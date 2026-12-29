using System;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Text;

namespace AuraNotch.App.Services
{
    /// <summary>
    /// Suppresses Windows' native bottom-right toast popup banners ONLY while AuraNotch is
    /// running, visible, and resumed — without touching the registry (so wpndatabase.db
    /// and Windows Notification Center history continue to work normally).
    /// </summary>
    internal sealed class WindowsToastSuppressorService : IDisposable
    {
        private const uint EVENT_OBJECT_SHOW = 0x8002;
        private const uint EVENT_OBJECT_LOCATIONCHANGE = 0x800B;
        private const uint WINEVENT_OUTOFCONTEXT = 0x0000;
        private const uint WINEVENT_SKIPOWNPROCESS = 0x0002;
        private const int OBJID_WINDOW = 0;
        private const int SW_HIDE = 0;
        private const uint MONITOR_DEFAULTTOPRIMARY = 1;

        private delegate void WinEventDelegate(
            IntPtr hWinEventHook,
            uint eventType,
            IntPtr hwnd,
            int idObject,
            int idChild,
            uint dwEventThread,
            uint dwmsEventTime);

        [StructLayout(LayoutKind.Sequential)]
        private struct RECT
        {
            public int Left;
            public int Top;
            public int Right;
            public int Bottom;
        }

        [StructLayout(LayoutKind.Sequential)]
        private struct MONITORINFO
        {
            public int cbSize;
            public RECT rcMonitor;
            public RECT rcWork;
            public uint dwFlags;
        }

        [DllImport("user32.dll")]
        private static extern IntPtr SetWinEventHook(
            uint eventMin,
            uint eventMax,
            IntPtr hmodWinEventProc,
            WinEventDelegate lpfnWinEventProc,
            uint idProcess,
            uint idThread,
            uint dwFlags);

        [DllImport("user32.dll")]
        private static extern bool UnhookWinEvent(IntPtr hWinEventHook);

        [DllImport("user32.dll", CharSet = CharSet.Auto)]
        private static extern int GetClassName(IntPtr hWnd, StringBuilder lpClassName, int nMaxCount);

        [DllImport("user32.dll", CharSet = CharSet.Auto)]
        private static extern int GetWindowText(IntPtr hWnd, StringBuilder lpString, int nMaxCount);

        [DllImport("user32.dll")]
        private static extern uint GetWindowThreadProcessId(IntPtr hWnd, out uint lpdwProcessId);

        [DllImport("user32.dll")]
        private static extern bool GetWindowRect(IntPtr hWnd, out RECT lpRect);

        [DllImport("user32.dll")]
        private static extern bool ShowWindow(IntPtr hWnd, int nCmdShow);

        [DllImport("user32.dll")]
        private static extern IntPtr MonitorFromPoint(POINT pt, uint dwFlags);

        [DllImport("user32.dll")]
        private static extern bool GetMonitorInfo(IntPtr hMonitor, ref MONITORINFO lpmi);

        [StructLayout(LayoutKind.Sequential)]
        private struct POINT
        {
            public int X;
            public int Y;
        }

        private readonly WinEventDelegate _winEventCallback;
        private IntPtr _showHook;
        private IntPtr _locationHook;
        private bool _isEnabled;
        private bool _disposed;

        public bool IsEnabled => _isEnabled;

        public WindowsToastSuppressorService()
        {
            // Keep delegate pinned on an instance field so GC cannot collect it while hooked.
            _winEventCallback = OnWinEvent;
        }

        public void SetEnabled(bool enabled)
        {
            if (_disposed)
                return;

            if (enabled)
            {
                _isEnabled = true;
                InstallHooks();
            }
            else
            {
                _isEnabled = false;
                RemoveHooks();
            }
        }

        private void InstallHooks()
        {
            try
            {
                const uint flags = WINEVENT_OUTOFCONTEXT | WINEVENT_SKIPOWNPROCESS;

                if (_showHook == IntPtr.Zero)
                {
                    _showHook = SetWinEventHook(
                        EVENT_OBJECT_SHOW,
                        EVENT_OBJECT_SHOW,
                        IntPtr.Zero,
                        _winEventCallback,
                        0,
                        0,
                        flags);
                }

                if (_locationHook == IntPtr.Zero)
                {
                    _locationHook = SetWinEventHook(
                        EVENT_OBJECT_LOCATIONCHANGE,
                        EVENT_OBJECT_LOCATIONCHANGE,
                        IntPtr.Zero,
                        _winEventCallback,
                        0,
                        0,
                        flags);
                }
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[TOAST-SUPPRESS] Hook install failed: " + ex.Message);
            }
        }

        private void RemoveHooks()
        {
            if (_showHook != IntPtr.Zero)
            {
                try { UnhookWinEvent(_showHook); } catch { }
                _showHook = IntPtr.Zero;
            }

            if (_locationHook != IntPtr.Zero)
            {
                try { UnhookWinEvent(_locationHook); } catch { }
                _locationHook = IntPtr.Zero;
            }
        }

        private void OnWinEvent(
            IntPtr hWinEventHook,
            uint eventType,
            IntPtr hwnd,
            int idObject,
            int idChild,
            uint dwEventThread,
            uint dwmsEventTime)
        {
            if (!_isEnabled || _disposed || hwnd == IntPtr.Zero || idObject != OBJID_WINDOW || idChild != 0)
                return;

            try
            {
                var classBuf = new StringBuilder(64);
                if (GetClassName(hwnd, classBuf, classBuf.Capacity) <= 0)
                    return;

                if (!string.Equals(classBuf.ToString(), "Windows.UI.Core.CoreWindow", StringComparison.Ordinal))
                    return;

                GetWindowThreadProcessId(hwnd, out uint pid);
                if (pid == 0)
                    return;

                string procName;
                try
                {
                    using Process proc = Process.GetProcessById((int)pid);
                    procName = proc.ProcessName;
                }
                catch
                {
                    return;
                }

                if (!string.Equals(procName, "ShellExperienceHost", StringComparison.OrdinalIgnoreCase))
                    return;

                var titleBuf = new StringBuilder(128);
                GetWindowText(hwnd, titleBuf, titleBuf.Capacity);
                string title = titleBuf.ToString().Trim();

                // Explicitly never hide Action Center, Notification Center, Quick Settings, Calendar, or Volume flyouts.
                if (title.Equals("Notification Center", StringComparison.OrdinalIgnoreCase) ||
                    title.Equals("Action center", StringComparison.OrdinalIgnoreCase) ||
                    title.Equals("Quick settings", StringComparison.OrdinalIgnoreCase) ||
                    title.Equals("Control Center", StringComparison.OrdinalIgnoreCase) ||
                    title.Equals("Calendar", StringComparison.OrdinalIgnoreCase) ||
                    title.Equals("Volume Control", StringComparison.OrdinalIgnoreCase))
                {
                    return;
                }

                if (!GetWindowRect(hwnd, out RECT rect))
                    return;

                int width = rect.Right - rect.Left;
                int height = rect.Bottom - rect.Top;

                // Safety guard: never hide tall/wide panels even if title changes.
                if (width <= 0 || height <= 0 || width > 480 || height > 340)
                    return;

                bool isMatch = title.Equals("New notification", StringComparison.OrdinalIgnoreCase);

                if (!isMatch && IsBottomRightToastGeometry(rect, width, height))
                {
                    isMatch = true;
                }

                if (isMatch)
                {
                    ShowWindow(hwnd, SW_HIDE);
                    Debug.WriteLine($"[TOAST-SUPPRESS] Hid native toast hwnd=0x{hwnd.ToInt64():X} title='{title}' size={width}x{height}");
                }
            }
            catch
            {
                // Ignore transient window/process races.
            }
        }

        private static bool IsBottomRightToastGeometry(RECT rect, int width, int height)
        {
            if (width < 250 || width > 460 || height < 60 || height > 300)
                return false;

            IntPtr monitor = MonitorFromPoint(new POINT { X = 0, Y = 0 }, MONITOR_DEFAULTTOPRIMARY);
            if (monitor == IntPtr.Zero)
                return false;

            var mi = new MONITORINFO { cbSize = Marshal.SizeOf<MONITORINFO>() };
            if (!GetMonitorInfo(monitor, ref mi))
                return false;

            // Typical native Windows toast sits near the bottom-right corner of the primary monitor.
            bool nearRight = rect.Right >= mi.rcMonitor.Right - 80 && rect.Right <= mi.rcMonitor.Right + 20;
            bool nearBottom = rect.Bottom >= mi.rcMonitor.Bottom - 120 && rect.Bottom <= mi.rcMonitor.Bottom + 20;
            return nearRight && nearBottom;
        }

        public void Dispose()
        {
            if (_disposed)
                return;

            _disposed = true;
            _isEnabled = false;
            RemoveHooks();
        }
    }
}
