using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Net;
using System.Net.Http;
using System.Net.NetworkInformation;
using System.Net.WebSockets;
using System.Runtime.InteropServices;
using System.Security.Policy;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;
using System.Windows;
using System.Windows.Interop;
using System.Windows.Threading;
using Windows.Media.Control;
using Windows.Storage.Streams;
using Forms = System.Windows.Forms;
using Drawing = System.Drawing;
using System.Diagnostics;
using Microsoft.Win32;
using AuraNotch.App.Services;

namespace AuraNotch.App
{
    public partial class MainWindow : Window
    {
        private const string AppVersion = "1.0.4"; // Bump this with each release
        private const string GitHubOwner = "amitesh0304";
        private const string GitHubRepo = "AuraNotch";

        private async Task CheckForUpdatesAsync()
        {
            try
            {
                using var http = new HttpClient();
                http.DefaultRequestHeaders.UserAgent.ParseAdd("AuraNotch-Updater");

                string json = await http.GetStringAsync(
                    $"https://api.github.com/repos/{GitHubOwner}/{GitHubRepo}/releases/latest");

                using var doc = JsonDocument.Parse(json);
                string tag = doc.RootElement.GetProperty("tag_name").GetString() ?? "";
                string latestVerStr = tag.TrimStart('v', 'V');

                if (!Version.TryParse(latestVerStr, out var latestVer) ||
                    !Version.TryParse(AppVersion, out var currentVer) ||
                    latestVer <= currentVer)
                {
                    return; // Already up to date
                }

                // Find AuraNotch_Setup.exe in the release assets
                string? downloadUrl = null;
                foreach (var asset in doc.RootElement.GetProperty("assets").EnumerateArray())
                {
                    string name = asset.GetProperty("name").GetString() ?? "";
                    if (name.EndsWith(".exe", StringComparison.OrdinalIgnoreCase))
                    {
                        downloadUrl = asset.GetProperty("browser_download_url").GetString();
                        break;
                    }
                }

                if (string.IsNullOrEmpty(downloadUrl)) return;

                var result = System.Windows.MessageBox.Show(
                    $"AuraNotch {tag} is available (you have v{AppVersion}).\n\nDownload and install now?",
                    "AuraNotch Update",
                    System.Windows.MessageBoxButton.YesNo,
                    System.Windows.MessageBoxImage.Information);

                if (result != System.Windows.MessageBoxResult.Yes) return;

                string tempPath = Path.Combine(Path.GetTempPath(), "AuraNotch_Setup.exe");
                byte[] data = await http.GetByteArrayAsync(downloadUrl);
                await File.WriteAllBytesAsync(tempPath, data);

                Process.Start(new ProcessStartInfo
                {
                    FileName = tempPath,
                    Arguments = "/VERYSILENT /CLOSEAPPLICATIONS /RESTARTAPPLICATIONS /NORESTART",
                    UseShellExecute = true
                });

                System.Windows.Application.Current.Shutdown();
            }
            catch
            {
                // Silently ignore network/offline errors on startup
            }
        }
        private const int GWL_EXSTYLE = -20;
        private const int WS_EX_TRANSPARENT = 0x00000020;
        private const int WS_EX_TOOLWINDOW = 0x00000080;

        private Forms.NotifyIcon? _trayIcon;
        private Forms.ToolStripMenuItem? _pauseMenuItem;
        private Forms.ToolStripMenuItem? _startupMenuItem;
        private const string StartupRunKey = @"SOFTWARE\Microsoft\Windows\CurrentVersion\Run";
        private const string StartupValueName = "AuraNotch";
        private bool _isPaused;
        private bool _isHiddenForFullscreen;
        private const double ReferenceScreenWidth = 1536.0; // Change to 1920.0 if you use 1080p at 100% scaling
        private double _barScale = 1.0;
        private double _notchScale = 1.0;
        private DateTimeOffset _lastFullscreenCheck = DateTimeOffset.MinValue;

        private readonly DispatcherTimer hoverTimer;
        private readonly DispatcherTimer mediaRefreshTimer;
        private readonly DispatcherTimer collapseRegionTimer;

        private readonly DispatcherTimer systemStatsTimer;
        private readonly DispatcherTimer audioMeterTimer;
        private readonly DispatcherTimer backdropShowTimer;
        private HwndSource? _backdropSource;
        private object? _dispatcherQueueController;
        private Windows.UI.Composition.Compositor? _compositor;
        private Windows.UI.Composition.Desktop.DesktopWindowTarget? _backdropTarget;
        private Windows.UI.Composition.SpriteVisual? _backdropVisual;
        private Windows.UI.Composition.CompositionRoundedRectangleGeometry? _backdropRoundedGeom;
        private DispatcherTimer? _backdropWarmUpTimer;
        private bool _isNativeBackdropAvailable = false;
        private bool _backdropVisible = false;
        private IAudioMeterInformation? _audioMeter;
        private DateTimeOffset _lastAudioMeterRetry = DateTimeOffset.MinValue;
        private DateTimeOffset _lastAudioDebugLog = DateTimeOffset.MinValue;
        private int _zeroPeakTicks = 0;
        private bool _audioLevelSettledAtZero = true;
        private long lastBytesReceived;
        private long lastBytesSent;
        private DateTimeOffset lastNetworkSampleTime;

        private GlobalSystemMediaTransportControlsSessionManager? mediaManager;

        private readonly Dictionary<string, MediaCache> mediaCache = new();

        private bool isExpanded = false;
        private bool isMiniLyricsMode = false;
        private bool isNotificationPillActive = false;
        private bool isExpandedNotificationPillActive = false;
        private bool isNotificationPillHitActive = false;
        private NotificationListenerService? _notificationListener;
        private WindowsToastSuppressorService? _toastSuppressor;
        private double miniNotchWidthCss = 216.0;
        private double miniNotchHeightCss = 23.0;
        private bool isMiniNotchHitActive = false;
        private bool isMiniDragActive = false;
        private DateTimeOffset _miniExitGraceUntil = DateTimeOffset.MinValue;
        private bool isWebViewReady = false;
        private bool isInteractionLocked = false;
        private bool isPinned = false;
        private bool isRefreshingMedia = false;

        private string? selectedSourceId;
        private bool manualSelectionLocked;
        private string? lastPlayingSourceId;
        private int? lastWindowsVolume;

        private static readonly HttpClient lyricsHttp = new HttpClient
        {
            Timeout = TimeSpan.FromSeconds(6)
        };

        private static readonly HttpClient jioSaavnHttp = CreateJioSaavnHttpClient();
        private static readonly HttpClient lyricsPlusHttp = CreateLyricsPlusHttpClient();
        private static readonly HttpClient lyricsMintHttp = CreateLyricsMintHttpClient();

        private static readonly string[] LyricsPlusMirrors =
        {
            "https://lyricsplus.binimum.org",
            "https://lyricsplus.atomix.one",
            "https://lyricsplus.prjktla.workers.dev",
            "https://lyricsplus-seven.vercel.app"
        };

        private readonly Dictionary<string, LyricLine[]> lyricsCache = new(StringComparer.OrdinalIgnoreCase);
        private readonly HashSet<string> lyricsInFlight = new(StringComparer.OrdinalIgnoreCase);
        private string? lastSentLyricsKey;

        private readonly LiveLyricSyncService _liveLyricSync;
        private string? _activeLyricsSourceId;
        private string? _activeLyricsKey;
        private LyricLine[] _activeLyricsLines = Array.Empty<LyricLine>();
        private bool _activeTrackIsPlaying;

        private sealed record LyricWord(double Time, double EndTime, string Text);

        private sealed class LyricLine
        {
            public double Time { get; set; }
            public string Text { get; set; } = "";
            public LyricWord[]? Words { get; set; }
        }

        // Chrome extension WebSocket bridge (ws://127.0.0.1:49152/)
        private const string ChromeExtensionSourceId = "chrome-extension";
        private HttpListener? extensionListener;
        private WebSocket? extensionSocket;
        private CancellationTokenSource? extensionCts;
        private DateTimeOffset lastExtensionUpdate = DateTimeOffset.MinValue;
        private bool isExtensionSourceShown;
        private bool isExtensionPlaying;
        private bool IsChromeExtensionActive =>
            (DateTimeOffset.UtcNow - lastExtensionUpdate).TotalSeconds < 3.0;

        private readonly JsonSerializerOptions jsonOptions =
            new JsonSerializerOptions
            {
                PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
                DefaultIgnoreCondition =
                    System.Text.Json.Serialization.JsonIgnoreCondition.WhenWritingNull
            };

        private sealed class MediaCache
        {
            public string Title { get; set; } = "";
            public string Artist { get; set; } = "";
            public string AlbumArt { get; set; } = "";

            public bool? IsPlaying { get; set; }

            public bool? PendingPlaybackStatus { get; set; }

            public DateTimeOffset PendingStatusSince { get; set; }

            // Temporary timeline synchronization.
            public double? OptimisticPositionSeconds { get; set; }

            public DateTimeOffset OptimisticPositionSince { get; set; }
            public double DurationSeconds { get; set; }

            public double LastPositionSeconds { get; set; }
            public DateTimeOffset LastPositionUpdatedAt { get; set; }
            public double LastWindowsPositionSeconds { get; set; }
            public DateTimeOffset LastWindowsUpdatedTime { get; set; }

            // Incremented on media commands so stale in-flight refreshes cannot overwrite newer state.
            public long StateVersion { get; set; }

            // Tracks the expected state after an explicit playPause command until Windows reports it.
            public bool? CommandExpectedIsPlaying { get; set; }
            public DateTimeOffset CommandExpectedSince { get; set; }
        }

        [StructLayout(LayoutKind.Sequential)]
        private struct POINT
        {
            public int X;
            public int Y;
        }

        [StructLayout(LayoutKind.Sequential)]
        private struct RECT
        {
            public int Left;
            public int Top;
            public int Right;
            public int Bottom;
        }

        [DllImport("user32.dll")]
        private static extern bool GetCursorPos(out POINT lpPoint);

        [DllImport("user32.dll")]
        private static extern short GetAsyncKeyState(int vKey);

        private const int VK_LBUTTON = 0x01;

        [DllImport("user32.dll")]
        private static extern bool GetWindowRect(
            IntPtr hWnd,
            out RECT lpRect
        );

        private enum QUERY_USER_NOTIFICATION_STATE
        {
            QUNS_NOT_PRESENT = 1,
            QUNS_BUSY = 2,
            QUNS_RUNNING_D3D_FULL_SCREEN = 3,
            QUNS_PRESENTATION_MODE = 4,
            QUNS_ACCEPTS_NOTIFICATIONS = 5,
            QUNS_QUIET_TIME = 6,
            QUNS_APP = 7
        }

        [StructLayout(LayoutKind.Sequential)]
        private struct MONITORINFO
        {
            public int cbSize;
            public RECT rcMonitor;
            public RECT rcWork;
            public uint dwFlags;
        }

        [DllImport("shell32.dll")]
        private static extern int SHQueryUserNotificationState(out QUERY_USER_NOTIFICATION_STATE pquns);

        [DllImport("user32.dll")]
        private static extern IntPtr GetForegroundWindow();

        [DllImport("user32.dll")]
        private static extern IntPtr MonitorFromWindow(IntPtr hwnd, uint dwFlags);

        [DllImport("user32.dll")]
        private static extern bool GetMonitorInfo(IntPtr hMonitor, ref MONITORINFO lpmi);

        [DllImport("user32.dll", CharSet = CharSet.Auto)]
        private static extern int GetClassName(IntPtr hWnd, StringBuilder lpClassName, int nMaxCount);

        private const uint MONITOR_DEFAULTTONEAREST = 2;
        private const int GWL_STYLE = -16;
        private const int WS_CAPTION = 0x00C00000;

        [DllImport("gdi32.dll")]
        private static extern IntPtr CreateRectRgn(int left, int top, int right, int bottom);

        [DllImport("gdi32.dll")]
        private static extern IntPtr CreateRoundRectRgn(int nLeftRect, int nTopRect, int nRightRect, int nBottomRect, int nWidthEllipse, int nHeightEllipse);

        [DllImport("gdi32.dll")]
        private static extern bool DeleteObject(IntPtr hObject);

        [DllImport("user32.dll")]
        private static extern bool ShowWindow(IntPtr hWnd, int nCmdShow);

        [DllImport("user32.dll")]
        private static extern bool SetForegroundWindow(IntPtr hWnd);

        [DllImport("user32.dll", CharSet = CharSet.Unicode)]
        private static extern bool SystemParametersInfo(uint uiAction, uint uiParam, StringBuilder pvParam, uint fWinIni);

        [DllImport("user32.dll")]
        private static extern uint GetSysColor(int nIndex);

        private const int SW_HIDE = 0;
        private const int SW_RESTORE = 9;
        private const int WS_POPUP = unchecked((int)0x80000000);
        private const int WS_EX_TOPMOST = 0x00000008;
        private const int WS_EX_NOACTIVATE = 0x08000000;
        private const int WS_EX_NOREDIRECTIONBITMAP = 0x00200000;
        private const uint SWP_SHOWWINDOW = 0x0040;
        private const int WM_SETTINGCHANGE = 0x001A;
        private const uint SPI_SETDESKWALLPAPER = 0x0014;
        private const uint SPI_GETDESKWALLPAPER = 0x0073;
        private const int COLOR_DESKTOP = 1;

        [StructLayout(LayoutKind.Sequential)]
        private struct DispatcherQueueOptions
        {
            public int dwSize;
            public int threadType;
            public int apartmentType;
        }

        [DllImport("CoreMessaging.dll")]
        private static extern int CreateDispatcherQueueController(
            DispatcherQueueOptions options,
            [MarshalAs(UnmanagedType.IUnknown)] out object dispatcherQueueController);

        [ComImport]
        [Guid("29E691FA-4567-4DCA-B319-D0F207EB6807")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface ICompositorDesktopInterop
        {
            [PreserveSig]
            int CreateDesktopWindowTarget(
                IntPtr hwndTarget,
                [MarshalAs(UnmanagedType.Bool)] bool isTopmost,
                out IntPtr result);
        }

        private enum GRAPHICS_EFFECT_PROPERTY_MAPPING
        {
            GRAPHICS_EFFECT_PROPERTY_MAPPING_UNKNOWN = 0,
            GRAPHICS_EFFECT_PROPERTY_MAPPING_DIRECT = 1
        }

        [ComImport]
        [Guid("2FC57384-A068-44D7-A331-30982FCF7177")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IGraphicsEffectD2D1Interop
        {
            [PreserveSig]
            int GetEffectId(out Guid id);

            [PreserveSig]
            int GetNamedPropertyMapping(
                [MarshalAs(UnmanagedType.LPWStr)] string name,
                out uint index,
                out GRAPHICS_EFFECT_PROPERTY_MAPPING mapping);

            [PreserveSig]
            int GetPropertyCount(out uint count);

            [PreserveSig]
            int GetProperty(uint index, [MarshalAs(UnmanagedType.IInspectable)] out object value);

            [PreserveSig]
            int GetSource(uint index, out Windows.Graphics.Effects.IGraphicsEffectSource source);

            [PreserveSig]
            int GetSourceCount(out uint count);
        }

        private sealed class D2DGaussianBlurEffect : Windows.Graphics.Effects.IGraphicsEffect, IGraphicsEffectD2D1Interop
        {
            private static readonly Guid CLSID_D2D1GaussianBlur = new Guid("1feb6d69-2fe6-4ac9-8c58-1d7f93e7a6a5");

            public string Name { get; set; } = "BackdropBlur";
            public float BlurAmount { get; set; } = 22f;
            public Windows.Graphics.Effects.IGraphicsEffectSource? Source { get; set; }

            public int GetEffectId(out Guid id)
            {
                id = CLSID_D2D1GaussianBlur;
                return 0;
            }

            public int GetNamedPropertyMapping(string name, out uint index, out GRAPHICS_EFFECT_PROPERTY_MAPPING mapping)
            {
                index = 0;
                mapping = GRAPHICS_EFFECT_PROPERTY_MAPPING.GRAPHICS_EFFECT_PROPERTY_MAPPING_UNKNOWN;
                return unchecked((int)0x80070057); // E_INVALIDARG
            }

            public int GetPropertyCount(out uint count)
            {
                count = 3;
                return 0;
            }

            public int GetProperty(uint index, out object value)
            {
                switch (index)
                {
                    case 0: // D2D1_GAUSSIANBLUR_PROP_STANDARD_DEVIATION
                        value = Windows.Foundation.PropertyValue.CreateSingle(BlurAmount);
                        return 0;
                    case 1: // D2D1_GAUSSIANBLUR_PROP_OPTIMIZATION (1 = Balanced)
                        value = Windows.Foundation.PropertyValue.CreateUInt32(1u);
                        return 0;
                    case 2: // D2D1_GAUSSIANBLUR_PROP_BORDER_MODE (1 = Hard)
                        value = Windows.Foundation.PropertyValue.CreateUInt32(1u);
                        return 0;
                    default:
                        value = null!;
                        return unchecked((int)0x80070057);
                }
            }

            public int GetSource(uint index, out Windows.Graphics.Effects.IGraphicsEffectSource source)
            {
                if (index == 0 && Source != null)
                {
                    source = Source;
                    return 0;
                }
                source = null!;
                return unchecked((int)0x80070057);
            }

            public int GetSourceCount(out uint count)
            {
                count = Source != null ? 1u : 0u;
                return 0;
            }
        }

        [DllImport("user32.dll")]
        private static extern int SetWindowRgn(IntPtr hWnd, IntPtr hRgn, bool bRedraw);

        [DllImport("user32.dll")]
        private static extern int GetWindowLong(IntPtr hWnd, int nIndex);

        [DllImport("user32.dll")]
        private static extern int SetWindowLong(IntPtr hWnd, int nIndex, int dwNewLong);

        [DllImport("user32.dll")]
        private static extern bool SetWindowPos(
            IntPtr hWnd,
            IntPtr hWndInsertAfter,
            int X,
            int Y,
            int cx,
            int cy,
            uint uFlags);

        [DllImport("user32.dll")]
        private static extern IntPtr WindowFromPoint(POINT point);

        [DllImport("user32.dll")]
        private static extern uint GetWindowThreadProcessId(IntPtr hWnd, out uint lpdwProcessId);

        [DllImport("user32.dll")]
        private static extern bool PostMessage(IntPtr hWnd, uint Msg, IntPtr wParam, IntPtr lParam);

        private const uint WM_MOUSELEAVE = 0x02A3;
        private const uint WM_NCMOUSELEAVE = 0x02A2;

        private static void DismissUnderlyingHover(POINT cursor, IntPtr selfHwnd)
        {
            IntPtr underHwnd = WindowFromPoint(cursor);
            if (underHwnd == IntPtr.Zero || underHwnd == selfHwnd)
                return;

            GetWindowThreadProcessId(underHwnd, out uint underPid);
            GetWindowThreadProcessId(selfHwnd, out uint selfPid);
            if (underPid == selfPid)
                return;

            PostMessage(underHwnd, WM_MOUSELEAVE, IntPtr.Zero, IntPtr.Zero);
            PostMessage(underHwnd, WM_NCMOUSELEAVE, IntPtr.Zero, IntPtr.Zero);
        }

        private const uint SWP_NOMOVE = 0x0002;
        private const uint SWP_NOSIZE = 0x0001;
        private const uint SWP_NOZORDER = 0x0004;
        private const uint SWP_NOACTIVATE = 0x0010;
        private const uint SWP_FRAMECHANGED = 0x0020;

        [StructLayout(LayoutKind.Sequential)]
        private struct SYSTEM_POWER_STATUS
        {
            public byte ACLineStatus;
            public byte BatteryFlag;
            public byte BatteryLifePercent;
            public byte SystemStatusFlag;
            public int BatteryLifeTime;
            public int BatteryFullLifeTime;
        }

        [DllImport("kernel32.dll")]
        private static extern bool GetSystemPowerStatus(out SYSTEM_POWER_STATUS status);

        private static int? GetBatteryPercentage()
        {
            if (GetSystemPowerStatus(out SYSTEM_POWER_STATUS status) &&
                status.BatteryLifePercent <= 100)
            {
                return status.BatteryLifePercent;
            }

            // Returns null if no battery is detected (e.g., desktop PC) or value is unknown (255).
            return null;
        }

        // ==========================================
        // WINDOWS MASTER VOLUME (CORE AUDIO COM)
        // ==========================================

        private static readonly Guid CLSID_MMDeviceEnumerator =
            new Guid("BCDE0395-E52F-467C-8E3D-C4579291692E");

        private static readonly Guid IID_IAudioEndpointVolume =
            new Guid("5CDF2C82-841E-4546-9722-0CF74078229A");

        private static readonly Guid IID_IAudioMeterInformation =
            new Guid("C02216F6-8C67-4B5B-9D00-D008E73E0064");

        private static readonly Guid IID_IAudioSessionManager2 =
            new Guid("77AA99A0-1BD6-484F-8BC7-2C654C9A9B6F");

        private static readonly Guid IID_IAudioSessionControl2 =
            new Guid("bfb7ff88-7239-4fc9-8fa2-07c950be9c6d");

        private static readonly Guid IID_ISimpleAudioVolume =
            new Guid("87CE5498-68D6-44E5-9215-6DA47EF883D8");

        [ComImport]
        [Guid("77AA99A0-1BD6-484F-8BC7-2C654C9A9B6F")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IAudioSessionManager2
        {
            [PreserveSig]
            int GetAudioSessionControl(IntPtr AudioSessionGuid, uint StreamFlags, out IntPtr SessionControl);

            [PreserveSig]
            int GetSimpleAudioVolume(IntPtr AudioSessionGuid, uint StreamFlags, out IntPtr AudioVolume);

            [PreserveSig]
            int GetSessionEnumerator(out IAudioSessionEnumerator SessionEnum);

            [PreserveSig]
            int RegisterSessionNotification(IntPtr SessionNotification);

            [PreserveSig]
            int UnregisterSessionNotification(IntPtr SessionNotification);

            [PreserveSig]
            int RegisterDuckNotification([MarshalAs(UnmanagedType.LPWStr)] string sessionID, IntPtr duckNotification);

            [PreserveSig]
            int UnregisterDuckNotification(IntPtr duckNotification);
        }

        [ComImport]
        [Guid("E2F5BB11-0570-40CA-ACDD-3AA01277DEE8")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IAudioSessionEnumerator
        {
            [PreserveSig]
            int GetCount(out int SessionCount);

            [PreserveSig]
            int GetSession(int SessionCount, out IAudioSessionControl2 Session);
        }

        [ComImport]
        [Guid("bfb7ff88-7239-4fc9-8fa2-07c950be9c6d")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IAudioSessionControl2
        {
            [PreserveSig] int GetState(out int pRetVal);
            [PreserveSig] int GetDisplayName([MarshalAs(UnmanagedType.LPWStr)] out string pRetVal);
            [PreserveSig] int SetDisplayName([MarshalAs(UnmanagedType.LPWStr)] string Value, ref Guid EventContext);
            [PreserveSig] int GetIconPath([MarshalAs(UnmanagedType.LPWStr)] out string pRetVal);
            [PreserveSig] int SetIconPath([MarshalAs(UnmanagedType.LPWStr)] string Value, ref Guid EventContext);
            [PreserveSig] int GetGroupingParam(out Guid pRetVal);
            [PreserveSig] int SetGroupingParam(ref Guid Override, ref Guid EventContext);
            [PreserveSig] int RegisterAudioSessionNotification(IntPtr NewNotifications);
            [PreserveSig] int UnregisterAudioSessionNotification(IntPtr NewNotifications);
            [PreserveSig] int GetSessionIdentifier([MarshalAs(UnmanagedType.LPWStr)] out string pRetVal);
            [PreserveSig] int GetSessionInstanceIdentifier([MarshalAs(UnmanagedType.LPWStr)] out string pRetVal);
            [PreserveSig] int GetProcessId(out uint pRetVal);
            [PreserveSig] int IsSystemSoundsSession();
            [PreserveSig] int SetDuckingPreference([MarshalAs(UnmanagedType.Bool)] bool optOut);
        }

        [ComImport]
        [Guid("87CE5498-68D6-44E5-9215-6DA47EF883D8")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface ISimpleAudioVolume
        {
            [PreserveSig]
            int SetMasterVolume(float fLevel, ref Guid EventContext);

            [PreserveSig]
            int GetMasterVolume(out float pfLevel);

            [PreserveSig]
            int SetMute([MarshalAs(UnmanagedType.Bool)] bool bMute, ref Guid EventContext);

            [PreserveSig]
            int GetMute([MarshalAs(UnmanagedType.Bool)] out bool pbMute);
        }

        [ComImport]
        [Guid("C02216F6-8C67-4B5B-9D00-D008E73E0064")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IAudioMeterInformation
        {
            [PreserveSig]
            int GetPeakValue(out float pfPeak);
        }

        [ComImport]
        [Guid("A95664D2-9614-4F35-A746-DE8DB63617E6")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IMMDeviceEnumerator
        {
            int EnumAudioEndpoints(int dataFlow, int stateMask, out object devices);

            [PreserveSig]
            int GetDefaultAudioEndpoint(int dataFlow, int role, out IMMDevice device);
        }

        [ComImport]
        [Guid("D666063F-1587-4E43-81F1-B948E807363F")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IMMDevice
        {
            [PreserveSig]
            int Activate(
                ref Guid iid,
                int dwClsCtx,
                IntPtr pActivationParams,
                [MarshalAs(UnmanagedType.IUnknown)] out object interfacePointer);
        }

        [ComImport]
        [Guid("5CDF2C82-841E-4546-9722-0CF74078229A")]
        [InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
        private interface IAudioEndpointVolume
        {
            int RegisterControlChangeNotify(IntPtr notify);
            int UnregisterControlChangeNotify(IntPtr notify);
            int GetChannelCount(out uint channelCount);
            int SetMasterVolumeLevel(float levelDb, Guid eventContext);

            [PreserveSig]
            int SetMasterVolumeLevelScalar(float level, Guid eventContext);

            int GetMasterVolumeLevel(out float levelDb);

            [PreserveSig]
            int GetMasterVolumeLevelScalar(out float level);
        }

        private static IAudioEndpointVolume? GetMasterVolumeEndpoint()
        {
            Type? enumeratorType = Type.GetTypeFromCLSID(CLSID_MMDeviceEnumerator);
            if (enumeratorType == null)
                return null;

            var enumerator = (IMMDeviceEnumerator?)Activator.CreateInstance(enumeratorType);
            if (enumerator == null)
                return null;

            try
            {
                // eRender = 0 (playback/speakers), eMultimedia = 1
                if (enumerator.GetDefaultAudioEndpoint(0, 1, out IMMDevice device) != 0 || device == null)
                    return null;

                try
                {
                    Guid iid = IID_IAudioEndpointVolume;
                    // CLSCTX_ALL = 23
                    if (device.Activate(ref iid, 23, IntPtr.Zero, out object endpointObj) != 0)
                        return null;

                    return endpointObj as IAudioEndpointVolume;
                }
                finally
                {
                    Marshal.ReleaseComObject(device);
                }
            }
            finally
            {
                Marshal.ReleaseComObject(enumerator);
            }
        }

        private static void SetWindowsVolume(int percent)
        {
            IAudioEndpointVolume? endpoint = null;
            try
            {
                endpoint = GetMasterVolumeEndpoint();
                if (endpoint == null)
                    return;

                float scalar = Math.Clamp(percent, 0, 100) / 100f;
                endpoint.SetMasterVolumeLevelScalar(scalar, Guid.Empty);
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Volume set error: " + ex.Message);
            }
            finally
            {
                if (endpoint != null)
                    Marshal.ReleaseComObject(endpoint);
            }
        }

        private static int? GetWindowsVolume()
        {
            IAudioEndpointVolume? endpoint = null;
            try
            {
                endpoint = GetMasterVolumeEndpoint();
                if (endpoint == null)
                    return null;

                if (endpoint.GetMasterVolumeLevelScalar(out float level) != 0)
                    return null;

                return (int)Math.Round(Math.Clamp(level, 0f, 1f) * 100f);
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Volume read error: " + ex.Message);
                return null;
            }
            finally
            {
                if (endpoint != null)
                    Marshal.ReleaseComObject(endpoint);
            }
        }

        private static bool MatchesSourceProcess(string sourceId, string processName)
        {
            if (string.IsNullOrWhiteSpace(sourceId) || string.IsNullOrWhiteSpace(processName))
                return false;

            string src = sourceId.ToLowerInvariant();
            string proc = processName.ToLowerInvariant();

            if (src == ChromeExtensionSourceId)
                return proc == "chrome";

            if (src.Contains("spotify") && proc.Contains("spotify"))
                return true;
            if ((src.Contains("msedge") || src.Contains("microsoftedge") || src == "edge") && proc.Contains("msedge"))
                return true;
            if (src.Contains("chrome") && proc == "chrome")
                return true;
            if (src.Contains("brave") && proc.Contains("brave"))
                return true;
            if (src.Contains("firefox") && proc.Contains("firefox"))
                return true;
            if (src.Contains("opera") && proc.Contains("opera"))
                return true;
            if (src.Contains("vlc") && proc.Contains("vlc"))
                return true;
            if (src.Contains("foobar") && proc.Contains("foobar"))
                return true;

            string friendly = GetFriendlyAppName(sourceId).ToLowerInvariant();
            if (!string.IsNullOrWhiteSpace(friendly) &&
                friendly != "unknown app" &&
                (proc == friendly || proc.Contains(friendly)))
            {
                return true;
            }

            return false;
        }

        private int? AdjustActiveSourceVolume(string? requestedSourceId, int deltaPercent)
        {
            string? targetSource = !string.IsNullOrWhiteSpace(requestedSourceId)
                ? requestedSourceId
                : (!string.IsNullOrWhiteSpace(selectedSourceId) ? selectedSourceId : lastPlayingSourceId);

            if (string.IsNullOrWhiteSpace(targetSource))
                return null;

            IMMDeviceEnumerator? enumerator = null;
            IMMDevice? device = null;
            IAudioSessionManager2? sessionManager = null;
            IAudioSessionEnumerator? sessionEnumerator = null;
            var matchingVolumes = new List<ISimpleAudioVolume>();

            try
            {
                Type? enumeratorType = Type.GetTypeFromCLSID(CLSID_MMDeviceEnumerator);
                if (enumeratorType == null)
                    return null;

                enumerator = (IMMDeviceEnumerator?)Activator.CreateInstance(enumeratorType);
                if (enumerator == null)
                    return null;

                // eRender = 0 (playback/speakers); try eMultimedia (1) then fall back to eConsole (0)
                if (enumerator.GetDefaultAudioEndpoint(0, 1, out device) != 0 || device == null)
                {
                    if (enumerator.GetDefaultAudioEndpoint(0, 0, out device) != 0 || device == null)
                        return null;
                }

                Guid mgrIid = IID_IAudioSessionManager2;
                if (device.Activate(ref mgrIid, 23, IntPtr.Zero, out object mgrObj) != 0 || mgrObj == null)
                    return null;

                sessionManager = mgrObj as IAudioSessionManager2;
                if (sessionManager == null)
                    return null;

                if (sessionManager.GetSessionEnumerator(out sessionEnumerator) != 0 || sessionEnumerator == null)
                    return null;

                if (sessionEnumerator.GetCount(out int sessionCount) != 0 || sessionCount <= 0)
                    return null;

                for (int i = 0; i < sessionCount; i++)
                {
                    IAudioSessionControl2? ctrl = null;
                    bool keepCtrl = false;
                    try
                    {
                        if (sessionEnumerator.GetSession(i, out ctrl) != 0 || ctrl == null)
                            continue;

                        if (ctrl.GetProcessId(out uint pid) != 0 || pid == 0)
                            continue;

                        string procName;
                        try
                        {
                            using var proc = Process.GetProcessById((int)pid);
                            procName = proc.ProcessName;
                        }
                        catch
                        {
                            continue;
                        }

                        if (!MatchesSourceProcess(targetSource, procName))
                            continue;

                        if (ctrl is ISimpleAudioVolume simpleVol)
                        {
                            matchingVolumes.Add(simpleVol);
                            keepCtrl = true;
                        }
                    }
                    catch
                    {
                    }
                    finally
                    {
                        if (!keepCtrl && ctrl != null)
                        {
                            try { Marshal.ReleaseComObject(ctrl); } catch { }
                        }
                    }
                }

                if (matchingVolumes.Count == 0)
                    return null;

                if (matchingVolumes[0].GetMasterVolume(out float currentLevel) != 0)
                    return null;

                int currentPercent = (int)Math.Round(Math.Clamp(currentLevel, 0f, 1f) * 100f);
                int targetPercent = Math.Clamp(currentPercent + deltaPercent, 0, 100);
                float newLevel = targetPercent / 100f;
                Guid eventCtx = Guid.Empty;

                foreach (var vol in matchingVolumes)
                {
                    try
                    {
                        if (deltaPercent > 0 && vol.GetMute(out bool isMuted) == 0 && isMuted)
                        {
                            vol.SetMute(false, ref eventCtx);
                        }
                        vol.SetMasterVolume(newLevel, ref eventCtx);
                    }
                    catch
                    {
                    }
                }

                return targetPercent;
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Per-source volume error: " + ex.Message);
                return null;
            }
            finally
            {
                foreach (var vol in matchingVolumes)
                {
                    try { Marshal.ReleaseComObject(vol); } catch { }
                }
                if (sessionEnumerator != null)
                {
                    try { Marshal.ReleaseComObject(sessionEnumerator); } catch { }
                }
                if (sessionManager != null)
                {
                    try { Marshal.ReleaseComObject(sessionManager); } catch { }
                }
                if (device != null)
                {
                    try { Marshal.ReleaseComObject(device); } catch { }
                }
                if (enumerator != null)
                {
                    try { Marshal.ReleaseComObject(enumerator); } catch { }
                }
            }
        }

        private void ReleaseAudioMeter()
        {
            if (_audioMeter != null)
            {
                try
                {
                    Marshal.ReleaseComObject(_audioMeter);
                }
                catch
                {
                }
                _audioMeter = null;
            }
        }

        private IAudioMeterInformation? EnsureAudioMeter()
        {
            if (_audioMeter != null)
                return _audioMeter;

            DateTimeOffset now = DateTimeOffset.UtcNow;
            if ((now - _lastAudioMeterRetry).TotalMilliseconds < 1000)
                return null;

            _lastAudioMeterRetry = now;

            try
            {
                Type? enumeratorType = Type.GetTypeFromCLSID(CLSID_MMDeviceEnumerator);
                if (enumeratorType == null)
                    return null;

                var enumerator = (IMMDeviceEnumerator?)Activator.CreateInstance(enumeratorType);
                if (enumerator == null)
                    return null;

                try
                {
                    // eRender = 0 (playback/speakers); try eMultimedia (1) then fall back to eConsole (0)
                    if (enumerator.GetDefaultAudioEndpoint(0, 1, out IMMDevice device) != 0 || device == null)
                    {
                        if (enumerator.GetDefaultAudioEndpoint(0, 0, out device) != 0 || device == null)
                            return null;
                    }

                    try
                    {
                        Guid iid = IID_IAudioMeterInformation;
                        // CLSCTX_ALL = 23
                        if (device.Activate(ref iid, 23, IntPtr.Zero, out object meterObj) != 0)
                            return null;

                        _audioMeter = meterObj as IAudioMeterInformation;
                        return _audioMeter;
                    }
                    finally
                    {
                        Marshal.ReleaseComObject(device);
                    }
                }
                finally
                {
                    Marshal.ReleaseComObject(enumerator);
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Audio meter init error: " + ex.Message);
                ReleaseAudioMeter();
                return null;
            }
        }

        private float ReadAudioPeakLevel()
        {
            IAudioMeterInformation? meter = EnsureAudioMeter();
            if (meter == null)
                return 0f;

            try
            {
                if (meter.GetPeakValue(out float peak) != 0)
                {
                    ReleaseAudioMeter();
                    return 0f;
                }

                return Math.Clamp(peak, 0f, 1f);
            }
            catch (COMException)
            {
                ReleaseAudioMeter();
                return 0f;
            }
            catch
            {
                ReleaseAudioMeter();
                return 0f;
            }
        }

        private void UpdateAudioMeterTimerState()
        {
            bool shouldRun =
                isWebViewReady &&
                isMiniLyricsMode &&
                !_isPaused &&
                !_isHiddenForFullscreen;

            if (shouldRun)
            {
                if (!audioMeterTimer.IsEnabled)
                    audioMeterTimer.Start();
            }
            else
            {
                if (audioMeterTimer.IsEnabled)
                    audioMeterTimer.Stop();

                _zeroPeakTicks = 0;

                if (!_audioLevelSettledAtZero)
                {
                    _audioLevelSettledAtZero = true;
                    if (isWebViewReady)
                        SendToWebView(new { action = "audioLevel", level = 0.0 });
                }
            }
        }

        private void UpdateLiveLyricSyncState()
        {
            bool isPlainUnsynced =
                _activeLyricsLines.Length > 0 &&
                _activeLyricsLines[0].Time < 0;

            bool matchesSelectedSource =
                !string.IsNullOrWhiteSpace(_activeLyricsSourceId) &&
                string.Equals(selectedSourceId, _activeLyricsSourceId, StringComparison.OrdinalIgnoreCase);

            bool shouldRun =
                isWebViewReady &&
                !_isPaused &&
                !_isHiddenForFullscreen &&
                _activeTrackIsPlaying &&
                isPlainUnsynced &&
                matchesSelectedSource &&
                !string.IsNullOrWhiteSpace(_activeLyricsKey);

            if (shouldRun)
            {
                string[] plainTexts = _activeLyricsLines.Select(l => l.Text).ToArray();
                _liveLyricSync.StartOrUpdate(_activeLyricsSourceId!, _activeLyricsKey!, plainTexts);
            }
            else
            {
                _liveLyricSync.StopCapture();
            }
        }

        private void AudioMeterTimer_Tick(object? sender, EventArgs e)
        {
            if (!isWebViewReady || !isMiniLyricsMode || _isPaused || _isHiddenForFullscreen)
            {
                UpdateAudioMeterTimerState();
                return;
            }

            float peak = ReadAudioPeakLevel();
            if (peak < 0.005f)
            {
                _zeroPeakTicks++;
                if (_zeroPeakTicks >= 90)
                {
                    _zeroPeakTicks = 0;
                    ReleaseAudioMeter();
                }

                if (_audioLevelSettledAtZero)
                    return;

                _audioLevelSettledAtZero = true;
                SendToWebView(new { action = "audioLevel", level = 0.0 });
                return;
            }

            _zeroPeakTicks = 0;
            _audioLevelSettledAtZero = false;

            DateTimeOffset now = DateTimeOffset.UtcNow;
            if ((now - _lastAudioDebugLog).TotalSeconds >= 2.0)
            {
                _lastAudioDebugLog = now;
                System.Diagnostics.Debug.WriteLine($"AuraNotch AudioPeak: {peak:F4}");
            }

            SendToWebView(new { action = "audioLevel", level = Math.Round(peak, 4) });
        }

        public MainWindow()
        {
            if (lyricsHttp.DefaultRequestHeaders.UserAgent.Count == 0)
            {
                lyricsHttp.DefaultRequestHeaders.UserAgent.ParseAdd("AuraNotch/1.0");
            }

            InitializeComponent();

            hoverTimer = new DispatcherTimer
            {
                Interval = TimeSpan.FromMilliseconds(16)
            };

            

        hoverTimer.Tick += HoverTimer_Tick;

            mediaRefreshTimer = new DispatcherTimer
            {
                Interval = TimeSpan.FromMilliseconds(500)
            };

            mediaRefreshTimer.Tick += MediaRefreshTimer_Tick;

            collapseRegionTimer = new DispatcherTimer
            {
                Interval = TimeSpan.FromMilliseconds(500)
            };

            collapseRegionTimer.Tick += (s, e) =>
            {
                collapseRegionTimer.Stop();
                if (!isExpanded)
                    ApplyWindowRegion(false);
            };

            systemStatsTimer = new DispatcherTimer
            {
                Interval = TimeSpan.FromSeconds(1)
            };
            systemStatsTimer.Tick += SystemStatsTimer_Tick;

            audioMeterTimer = new DispatcherTimer
            {
                Interval = TimeSpan.FromMilliseconds(33)
            };
            audioMeterTimer.Tick += AudioMeterTimer_Tick;

            backdropShowTimer = new DispatcherTimer
            {
                Interval = TimeSpan.FromMilliseconds(150)
            };
            backdropShowTimer.Tick += (s, e) =>
            {
                backdropShowTimer.Stop();
                if (isExpanded && !isMiniLyricsMode && !_isPaused && !_isHiddenForFullscreen)
                {
                    ShowExpandedBackdropNow();
                }
            };

            _liveLyricSync = new LiveLyricSyncService(
                TransliterateToEnglish,
                NormalizeForPhoneticMatch,
                ComputePhoneticSimilarity,
                (sourceId, index) =>
                {
                    try
                    {
                        Dispatcher.BeginInvoke(() =>
                        {
                            if (!isWebViewReady || _isPaused || _isHiddenForFullscreen)
                                return;
                            if (!string.Equals(selectedSourceId, sourceId, StringComparison.OrdinalIgnoreCase))
                                return;

                            SendToWebView(new
                            {
                                action = "setLiveLyricIndex",
                                sourceId,
                                index
                            });
                        });
                    }
                    catch
                    {
                    }
                });

            Closed += MainWindow_Closed;
        }

        // ==========================================
        // NATIVE WINDOWS ACRYLIC BACKDROP + MICA WALLPAPER SAMPLER
        // ==========================================

        private void InitializeNativeBackdrop()
        {
            try
            {
                // Ensure a Windows.System.DispatcherQueue exists on the WPF UI thread for Windows.UI.Composition
                if (_dispatcherQueueController == null &&
                    Windows.System.DispatcherQueue.GetForCurrentThread() == null)
                {
                    var dqOptions = new DispatcherQueueOptions
                    {
                        dwSize = Marshal.SizeOf<DispatcherQueueOptions>(),
                        threadType = 2,    // DQTYPE_THREAD_CURRENT
                        apartmentType = 0  // DQTAT_COM_NONE
                    };
                    CreateDispatcherQueueController(dqOptions, out _dispatcherQueueController);
                }

                // Pure DirectComposition HWND (WS_EX_NOREDIRECTIONBITMAP = zero GDI black box, zero 90-deg corners)
                var parameters = new HwndSourceParameters("AuraNotchBackdrop")
                {
                    Width = 1,
                    Height = 1,
                    PositionX = 0,
                    PositionY = 0,
                    WindowStyle = WS_POPUP,
                    ExtendedWindowStyle =
                        WS_EX_NOREDIRECTIONBITMAP |
                        WS_EX_TOOLWINDOW |
                        WS_EX_TRANSPARENT |
                        WS_EX_NOACTIVATE |
                        WS_EX_TOPMOST
                };

                _backdropSource = new HwndSource(parameters);
                IntPtr backdropHwnd = _backdropSource.Handle;
                if (backdropHwnd == IntPtr.Zero)
                {
                    DisposeNativeBackdrop();
                    return;
                }

                _compositor = new Windows.UI.Composition.Compositor();

                // Create DesktopWindowTarget for the backdrop HWND via ICompositorDesktopInterop
                IntPtr compositorPtr = WinRT.MarshalInspectable<Windows.UI.Composition.Compositor>.FromManaged(_compositor);
                try
                {
                    Guid interopIid = typeof(ICompositorDesktopInterop).GUID;
                    if (Marshal.QueryInterface(compositorPtr, in interopIid, out IntPtr interopPtr) != 0 || interopPtr == IntPtr.Zero)
                    {
                        DisposeNativeBackdrop();
                        return;
                    }

                    try
                    {
                        var interop = (ICompositorDesktopInterop)Marshal.GetObjectForIUnknown(interopPtr);
                        int hr = interop.CreateDesktopWindowTarget(backdropHwnd, false, out IntPtr targetPtr);
                        if (hr != 0 || targetPtr == IntPtr.Zero)
                        {
                            DisposeNativeBackdrop();
                            return;
                        }

                        try
                        {
                            _backdropTarget = WinRT.MarshalInterface<Windows.UI.Composition.Desktop.DesktopWindowTarget>.FromAbi(targetPtr);
                        }
                        finally
                        {
                            Marshal.Release(targetPtr);
                        }
                    }
                    finally
                    {
                        Marshal.Release(interopPtr);
                    }
                }
                finally
                {
                    Marshal.Release(compositorPtr);
                }

                // Build live GPU-blurred Acrylic HostBackdropBrush via D2D1GaussianBlur
                var blurEffect = new D2DGaussianBlurEffect
                {
                    BlurAmount = 22f,
                    Source = new Windows.UI.Composition.CompositionEffectSourceParameter("backdrop")
                };

                using var effectFactory = _compositor.CreateEffectFactory(blurEffect);
                var effectBrush = effectFactory.CreateBrush();
                effectBrush.SetSourceParameter("backdrop", _compositor.CreateHostBackdropBrush());

                // Hardware-antialiased 20px rounded rectangle clip (exact match to .notch.open border-radius)
                _backdropRoundedGeom = _compositor.CreateRoundedRectangleGeometry();
                var clip = _compositor.CreateGeometricClip(_backdropRoundedGeom);

                _backdropVisual = _compositor.CreateSpriteVisual();
                _backdropVisual.Brush = effectBrush;
                _backdropVisual.Clip = clip;

                _backdropTarget.Root = _backdropVisual;

                ShowWindow(backdropHwnd, SW_HIDE);
                _backdropVisible = false;
                _isNativeBackdropAvailable = true;
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Native DirectComposition Acrylic unavailable (falling back): " + ex.Message);
                DisposeNativeBackdrop();
            }
        }

        private void ScheduleShowExpandedBackdrop()
        {
            if (!_isNativeBackdropAvailable || _backdropSource == null)
                return;

            backdropShowTimer.Stop();
            backdropShowTimer.Start();
        }

        private void WarmUpNativeBackdrop()
        {
            if (!_isNativeBackdropAvailable ||
                _backdropSource == null ||
                _backdropVisual == null ||
                _backdropRoundedGeom == null ||
                isExpanded)
            {
                return;
            }

            IntPtr mainHwnd = new WindowInteropHelper(this).Handle;
            IntPtr backdropHwnd = _backdropSource.Handle;
            if (mainHwnd == IntPtr.Zero || backdropHwnd == IntPtr.Zero)
                return;

            try
            {
                _backdropWarmUpTimer?.Stop();

                _backdropVisual.Opacity = 0f;
                var tinySize = new System.Numerics.Vector2(4, 4);
                _backdropVisual.Size = tinySize;
                _backdropRoundedGeom.Size = tinySize;
                _backdropRoundedGeom.CornerRadius = new System.Numerics.Vector2(2f, 2f);

                SetWindowPos(
                    backdropHwnd,
                    mainHwnd,
                    -100,
                    -100,
                    4,
                    4,
                    SWP_NOACTIVATE | SWP_SHOWWINDOW
                );

                _backdropWarmUpTimer = new DispatcherTimer
                {
                    Interval = TimeSpan.FromMilliseconds(50)
                };
                _backdropWarmUpTimer.Tick += (s, e) =>
                {
                    _backdropWarmUpTimer?.Stop();
                    if (_backdropSource != null && _backdropVisual != null && !isExpanded)
                    {
                        try
                        {
                            ShowWindow(_backdropSource.Handle, SW_HIDE);
                        }
                        catch
                        {
                        }
                        _backdropVisual.Opacity = 1f;
                    }
                };
                _backdropWarmUpTimer.Start();
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Native backdrop warm-up error: " + ex.Message);
            }
        }

        private void ShowExpandedBackdropNow()
        {
            if (!_isNativeBackdropAvailable ||
                _backdropSource == null ||
                _backdropVisual == null ||
                _backdropRoundedGeom == null)
            {
                return;
            }

            _backdropWarmUpTimer?.Stop();
            _backdropVisual.Opacity = 1f;

            IntPtr mainHwnd = new WindowInteropHelper(this).Handle;
            IntPtr backdropHwnd = _backdropSource.Handle;
            if (mainHwnd == IntPtr.Zero || backdropHwnd == IntPtr.Zero)
                return;

            if (!GetWindowRect(mainHwnd, out RECT mainRect))
                return;

            var dpi = System.Windows.Media.VisualTreeHelper.GetDpi(this);
            double zoom = AuraWebView.ZoomFactor > 0 ? AuraWebView.ZoomFactor : 1.0;
            double scaleX = dpi.DpiScaleX * zoom;
            double scaleY = dpi.DpiScaleY * zoom;

            // Match .notch.open's exact pixel dimensions and 20px rounded corners (inset 1px inside border)
            int widthPx = Math.Max(40, (int)Math.Round(460.0 * _notchScale * scaleX) - 2);
            int heightPx = Math.Max(20, (int)Math.Round(148.0 * _notchScale * scaleY) - 2);
            int centerX = (mainRect.Left + mainRect.Right) / 2;
            int leftPx = centerX - (widthPx / 2);
            int topPx = mainRect.Top + (int)Math.Round(1.0 * scaleY) + 1;
            float radiusPx = Math.Max(4f, (float)(19.5 * _notchScale * scaleX));

            var sizeVec = new System.Numerics.Vector2(widthPx, heightPx);
            _backdropVisual.Size = sizeVec;
            _backdropRoundedGeom.Size = sizeVec;
            _backdropRoundedGeom.CornerRadius = new System.Numerics.Vector2(radiusPx, radiusPx);

            // Insert directly behind MainWindow in Z-order
            SetWindowPos(
                backdropHwnd,
                mainHwnd,
                leftPx,
                topPx,
                widthPx,
                heightPx,
                SWP_NOACTIVATE | SWP_SHOWWINDOW
            );

            _backdropVisible = true;
            if (isWebViewReady)
            {
                SendToWebView(new { action = "setBackdropActive", active = true });
            }
        }

        private void HideNativeBackdrop()
        {
            backdropShowTimer.Stop();
            _backdropWarmUpTimer?.Stop();

            if (_backdropSource != null && _backdropVisible)
            {
                try
                {
                    ShowWindow(_backdropSource.Handle, SW_HIDE);
                }
                catch
                {
                }
                _backdropVisible = false;
            }

            if (isWebViewReady)
            {
                SendToWebView(new { action = "setBackdropActive", active = false });
            }
        }

        private void DisposeNativeBackdrop()
        {
            backdropShowTimer.Stop();
            _backdropWarmUpTimer?.Stop();
            _backdropWarmUpTimer = null;
            _isNativeBackdropAvailable = false;
            _backdropVisible = false;

            try { _backdropVisual?.Dispose(); } catch { }
            _backdropVisual = null;

            try { _backdropRoundedGeom?.Dispose(); } catch { }
            _backdropRoundedGeom = null;

            try { _backdropTarget?.Dispose(); } catch { }
            _backdropTarget = null;

            try { _compositor?.Dispose(); } catch { }
            _compositor = null;

            if (_backdropSource != null)
            {
                try
                {
                    _backdropSource.Dispose();
                }
                catch
                {
                }
                _backdropSource = null;
            }
        }

        private IntPtr WndProcHook(IntPtr hwnd, int msg, IntPtr wParam, IntPtr lParam, ref bool handled)
        {
            if (msg == WM_SETTINGCHANGE && (uint)wParam.ToInt64() == SPI_SETDESKWALLPAPER)
            {
                _ = SampleAndSendWallpaperMicaAsync();
            }
            return IntPtr.Zero;
        }

        private async Task SampleAndSendWallpaperMicaAsync()
        {
            var palette = await Task.Run(() => SampleDesktopWallpaperMica());
            if (palette == null)
                return;

            Dispatcher.Invoke(() =>
            {
                if (!isWebViewReady)
                    return;

                SendToWebView(new
                {
                    action = "setMicaPalette",
                    left = palette.Value.Left,
                    center = palette.Value.Center,
                    right = palette.Value.Right
                });
            });
        }

        private static (string Left, string Center, string Right)? SampleDesktopWallpaperMica()
        {
            try
            {
                var pathBuilder = new StringBuilder(260);
                if (SystemParametersInfo(SPI_GETDESKWALLPAPER, (uint)pathBuilder.Capacity, pathBuilder, 0))
                {
                    string wallpaperPath = pathBuilder.ToString().Trim('\0', ' ');
                    if (!string.IsNullOrEmpty(wallpaperPath) && File.Exists(wallpaperPath))
                    {
                        using var src = new Drawing.Bitmap(wallpaperPath);
                        using var thumb = new Drawing.Bitmap(60, 34);
                        using (var g = Drawing.Graphics.FromImage(thumb))
                        {
                            g.InterpolationMode = Drawing.Drawing2D.InterpolationMode.HighQualityBilinear;
                            g.DrawImage(src, 0, 0, 60, 34);
                        }

                        // Sample top-center strip where AuraNotch sits (left, center, right thirds)
                        string left = AverageRegionRgb(thumb, 14, 0, 10, 7);
                        string center = AverageRegionRgb(thumb, 25, 0, 10, 7);
                        string right = AverageRegionRgb(thumb, 36, 0, 10, 7);
                        return (left, center, right);
                    }
                }

                // Fallback to Windows solid desktop background color
                uint sysColor = GetSysColor(COLOR_DESKTOP);
                int r = (int)(sysColor & 0xFF);
                int gCol = (int)((sysColor >> 8) & 0xFF);
                int b = (int)((sysColor >> 16) & 0xFF);
                string solid = NormalizeMicaColor(r, gCol, b);
                return (solid, solid, solid);
            }
            catch
            {
                return null;
            }
        }

        private static string AverageRegionRgb(Drawing.Bitmap bmp, int startX, int startY, int width, int height)
        {
            long sumR = 0, sumG = 0, sumB = 0;
            int count = 0;
            int endX = Math.Min(bmp.Width, startX + width);
            int endY = Math.Min(bmp.Height, startY + height);

            for (int y = Math.Max(0, startY); y < endY; y++)
            {
                for (int x = Math.Max(0, startX); x < endX; x++)
                {
                    Drawing.Color c = bmp.GetPixel(x, y);
                    sumR += c.R;
                    sumG += c.G;
                    sumB += c.B;
                    count++;
                }
            }

            if (count == 0)
                return "96, 82, 72";

            return NormalizeMicaColor((int)(sumR / count), (int)(sumG / count), (int)(sumB / count));
        }

        private static string NormalizeMicaColor(int r, int g, int b)
        {
            // Keep wallpaper hue recognizable while balanced for dark-mode Mica legibility
            double max = Math.Max(r, Math.Max(g, b)) / 255.0;
            double min = Math.Min(r, Math.Min(g, b)) / 255.0;
            double l = (max + min) / 2.0;

            if (l < 0.25)
            {
                double lift = 0.32 / Math.Max(l, 0.08);
                r = Math.Min(255, (int)Math.Round(r * lift));
                g = Math.Min(255, (int)Math.Round(g * lift));
                b = Math.Min(255, (int)Math.Round(b * lift));
            }
            else if (l > 0.78)
            {
                double damp = 0.72 / l;
                r = (int)Math.Round(r * damp);
                g = (int)Math.Round(g * damp);
                b = (int)Math.Round(b * damp);
            }

            return $"{Math.Clamp(r, 0, 255)}, {Math.Clamp(g, 0, 255)}, {Math.Clamp(b, 0, 255)}";
        }

        // ==========================================
        // ALT + TAB HIDING & SYSTEM TRAY
        // ==========================================

        protected override void OnSourceInitialized(EventArgs e)
        {
            base.OnSourceInitialized(e);

            var hwnd = new WindowInteropHelper(this).Handle;
            int exStyle = GetWindowLong(hwnd, GWL_EXSTYLE);
            SetWindowLong(hwnd, GWL_EXSTYLE, exStyle | WS_EX_TOOLWINDOW);

            HwndSource.FromHwnd(hwnd)?.AddHook(WndProcHook);
            InitializeNativeBackdrop();
            InitializeTrayIcon();
        }

        private void InitializeTrayIcon()
        {
            var menu = new Forms.ContextMenuStrip();

            _pauseMenuItem = new Forms.ToolStripMenuItem("Pause AuraNotch");
            _pauseMenuItem.Click += (_, _) => Dispatcher.Invoke(TogglePause);
            menu.Items.Add(_pauseMenuItem);
            _startupMenuItem = new Forms.ToolStripMenuItem("Start with Windows")
            {
                Checked = IsStartupEnabled()
            };
            _startupMenuItem.Click += (_, _) => Dispatcher.Invoke(ToggleStartup);
            menu.Items.Add(_startupMenuItem);

            menu.Items.Add(new Forms.ToolStripSeparator());

            var exitItem = new Forms.ToolStripMenuItem("Exit");
            exitItem.Click += (_, _) => Dispatcher.Invoke(ExitApp);
            menu.Items.Add(exitItem);

            _trayIcon = new Forms.NotifyIcon
            {
                Text = "AuraNotch",
                Icon = Drawing.Icon.ExtractAssociatedIcon(Environment.ProcessPath!) ?? Drawing.SystemIcons.Application,
                ContextMenuStrip = menu,
                Visible = true
            };

            _trayIcon.DoubleClick += (_, _) => Dispatcher.Invoke(TogglePause);
        }

        private void StartNotificationListener()
        {
            if (_notificationListener != null)
                return;

            _notificationListener = new NotificationListenerService();
            _notificationListener.NotificationReceived += OnWindowsNotificationReceived;
            _ = _notificationListener.StartAsync();
        }

        private void UpdateWindowsToastSuppressionState()
        {
            bool shouldSuppress = isWebViewReady && !_isPaused && !_isHiddenForFullscreen;
            _toastSuppressor?.SetEnabled(shouldSuppress);
        }

        private void OnWindowsNotificationReceived(NotificationPayload n)
        {
            Dispatcher.BeginInvoke(() =>
            {
                if (!isWebViewReady || _isPaused || _isHiddenForFullscreen || isMiniLyricsMode)
                {
                    System.Diagnostics.Debug.WriteLine(
                        $"[NOTIF] Skipped id={n.Id} app='{n.AppName}' (ready={isWebViewReady}, paused={_isPaused}, fs={_isHiddenForFullscreen}, mini={isMiniLyricsMode})"
                    );
                    return;
                }

                // Ensure the overlay window is unclipped so the notification pill renders without clipping
                collapseRegionTimer.Stop();
                ApplyWindowRegion(true);

                SendToWebView(new
                {
                    action = "showNotificationPill",
                    id = n.Id,
                    appId = n.AppId,
                    appName = n.AppName,
                    appLogo = n.AppLogoDataUri,
                    title = n.Title,
                    content = n.Content
                });
            });
        }

        private void LaunchOrFocusNotificationApp(string? appId, string? appName)
        {
            try
            {
                string trimmedId = (appId ?? "").Trim();
                string trimmedName = (appName ?? "").Trim();
                bool isRawExePath =
                    trimmedId.EndsWith(".exe", StringComparison.OrdinalIgnoreCase) &&
                    (Path.IsPathRooted(trimmedId) || File.Exists(trimmedId));

                // Primary: Store/MSIX/UWP apps (e.g. WhatsApp) + desktop apps registered in AppsFolder
                if (!string.IsNullOrWhiteSpace(trimmedId) && !isRawExePath)
                {
                    try
                    {
                        Process.Start(new ProcessStartInfo
                        {
                            FileName = "explorer.exe",
                            Arguments = $"shell:AppsFolder\\{trimmedId}",
                            UseShellExecute = true
                        });
                        return;
                    }
                    catch (Exception ex)
                    {
                        System.Diagnostics.Debug.WriteLine("[NOTIF] AppsFolder launch failed: " + ex.Message);
                    }
                }

                // Fallback A: direct .exe file path
                if (trimmedId.EndsWith(".exe", StringComparison.OrdinalIgnoreCase) && File.Exists(trimmedId))
                {
                    string exeProcessName = Path.GetFileNameWithoutExtension(trimmedId);
                    if (!string.IsNullOrWhiteSpace(exeProcessName) &&
                        TryFocusProcessByNameOrTitle(exeProcessName, matchTitle: false))
                    {
                        return;
                    }

                    try
                    {
                        Process.Start(new ProcessStartInfo
                        {
                            FileName = trimmedId,
                            UseShellExecute = true
                        });
                        return;
                    }
                    catch (Exception ex)
                    {
                        System.Diagnostics.Debug.WriteLine("[NOTIF] Direct exe launch failed: " + ex.Message);
                    }
                }

                // Fallback B: match running process by appName (ProcessName or MainWindowTitle)
                if (!string.IsNullOrWhiteSpace(trimmedName))
                {
                    TryFocusProcessByNameOrTitle(trimmedName, matchTitle: true);
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("[NOTIF] LaunchOrFocusNotificationApp error: " + ex.Message);
            }
        }

        private static bool TryFocusProcessByNameOrTitle(string query, bool matchTitle)
        {
            if (string.IsNullOrWhiteSpace(query))
                return false;

            Process[] processes = Process.GetProcesses();
            try
            {
                foreach (Process proc in processes)
                {
                    try
                    {
                        IntPtr hwnd = proc.MainWindowHandle;
                        if (hwnd == IntPtr.Zero)
                            continue;

                        bool nameMatches =
                            !string.IsNullOrWhiteSpace(proc.ProcessName) &&
                            (string.Equals(proc.ProcessName, query, StringComparison.OrdinalIgnoreCase) ||
                             proc.ProcessName.Contains(query, StringComparison.OrdinalIgnoreCase));

                        bool titleMatches =
                            matchTitle &&
                            !string.IsNullOrWhiteSpace(proc.MainWindowTitle) &&
                            proc.MainWindowTitle.Contains(query, StringComparison.OrdinalIgnoreCase);

                        if (nameMatches || titleMatches)
                        {
                            ShowWindow(hwnd, SW_RESTORE);
                            SetForegroundWindow(hwnd);
                            return true;
                        }
                    }
                    catch
                    {
                    }
                }
            }
            finally
            {
                foreach (Process proc in processes)
                {
                    try { proc.Dispose(); } catch { }
                }
            }

            return false;
        }

        private void UpdateNotificationPillHitTesting(
            POINT cursor,
            RECT rect,
            IntPtr hwnd,
            double scaleX,
            double scaleY)
        {
            int windowCenterX = (rect.Left + rect.Right) / 2;
            int relX = cursor.X - windowCenterX;
            int relY = cursor.Y - rect.Top;

            double halfW = (180.0 * _barScale * 1.2 / 2.0 + 6.0) * scaleX;
            double maxH = (58.0 * _notchScale + 8.0) * scaleY;

            bool overPill =
                Math.Abs(relX) <= halfW &&
                relY >= 0 &&
                relY <= maxH;

            if (overPill != isNotificationPillHitActive)
            {
                isNotificationPillHitActive = overPill;
                if (overPill)
                {
                    SetClickThrough(false);
                    HitShield.Visibility = Visibility.Visible;
                }
                else
                {
                    HitShield.Visibility = Visibility.Collapsed;
                    SetClickThrough(true);
                }
            }
        }

        private void HideNotificationPillForSystemState()
        {
            if (!isNotificationPillActive && !isExpandedNotificationPillActive)
                return;

            isNotificationPillActive = false;
            isExpandedNotificationPillActive = false;
            isNotificationPillHitActive = false;
            if (isWebViewReady)
            {
                SendToWebView(new { action = "dismissNotificationPill" });
            }
        }

        private static bool IsStartupEnabled()
        {
            try
            {
                using RegistryKey? key = Registry.CurrentUser.OpenSubKey(StartupRunKey, false);
                return key?.GetValue(StartupValueName) is string value &&
                       !string.IsNullOrWhiteSpace(value);
            }
            catch
            {
                return false;
            }
        }

        private static void SetStartupEnabled(bool enable)
        {
            try
            {
                using RegistryKey? key = Registry.CurrentUser.OpenSubKey(StartupRunKey, true);
                if (key == null) return;

                if (enable)
                {
                    string exePath = Environment.ProcessPath ?? string.Empty;
                    if (!string.IsNullOrEmpty(exePath))
                    {
                        key.SetValue(StartupValueName, $"\"{exePath}\"");
                    }
                }
                else
                {
                    key.DeleteValue(StartupValueName, false);
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Startup registry error: " + ex.Message);
            }
        }

        private void ToggleStartup()
        {
            bool nextState = !IsStartupEnabled();
            SetStartupEnabled(nextState);
            if (_startupMenuItem != null)
            {
                _startupMenuItem.Checked = nextState;
            }
        }

        private void TogglePause()
        {
            _isPaused = !_isPaused;

            if (_isPaused)
            {
                HideNotificationPillForSystemState();
                HideNativeBackdrop();
                Hide();
                if (_pauseMenuItem != null) _pauseMenuItem.Text = "Resume AuraNotch";
                if (_trayIcon != null) _trayIcon.Text = "AuraNotch (Paused)";
            }
            else
            {
                Show();
                if (isExpanded && !isMiniLyricsMode)
                {
                    ShowExpandedBackdropNow();
                }
                if (_pauseMenuItem != null) _pauseMenuItem.Text = "Pause AuraNotch";
                if (_trayIcon != null) _trayIcon.Text = "AuraNotch";
            }

            UpdateAudioMeterTimerState();
            UpdateLiveLyricSyncState();
            UpdateWindowsToastSuppressionState();
        }

        private void ExitApp()
        {
            if (_trayIcon != null)
            {
                _trayIcon.Visible = false;
                _trayIcon.Dispose();
                _trayIcon = null;
            }

            System.Windows.Application.Current.Shutdown();
        }

        private async void Window_Loaded(
            object sender,
            RoutedEventArgs e
           
        )
        {
            Left = (SystemParameters.PrimaryScreenWidth - Width) / 2;
            Top = 0;
            Topmost = true;

            try
            {
                await AuraWebView.EnsureCoreWebView2Async();

                AuraWebView.CoreWebView2.WebMessageReceived +=
                    CoreWebView2_WebMessageReceived;

                AuraWebView.ZoomFactor = 1.0;

                AuraWebView.CoreWebView2.Settings
                    .AreDefaultContextMenusEnabled = false;

                string htmlPath = Path.Combine(
                    AppDomain.CurrentDomain.BaseDirectory,
                    "WebUI",
                    "index.html"
                );

                if (!File.Exists(htmlPath))
                {
                    System.Windows.MessageBox.Show(
                        "AuraNotch HTML file not found:\n" + htmlPath,
                        "AuraNotch"
                    );

                    return;
                }

                AuraWebView.NavigationCompleted += async (s, args) =>
                {
                    isWebViewReady = args.IsSuccess;

                    if (!isWebViewReady)
                        return;

                    // Apply the Windows text size, as the old WebView2 control did.
                    string scaleText = await AuraWebView.CoreWebView2
                        .ExecuteScriptAsync("window.devicePixelRatio");

                    double windowsScale =
                        System.Windows.Media.VisualTreeHelper.GetDpi(this).DpiScaleX;

                    if (double.TryParse(scaleText,
                            System.Globalization.NumberStyles.Float,
                            System.Globalization.CultureInfo.InvariantCulture,
                            out double pageScale) &&
                        pageScale > 0)
                    {
                        AuraWebView.ZoomFactor =
                            pageScale / (windowsScale * AuraWebView.ZoomFactor);
                    }

                    ApplyResponsiveScale();
                    WarmUpNativeBackdrop();
                    hoverTimer.Start();

                    SampleNetworkBytes(out lastBytesReceived, out lastBytesSent);
                    lastNetworkSampleTime = DateTimeOffset.UtcNow;
                    systemStatsTimer.Start();
                    int? initialBattery = GetBatteryPercentage();
                    if (initialBattery.HasValue)
                    {
                        SendToWebView(new { battery = initialBattery.Value });
                    }

                    int? currentVolume = GetWindowsVolume();
                    if (currentVolume.HasValue)
                    {
                        lastWindowsVolume = currentVolume.Value;
                        SendToWebView(new
                        {
                            action = "setVolume",
                            value = currentVolume.Value,
                            silent = true
                        });
                    }

                    await InitializeMediaSessionsAsync();
                    StartChromeExtensionBridge();
                    _toastSuppressor = new WindowsToastSuppressorService();
                    UpdateWindowsToastSuppressionState();

                    // Defer non-urgent startup tasks off the first-frame / warm-up path
                    var deferredStartupTimer = new DispatcherTimer
                    {
                        Interval = TimeSpan.FromMilliseconds(400)
                    };
                    deferredStartupTimer.Tick += (_, _) =>
                    {
                        deferredStartupTimer.Stop();
                        _ = SampleAndSendWallpaperMicaAsync();
                        StartNotificationListener();
                        _ = CheckForUpdatesAsync();
                    };
                    deferredStartupTimer.Start();
                };

                AuraWebView.Source = new Uri(htmlPath);
            }
            catch (Exception ex)
            {
                System.Windows.MessageBox.Show(
                    "AuraNotch initialization failed:\n" + ex.Message,
                    "AuraNotch"
                );
            }
        }

        // ==========================================
        // WINDOWS MEDIA SESSION INITIALIZATION
        // ==========================================

        private async Task InitializeMediaSessionsAsync()
        {
            try
            {
                mediaManager =
                    await GlobalSystemMediaTransportControlsSessionManager
                        .RequestAsync();

                System.Diagnostics.Debug.WriteLine(
                    "AuraNotch: Windows media manager connected."
                );

                await RefreshMediaSourcesAsync();

                mediaRefreshTimer.Start();
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine(
                    "Media session initialization failed: " + ex
                );

                SendToWebView(new
                {
                    action = "setSources",
                    sources = Array.Empty<object>()
                });
            }
        }

        // ==========================================
        // CHROME EXTENSION WEBSOCKET BRIDGE
        // ==========================================

        private void StartChromeExtensionBridge()
        {
            if (extensionListener != null)
                return;

            extensionCts = new CancellationTokenSource();
            var token = extensionCts.Token;

            Task.Run(async () =>
            {
                try
                {
                    extensionListener = new HttpListener();
                    extensionListener.Prefixes.Add("http://127.0.0.1:49152/");
                    extensionListener.Start();

                    while (!token.IsCancellationRequested)
                    {
                        HttpListenerContext context = await extensionListener.GetContextAsync();
                        if (!context.Request.IsWebSocketRequest)
                        {
                            context.Response.StatusCode = 400;
                            context.Response.Close();
                            continue;
                        }

                        var wsContext = await context.AcceptWebSocketAsync(null);
                        extensionSocket = wsContext.WebSocket;
                        _ = HandleExtensionSocketAsync(wsContext.WebSocket, token);
                    }
                }
                catch (Exception ex)
                {
                    System.Diagnostics.Debug.WriteLine("Extension bridge error: " + ex.Message);
                }
            }, token);
        }

        private async Task HandleExtensionSocketAsync(WebSocket socket, CancellationToken token)
        {
            var buffer = new byte[8192];
            try
            {
                while (socket.State == WebSocketState.Open && !token.IsCancellationRequested)
                {
                    var result = await socket.ReceiveAsync(new ArraySegment<byte>(buffer), token);
                    if (result.MessageType == WebSocketMessageType.Close)
                        break;

                    string json = Encoding.UTF8.GetString(buffer, 0, result.Count);
                    using JsonDocument doc = JsonDocument.Parse(json);
                    JsonElement root = doc.RootElement;

                    if (root.TryGetProperty("type", out JsonElement typeEl) &&
                        typeEl.GetString() == "mediaUpdate")
                    {
                        string title = root.TryGetProperty("title", out var t) ? t.GetString() ?? "Chrome" : "Chrome";
                        string artist = root.TryGetProperty("artist", out var a) ? a.GetString() ?? "Chrome" : "Chrome";
                        // NaN arrives as JSON null while a Reel loads; GetDouble() would throw and drop the socket.
                        double currentTime = root.TryGetProperty("currentTime", out var c) && c.ValueKind == JsonValueKind.Number ? c.GetDouble() : 0;
                        double duration = root.TryGetProperty("duration", out var d) && d.ValueKind == JsonValueKind.Number ? d.GetDouble() : 0;
                        bool isPlaying = root.TryGetProperty("isPlaying", out var p) && p.GetBoolean();
                        double progress = duration > 0 ? Math.Clamp(currentTime / duration * 100.0, 0, 100) : 0;

                        // Read optional Spotify Web fallback lyrics before the JsonDocument is disposed.
                        LyricLine[]? extFallbackLines = null;
                        if (root.TryGetProperty("lyrics", out var extLyrics) &&
                            extLyrics.ValueKind == JsonValueKind.Array &&
                            extLyrics.GetArrayLength() > 0)
                        {
                            extFallbackLines = extLyrics.EnumerateArray()
                                .Select(el => new LyricLine
                                {
                                    Time = -1,
                                    Text = TransliterateToEnglish(el.GetProperty("text").GetString() ?? "")
                                })
                                .Where(l => l.Text.Length > 0)
                                .ToArray();
                        }

                        lastExtensionUpdate = DateTimeOffset.UtcNow;
                        System.Diagnostics.Debug.WriteLine($"[EXT] title='{title}' | artist='{artist}' | playing={isPlaying} | selected='{selectedSourceId}'");

                        Dispatcher.Invoke(() =>
                        {
                            bool isSelectedCurrentlyPlaying = false;
                            if (selectedSourceId == ChromeExtensionSourceId)
                            {
                                isSelectedCurrentlyPlaying = isExtensionPlaying;
                            }
                            else if (selectedSourceId != null && mediaManager != null)
                            {
                                try
                                {
                                    isSelectedCurrentlyPlaying = mediaManager.GetSessions().Any(s =>
                                        string.Equals(s.SourceAppUserModelId, selectedSourceId, StringComparison.OrdinalIgnoreCase) &&
                                        s.GetPlaybackInfo().PlaybackStatus ==
                                            GlobalSystemMediaTransportControlsSessionPlaybackStatus.Playing);
                                }
                                catch
                                {
                                    isSelectedCurrentlyPlaying = mediaCache.TryGetValue(selectedSourceId, out var activeCache) &&
                                        activeCache.IsPlaying == true;
                                }
                            }

                            bool chromeJustStartedPlaying = isPlaying && !isExtensionPlaying;
                            if (chromeJustStartedPlaying)
                            {
                                manualSelectionLocked = false;
                            }

                            bool switchSelection =
                                selectedSourceId != ChromeExtensionSourceId &&
                                (selectedSourceId == null ||
                                 selectedSourceId.Contains("chrome", StringComparison.OrdinalIgnoreCase) ||
                                 (!manualSelectionLocked && isPlaying && !isSelectedCurrentlyPlaying));

                            if (switchSelection)
                            {
                                selectedSourceId = ChromeExtensionSourceId;
                            }

                            // Borrow Chrome's cached SMTC album art and clean artist name
                            // so the UI doesn't flash to the purple note or "youtube.com".
                            var smtcChrome = mediaCache
     .FirstOrDefault(kv => kv.Key.Contains("chrome", StringComparison.OrdinalIgnoreCase))
     .Value;

                            bool sameAsCachedSmtc =
                                smtcChrome != null &&
                                !string.IsNullOrWhiteSpace(smtcChrome.Title) &&
                                IsTrackMatch(CleanTrackTitle(title), CleanTrackTitle(smtcChrome.Title));

                            string displayArt = sameAsCachedSmtc ? smtcChrome!.AlbumArt : "";
                            string displayArtist = CleanArtistName(artist);
                            if (string.IsNullOrWhiteSpace(displayArtist))
                            {
                                displayArtist = sameAsCachedSmtc && !string.IsNullOrWhiteSpace(CleanArtistName(smtcChrome!.Artist))
                                    ? smtcChrome.Artist
                                    : artist;
                            }

                            SendToWebView(new
                            {
                                action = "upsertSource",
                                source = new
                                {
                                    id = ChromeExtensionSourceId,
                                    name = "Chrome",
                                    title = title,
                                    artist = displayArtist,
                                    albumArt = displayArt,
                                    durationSeconds = duration,
                                    positionSeconds = currentTime,
                                    progress = progress,
                                    isPlaying = isPlaying
                                }
                            });

                            if (string.Equals(selectedSourceId, ChromeExtensionSourceId, StringComparison.OrdinalIgnoreCase))
                            {
                                _activeTrackIsPlaying = isPlaying;
                                RequestLyricsForTrack(ChromeExtensionSourceId, title, artist, duration);

                                if (extFallbackLines != null && extFallbackLines.Length > 0)
                                {
                                    string lKey = $"{title.Trim()}|{artist.Trim()}";
                                    if (!lyricsCache.TryGetValue(lKey, out var cached) || cached.Length == 0)
                                    {
                                        lyricsCache[lKey] = extFallbackLines;
                                        lastSentLyricsKey = lKey;
                                        _activeLyricsSourceId = ChromeExtensionSourceId;
                                        _activeLyricsKey = lKey;
                                        _activeLyricsLines = extFallbackLines;
                                        SendToWebView(new
                                        {
                                            action = "setLyrics",
                                            sourceId = ChromeExtensionSourceId,
                                            status = "ok",
                                            lines = extFallbackLines
                                        });
                                    }
                                }

                                UpdateLiveLyricSyncState();
                            }

                            isExtensionPlaying = isPlaying;
                            isExtensionSourceShown = true;

                            // Tell the UI too, otherwise it keeps showing the SMTC Chrome source.
                            if (switchSelection)
                            {
                                SendToWebView(new
                                {
                                    action = "selectSource",
                                    sourceId = ChromeExtensionSourceId
                                });
                            }
                        });
                    }
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Extension socket error: " + ex.Message);
            }
            finally
            {
                if (extensionSocket == socket)
                    extensionSocket = null;
            }
        }

        private async Task SendToChromeExtensionAsync(object payload)
        {
            if (extensionSocket == null || extensionSocket.State != WebSocketState.Open)
                return;

            try
            {
                string json = JsonSerializer.Serialize(payload, jsonOptions);
                byte[] bytes = Encoding.UTF8.GetBytes(json);
                await extensionSocket.SendAsync(
                    new ArraySegment<byte>(bytes),
                    WebSocketMessageType.Text,
                    true,
                    CancellationToken.None
                );
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Extension send error: " + ex.Message);
            }
        }

        // ==========================================
        // MEDIA SESSION REFRESH
        // ==========================================

        private async void MediaRefreshTimer_Tick(
            object? sender,
            EventArgs e
        )
        {
            await RefreshMediaSourcesAsync();
        }

        private async Task RefreshMediaSourcesAsync()
        {
            if (mediaManager == null ||
                !isWebViewReady ||
                isRefreshingMedia)
            {
                return;
            }

            isRefreshingMedia = true;

            try
            {
                var sessions = mediaManager.GetSessions();
                bool extensionActive = IsChromeExtensionActive;

                // When the extension is active, keep Chrome's SMTC session updated in cache only
                // so the new song's album art and artist name stay fresh.
                if (extensionActive)
                {
                    var hiddenChrome = sessions.FirstOrDefault(s =>
                        !string.IsNullOrWhiteSpace(s.SourceAppUserModelId) &&
                        s.SourceAppUserModelId.Contains("chrome", StringComparison.OrdinalIgnoreCase));

                    if (hiddenChrome != null)
                    {
                        await UpdateSessionMetadataAsync(
                            hiddenChrome,
                            hiddenChrome.SourceAppUserModelId,
                            cacheOnly: true
                        );
                    }
                }

                var orderedSessions = sessions
                    .Where(session =>
                        !string.IsNullOrWhiteSpace(session.SourceAppUserModelId))
                    // The extension replaces Chrome's SMTC session while it is active.
                    .Where(session =>
                        !(extensionActive &&
                          session.SourceAppUserModelId.Contains("chrome", StringComparison.OrdinalIgnoreCase))).OrderByDescending(session =>
                        session.GetPlaybackInfo().PlaybackStatus ==
                        GlobalSystemMediaTransportControlsSessionPlaybackStatus.Playing)
                    .GroupBy(session =>
                        session.SourceAppUserModelId,
                        StringComparer.OrdinalIgnoreCase)
                    .Select(group => group.First())
                    .ToList();

                var activeIds = new HashSet<string>();

                foreach (var session in orderedSessions)
                {
                    string appId =
                        session.SourceAppUserModelId ?? "";

                    if (string.IsNullOrWhiteSpace(appId))
                        continue;

                    activeIds.Add(appId);

                    await UpdateSessionMetadataAsync(
                        session,
                        appId
                    );
                }

                if (extensionActive && isExtensionSourceShown)
                {
                    activeIds.Add(ChromeExtensionSourceId);
                }
                else if (isExtensionSourceShown && !IsChromeExtensionActive)
                {
                    isExtensionSourceShown = false;
                    isExtensionPlaying = false;

                    SendToWebView(new
                    {
                        action = "removeSource",
                        sourceId = ChromeExtensionSourceId
                    });
                }

                // Remove sessions that Windows no longer reports.
                var removedIds = mediaCache.Keys
                    .Where(id => !activeIds.Contains(id))
                    .ToList();

                foreach (string id in removedIds)
                {
                    // Keep Chrome's cache in memory for artwork/artist while the extension is active,
                    // but still remove the duplicate SMTC Chrome chip from the UI.
                    if (!(extensionActive && id.Contains("chrome", StringComparison.OrdinalIgnoreCase)))
                    {
                        mediaCache.Remove(id);
                    }

                    SendToWebView(new
                    {
                        action = "removeSource",
                        sourceId = id
                    });
                }

                string? playingSourceId = orderedSessions
                    .Where(session =>
                        session.GetPlaybackInfo().PlaybackStatus ==
                        GlobalSystemMediaTransportControlsSessionPlaybackStatus.Playing)
                    .Select(session =>
                        session.SourceAppUserModelId)
                    .FirstOrDefault(id =>
                        !string.IsNullOrWhiteSpace(id));

                if (playingSourceId == null && extensionActive && isExtensionPlaying)
                {
                    playingSourceId = ChromeExtensionSourceId;
                }

                bool playbackSourceChanged =
    playingSourceId != null && playingSourceId != lastPlayingSourceId;

                if (playbackSourceChanged)
                {
                    manualSelectionLocked = false;
                }

                lastPlayingSourceId = playingSourceId;

                bool isSelectedPlaying = selectedSourceId != null &&
                    mediaCache.TryGetValue(selectedSourceId, out var selCache) &&
                    selCache.IsPlaying == true;

                if (selectedSourceId == null ||
                    !activeIds.Contains(selectedSourceId) ||
                    (!manualSelectionLocked && !isSelectedPlaying && playingSourceId != null && playingSourceId != selectedSourceId))
                {
                    string? nextId = playingSourceId ?? activeIds.FirstOrDefault();
                    if (nextId != null && nextId != selectedSourceId)
                    {
                        selectedSourceId = nextId;
                        _activeTrackIsPlaying =
                            string.Equals(selectedSourceId, ChromeExtensionSourceId, StringComparison.OrdinalIgnoreCase)
                                ? isExtensionPlaying
                                : (mediaCache.TryGetValue(selectedSourceId, out var nextCache) && nextCache.IsPlaying == true);
                        SendToWebView(new
                        {
                            action = "selectSource",
                            sourceId = selectedSourceId
                        });
                        UpdateLiveLyricSyncState();
                    }
                    else if (nextId == null)
                    {
                        _activeTrackIsPlaying = false;
                        UpdateLiveLyricSyncState();
                    }
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine(
                    "Media refresh error: " + ex
                );
            }
            finally
            {
                isRefreshingMedia = false;
            }
        }

        // ==========================================
        // REAL MEDIA METADATA
        // ==========================================

        private async Task UpdateSessionMetadataAsync(
         GlobalSystemMediaTransportControlsSession session,
         string appId,
         bool cacheOnly = false
     )
        {
            // When the Chrome extension is active, only refresh cache (never push UI updates).
            if (!cacheOnly &&
                IsChromeExtensionActive &&
                appId.Contains("chrome", StringComparison.OrdinalIgnoreCase))
            {
                return;
            }

            try
            {
                if (!mediaCache.TryGetValue(
                    appId,
                    out MediaCache? initialCache))
                {
                    initialCache = new MediaCache();
                    mediaCache[appId] = initialCache;
                }

                long versionAtStart = initialCache.StateVersion;

                var properties =
                    await session.TryGetMediaPropertiesAsync();

                if (properties == null)
                    return;

                string title = properties.Title ?? "";
                string artist = properties.Artist ?? "";

                if (!mediaCache.TryGetValue(
                    appId,
                    out MediaCache? cache))
                {
                    cache = new MediaCache();
                    mediaCache[appId] = cache;
                }

                if (cache.StateVersion != versionAtStart)
                    return;

                bool trackChanged =
                    cache.Title != title ||
                    cache.Artist != artist;

                cache.Title = title;
                cache.Artist = artist;

                string previousArt = cache.AlbumArt;
                // Retrieve artwork only when the track changes.
                if (trackChanged || string.IsNullOrEmpty(cache.AlbumArt))
                {
                    string artwork = await GetAlbumArtworkAsync(
                        properties.Thumbnail
                    );

                    if (!string.IsNullOrEmpty(artwork))
                        cache.AlbumArt = artwork;
                }

                var playbackInfo = session.GetPlaybackInfo();
                var timeline = session.GetTimelineProperties();

                double durationSeconds = Math.Max(
                    0,
                    (timeline.EndTime - timeline.StartTime).TotalSeconds
                );

                double windowsPositionSeconds = Math.Max(
                    0,
                    (timeline.Position - timeline.StartTime).TotalSeconds
                );

                // Detect duration changes including initial 0 -> N transitions when a reel loads.
                bool durationChanged = Math.Abs(durationSeconds - cache.DurationSeconds) > 0.5;

                bool windowsTimelineMoved =
                    timeline.LastUpdatedTime != cache.LastWindowsUpdatedTime ||
                    Math.Abs(windowsPositionSeconds - cache.LastWindowsPositionSeconds) > 0.5;

                DateTimeOffset now = DateTimeOffset.UtcNow;

                // Clear stale play/pause command expectations when scrolling to a new reel or after 4s.
                if (trackChanged || durationChanged ||
                    (cache.CommandExpectedIsPlaying.HasValue &&
                     (now - cache.CommandExpectedSince).TotalSeconds >= 4.0))
                {
                    cache.CommandExpectedIsPlaying = null;
                }

                // DIAGNOSTIC: Report the playback status received from Windows.
                System.Diagnostics.Debug.WriteLine(
                    $"APP: {appId} | " +
                    $"TITLE: {title} | " +
                    $"WINDOWS STATUS: {playbackInfo?.PlaybackStatus} | " +
                    $"POS: {windowsPositionSeconds:F1}/{durationSeconds:F1}s | " +
                    $"UPDATED: {timeline.LastUpdatedTime:HH:mm:ss.fff}"
                );

                var playbackStatus = playbackInfo?.PlaybackStatus;

                // Ignore transient "Changing" states so a playing video/track doesn't falsely flip to Paused.
                if (playbackStatus ==
                    GlobalSystemMediaTransportControlsSessionPlaybackStatus.Changing &&
                    cache.IsPlaying.HasValue)
                {
                    // Keep the existing cached state while Windows finishes transitioning.
                }
                else
                {
                    bool reportedIsPlaying =
                        playbackStatus ==
                        GlobalSystemMediaTransportControlsSessionPlaybackStatus.Playing;

                    if (cache.CommandExpectedIsPlaying.HasValue)
                    {
                        // Wait for Windows to actually reflect the explicit command.
                        if (reportedIsPlaying == cache.CommandExpectedIsPlaying.Value)
                        {
                            cache.IsPlaying = reportedIsPlaying;
                            cache.CommandExpectedIsPlaying = null;
                            cache.PendingPlaybackStatus = null;
                        }
                    }
                    // Initialise the status on the first update.
                    else if (cache.IsPlaying == null)
                    {
                        cache.IsPlaying = reportedIsPlaying;
                        cache.PendingPlaybackStatus = null;
                    }
                    else if (reportedIsPlaying == cache.IsPlaying.Value)
                    {
                        // Windows has returned to the existing status.
                        cache.PendingPlaybackStatus = null;
                    }
                    else
                    {
                        // A different status has appeared.
                        if (cache.PendingPlaybackStatus != reportedIsPlaying)
                        {
                            cache.PendingPlaybackStatus = reportedIsPlaying;
                            cache.PendingStatusSince = now;
                        }
                        else if (
                            (now - cache.PendingStatusSince)
                                .TotalSeconds >= 0.8)
                        {
                            // Accept the new status quickly once stable.
                            cache.IsPlaying = reportedIsPlaying;
                            cache.PendingPlaybackStatus = null;
                        }
                    }
                }

                bool isPlaying = cache.IsPlaying ?? false;

                double positionSeconds;

                // 1. If the user just dragged the slider, hold that position briefly.
                if (cache.OptimisticPositionSeconds.HasValue && !trackChanged && !durationChanged)
                {
                    double optimisticElapsed = (now - cache.OptimisticPositionSince).TotalSeconds;
                    double optimisticPosition = cache.OptimisticPositionSeconds.Value;

                    if (isPlaying)
                        optimisticPosition += Math.Max(0, optimisticElapsed);

                    // Where Windows says playback is now (its raw value can be old).
                    double reportedPosition = windowsPositionSeconds;

                    if (isPlaying && timeline.LastUpdatedTime > now.AddDays(-1))
                    {
                        double sinceUpdate = (now - timeline.LastUpdatedTime).TotalSeconds;
                        if (sinceUpdate > 0 && sinceUpdate < 120)
                            reportedPosition += sinceUpdate;
                    }

                    bool seekConfirmed = Math.Abs(reportedPosition - optimisticPosition) <= 1.5;

                    if (!seekConfirmed && optimisticElapsed < 3.0)
                    {
                        positionSeconds = optimisticPosition;
                    }
                    else
                    {
                        // Confirmed, or ignored by the player: follow Windows again.
                        cache.OptimisticPositionSeconds = null;
                        positionSeconds = reportedPosition;
                    }
                }
                // 2. If the Reel/track changed OR Chrome pushed a fresh timeline update, sync to Chrome immediately.
                else if (trackChanged || durationChanged || cache.LastPositionUpdatedAt == default || windowsTimelineMoved)
                {
                    cache.OptimisticPositionSeconds = null;
                    positionSeconds = windowsPositionSeconds;

                    if (isPlaying && timeline.LastUpdatedTime > now.AddDays(-1))
                    {
                        double elapsedSinceChromeUpdate = (now - timeline.LastUpdatedTime).TotalSeconds;
                        if (elapsedSinceChromeUpdate > 0 && elapsedSinceChromeUpdate < 120)
                            positionSeconds += elapsedSinceChromeUpdate;
                    }
                }
                // 3. Chrome's data is frozen while playing — keep advancing locally every tick.
                else if (isPlaying)
                {
                    double localElapsed = Math.Max(0, (now - cache.LastPositionUpdatedAt).TotalSeconds);
                    positionSeconds = cache.LastPositionSeconds + localElapsed;
                }
                else
                {
                    positionSeconds = cache.LastPositionSeconds;
                }

                if (durationSeconds > 0 && isPlaying && positionSeconds >= durationSeconds)
                {
                    positionSeconds %= durationSeconds;
                }
                else
                {
                    positionSeconds = Math.Max(0, Math.Min(positionSeconds, durationSeconds));
                }

                cache.DurationSeconds = durationSeconds;
                cache.LastPositionSeconds = positionSeconds;
                cache.LastPositionUpdatedAt = now;
                cache.LastWindowsPositionSeconds = windowsPositionSeconds;
                cache.LastWindowsUpdatedTime = timeline.LastUpdatedTime;

                double progress = durationSeconds > 0
                    ? positionSeconds / durationSeconds * 100
                    : 0;

                if (!cacheOnly)
                {
                    SendToWebView(new
                    {
                        action = "upsertSource",

                        source = new
                        {
                            id = appId,
                            name = GetFriendlyAppName(appId),

                            title = title,
                            artist = artist,

                            albumArt = cache.AlbumArt != previousArt ? cache.AlbumArt : null,

                            durationSeconds = durationSeconds,
                            positionSeconds = positionSeconds,
                            progress = progress,

                            isPlaying = isPlaying
                        }
                    });

                    if (string.Equals(selectedSourceId, appId, StringComparison.OrdinalIgnoreCase))
                    {
                        _activeTrackIsPlaying = isPlaying;
                        RequestLyricsForTrack(appId, title, artist, durationSeconds);
                        UpdateLiveLyricSyncState();
                    }
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine(
                    $"Metadata error ({appId}): {ex.Message}"
                );
            }
        }

        // ==========================================
        // ALBUM ARTWORK
        // ==========================================

        private async Task<string> GetAlbumArtworkAsync(
            IRandomAccessStreamReference? thumbnail
        )
        {
            if (thumbnail == null)
                return "";

            try
            {
                using IRandomAccessStreamWithContentType stream =
                    await thumbnail.OpenReadAsync();

                if (stream.Size == 0 || stream.Size > 5 * 1024 * 1024)
                    return "";

                using DataReader reader = new DataReader(
                    stream.GetInputStreamAt(0)
                );

                uint size = checked((uint)stream.Size);

                await reader.LoadAsync(size);

                byte[] bytes = new byte[size];

                reader.ReadBytes(bytes);

                string base64 = Convert.ToBase64String(bytes);

                string contentType = stream.ContentType;

                if (string.IsNullOrWhiteSpace(contentType))
                    contentType = "image/jpeg";

                return $"data:{contentType};base64,{base64}";
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine(
                    "Album artwork error: " + ex.Message
                );

                return "";
            }
        }

        // ==========================================
        // APPLICATION NAME FORMATTING
        // ==========================================

        private static string GetFriendlyAppName(string appId)
        {
            if (string.IsNullOrWhiteSpace(appId))
                return "Unknown App";

            string id = appId.ToLowerInvariant();

            if (id.Contains("spotify"))
                return "Spotify";

            if (id.Contains("chrome"))
                return "Chrome";

            if (id.Contains("msedge") ||
                id.Contains("microsoftedge"))
                return "Edge";

            if (id.Contains("firefox"))
                return "Firefox";

            if (id.Contains("vlc"))
                return "VLC";

            if (id.Contains("foobar"))
                return "foobar2000";

            if (id.Contains("music"))
                return "Music";

            string name = appId;

            int separator = name.LastIndexOf('\\');

            if (separator >= 0)
                name = name[(separator + 1)..];

            int packageSeparator = name.IndexOf('!');

            if (packageSeparator >= 0)
                name = name[..packageSeparator];

            if (name.Contains('.'))
            {
                string[] parts = name.Split(
                    '.',
                    StringSplitOptions.RemoveEmptyEntries
                );

                name = parts.LastOrDefault() ?? name;
            }

            return name;
        }

        // ==========================================
        // WEBVIEW COMMUNICATION
        // ==========================================

        private void SendToWebView(object data)
        {
            if (!isWebViewReady ||
                AuraWebView.CoreWebView2 == null)
            {
                return;
            }

            string json = JsonSerializer.Serialize(
                data,
                jsonOptions
            );

            AuraWebView.CoreWebView2.PostWebMessageAsJson(json);
        }

        private async void CoreWebView2_WebMessageReceived(
            object? sender,
            Microsoft.Web.WebView2.Core.CoreWebView2WebMessageReceivedEventArgs e
        )
        {
            try
            {
                using JsonDocument document =
                    JsonDocument.Parse(e.WebMessageAsJson);

                JsonElement root = document.RootElement;

                if (!root.TryGetProperty(
                    "action",
                    out JsonElement actionElement))
                {
                    return;
                }

                string? action = actionElement.GetString();

                switch (action)
                {
                    case "setPinned":
                        if (root.TryGetProperty("value", out JsonElement pinnedElement))
                        {
                            isPinned = pinnedElement.GetBoolean();
                            if (isPinned && !isExpanded && !isMiniLyricsMode)
                            {
                                isExpanded = true;
                                RestoreExpandedHitShieldSize();
                                SetClickThrough(false);
                                HitShield.Visibility = Visibility.Visible;
                                SendToWebView(new { action = "expand" });
                                ScheduleShowExpandedBackdrop();
                            }
                        }
                        break;

                    case "enterMiniLyrics":
                        if (root.TryGetProperty("width", out JsonElement enterW) &&
                            enterW.TryGetDouble(out double enterWidth) &&
                            enterWidth > 0)
                        {
                            miniNotchWidthCss = enterWidth;
                        }
                        if (root.TryGetProperty("height", out JsonElement enterH) &&
                            enterH.TryGetDouble(out double enterHeight) &&
                            enterHeight > 0)
                        {
                            miniNotchHeightCss = enterHeight;
                        }
                        isMiniLyricsMode = true;
                        isExpanded = false;
                        isInteractionLocked = false;
                        HideNativeBackdrop();
                        UpdateAudioMeterTimerState();
                        UpdateMiniHitShieldSize();
                        RefreshMiniLyricsHitTestingNow(forceUpdate: true);
                        break;

                    case "updateMiniLyricsBounds":
                        if (root.TryGetProperty("width", out JsonElement updW) &&
                            updW.TryGetDouble(out double updWidth) &&
                            updWidth > 0)
                        {
                            miniNotchWidthCss = updWidth;
                        }
                        if (root.TryGetProperty("height", out JsonElement updH) &&
                            updH.TryGetDouble(out double updHeight) &&
                            updHeight > 0)
                        {
                            miniNotchHeightCss = updHeight;
                        }
                        if (isMiniLyricsMode)
                        {
                            UpdateMiniHitShieldSize();
                            RefreshMiniLyricsHitTestingNow(forceUpdate: false);
                        }
                        break;

                    case "exitMiniLyrics":
                        isMiniLyricsMode = false;
                        isMiniDragActive = false;
                        isMiniNotchHitActive = false;
                        isExpanded = true;
                        _miniExitGraceUntil = DateTimeOffset.UtcNow.AddMilliseconds(460);
                        UpdateAudioMeterTimerState();
                        RestoreExpandedHitShieldSize();
                        SetClickThrough(false);
                        HitShield.Visibility = Visibility.Visible;
                        ScheduleShowExpandedBackdrop();
                        break;

                    case "adjustSourceVolume":
                        {
                            int delta = 0;
                            if (root.TryGetProperty("delta", out JsonElement deltaEl) &&
                                deltaEl.TryGetInt32(out int parsedDelta))
                            {
                                delta = parsedDelta;
                            }

                            string? reqSourceId = root.TryGetProperty("sourceId", out JsonElement reqSrcEl)
                                ? reqSrcEl.GetString()
                                : null;

                            if (delta != 0)
                            {
                                int? updatedVolume = AdjustActiveSourceVolume(reqSourceId, delta);
                                if (updatedVolume.HasValue)
                                {
                                    SendToWebView(new
                                    {
                                        action = "sourceVolumeUpdate",
                                        volume = updatedVolume.Value
                                    });
                                }
                            }
                            break;
                        }
                    case "miniDragState":
                        {
                            bool active = root.TryGetProperty("active", out JsonElement activeEl) &&
                                          activeEl.ValueKind == JsonValueKind.True;
                            isMiniDragActive = active;
                            if (active && isMiniLyricsMode)
                            {
                                isInteractionLocked = true;
                                SetClickThrough(false);
                                HitShield.Visibility = Visibility.Visible;
                            }
                            else if (!active)
                            {
                                isInteractionLocked = false;
                                if (isMiniLyricsMode)
                                {
                                    RefreshMiniLyricsHitTestingNow(forceUpdate: false);
                                }
                            }
                            break;
                        }

                    case "notificationPillState":
                        {
                            bool active = root.TryGetProperty("active", out JsonElement npActiveEl) &&
                                          npActiveEl.ValueKind == JsonValueKind.True;
                            string mode = root.TryGetProperty("mode", out JsonElement npModeEl) &&
                                          npModeEl.ValueKind == JsonValueKind.String
                                ? (npModeEl.GetString() ?? "bar")
                                : "bar";

                            if (string.Equals(mode, "island", StringComparison.OrdinalIgnoreCase))
                            {
                                isExpandedNotificationPillActive = active;
                                isNotificationPillActive = false;
                                if (active && isExpanded)
                                {
                                    collapseRegionTimer.Stop();
                                    ApplyWindowRegion(true);
                                    double zoom = AuraWebView.ZoomFactor > 0 ? AuraWebView.ZoomFactor : 1.0;
                                    HitShield.Width = Math.Clamp(460.0 * _notchScale * zoom, 180.0, Width);
                                    HitShield.Height = Math.Clamp((148.0 + 8.0 + 58.0 + 10.0) * _notchScale * zoom, 150.0, Height);
                                    HitShield.CornerRadius = new CornerRadius(20);
                                }
                                else if (isExpanded)
                                {
                                    RestoreExpandedHitShieldSize();
                                }
                            }
                            else
                            {
                                isNotificationPillActive = active;
                                if (active)
                                {
                                    isExpandedNotificationPillActive = false;
                                    collapseRegionTimer.Stop();
                                    ApplyWindowRegion(true);
                                    double zoom = AuraWebView.ZoomFactor > 0 ? AuraWebView.ZoomFactor : 1.0;
                                    HitShield.Width = Math.Clamp((180.0 * _barScale * 1.2 + 8.0) * zoom, 160.0, Width);
                                    HitShield.Height = Math.Clamp((58.0 * _notchScale + 8.0) * zoom, 40.0, Height);
                                    HitShield.CornerRadius = new CornerRadius(29);
                                }
                                else
                                {
                                    isNotificationPillHitActive = false;
                                    if (isMiniLyricsMode)
                                    {
                                        UpdateMiniHitShieldSize();
                                        RefreshMiniLyricsHitTestingNow(forceUpdate: true);
                                    }
                                    else if (!isExpanded)
                                    {
                                        HitShield.Visibility = Visibility.Collapsed;
                                        SetClickThrough(true);
                                    }
                                }
                            }
                            break;
                        }

                    case "openNotificationApp":
                        {
                            string? appId = root.TryGetProperty("appId", out JsonElement appIdEl)
                                ? appIdEl.GetString()
                                : null;
                            string? appName = root.TryGetProperty("appName", out JsonElement appNameEl)
                                ? appNameEl.GetString()
                                : null;
                            LaunchOrFocusNotificationApp(appId, appName);
                            break;
                        }

                    case "collapseWithNotification":
                        isExpanded = false;
                        isExpandedNotificationPillActive = false;
                        isNotificationPillActive = false;
                        isNotificationPillHitActive = false;
                        HideNativeBackdrop();
                        HitShield.Visibility = Visibility.Collapsed;
                        SetClickThrough(true);
                        break;

                    case "interactionStart":
                        isInteractionLocked = true;
                        break;

                    case "interactionEnd":
                        isInteractionLocked = false;
                        break;

                    case "selectSource":
                        if (root.TryGetProperty(
                            "sourceId",
                            out JsonElement sourceId))
                        {
                            selectedSourceId = sourceId.GetString();
                            manualSelectionLocked = true;
                            _activeTrackIsPlaying =
                                !string.IsNullOrWhiteSpace(selectedSourceId) &&
                                (string.Equals(selectedSourceId, ChromeExtensionSourceId, StringComparison.OrdinalIgnoreCase)
                                    ? isExtensionPlaying
                                    : (mediaCache.TryGetValue(selectedSourceId, out var selPlayCache) && selPlayCache.IsPlaying == true));
                            UpdateLiveLyricSyncState();
                        }
                        break;

                    case "seek":
                        if (root.TryGetProperty(
                            "sourceId",
                            out JsonElement seekSourceId) &&
                            root.TryGetProperty(
                            "position",
                            out JsonElement positionElement))
                        {
                            string? appId = seekSourceId.GetString();
                            double positionSeconds = positionElement.GetDouble();

                            if (!string.IsNullOrWhiteSpace(appId))
                            {
                                await SeekMediaAsync(
                                    appId,
                                    positionSeconds
                                );
                            }
                        }
                        break;

                    case "playPause":
                    case "previous":
                    case "next":
                        {
                            string? appId = null;

                            if (root.TryGetProperty(
                                "sourceId",
                                out JsonElement sourceElement))
                            {
                                appId = sourceElement.GetString();
                            }

                            if (string.IsNullOrWhiteSpace(appId))
                                appId = selectedSourceId;

                            if (!string.IsNullOrWhiteSpace(appId))
                            {
                                await HandleMediaCommandAsync(action, appId);
                            }

                            break;
                        }

                    case "volume":
                        if (root.TryGetProperty("value", out JsonElement volumeElement))
                        {
                            int volumePercent = (int)Math.Round(volumeElement.GetDouble());
                            lastWindowsVolume = volumePercent;
                            SetWindowsVolume(volumePercent);
                        }

                        break;
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine(
                    "WebView message error: " + ex.Message
                );
            }
        }

        private GlobalSystemMediaTransportControlsSession? GetTargetSession(string appId)
        {
            if (mediaManager == null)
                return null;

            var matches = mediaManager.GetSessions()
                .Where(s => appId == ChromeExtensionSourceId
                    ? s.SourceAppUserModelId.Contains("chrome", StringComparison.OrdinalIgnoreCase)
                    : string.Equals(
                        s.SourceAppUserModelId,
                        appId,
                        StringComparison.OrdinalIgnoreCase))
                .ToList();

            // Prefer the session that is currently playing
            return matches.FirstOrDefault(s =>
                s.GetPlaybackInfo()?.PlaybackStatus ==
                GlobalSystemMediaTransportControlsSessionPlaybackStatus.Playing)
                ?? matches.FirstOrDefault();
        }

        private async Task SeekMediaAsync(string appId, double positionSeconds)
        {
            if (IsChromeExtensionActive &&
                (appId == ChromeExtensionSourceId || appId.Contains("chrome", StringComparison.OrdinalIgnoreCase)))
            {
                await SendToChromeExtensionAsync(new
                {
                    action = "seek",
                    position = Math.Max(0, positionSeconds)
                });
                return;
            }

            try
            {
                var session = GetTargetSession(appId);
                if (session == null)
                    return;

                var controls = session.GetPlaybackInfo()?.Controls;
                var timeline = session.GetTimelineProperties();

                double maxSeconds = Math.Max(0, (timeline.EndTime - timeline.StartTime).TotalSeconds);
                double clampedSeconds = maxSeconds > 0
                    ? Math.Clamp(positionSeconds, 0, maxSeconds)
                    : Math.Max(0, positionSeconds);
                // No timeline (unknown duration): a seek would only jump to the start.
                if (maxSeconds <= 0)
                    return;

                // Lock the optimistic position BEFORE awaiting Chrome so the 1s timer cannot snap it back.
                if (!mediaCache.TryGetValue(appId, out MediaCache? cache))
                {
                    cache = new MediaCache();
                    mediaCache[appId] = cache;
                }

                cache.OptimisticPositionSeconds = clampedSeconds;
                cache.OptimisticPositionSince = DateTimeOffset.UtcNow;
                cache.StateVersion++;

                double progress = maxSeconds > 0
                    ? clampedSeconds / maxSeconds * 100
                    : 0;

                SendToWebView(new
                {
                    action = "upsertSource",
                    source = new
                    {
                        id = appId,
                        name = GetFriendlyAppName(appId),
                        title = cache.Title,
                        artist = cache.Artist,
                        albumArt = cache.AlbumArt,
                        durationSeconds = maxSeconds,
                        positionSeconds = clampedSeconds,
                        progress = progress,
                        isPlaying = cache.IsPlaying ?? false
                    }
                });

                long positionTicks = timeline.StartTime.Ticks +
                    TimeSpan.FromSeconds(clampedSeconds).Ticks;

                bool success = await session.TryChangePlaybackPositionAsync(positionTicks);

                System.Diagnostics.Debug.WriteLine(
                    $"SEEK ({appId}) | CanSeek: {controls?.IsPlaybackPositionEnabled} | " +
                    $"Target: {clampedSeconds:F2}s | Success: {success}"
                );

                // Only release the lock if Windows outright rejected the seek.
                if (!success)
                {
                    cache.OptimisticPositionSeconds = null;
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("Seek error: " + ex.Message);
            }
        }

        private async Task HandleMediaCommandAsync(
            string action,
            string appId
        )
        {
            if (action == "playPause" &&
                IsChromeExtensionActive &&
                (appId == ChromeExtensionSourceId || appId.Contains("chrome", StringComparison.OrdinalIgnoreCase)))
            {
                await SendToChromeExtensionAsync(new { action = "playPause" });
                return;
            }

            try
            {
                if (mediaManager == null)
                    return;

                var session = GetTargetSession(appId);
                if (session == null)
                {
                    System.Diagnostics.Debug.WriteLine($"Media session not found: {appId}");
                    return;
                }

                bool success;

                bool? previousIsPlaying = mediaCache.TryGetValue(
                    appId,
                    out MediaCache? previousCache)
                        ? previousCache.IsPlaying
                        : null;

                switch (action)
                {
                    case "playPause":
                        if (previousIsPlaying == true)
                            success = await session.TryPauseAsync();
                        else if (previousIsPlaying == false)
                            success = await session.TryPlayAsync();
                        else
                            success = await session.TryTogglePlayPauseAsync();

                        // Fallback if the specific command was rejected
                        if (!success)
                            success = await session.TryTogglePlayPauseAsync();
                        break;

                    case "previous":
                        success = await session.TrySkipPreviousAsync();
                        break;

                    case "next":
                        success = await session.TrySkipNextAsync();
                        break;

                    default:
                        return;
                }

                if (!success)
                {
                    System.Diagnostics.Debug.WriteLine(
                        $"Media command rejected: {action} ({appId})"
                    );
                    return;
                }

                System.Diagnostics.Debug.WriteLine(
                    $"Media command successful: {action} ({appId})"
                );

                // Immediately update the playback state after Play/Pause.
                if (action == "playPause")
                {
                    var playbackInfo = session.GetPlaybackInfo();

                    bool actualIsPlaying =
                        playbackInfo?.PlaybackStatus ==
                        GlobalSystemMediaTransportControlsSessionPlaybackStatus.Playing;

                    if (!mediaCache.TryGetValue(
                        appId,
                        out MediaCache? cache))
                    {
                        cache = new MediaCache();
                        mediaCache[appId] = cache;
                    }

                    // Optimistically update the cached state.
                    cache.IsPlaying = previousIsPlaying.HasValue
                        ? !previousIsPlaying.Value
                        : actualIsPlaying;

                    cache.PendingPlaybackStatus = null;
                    cache.CommandExpectedIsPlaying = cache.IsPlaying;
                    cache.CommandExpectedSince = DateTimeOffset.UtcNow;
                    cache.StateVersion++;

                    bool isPlaying = cache.IsPlaying ?? false;

                    // Get the current timeline.
                    var timeline = session.GetTimelineProperties();

                    double durationSeconds = Math.Max(
                        0,
                        (timeline.EndTime - timeline.StartTime).TotalSeconds
                    );

                    // Continue from the position already on screen. Windows' raw
                    // Position can be many seconds old (the slider jumped back).
                    DateTimeOffset now = DateTimeOffset.UtcNow;
                    double positionSeconds;

                    if (cache.LastPositionUpdatedAt != default)
                    {
                        positionSeconds = cache.LastPositionSeconds;

                        if (previousIsPlaying == true)
                            positionSeconds += Math.Max(0, (now - cache.LastPositionUpdatedAt).TotalSeconds);
                    }
                    else
                    {
                        positionSeconds = Math.Max(0, (timeline.Position - timeline.StartTime).TotalSeconds);
                    }

                    if (durationSeconds > 0 && positionSeconds > durationSeconds)
                        positionSeconds %= durationSeconds;

                    cache.OptimisticPositionSeconds = null;
                    cache.LastPositionSeconds = positionSeconds;
                    cache.LastPositionUpdatedAt = now;

                    positionSeconds = Math.Max(
                        0,
                        Math.Min(positionSeconds, durationSeconds)
                    );

                    double progress = durationSeconds > 0
                        ? positionSeconds / durationSeconds * 100
                        : 0;

                    // Immediately update the WebView.
                    SendToWebView(new
                    {
                        action = "upsertSource",

                        source = new
                        {
                            id = appId,
                            name = GetFriendlyAppName(appId),

                            title = cache.Title,
                            artist = cache.Artist,
                            albumArt = cache.AlbumArt,

                            durationSeconds = durationSeconds,
                            positionSeconds = positionSeconds,
                            progress = progress,

                            isPlaying = isPlaying
                        }
                    });
                }
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine(
                    $"Media command error ({action}): {ex.Message}"
                );
            }
        }

        // ==========================================
        // HOVER EXPANSION
        // ==========================================

        private bool IsFullscreenAppActive()
        {
            // 1. Exclusive fullscreen games (DirectX) and presentation mode
            if (SHQueryUserNotificationState(out var state) == 0)
            {
                if (state == QUERY_USER_NOTIFICATION_STATE.QUNS_RUNNING_D3D_FULL_SCREEN ||
                    state == QUERY_USER_NOTIFICATION_STATE.QUNS_PRESENTATION_MODE)
                {
                    return true;
                }
            }

            // 2. Foreground window check for borderless games and fullscreen video players
            IntPtr fg = GetForegroundWindow();
            IntPtr self = new WindowInteropHelper(this).Handle;
            if (fg == IntPtr.Zero || fg == self)
                return false;

            // Ignore the Windows desktop and taskbar
            var className = new StringBuilder(64);
            GetClassName(fg, className, className.Capacity);
            string cls = className.ToString();
            if (cls is "Progman" or "WorkerW" or "Shell_TrayWnd" or "Shell_SecondaryTrayWnd")
                return false;

            // Skip normal maximized apps (Chrome tabs, Visual Studio, etc.) that still have a title bar
            int style = GetWindowLong(fg, GWL_STYLE);
            if ((style & WS_CAPTION) == WS_CAPTION)
                return false;

            if (!GetWindowRect(fg, out RECT winRect))
                return false;

            IntPtr monitor = MonitorFromWindow(fg, MONITOR_DEFAULTTONEAREST);
            MONITORINFO mi = new MONITORINFO { cbSize = Marshal.SizeOf<MONITORINFO>() };
            if (!GetMonitorInfo(monitor, ref mi))
                return false;

            const int tolerance = 2;
            return winRect.Left <= mi.rcMonitor.Left + tolerance &&
                   winRect.Top <= mi.rcMonitor.Top + tolerance &&
                   winRect.Right >= mi.rcMonitor.Right - tolerance &&
                   winRect.Bottom >= mi.rcMonitor.Bottom - tolerance;
        }

        private void ApplyResponsiveScale()
        {
            double screenWidth = SystemParameters.PrimaryScreenWidth;
            double ratio = screenWidth / ReferenceScreenWidth;

            // Half width (0.5) => bar is 60% (-40%), notch is 75% (-25%)
            _barScale = Math.Clamp(0.2 + (0.8 * ratio), 0.45, 1.30);
            _notchScale = Math.Clamp(0.5 + (0.5 * ratio), 0.60, 1.25);

            if (!isMiniLyricsMode)
            {
                miniNotchWidthCss = Math.Round(180.0 * _barScale * 1.2);
                miniNotchHeightCss = Math.Round(23.0 * _notchScale);
            }

            SendToWebView(new
            {
                action = "setScale",
                barScale = _barScale,
                notchScale = _notchScale
            });
        }

        private void UpdateMiniHitShieldSize()
        {
            double zoom = AuraWebView.ZoomFactor > 0 ? AuraWebView.ZoomFactor : 1.0;
            HitShield.Width = Math.Clamp((miniNotchWidthCss + 8.0) * zoom, 60.0, Width);
            HitShield.Height = Math.Clamp((miniNotchHeightCss + 4.0) * zoom, 16.0, Height);
            HitShield.CornerRadius = new CornerRadius(0, 0, 12, 12);
        }

        private void RestoreExpandedHitShieldSize()
        {
            double zoom = AuraWebView.ZoomFactor > 0 ? AuraWebView.ZoomFactor : 1.0;
            HitShield.Width = Math.Clamp(460.0 * _notchScale * zoom, 180.0, Width);
            HitShield.Height = Math.Clamp(150.0 * _notchScale * zoom, 80.0, Height);
            HitShield.CornerRadius = new CornerRadius(20);
        }

        private void ApplyMiniLyricsHitTesting(
            POINT cursor,
            RECT rect,
            IntPtr hwnd,
            double scaleX,
            double scaleY,
            bool forceUpdate = false)
        {
            int windowCenterX = (rect.Left + rect.Right) / 2;
            int relX = cursor.X - windowCenterX;
            int relY = cursor.Y - rect.Top;

            double halfW = (miniNotchWidthCss / 2.0 + 4.0) * scaleX;
            double maxH = (miniNotchHeightCss + 4.0) * scaleY;

            bool cursorOverMini =
                Math.Abs(relX) <= halfW &&
                relY >= 0 &&
                relY <= maxH;

            if (forceUpdate || cursorOverMini != isMiniNotchHitActive)
            {
                isMiniNotchHitActive = cursorOverMini;
                if (cursorOverMini)
                {
                    DismissUnderlyingHover(cursor, hwnd);
                    SetClickThrough(false);
                    HitShield.Visibility = Visibility.Visible;
                }
                else
                {
                    HitShield.Visibility = Visibility.Collapsed;
                    SetClickThrough(true);
                }
            }
        }

        private void RefreshMiniLyricsHitTestingNow(bool forceUpdate)
        {
            IntPtr hwnd = new WindowInteropHelper(this).Handle;
            if (hwnd == IntPtr.Zero ||
                !GetCursorPos(out POINT cursor) ||
                !GetWindowRect(hwnd, out RECT rect))
            {
                isMiniNotchHitActive = false;
                HitShield.Visibility = Visibility.Collapsed;
                SetClickThrough(true);
                return;
            }

            var dpi = System.Windows.Media.VisualTreeHelper.GetDpi(this);
            double scaleX = dpi.DpiScaleX * AuraWebView.ZoomFactor;
            double scaleY = dpi.DpiScaleY * AuraWebView.ZoomFactor;

            ApplyMiniLyricsHitTesting(cursor, rect, hwnd, scaleX, scaleY, forceUpdate);
        }

        private void HoverTimer_Tick(
            object? sender,
            EventArgs e
        )
        {
            if (!isWebViewReady || _isPaused)
                return;

            // Safety net: if a mini-notch drag is active but the left mouse button is no longer
            // physically held down, force-cancel the drag and restore normal hit-testing.
            if (isMiniDragActive && (GetAsyncKeyState(VK_LBUTTON) & 0x8000) == 0)
            {
                isMiniDragActive = false;
                isInteractionLocked = false;
                SendToWebView(new { action = "cancelMiniDrag" });
                if (isMiniLyricsMode)
                {
                    RefreshMiniLyricsHitTestingNow(forceUpdate: true);
                }
            }

            if (isInteractionLocked)
                return;

            DateTimeOffset now = DateTimeOffset.UtcNow;
            if ((now - _lastFullscreenCheck).TotalMilliseconds >= 300)
            {
                _lastFullscreenCheck = now;
                bool fullscreen = IsFullscreenAppActive();

                if (fullscreen && !_isHiddenForFullscreen)
                {
                    _isHiddenForFullscreen = true;
                    if (isExpanded)
                    {
                        isExpanded = false;
                        HitShield.Visibility = Visibility.Collapsed;
                        SetClickThrough(true);
                        HideNativeBackdrop();
                        SendToWebView(new { action = "collapse" });
                    }
                    else if (isMiniLyricsMode)
                    {
                        isMiniNotchHitActive = false;
                        HitShield.Visibility = Visibility.Collapsed;
                        SetClickThrough(true);
                        HideNativeBackdrop();
                    }
                    if (isNotificationPillActive || isExpandedNotificationPillActive)
                    {
                        HideNotificationPillForSystemState();
                    }
                    Hide();
                    UpdateAudioMeterTimerState();
                    UpdateLiveLyricSyncState();
                    UpdateWindowsToastSuppressionState();
                    return;
                }
                else if (!fullscreen && _isHiddenForFullscreen)
                {
                    _isHiddenForFullscreen = false;
                    Show();
                    UpdateAudioMeterTimerState();
                    UpdateLiveLyricSyncState();
                    UpdateWindowsToastSuppressionState();
                }
            }

            if (_isHiddenForFullscreen)
                return;

            

            int? currentVolume = GetWindowsVolume();
            if (currentVolume.HasValue && currentVolume.Value != lastWindowsVolume)
            {
                lastWindowsVolume = currentVolume.Value;

                SendToWebView(new
                {
                    action = "setVolume",
                    value = currentVolume.Value
                });
            }

            IntPtr hwnd = new WindowInteropHelper(this).Handle;

            if (!GetCursorPos(out POINT cursor) ||
                !GetWindowRect(hwnd, out RECT rect))
            {
                return;
            }

            var dpi =
                System.Windows.Media.VisualTreeHelper.GetDpi(this);

            double scaleX = dpi.DpiScaleX * AuraWebView.ZoomFactor;
            double scaleY = dpi.DpiScaleY * AuraWebView.ZoomFactor;

            if (isNotificationPillActive && !isExpanded)
            {
                UpdateNotificationPillHitTesting(cursor, rect, hwnd, scaleX, scaleY);
                return;
            }

            if (isMiniLyricsMode)
            {
                if (isMiniDragActive)
                {
                    SetClickThrough(false);
                    HitShield.Visibility = Visibility.Visible;
                    return;
                }
                ApplyMiniLyricsHitTesting(cursor, rect, hwnd, scaleX, scaleY);
                return;
            }

            int windowCenterX = (rect.Left + rect.Right) / 2;
            int relX = cursor.X - windowCenterX;
            int relY = cursor.Y - rect.Top;

            bool overDetachedPill = isExpanded && isExpandedNotificationPillActive &&
                Math.Abs(relX) <= (180.0 * _barScale * 1.2 / 2.0 + 12.0) * scaleX &&
                relY >= 140.0 * _notchScale * scaleY &&
                relY <= (148.0 + 8.0 + 58.0 + 14.0) * _notchScale * scaleY;

            bool shouldBeOpen = isExpanded
            ? (
                (Math.Abs(relX) <= 285 * _notchScale * scaleX &&
                 relY >= 0 &&
                 relY <= 174 * _notchScale * scaleY) ||
                overDetachedPill
              )
            : (
                Math.Abs(relX) <= 91 * _barScale * scaleX &&
                relY >= 0 &&
                relY <= 4 * scaleY
              );

            if (shouldBeOpen && !isExpanded)
            {
                DismissUnderlyingHover(cursor, hwnd);
                isExpanded = true;
                RestoreExpandedHitShieldSize();
                SetClickThrough(false);
                HitShield.Visibility = Visibility.Visible;

                SendToWebView(new
                {
                    action = "expand"
                });
                ScheduleShowExpandedBackdrop();
            }
            else if (!shouldBeOpen && isExpanded && !isPinned && now >= _miniExitGraceUntil)
            {
                if (isExpandedNotificationPillActive)
                {
                    isExpanded = false;
                    isExpandedNotificationPillActive = false;
                    isNotificationPillActive = false;
                    isNotificationPillHitActive = false;

                    HideNativeBackdrop();
                    HitShield.Visibility = Visibility.Collapsed;
                    SetClickThrough(true);

                    SendToWebView(new
                    {
                        action = "collapseWithNotification"
                    });
                }
                else
                {
                    isExpanded = false;
                    HitShield.Visibility = Visibility.Collapsed;
                    SetClickThrough(true);
                    HideNativeBackdrop();

                    SendToWebView(new
                    {
                        action = "collapse"
                    });
                }
            }
        }

        private void SetClickThrough(bool clickThrough)
        {
            IntPtr hwnd = new WindowInteropHelper(this).Handle;
            if (hwnd == IntPtr.Zero)
                return;

            int exStyle = GetWindowLong(hwnd, GWL_EXSTYLE);
            if (clickThrough)
                exStyle |= WS_EX_TRANSPARENT;
            else
                exStyle &= ~WS_EX_TRANSPARENT;

            SetWindowLong(hwnd, GWL_EXSTYLE, exStyle);
            SetWindowPos(
                hwnd,
                IntPtr.Zero,
                0, 0, 0, 0,
                SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_FRAMECHANGED
            );
        }

        private void ApplyWindowRegion(bool expanded)
        {
            IntPtr hwnd = new WindowInteropHelper(this).Handle;
            if (hwnd == IntPtr.Zero)
                return;

            if (expanded)
            {
                // Restore full window region without forcing a synchronous repaint
                // so the CSS morph animation starts cleanly with no square flash.
                SetWindowRgn(hwnd, IntPtr.Zero, false);
                return;
            }

            // Clip the window strictly to the small closed bar (220x20 logical px at top center).
            // Everything outside this region is 100% click-through to windows underneath.
            var dpi = System.Windows.Media.VisualTreeHelper.GetDpi(this);
            int windowWidthPx = (int)Math.Round(Width * dpi.DpiScaleX);
            int barWidthPx = (int)Math.Round(182 * _barScale * dpi.DpiScaleX);
            int barHeightPx = (int)Math.Round(4 * dpi.DpiScaleY);

            int left = (windowWidthPx - barWidthPx) / 2;
            int right = left + barWidthPx;

            IntPtr rgn = CreateRectRgn(left, 0, right, barHeightPx);
            if (SetWindowRgn(hwnd, rgn, false) == 0)
            {
                DeleteObject(rgn);
            }
        }

        // ==========================================
        // NETWORK SPEED MONITOR
        // ==========================================

        private static void SampleNetworkBytes(out long received, out long sent)
        {
            received = 0;
            sent = 0;

            foreach (NetworkInterface ni in NetworkInterface.GetAllNetworkInterfaces())
            {
                if (ni.OperationalStatus != OperationalStatus.Up ||
                    ni.NetworkInterfaceType == NetworkInterfaceType.Loopback ||
                    ni.NetworkInterfaceType == NetworkInterfaceType.Tunnel)
                {
                    continue;
                }

                try
                {
                    IPInterfaceStatistics stats = ni.GetIPStatistics();
                    received += stats.BytesReceived;
                    sent += stats.BytesSent;
                }
                catch
                {
                    // Skip virtual/unavailable adapters
                }
            }
        }

        private void SystemStatsTimer_Tick(object? sender, EventArgs e)
        {
            if (!isWebViewReady)
                return;

            SampleNetworkBytes(out long currentReceived, out long currentSent);
            DateTimeOffset now = DateTimeOffset.UtcNow;
            double elapsedSeconds = (now - lastNetworkSampleTime).TotalSeconds;

            if (elapsedSeconds > 0)
            {
                double downloadBytesPerSec = Math.Max(0, (currentReceived - lastBytesReceived) / elapsedSeconds);
                double uploadBytesPerSec = Math.Max(0, (currentSent - lastBytesSent) / elapsedSeconds);

                int? battery = GetBatteryPercentage();

                SendToWebView(new
                {
                    download = downloadBytesPerSec,
                    upload = uploadBytesPerSec,
                    battery = battery
                });
            }

            lastBytesReceived = currentReceived;
            lastBytesSent = currentSent;
            lastNetworkSampleTime = now;
        }

        // ==========================================
        // SYNCED LYRICS (LRCLIB + LYRICS.OVH)
        // ==========================================

        private static readonly Regex LrcLineRegex =
            new(@"\[(\d{1,2}):(\d{2})(?:\.(\d{1,3}))?\](.*)", RegexOptions.Compiled);

        private static readonly Regex EnhancedWordTagRegex =
            new(@"<(\d{1,2}):(\d{2})(?:[.,](\d{1,3}))?>", RegexOptions.Compiled);

        private static double ParseLrcTimestamp(string minStr, string secStr, string? fracStr)
        {
            int minutes = int.Parse(minStr);
            int seconds = int.Parse(secStr);
            double fraction = 0;

            if (!string.IsNullOrEmpty(fracStr))
            {
                string ms = fracStr.PadRight(3, '0')[..3];
                fraction = int.Parse(ms) / 1000.0;
            }

            return minutes * 60 + seconds + fraction;
        }

        private static string TransliteratePreservingSpaces(string text)
        {
            if (string.IsNullOrEmpty(text))
                return text;

            int leadLen = 0;
            while (leadLen < text.Length && char.IsWhiteSpace(text[leadLen]))
                leadLen++;

            int trailStart = text.Length;
            while (trailStart > leadLen && char.IsWhiteSpace(text[trailStart - 1]))
                trailStart--;

            string core = text.Substring(leadLen, trailStart - leadLen);
            if (core.Length == 0)
                return text;

            string converted = ContainsIndicOrUrduScript(core) ? TransliterateToEnglish(core) : core;
            string lead = leadLen > 0 ? " " : "";
            string trail = trailStart < text.Length ? " " : "";
            return lead + converted + trail;
        }

        private static LyricLine[] ParseLrc(string lrc)
        {
            var lines = new List<LyricLine>();

            foreach (string rawLine in lrc.Split('\n'))
            {
                Match m = LrcLineRegex.Match(rawLine);
                if (!m.Success)
                    continue;

                double lineTime = ParseLrcTimestamp(
                    m.Groups[1].Value,
                    m.Groups[2].Value,
                    m.Groups[3].Success ? m.Groups[3].Value : null
                );

                string rawText = m.Groups[4].Value;
                if (string.IsNullOrWhiteSpace(rawText))
                    continue;

                MatchCollection wordMatches = EnhancedWordTagRegex.Matches(rawText);
                if (wordMatches.Count >= 2)
                {
                    var rawWords = new List<(double Time, string Text)>();
                    bool needsTranslit = ContainsIndicOrUrduScript(rawText);

                    string prefix = rawText[..wordMatches[0].Index];
                    if (!string.IsNullOrWhiteSpace(prefix))
                    {
                        string prefixText = Regex.Replace(prefix, @"\s+", " ").TrimStart();
                        if (needsTranslit)
                            prefixText = TransliteratePreservingSpaces(prefixText);
                        rawWords.Add((lineTime, prefixText));
                    }

                    for (int i = 0; i < wordMatches.Count; i++)
                    {
                        Match wm = wordMatches[i];
                        double wordTime = ParseLrcTimestamp(
                            wm.Groups[1].Value,
                            wm.Groups[2].Value,
                            wm.Groups[3].Success ? wm.Groups[3].Value : null
                        );

                        int contentStart = wm.Index + wm.Length;
                        int contentEnd = i + 1 < wordMatches.Count ? wordMatches[i + 1].Index : rawText.Length;
                        string chunk = rawText.Substring(contentStart, contentEnd - contentStart);

                        if (string.IsNullOrWhiteSpace(chunk))
                            continue;

                        string normalizedChunk = Regex.Replace(chunk, @"\s+", " ");
                        if (needsTranslit)
                            normalizedChunk = TransliteratePreservingSpaces(normalizedChunk);

                        rawWords.Add((wordTime, normalizedChunk));
                    }

                    if (rawWords.Count >= 2)
                    {
                        bool anyChunkHasSpace = rawWords.Any(w => w.Text.Contains(' '));
                        var words = new LyricWord[rawWords.Count];
                        var textBuilder = new StringBuilder();

                        for (int i = 0; i < rawWords.Count; i++)
                        {
                            string wText = rawWords[i].Text;
                            if (!anyChunkHasSpace && i < rawWords.Count - 1)
                            {
                                wText += " ";
                            }
                            else if (i == 0)
                            {
                                wText = wText.TrimStart();
                            }

                            if (i == rawWords.Count - 1)
                            {
                                wText = wText.TrimEnd();
                            }

                            double endTime = i + 1 < rawWords.Count ? rawWords[i + 1].Time : -1;
                            words[i] = new LyricWord(rawWords[i].Time, endTime, wText);
                            textBuilder.Append(wText);
                        }

                        string cleanLineText = Regex.Replace(textBuilder.ToString(), @"\s+", " ").Trim();
                        if (!string.IsNullOrEmpty(cleanLineText))
                        {
                            lines.Add(new LyricLine
                            {
                                Time = lineTime,
                                Text = cleanLineText,
                                Words = words
                            });
                            continue;
                        }
                    }
                }

                string cleanText = EnhancedWordTagRegex.Replace(rawText, " ");
                cleanText = Regex.Replace(cleanText, @"\s+", " ").Trim();
                if (string.IsNullOrEmpty(cleanText))
                    continue;

                lines.Add(new LyricLine
                {
                    Time = lineTime,
                    Text = cleanText
                });
            }

            return lines.OrderBy(l => l.Time).ToArray();
        }

        private static string CleanTrackTitle(string title)
        {
            // Remove anything in (...) or [...] like (Official Video), [Lyrics], (4K)
            string cleaned = Regex.Replace(title, @"\s*[\(\[].*?[\)\]]", "");

            // Remove trailing " - YouTube" / " - YouTube Music" from Chrome tab titles
            cleaned = Regex.Replace(
                cleaned,
                @"\s*-\s*YouTube(\s+Music)?\s*$",
                "",
                RegexOptions.IgnoreCase
            );

            // Remove YouTube suffixes after " - "
            cleaned = Regex.Replace(
                cleaned,
                @"\s*-\s*(Remaster(ed)?|Single|Radio Edit|Live|Acoustic|Bonus Track|Official.*|Lyric(al|s)?.*|Full\s*(Video|Song|Audio)?|Audio|Video).*$",
                "",
                RegexOptions.IgnoreCase
            );

            // For "Song Name | Movie | Channel" on YouTube, keep the first part
            int pipeIdx = cleaned.IndexOf('|');
            if (pipeIdx > 0)
            {
                cleaned = cleaned[..pipeIdx];
            }

            // Strip trailing standalone keywords like "Official Video", "Lyrics", "4K"
            cleaned = Regex.Replace(
                cleaned,
                @"\b(official\s*(music\s*)?(video|audio)|lyric(al|s)?\s*(video)?|full\s*(song|video|audio)|4k|hd)\b",
                "",
                RegexOptions.IgnoreCase
            );

            return Regex.Replace(cleaned, @"\s{2,}", " ").Trim(' ', '-', '|', ':');
        }

        private static string CleanArtistName(string artist)
        {
            if (string.IsNullOrWhiteSpace(artist))
                return "";

            string cleaned = artist
                .Replace(" - Topic", "", StringComparison.OrdinalIgnoreCase)
                .Replace("VEVO", "", StringComparison.OrdinalIgnoreCase)
                .Trim();

            string lower = cleaned.ToLowerInvariant();
            if (lower.Contains("youtube") ||
                lower.Contains("chrome") ||
                lower.Contains(".com") ||
                lower is "unknown" or "t-series" or "zee music company" or
                "sony music india" or "saregama music" or "yrf" or
                "tips official" or "speed records" or "desi music factory")
            {
                return "";
            }

            return cleaned;
        }

        // ==========================================
        // INDIC & URDU TRANSLITERATION
        // ==========================================

        private static bool ContainsIndicOrUrduScript(string text)
        {
            foreach (char c in text)
            {
                if ((c >= '\u0900' && c <= '\u0D7F') || // Devanagari, Bengali/Assamese, Gurmukhi, Gujarati, Odia, Tamil, Telugu, Kannada, Malayalam
                    (c >= '\u0600' && c <= '\u06FF'))   // Urdu / Perso-Arabic
                {
                    return true;
                }
            }
            return false;
        }

        private static bool ContainsUrduScript(string text)
        {
            foreach (char c in text)
            {
                if (c >= '\u0600' && c <= '\u06FF')
                    return true;
            }
            return false;
        }

        private static char NormalizeIndicToDevanagari(char c)
        {
            // All major Indic blocks start on 0x80 boundaries and align with Devanagari (0x0900):
            // 0x0900 Devanagari (Hindi, Marathi, Sanskrit, Nepali)
            // 0x0980 Bengali / Assamese
            // 0x0A00 Gurmukhi (Punjabi)
            // 0x0A80 Gujarati
            // 0x0B00 Odia
            // 0x0B80 Tamil
            // 0x0C00 Telugu
            // 0x0C80 Kannada
            // 0x0D00 Malayalam
            if (c >= '\u0980' && c <= '\u0D7F')
            {
                int offset = c & 0x007F;
                return (char)(0x0900 + offset);
            }
            return c;
        }

        private sealed class UrduToken
        {
            public string Text { get; set; } = "";
            public bool IsVowel { get; set; }
            public bool IsNasal { get; set; }
            public string? ExplicitVowel { get; set; }
            public bool HasSukun { get; set; }
            public bool IsConsonant => !IsVowel && !IsNasal;
        }

        // Core universal Urdu grammar & lyrical words (resolves unwritten short vowels across songs)
        private static readonly Dictionary<string, string> UrduLexicon = new(StringComparer.Ordinal)
        {
            // Pronouns, postpositions, particles & short high-frequency words
            ["میں"] = "me",
            ["مے"] = "me",
            ["ہم"] = "hum",
            ["تم"] = "tum",
            ["تو"] = "tu",
            ["وہ"] = "wo",
            ["وہی"] = "wohi",
            ["یہ"] = "ye",
            ["یہی"] = "yehi",
            ["اس"] = "is",
            ["اسے"] = "usse",
            ["اسی"] = "usi",
            ["ان"] = "in",
            ["انہیں"] = "unhein",
            ["جس"] = "jis",
            ["جسے"] = "jise",
            ["جو"] = "jo",
            ["کس"] = "kis",
            ["کسے"] = "kise",
            ["کسی"] = "kisi",
            ["کون"] = "kaun",
            ["کیا"] = "kya",
            ["کیوں"] = "kyu",
            ["یوں"] = "yun",
            ["کہ"] = "ke",
            ["کہہ"] = "keh",
            ["کے"] = "ke",
            ["کی"] = "ki",
            ["کا"] = "ka",
            ["کو"] = "ko",
            ["سے"] = "se",
            ["نے"] = "ne",
            ["پہ"] = "pe",
            ["پر"] = "par",
            ["تک"] = "tak",
            ["بھی"] = "bhi",
            ["ہی"] = "hi",
            ["نہ"] = "na",
            ["نا"] = "na",
            ["نہیں"] = "nahi",
            ["ہاں"] = "haan",
            ["اور"] = "aur",
            ["یا"] = "ya",
            ["اب"] = "ab",
            ["جب"] = "jab",
            ["کب"] = "kab",
            ["تب"] = "tab",
            ["سب"] = "sab",
            ["بس"] = "bas",
            ["ہر"] = "har",
            ["بن"] = "bin",
            ["بنا"] = "bina",
            ["بغیر"] = "baghair",
            ["پھر"] = "phir",
            ["اگر"] = "agar",
            ["مگر"] = "magar",
            ["لیکن"] = "lekin",
            ["بلکہ"] = "balki",
            ["کیونکہ"] = "kyunki",
            ["بے"] = "be",
            ["ارے"] = "are",
            ["او"] = "o",
            ["کچھ"] = "kuchh",
            ["بہت"] = "bahut",
            ["کم"] = "kam",
            ["ذرا"] = "zara",
            ["صرف"] = "sirf",
            ["فقط"] = "faqat",
            ["ایک"] = "ek",
            ["دو"] = "do",
            ["تین"] = "teen",
            ["کئی"] = "kai",
            ["ایسے"] = "aese",
            ["ایسا"] = "aisa",
            ["ایسی"] = "aisi",
            ["جیسے"] = "jaise",
            ["جیسا"] = "jaisa",
            ["جیسی"] = "jaisi",
            ["کیسے"] = "kaise",
            ["کیسا"] = "kaisa",
            ["کیسی"] = "kaisi",
            ["ویسے"] = "waise",
            ["ویسا"] = "waisa",
            ["ویسی"] = "waisi",
            ["ابھی"] = "abhi",
            ["کبھی"] = "kabhi",
            ["سبھی"] = "sabhi",
            ["تبھی"] = "tabhi",
            ["یہاں"] = "yahaan",
            ["یہیں"] = "yahin",
            ["وہاں"] = "wahaan",
            ["وہیں"] = "wahin",
            ["کہاں"] = "kahaan",
            ["کہیں"] = "kahin",
            ["جہاں"] = "jahaan",

            // Possessives & object pronouns
            ["میرا"] = "mera",
            ["میری"] = "meri",
            ["میرے"] = "mere",
            ["تیرا"] = "tera",
            ["تیری"] = "teri",
            ["تیرے"] = "tere",
            ["ہمارا"] = "hamara",
            ["ہماری"] = "hamari",
            ["ہمارے"] = "hamare",
            ["تمہارا"] = "tumhara",
            ["تمہاری"] = "tumhari",
            ["تمہارے"] = "tumhare",
            ["تمھارا"] = "tumhara",
            ["تمھاری"] = "tumhari",
            ["تمھارے"] = "tumhare",
            ["اپنا"] = "apna",
            ["اپنی"] = "apni",
            ["اپنے"] = "apne",
            ["مجھ"] = "mujh",
            ["مجھے"] = "mujhe",
            ["تجھ"] = "tujh",
            ["تجھے"] = "tujhe",
            ["ہمیں"] = "humein",
            ["تمہیں"] = "tumhein",
            ["تمھیں"] = "tumhein",

            // Auxiliaries & common verbs
            ["ہے"] = "hai",
            ["ہیں"] = "hain",
            ["ہوں"] = "hun",
            ["ہو"] = "ho",
            ["ہوگا"] = "hoga",
            ["ہوگی"] = "hogi",
            ["ہونگے"] = "honge",
            ["ہوتا"] = "hota",
            ["ہوتی"] = "hoti",
            ["ہوتے"] = "hote",
            ["ہونا"] = "hona",
            ["ہوا"] = "hua",
            ["ہوئی"] = "hui",
            ["ہوئیں"] = "huin",
            ["ہوئے"] = "hue",
            ["تھا"] = "tha",
            ["تھی"] = "thi",
            ["تھے"] = "the",
            ["تھیں"] = "thin",
            ["کر"] = "kar",
            ["کرنا"] = "karna",
            ["کرتا"] = "karta",
            ["کرتی"] = "karti",
            ["کرتے"] = "karte",
            ["کرنے"] = "karne",
            ["کرو"] = "karo",
            ["کریں"] = "karein",
            ["کیے"] = "kiye",
            ["گی"] = "gi",
            ["گا"] = "ga",
            ["گے"] = "ge",
            ["گیا"] = "gaya",
            ["گئی"] = "gayi",
            ["گئے"] = "gaye",
            ["گئیں"] = "gayein",
            ["مل"] = "mil",
            ["ملا"] = "mila",
            ["ملی"] = "mili",
            ["ملے"] = "mile",
            ["ملیں"] = "milein",
            ["ملتا"] = "milta",
            ["ملتی"] = "milti",
            ["ملتے"] = "milte",
            ["ملنا"] = "milna",
            ["رہ"] = "reh",
            ["رہا"] = "raha",
            ["رہی"] = "rahi",
            ["رہے"] = "rahe",
            ["رہنا"] = "rehna",
            ["لگا"] = "laga",
            ["لگی"] = "lagi",
            ["لگے"] = "lage",
            ["دے"] = "de",
            ["دی"] = "di",
            ["دیا"] = "diya",
            ["دیے"] = "diye",
            ["دیتی"] = "deti",
            ["دیتا"] = "deta",
            ["دیتے"] = "dete",
            ["دینا"] = "dena",
            ["لے"] = "le",
            ["لی"] = "li",
            ["لیا"] = "liya",
            ["لیے"] = "liye",
            ["لینا"] = "lena",
            ["آ"] = "aa",
            ["آتا"] = "aata",
            ["آتی"] = "aati",
            ["آتے"] = "aate",
            ["آیا"] = "aaya",
            ["آئی"] = "aayi",
            ["آئے"] = "aaye",
            ["آئیں"] = "aaein",
            ["جا"] = "ja",
            ["جاتا"] = "jaata",
            ["جاتی"] = "jaati",
            ["جاتے"] = "jaate",
            ["جائے"] = "jaaye",
            ["جائیں"] = "jaaein",
            ["پڑا"] = "pada",
            ["پڑی"] = "padi",
            ["پڑے"] = "pade",
            ["کہتا"] = "kehta",
            ["کہتی"] = "kehti",
            ["کہتے"] = "kehte",
            ["دیکھ"] = "dekh",
            ["دیکھا"] = "dekha",
            ["دیکھی"] = "dekhi",
            ["دیکھے"] = "dekhe",
            ["دیکھوں"] = "dekhun",
            ["دیکھنا"] = "dekhna",
            ["سوچ"] = "soch",
            ["سوچا"] = "socha",
            ["سوچتا"] = "sochta",
            ["سوچوں"] = "sochun",
            ["سوچو"] = "socho",
            ["سن"] = "sun",
            ["سنا"] = "suna",
            ["سنی"] = "suni",
            ["سننا"] = "sunna",
            ["چل"] = "chal",
            ["چلا"] = "chala",
            ["چلے"] = "chale",
            ["چلی"] = "chali",
            ["اتر"] = "utar",
            ["بھر"] = "bhar",
            ["مکر"] = "muqar",
            ["ٹھہرا"] = "thehra",
            ["چبھتی"] = "chubhti",
            ["چھوڑو"] = "chhoro",
            ["بکھرو"] = "bikhro",
            ["جگاتی"] = "jagati",
            ["کٹتی"] = "katti",
            ["پکارتا"] = "pukaarta",
            ["جانتا"] = "jaanta",
            ["رونے"] = "rone",
            ["رونا"] = "rona",
            ["ہنسنا"] = "hansna",
            ["بننا"] = "banna",
            ["سمجھ"] = "samajh",
            ["بھول"] = "bhool",
            ["بچھڑ"] = "bichhar",

            // High-frequency song & poetry vocabulary
            ["شاید"] = "shayad",
            ["صحیح"] = "sahi",
            ["غلط"] = "ghalat",
            ["اکثر"] = "aksar",
            ["طلب"] = "talab",
            ["دل"] = "dil",
            ["بات"] = "baat",
            ["باتیں"] = "baatein",
            ["نظر"] = "nazar",
            ["نظریں"] = "nazrein",
            ["حیران"] = "hairaan",
            ["مان"] = "maan",
            ["تصویر"] = "tasveer",
            ["تصویریں"] = "tasveerein",
            ["تنہائی"] = "tanhai",
            ["تنہائیاں"] = "tanhaiyan",
            ["تارہ"] = "taara",
            ["تارے"] = "taare",
            ["آسرے"] = "aasre",
            ["آسرا"] = "aasra",
            ["رات"] = "raat",
            ["راتیں"] = "raatein",
            ["منتظر"] = "muntazir",
            ["انتظار"] = "intezar",
            ["آج"] = "aaj",
            ["کل"] = "kal",
            ["پکار"] = "pukaar",
            ["کان"] = "kaan",
            ["یقین"] = "yakeen",
            ["شاعر"] = "shayar",
            ["شاعری"] = "shaiyari",
            ["اجنبی"] = "ajnabi",
            ["لب"] = "lab",
            ["لبوں"] = "labon",
            ["کاش"] = "kaash",
            ["ہنسی"] = "hasi",
            ["جگہ"] = "jagah",
            ["خالی"] = "khaali",
            ["دور"] = "door",
            ["یاد"] = "yaad",
            ["یادیں"] = "yaadein",
            ["ادھورا"] = "adhoora",
            ["ادھوری"] = "adhoori",
            ["ادھورے"] = "adhoore",
            ["لازم"] = "laazim",
            ["لازمی"] = "laazmi",
            ["مسافر"] = "musafir",
            ["کمی"] = "kami",
            ["شے"] = "shai",
            ["حاصل"] = "haasil",
            ["آنکھ"] = "ankh",
            ["آنکھوں"] = "ankhon",
            ["آنکھیں"] = "ankhein",
            ["نمی"] = "nami",
            ["وفا"] = "wafa",
            ["جفا"] = "jafa",
            ["ہوائیں"] = "hawaein",
            ["نشانی"] = "nishaani",
            ["پرانی"] = "puraani",
            ["پرانا"] = "puraana",
            ["لفظ"] = "lafz",
            ["لفظوں"] = "lafzon",
            ["عکس"] = "aks",
            ["تلاش"] = "talash",
            ["شخص"] = "shakhs",
            ["چہرہ"] = "chehra",
            ["رخی"] = "rukhi",
            ["انداز"] = "andaaz",
            ["آواز"] = "awaaz",
            ["ناز"] = "naaz",
            ["ساز"] = "saaz",
            ["دھن"] = "dhun",
            ["راستہ"] = "raasta",
            ["راستے"] = "raastay",
            ["رستہ"] = "rasta",
            ["رستے"] = "raste",
            ["پتا"] = "pata",
            ["پتے"] = "patte",
            ["تاش"] = "taash",
            ["ماضی"] = "maazi",
            ["بیتی"] = "beeti",
            ["خواب"] = "khwaab",
            ["خوابوں"] = "khwabon",
            ["آنسو"] = "ansoo",
            ["مشکل"] = "mushkil",
            ["گھڑی"] = "ghadi",
            ["جدائی"] = "judaai",
            ["وقت"] = "waqt",
            ["دوبارہ"] = "dubara",
            ["چپ"] = "chup",
            ["پاس"] = "paas",
            ["نیا"] = "naya",
            ["نئی"] = "nayi",
            ["نئے"] = "naye",
            ["ساتھ"] = "saath",
            ["ہاتھ"] = "haath",
            ["پیار"] = "pyaar",
            ["عشق"] = "ishq",
            ["محبت"] = "mohabbat",
            ["زندگی"] = "zindagi",
            ["دنیا"] = "duniya",
            ["خدا"] = "khuda",
            ["خوش"] = "khush",
            ["خوشی"] = "khushi",
            ["خاموش"] = "khamosh",
            ["خاموشی"] = "khamoshi",
            ["خوب"] = "khoob",
            ["غم"] = "gham",
            ["درد"] = "dard",
            ["زخم"] = "zakhm",
            ["سفر"] = "safar",
            ["منزل"] = "manzil",
            ["محفل"] = "mahfil",
            ["قسمت"] = "qismat",
            ["مقدر"] = "muqaddar",
            ["نصیب"] = "naseeb",
            ["تقدیر"] = "taqdeer",
            ["سکون"] = "sukoon",
            ["جنون"] = "junoon",
            ["فریب"] = "fareb",
            ["موسم"] = "mausam",
            ["بارش"] = "baarish",
            ["بادل"] = "baadal",
            ["چاند"] = "chaand",
            ["آسمان"] = "aasmaan",
            ["زمین"] = "zameen",
            ["پانی"] = "paani",
            ["شام"] = "shaam",
            ["صبح"] = "subah",
            ["نام"] = "naam",
            ["کام"] = "kaam",
            ["شہر"] = "shehr",
            ["سانس"] = "saans",
            ["سانسیں"] = "saansein",
            ["دھڑکن"] = "dhadkan",
            ["جسم"] = "jism",
            ["رسم"] = "rasm",
            ["اسم"] = "ism",
            ["ذکر"] = "zikr",
            ["فکر"] = "fikr",
            ["شکر"] = "shukr",
            ["صبر"] = "sabr",
            ["سچ"] = "sach",
            ["جھوٹ"] = "jhoot",
            ["بڑا"] = "bada",
            ["بڑی"] = "badi",
            ["بڑے"] = "bade",
            ["چھوٹا"] = "chhota",
            ["پورا"] = "poora",
            ["پوری"] = "poori",
            ["پورے"] = "poore",
            ["اچھا"] = "achha",
            ["اچھی"] = "achhi",
            ["اچھے"] = "achhe",
            ["برا"] = "bura",
            ["بری"] = "buri",
            ["برے"] = "bure",
            ["آخری"] = "aakhiri",
            ["پہلا"] = "pehla",
            ["پہلی"] = "pehli",
            ["پہلے"] = "pehle",
            ["چاہت"] = "chahat",
            ["چاہیے"] = "chahiye",
            ["گھر"] = "ghar",
            ["در"] = "dar",
            ["تھم"] = "tham",
            ["سچا"] = "sacha",
            ["جھوٹا"] = "jhoota",
            ["روح"] = "rooh",
            ["دعا"] = "dua",
            ["دعائیں"] = "duaein",
            ["وفائیں"] = "wafaein",
            ["سزا"] = "saza",
            ["مزا"] = "maza",
            ["دوا"] = "dawa",
            ["آگ"] = "aag",
            ["پھول"] = "phool",
            ["کانٹے"] = "kaante",
            ["کوئی"] = "koi"
        };

        private static readonly (string Urdu, string Roman, int MinStem)[] UrduSuffixes =
        {
            ("ئیاں", "iyan", 2),
            ("ئیں", "ein", 1),
            ("یاں", "iyan", 2),
            ("یں", "ein", 2),
            ("وں", "on", 2),
            ("ئے", "ye", 1),
            ("ائی", "ai", 2),
            ("اؤ", "ao", 2)
        };

        private static readonly HashSet<string> UrduCodaClusters = new(StringComparer.Ordinal)
        {
            "rd", "nd", "ng", "fz", "qt", "kht", "khs", "rz", "rf", "st", "sht",
            "nt", "rm", "zm", "ks", "lm", "ql", "rp", "lp", "fs", "pt", "kt",
            "zb", "rb", "ft", "shq", "sb", "ns", "ld", "rk"
        };

        private static string NormalizeUrduChars(string text)
        {
            var sb = new StringBuilder(text.Length);
            foreach (char c in text)
            {
                switch (c)
                {
                    case 'ك': sb.Append('ک'); break;
                    case 'ي':
                    case 'ى': sb.Append('ی'); break;
                    case 'ه':
                    case 'ة':
                    case 'ۀ': sb.Append('ہ'); break;
                    case 'أ':
                    case 'إ':
                    case 'ٱ': sb.Append('ا'); break;
                    case 'ؤ': sb.Append('و'); break;
                    case 'ۓ': sb.Append('ے'); break;
                    case '،': sb.Append(','); break;
                    case '؛': sb.Append(';'); break;
                    case '؟': sb.Append('?'); break;
                    case '۔': sb.Append('.'); break;
                    case '\u200C': sb.Append(' '); break; // ZWNJ (word boundary in compound words)
                    case '\u200D':
                    case '\u0640': break; // ZWJ / tatweel
                    default: sb.Append(c); break;
                }
            }
            return sb.ToString();
        }

        private static string StripUrduDiacritics(string word)
        {
            var sb = new StringBuilder(word.Length);
            foreach (char c in word)
            {
                if ((c >= '\u064B' && c <= '\u0652') || c == '\u0670')
                    continue;
                sb.Append(c);
            }
            return sb.ToString();
        }

        private static string TransliterateUrdu(string input)
        {
            string normalized = NormalizeUrduChars(input);
            return Regex.Replace(
                normalized,
                @"[\u0621-\u0652\u066E-\u06D3\u06D5\u0670]+",
                m => TransliterateUrduWord(m.Value, true)
            );
        }

        private static string TransliterateUrduWord(string word, bool allowAffixes)
        {
            string lookup = StripUrduDiacritics(word);
            if (lookup.Length == 0)
                return "";

            if (UrduLexicon.TryGetValue(lookup, out string? known))
                return known;

            if (allowAffixes)
            {
                if (lookup.StartsWith("بے") && lookup.Length >= 4)
                    return "be " + TransliterateUrduWord(lookup[2..], true);

                foreach (var (urduSuf, romanSuf, minStem) in UrduSuffixes)
                {
                    if (lookup.EndsWith(urduSuf, StringComparison.Ordinal) &&
                        lookup.Length - urduSuf.Length >= minStem)
                    {
                        string stem = lookup[..^urduSuf.Length];
                        string romanStem = TransliterateUrduWord(stem, false);
                        if (romanStem.EndsWith("a") && romanSuf.StartsWith("a"))
                            return romanStem[..^1] + romanSuf;
                        return romanStem + romanSuf;
                    }
                }
            }

            return TransliterateUrduPhonetic(word);
        }

        private static string TransliterateUrduPhonetic(string w)
        {
            var tokens = new List<UrduToken>(w.Length);

            for (int i = 0; i < w.Length; i++)
            {
                char c = w[i];

                // Handle diacritics when present in source text
                if (c == '\u064E' && tokens.Count > 0) { tokens[^1].ExplicitVowel = "a"; continue; }
                if (c == '\u0650' && tokens.Count > 0) { tokens[^1].ExplicitVowel = "i"; continue; }
                if (c == '\u064F' && tokens.Count > 0) { tokens[^1].ExplicitVowel = "u"; continue; }
                if (c == '\u0652' && tokens.Count > 0) { tokens[^1].HasSukun = true; continue; }
                if (c == '\u064B') { tokens.Add(new UrduToken { Text = "an", IsVowel = true }); continue; }
                if (c == '\u0651' && tokens.Count > 0 && tokens[^1].IsConsonant)
                {
                    if (tokens[^1].Text.Length == 1)
                    {
                        tokens[^1].HasSukun = true;
                        tokens.Add(new UrduToken { Text = tokens[^1].Text });
                    }
                    continue;
                }

                // Aspiration (do-chashmi he)
                if (c == 'ھ' && tokens.Count > 0 && tokens[^1].IsConsonant)
                {
                    tokens[^1].Text = tokens[^1].Text switch
                    {
                        "b" => "bh",
                        "p" => "ph",
                        "t" => "th",
                        "j" => "jh",
                        "ch" => "chh",
                        "d" => "dh",
                        "r" => "rh",
                        "k" => "kh",
                        "g" => "gh",
                        "l" => "lh",
                        "m" => "mh",
                        "n" => "nh",
                        _ => tokens[^1].Text + "h"
                    };
                    continue;
                }

                switch (c)
                {
                    case 'آ':
                        tokens.Add(new UrduToken { Text = i == 0 ? "aa" : "a", IsVowel = true });
                        break;
                    case 'ا':
                        if (i == 0 && i + 1 < w.Length && w[i + 1] == 'و')
                        {
                            tokens.Add(new UrduToken { Text = "o", IsVowel = true });
                            i++;
                        }
                        else
                        {
                            tokens.Add(new UrduToken { Text = "a", IsVowel = true });
                        }
                        break;
                    case 'و':
                        {
                            bool nextIsAlif = i + 1 < w.Length && (w[i + 1] == 'ا' || w[i + 1] == 'آ');
                            bool prevIsVowel = tokens.Count > 0 && tokens[^1].IsVowel;
                            bool isKhwa = i == 1 && w[0] == 'خ';
                            if (i == 0 || isKhwa || nextIsAlif || prevIsVowel)
                                tokens.Add(new UrduToken { Text = "w" });
                            else
                                tokens.Add(new UrduToken { Text = "o", IsVowel = true });
                            break;
                        }
                    case 'ی':
                        {
                            bool nextIsWawAsCons = i + 2 < w.Length && w[i + 1] == 'و' && (w[i + 2] == 'ا' || w[i + 2] == 'آ');
                            bool nextIsVowelLetter = i + 1 < w.Length &&
                                (w[i + 1] == 'ا' || w[i + 1] == 'آ' || w[i + 1] == 'ے' || (w[i + 1] == 'و' && !nextIsWawAsCons));

                            if (i == 0 || nextIsVowelLetter)
                                tokens.Add(new UrduToken { Text = "y" });
                            else if (i == w.Length - 1)
                                tokens.Add(new UrduToken { Text = "i", IsVowel = true });
                            else if (i + 1 < w.Length && w[i + 1] == 'ں')
                                tokens.Add(new UrduToken { Text = "ei", IsVowel = true });
                            else
                                tokens.Add(new UrduToken { Text = "ee", IsVowel = true });
                            break;
                        }
                    case 'ے':
                        tokens.Add(new UrduToken { Text = "e", IsVowel = true });
                        break;
                    case 'ئ':
                        tokens.Add(new UrduToken { Text = "i", IsVowel = true });
                        break;
                    case 'ع':
                        tokens.Add(new UrduToken { Text = "a", IsVowel = true });
                        break;
                    case 'ہ':
                        if (i == w.Length - 1 && w.Length > 2 && w[i - 1] != 'ا' && w[i - 1] != 'آ')
                            tokens.Add(new UrduToken { Text = "a", IsVowel = true });
                        else
                            tokens.Add(new UrduToken { Text = "h" });
                        break;
                    case 'ں':
                        tokens.Add(new UrduToken { Text = "n", IsNasal = true });
                        break;
                    case 'ء':
                        break;
                    case 'ب': tokens.Add(new UrduToken { Text = "b" }); break;
                    case 'پ': tokens.Add(new UrduToken { Text = "p" }); break;
                    case 'ت':
                    case 'ٹ':
                    case 'ط': tokens.Add(new UrduToken { Text = "t" }); break;
                    case 'ث':
                    case 'س':
                    case 'ص': tokens.Add(new UrduToken { Text = "s" }); break;
                    case 'ج': tokens.Add(new UrduToken { Text = "j" }); break;
                    case 'چ': tokens.Add(new UrduToken { Text = "ch" }); break;
                    case 'ح': tokens.Add(new UrduToken { Text = "h" }); break;
                    case 'خ': tokens.Add(new UrduToken { Text = "kh" }); break;
                    case 'د':
                    case 'ڈ': tokens.Add(new UrduToken { Text = "d" }); break;
                    case 'ذ':
                    case 'ز':
                    case 'ض':
                    case 'ظ': tokens.Add(new UrduToken { Text = "z" }); break;
                    case 'ر':
                    case 'ڑ': tokens.Add(new UrduToken { Text = "r" }); break;
                    case 'ژ': tokens.Add(new UrduToken { Text = "zh" }); break;
                    case 'ش': tokens.Add(new UrduToken { Text = "sh" }); break;
                    case 'غ': tokens.Add(new UrduToken { Text = "gh" }); break;
                    case 'ف': tokens.Add(new UrduToken { Text = "f" }); break;
                    case 'ق': tokens.Add(new UrduToken { Text = "q" }); break;
                    case 'ک': tokens.Add(new UrduToken { Text = "k" }); break;
                    case 'گ': tokens.Add(new UrduToken { Text = "g" }); break;
                    case 'ل': tokens.Add(new UrduToken { Text = "l" }); break;
                    case 'م': tokens.Add(new UrduToken { Text = "m" }); break;
                    case 'ن': tokens.Add(new UrduToken { Text = "n" }); break;
                    default:
                        tokens.Add(new UrduToken { Text = c.ToString(), IsVowel = true });
                        break;
                }
            }

            // Schwa insertion with Urdu syllable & coda-cluster rules
            var sb = new StringBuilder(tokens.Count * 2);
            bool lastEmittedVowel = false;

            for (int i = 0; i < tokens.Count; i++)
            {
                var tok = tokens[i];

                if (tok.IsVowel)
                {
                    if (sb.Length > 0 && sb[^1] == 'a' && tok.Text == "a")
                        continue;
                    sb.Append(tok.Text);
                    lastEmittedVowel = true;
                    continue;
                }

                if (tok.IsNasal)
                {
                    sb.Append(tok.Text);
                    lastEmittedVowel = true;
                    continue;
                }

                sb.Append(tok.Text);

                if (tok.ExplicitVowel != null)
                {
                    sb.Append(tok.ExplicitVowel);
                    lastEmittedVowel = true;
                    continue;
                }

                if (tok.HasSukun)
                {
                    lastEmittedVowel = false;
                    continue;
                }

                bool nextIsCons = i + 1 < tokens.Count && tokens[i + 1].IsConsonant;
                if (!nextIsCons)
                {
                    lastEmittedVowel = false;
                    continue;
                }

                bool isFinalPair = (i == tokens.Count - 2);
                if (isFinalPair && tokens.Count >= 3 &&
                    UrduCodaClusters.Contains(tok.Text + tokens[i + 1].Text))
                {
                    lastEmittedVowel = false;
                    continue;
                }

                // Closed mid-word syllable (e.g. tan-ha, pakar-ta, man-zal, mat-lab)
                if (!isFinalPair && lastEmittedVowel && i + 2 < tokens.Count)
                {
                    lastEmittedVowel = false;
                    continue;
                }

                sb.Append('a');
                lastEmittedVowel = true;
            }

            return sb.ToString();
        }




        private static string TransliterateToEnglish(string input)
        {
            if (string.IsNullOrWhiteSpace(input))
                return input;

            try
            {
                input = input.Normalize(NormalizationForm.FormC);
            }
            catch
            {
                // Keep original string if it contains malformed Unicode
            }

            if (ContainsUrduScript(input))
            {
                input = TransliterateUrdu(input);
            }

            // Map Bengali, Punjabi, Gujarati, Odia, etc. to Devanagari code points
            char[] normalizedChars = new char[input.Length];
            for (int k = 0; k < input.Length; k++)
            {
                normalizedChars[k] = NormalizeIndicToDevanagari(input[k]);
            }
            input = new string(normalizedChars);

            // Strip Gurmukhi addak (U+0A71 -> U+0971 after Indic normalization) so it never leaks into output
            input = input.Replace("\u0971", string.Empty);

            // Keep pre-pass ONLY for explicit multi-char long-oo nukta kh (e.g. ख़ूब -> khoob)
            // Nukta consonants themselves are handled in the main loop so inherent 'a' is preserved!
            input = input
                .Replace("ख़ू", "khoo")
                .Replace("\u0959ू", "khoo");

            var vowels = new Dictionary<char, string>
            {
                ['अ'] = "a",
                ['आ'] = "aa",
                ['इ'] = "i",
                ['ई'] = "i",
                ['उ'] = "u",
                ['ऊ'] = "oo",
                ['ऋ'] = "ri",
                ['ए'] = "e",
                ['ऐ'] = "ai",
                ['ओ'] = "o",
                ['औ'] = "au"
            };

            var matras = new Dictionary<char, string>
            {
                ['ा'] = "a",
                ['ि'] = "i",
                ['ी'] = "i",
                ['ु'] = "u",
                ['ू'] = "oo",
                ['ृ'] = "ri",
                ['े'] = "e",
                ['ै'] = "ai",
                ['ो'] = "o",
                ['ौ'] = "au",
                ['ॉ'] = "o",
                ['ॅ'] = "e"
            };

            var consonants = new Dictionary<char, string>
            {
                ['क'] = "k",
                ['ख'] = "kh",
                ['ग'] = "g",
                ['घ'] = "gh",
                ['ङ'] = "ng",
                ['च'] = "ch",
                ['छ'] = "chh",
                ['ज'] = "j",
                ['झ'] = "jh",
                ['ञ'] = "ny",
                ['ट'] = "t",
                ['ठ'] = "th",
                ['ड'] = "d",
                ['ढ'] = "dh",
                ['ण'] = "n",
                ['त'] = "t",
                ['थ'] = "th",
                ['द'] = "d",
                ['ध'] = "dh",
                ['न'] = "n",
                ['प'] = "p",
                ['फ'] = "ph",
                ['ब'] = "b",
                ['भ'] = "bh",
                ['म'] = "m",
                ['य'] = "y",
                ['र'] = "r",
                ['ल'] = "l",
                ['व'] = "v",
                ['श'] = "sh",
                ['ष'] = "sh",
                ['स'] = "s",
                ['ह'] = "h",
                ['ळ'] = "l",
                // Precomposed nukta consonants (preserves inherent 'a'!)
                ['\u0958'] = "k",  // क़
                ['\u0959'] = "kh", // ख़
                ['\u095A'] = "gh", // ग़
                ['\u095B'] = "z",  // ज़
                ['\u095C'] = "d",  // ड़
                ['\u095D'] = "dh", // ढ़
                ['\u095E'] = "f",  // फ़
                ['\u095F'] = "y"   // य़
            };

            const char halant = '्';
            const char nukta = '़';
            var labials = new HashSet<char> { 'प', 'फ', 'ब', 'भ', 'म' };

            var sb = new StringBuilder(input.Length * 2);

            for (int i = 0; i < input.Length; i++)
            {
                char c = input[i];

                if (c == halant || c == nukta)
                    continue;

                if (vowels.TryGetValue(c, out var v))
                {
                    sb.Append(v);
                    continue;
                }

                if (c == 'ं' || c == 'ँ')
                {
                    char next = i + 1 < input.Length ? input[i + 1] : '\0';
                    sb.Append(labials.Contains(next) ? 'm' : 'n');
                    continue;
                }

                if (c == 'ः')
                {
                    sb.Append('h');
                    continue;
                }

                if (consonants.TryGetValue(c, out var cons))
                {
                    // Handle decomposed nukta sequence (base consonant + U+093C)
                    int consEndIdx = i;
                    if (i + 1 < input.Length && input[i + 1] == nukta)
                    {
                        consEndIdx = i + 1;
                        cons = c switch
                        {
                            'क' => "k",
                            'ख' => "kh",
                            'ग' => "gh",
                            'ज' => "z",
                            'ड' => "d",
                            'ढ' => "dh",
                            'फ' => "f",
                            _ => cons
                        };
                    }

                    // Post-halant 'व' sounds like 'w' (e.g. ख्वाब -> khwab)
                    if (c == 'व' && i > 0 && input[i - 1] == halant)
                    {
                        cons = "w";
                    }

                    sb.Append(cons);

                    int nextIdx = consEndIdx + 1;
                    char next = nextIdx < input.Length ? input[nextIdx] : '\0';

                    if (matras.TryGetValue(next, out var m))
                    {
                        // Long 'ी' before a nasal or mid-word consonant renders naturally as "ee"
                        if (next == 'ी')
                        {
                            char afterMatra = nextIdx + 1 < input.Length ? input[nextIdx + 1] : '\0';
                            bool isMidWord = afterMatra != '\0' && IsDevanagariLetter(afterMatra);
                            m = isMidWord ? "ee" : "i";
                        }
                        // Long 'ा' before nasal+end (e.g. हाँ -> haan) or inside a word (शाम -> shaam, रात -> raat)
                        else if (next == 'ा')
                        {
                            char afterMatra = nextIdx + 1 < input.Length ? input[nextIdx + 1] : '\0';
                            bool beforeAnusvara = afterMatra == 'ं' || afterMatra == 'ँ';
                            bool isWordFinal = afterMatra == '\0' || !IsDevanagariLetter(afterMatra);
                            if (beforeAnusvara || !isWordFinal)
                            {
                                if (c == 'ह' && beforeAnusvara)
                                    m = "aa";
                                else if (!isWordFinal && afterMatra != 'ा' && afterMatra != 'य' && afterMatra != 'व' && afterMatra != 'न' && afterMatra != 'ए' && afterMatra != 'ऐ' && afterMatra != 'ओ')
                                    m = "aa";
                                else if (c == 'म' && afterMatra == 'न')
                                    m = "aa";
                            }
                        }
                        // Word-final 'े' + 'ं'/'ँ' renders naturally as "ein" (e.g. में -> mein, सांसें -> sansein)
                        else if (next == 'े')
                        {
                            char afterMatra = nextIdx + 1 < input.Length ? input[nextIdx + 1] : '\0';
                            char afterNasal = nextIdx + 2 < input.Length ? input[nextIdx + 2] : '\0';
                            bool nasalAtEnd = (afterMatra == 'ं' || afterMatra == 'ँ') &&
                                              (afterNasal == '\0' || !IsDevanagariLetter(afterNasal));
                            if (nasalAtEnd)
                            {
                                sb.Append("ein");
                                i = nextIdx + 1;
                                continue;
                            }
                        }
                        // Word-final 'ू' + 'ँ'/'ं' renders cleanly as "u" (देखूँ -> dekhu, डूबूँ -> doobu, हूँ -> hu)
                        // while preserving "un" for "क्यूँ" -> kyun
                        else if (next == 'ू')
                        {
                            char afterMatra = nextIdx + 1 < input.Length ? input[nextIdx + 1] : '\0';
                            char afterNasal = nextIdx + 2 < input.Length ? input[nextIdx + 2] : '\0';
                            bool nasalAtEnd = (afterMatra == 'ं' || afterMatra == 'ँ') &&
                                              (afterNasal == '\0' || !IsDevanagariLetter(afterNasal));
                            if (nasalAtEnd)
                            {
                                sb.Append(c == 'य' ? "un" : "u");
                                i = nextIdx + 1;
                                continue;
                            }
                        }

                        // Special case: Gurmukhi precomposed 'ਆ' after 'ਿ' (ਮਿਲਿਆ -> mileya)
                        // Hindi 'ि' + 'य' + 'ा' stays natural "iya" (e.g. दूरियाँ -> dooriyan, तारीफ़ियाँ -> taarifiyan)
                        if (next == 'ि' && nextIdx + 1 < input.Length && input[nextIdx + 1] == 'आ')
                        {
                            sb.Append("eya");
                            i = nextIdx + 1;
                            continue;
                        }
                        if (next == 'ि' && nextIdx + 2 < input.Length &&
                            input[nextIdx + 1] == 'अ' && input[nextIdx + 2] == 'ा')
                        {
                            sb.Append("eya");
                            i = nextIdx + 2;
                            continue;
                        }

                        // Vowel glide: 'ा' + 'ए' / 'ए'+'ँ' -> "aye" / "ayein" (e.g. बताए -> bataye, हवाएँ -> hawayein)
                        if (next == 'ा' && nextIdx + 1 < input.Length && input[nextIdx + 1] == 'ए')
                        {
                            char afterE = nextIdx + 2 < input.Length ? input[nextIdx + 2] : '\0';
                            if (afterE == 'ं' || afterE == 'ँ')
                            {
                                sb.Append("ayein");
                                i = nextIdx + 2;
                                continue;
                            }
                            sb.Append("aye");
                            i = nextIdx + 1;
                            continue;
                        }

                        sb.Append(m);
                        i = nextIdx;
                    }
                    else if (next == halant)
                    {
                        i = nextIdx;
                    }
                    else
                    {
                        // Add inherent 'a' only if NOT at the end of a word
                        bool isWordEnd = next == '\0' || !IsDevanagariLetter(next);
                        if (!isWordEnd)
                        {
                            sb.Append('a');
                        }
                        i = consEndIdx;
                    }

                    continue;
                }

                if (matras.TryGetValue(c, out var strayMatra))
                {
                    sb.Append(strayMatra);
                    continue;
                }

                sb.Append(c);
            }

            string result = sb.ToString();

            // General Hindi schwa deletion across words (e.g. dhadaka -> dhadka, samajhate -> samjhte,
            // isamen -> ismein, kisako -> kisko, nazaron -> nazron, izahaar -> izhaar, aasamaan -> asmaan)
            result = Regex.Replace(result, @"\bdekhata\b", "dekhta", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bsaamane\b|\bsamane\b", "samne", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bchehara\b", "chehra", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\btujhako\b", "tujhko", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bapani\b", "apni", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bitani\b", "itni", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bmujhase\b", "mujhse", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\baasamaan\b|\baasaman\b|\basaman\b", "asmaan", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bsajana(n)?\b", "sajna", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bdhadaka\b", "dhadka", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bsamajhate\b", "samjhte", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bisamein\b|\bisamen\b", "isme", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bkisako\b", "kisko", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bnazaron\b", "nazron", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bizahaar\b", "izhaar", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bkahane\b", "kehne", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bkahana\b", "kehna", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bkahta\b|\bkahata\b", "kehta", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\brahana\b", "rehna", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\brahata\b", "rehta", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bhavaayein\b|\bhavaaen\b", "hawayein", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bpheeka\b", "feeka", RegexOptions.IgnoreCase);

            // General pattern: C + a + h + a + (n/t/l/r) -> C + eh + (n/t/l/r)
            result = Regex.Replace(result, @"\b([bcdfghjklmnpqrstvwxyz])aha([ntlr][a-z]*)\b", "$1eh$2", RegexOptions.IgnoreCase);
            // General pattern: -iyaan / -iyan vowel normalization after long 'ee' (taareefiyan -> taarifiyan)
            result = Regex.Replace(result, @"\btaareefiyan\b", "taarifiyan", RegexOptions.IgnoreCase);

            // Common English/Hinglish spelling conventions
            result = Regex.Replace(result, @"\bham\b", "hum", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\btoo\b", "tu", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bto\b", "toh", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bmen\b", "mein", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bnaheen\b|\bnahin\b", "nahi", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\binhein\b|\binhen\b", "inhe", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bunhein\b|\bunhen\b", "unhe", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\btumhein\b|\btumhen\b", "tumhe", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bhumein\b|\bhumen\b", "hume", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bmaanga\b|\bmanga\b", "maanga", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\byara\b", "yaara", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bkhwab\b|\bkhvab\b", "khwab", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bchand\b|\bchaand\b", "chand", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bshaa?m\b", "shaam", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\braa?t\b", "raat", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bjaa?ne\b", "jaane", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bbaa?hon\b", "baahon", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bvaisa\b", "waisa", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bmiliaa?\b", "mileya", RegexOptions.IgnoreCase);
            result = Regex.Replace(result, @"\bish(a?[kq])\b", "ishq", RegexOptions.IgnoreCase);

            // Capitalize first letter of the line and after sentence endings
            if (!string.IsNullOrEmpty(result))
            {
                result = Regex.Replace(
                    result,
                    @"(^|[.!?]\s+)([a-z])",
                    m => m.Groups[1].Value + char.ToUpper(m.Groups[2].Value[0])
                );
            }

            return result;

            static bool IsDevanagariLetter(char ch) =>
                ch >= '\u0900' && ch <= '\u097F' && ch != '।';
        }

        private static LyricLine[] ExtractLyricsFromJson(JsonElement el)
        {
            if (el.TryGetProperty("syncedLyrics", out var synced) &&
                synced.ValueKind == JsonValueKind.String &&
                !string.IsNullOrWhiteSpace(synced.GetString()))
            {
                return ParseLrc(synced.GetString()!);
            }

            if (el.TryGetProperty("plainLyrics", out var plain) &&
                plain.ValueKind == JsonValueKind.String &&
                !string.IsNullOrWhiteSpace(plain.GetString()))
            {
                return plain.GetString()!
                    .Split('\n', StringSplitOptions.RemoveEmptyEntries)
                    .Select(l => new LyricLine { Time = -1, Text = l.Trim() })
                    .Where(l => l.Text.Length > 0)
                    .ToArray();
            }

            return Array.Empty<LyricLine>();
        }

        private static bool IsTrackMatch(string expected, string actual)
        {
            if (string.IsNullOrWhiteSpace(expected) || string.IsNullOrWhiteSpace(actual))
                return false;

            static string Normalize(string s) =>
                Regex.Replace(CleanTrackTitle(s).ToLowerInvariant(), @"[^a-z0-9\u0900-\u0D7F\u0600-\u06FF]+", " ").Trim();

            string a = Normalize(expected);
            string b = Normalize(actual);
            if (a.Length == 0 || b.Length == 0)
                return false;

            return a == b || a.Contains(b) || b.Contains(a);
        }

        private static int GetScriptPriority(LyricLine[] lines)
        {
            int urduCount = 0;
            int indicCount = 0;

            foreach (var line in lines)
            {
                if (ContainsUrduScript(line.Text)) urduCount++;
                else if (ContainsIndicOrUrduScript(line.Text)) indicCount++;
            }

            if (urduCount > 0) return 1;  // Fallback: Urdu omits short vowels
            if (indicCount > 0) return 2; // Better: Devanagari/Indic writes every vowel
            return 3;                     // Best: Already Latin / Romanized
        }

        private static HttpClient CreateJioSaavnHttpClient()
        {
            var client = new HttpClient
            {
                Timeout = TimeSpan.FromSeconds(3.5)
            };
            client.DefaultRequestHeaders.UserAgent.ParseAdd(
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
            );
            return client;
        }

        private static HttpClient CreateLyricsPlusHttpClient()
        {
            var client = new HttpClient
            {
                Timeout = TimeSpan.FromSeconds(5.0)
            };
            client.DefaultRequestHeaders.UserAgent.ParseAdd(
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 AuraNotch/1.0"
            );
            return client;
        }

        private static HttpClient CreateLyricsMintHttpClient()
        {
            var client = new HttpClient
            {
                Timeout = TimeSpan.FromSeconds(3.5)
            };
            client.DefaultRequestHeaders.UserAgent.ParseAdd(
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
            );
            return client;
        }

        private static async Task<LyricLine[]> FetchWordSyncedLyricsAsync(
            string cleanTitle,
            string cleanArtist,
            double durationSeconds)
        {
            if (string.IsNullOrWhiteSpace(cleanTitle))
                return Array.Empty<LyricLine>();

            string titleEnc = Uri.EscapeDataString(cleanTitle);
            string artistEnc = Uri.EscapeDataString(cleanArtist ?? "");
            string durParam = durationSeconds > 0 ? $"&duration={Math.Round(durationSeconds)}" : "";
            string queryPath =
                $"/v2/lyrics/get?title={titleEnc}&artist={artistEnc}{durParam}&source=apple,lyricsplus,musixmatch-word,musixmatch";

            foreach (string baseUrl in LyricsPlusMirrors)
            {
                try
                {
                    string url = baseUrl + queryPath;
                    using HttpResponseMessage resp = await lyricsPlusHttp.GetAsync(url);
                    if (!resp.IsSuccessStatusCode)
                        continue;

                    string json = await resp.Content.ReadAsStringAsync();
                    if (string.IsNullOrWhiteSpace(json))
                        continue;

                    using JsonDocument doc = JsonDocument.Parse(json);
                    JsonElement root = doc.RootElement;
                    if (root.ValueKind != JsonValueKind.Object)
                        continue;

                    if (!root.TryGetProperty("type", out var typeEl) ||
                        typeEl.ValueKind != JsonValueKind.String ||
                        (!string.Equals(typeEl.GetString(), "Word", StringComparison.OrdinalIgnoreCase) &&
                         !string.Equals(typeEl.GetString(), "Syllable", StringComparison.OrdinalIgnoreCase)))
                    {
                        continue;
                    }

                    if (!root.TryGetProperty("lyrics", out var lyricsArr) ||
                        lyricsArr.ValueKind != JsonValueKind.Array)
                    {
                        continue;
                    }

                    var parsedLines = new List<LyricLine>();

                    foreach (var lineEl in lyricsArr.EnumerateArray())
                    {
                        if (lineEl.ValueKind != JsonValueKind.Object)
                            continue;

                        if (!lineEl.TryGetProperty("syllabus", out var syllabusArr) ||
                            syllabusArr.ValueKind != JsonValueKind.Array ||
                            syllabusArr.GetArrayLength() == 0)
                        {
                            continue;
                        }

                        double lineTimeSec = lineEl.TryGetProperty("time", out var ltEl) && ltEl.TryGetDouble(out double ltMs)
                            ? ltMs / 1000.0
                            : -1;

                        string rawLineText = lineEl.TryGetProperty("text", out var lTextEl) && lTextEl.ValueKind == JsonValueKind.String
                            ? lTextEl.GetString() ?? ""
                            : "";

                        var rawWords = new List<(double Time, double EndTime, string Text)>();
                        bool anyIndicOrUrdu = ContainsIndicOrUrduScript(rawLineText);

                        foreach (var sylEl in syllabusArr.EnumerateArray())
                        {
                            if (sylEl.ValueKind != JsonValueKind.Object)
                                continue;

                            string sText = sylEl.TryGetProperty("text", out var stEl) && stEl.ValueKind == JsonValueKind.String
                                ? stEl.GetString() ?? ""
                                : "";
                            if (sText.Length == 0)
                                continue;

                            double sTimeMs = sylEl.TryGetProperty("time", out var sTimeEl) && sTimeEl.TryGetDouble(out double tm)
                                ? tm
                                : (lineTimeSec >= 0 ? lineTimeSec * 1000.0 : 0);
                            double sDurMs = sylEl.TryGetProperty("duration", out var sDurEl) && sDurEl.TryGetDouble(out double dm)
                                ? Math.Max(0, dm)
                                : 0;

                            if (ContainsIndicOrUrduScript(sText))
                                anyIndicOrUrdu = true;

                            string normText = Regex.Replace(sText, @"\s+", " ");
                            rawWords.Add((sTimeMs / 1000.0, sDurMs > 0 ? (sTimeMs + sDurMs) / 1000.0 : -1, normText));
                        }

                        if (rawWords.Count == 0)
                            continue;

                        if (lineTimeSec < 0)
                            lineTimeSec = rawWords[0].Time;

                        bool anySpace = rawWords.Any(w => w.Text.Contains(' '));
                        var words = new LyricWord[rawWords.Count];
                        var joinedBuilder = new StringBuilder();

                        for (int i = 0; i < rawWords.Count; i++)
                        {
                            var rw = rawWords[i];
                            string wText = anyIndicOrUrdu ? TransliteratePreservingSpaces(rw.Text) : rw.Text;

                            if (!anySpace && i < rawWords.Count - 1)
                            {
                                wText += " ";
                            }
                            else if (i == 0)
                            {
                                wText = wText.TrimStart();
                            }

                            if (i == rawWords.Count - 1)
                            {
                                wText = wText.TrimEnd();
                            }

                            double endTime = rw.EndTime;
                            if (endTime <= rw.Time && i + 1 < rawWords.Count)
                                endTime = rawWords[i + 1].Time;

                            words[i] = new LyricWord(rw.Time, endTime, wText);
                            joinedBuilder.Append(wText);
                        }

                        string lineText = !string.IsNullOrWhiteSpace(rawLineText)
                            ? (anyIndicOrUrdu ? TransliterateToEnglish(rawLineText) : rawLineText)
                            : joinedBuilder.ToString();
                        lineText = Regex.Replace(lineText, @"\s+", " ").Trim();

                        if (string.IsNullOrEmpty(lineText))
                            continue;

                        parsedLines.Add(new LyricLine
                        {
                            Time = lineTimeSec,
                            Text = lineText,
                            Words = words
                        });
                    }

                    if (parsedLines.Count >= 3)
                    {
                        System.Diagnostics.Debug.WriteLine(
                            $"[LYRICSPLUS] Word-synced hit from {baseUrl} ({parsedLines.Count} lines) for '{cleanTitle}'"
                        );
                        return parsedLines.OrderBy(l => l.Time).ToArray();
                    }
                }
                catch (Exception ex)
                {
                    System.Diagnostics.Debug.WriteLine($"[LYRICSPLUS] Mirror {baseUrl} failed: {ex.Message}");
                }
            }

            return Array.Empty<LyricLine>();
        }

        private static async Task<string[]> FetchJioSaavnLyricsAsync(string cleanTitle, string cleanArtist)
        {
            if (string.IsNullOrWhiteSpace(cleanTitle))
                return Array.Empty<string>();

            try
            {
                string query = string.IsNullOrWhiteSpace(cleanArtist)
                    ? cleanTitle
                    : $"{cleanTitle} {cleanArtist}";

                string searchUrl =
                    $"https://www.jiosaavn.com/api.php?__call=autocomplete.get&_format=json&_marker=0&cc=in&includeMetaTags=1&query={Uri.EscapeDataString(query)}";

                using HttpResponseMessage searchResp = await jioSaavnHttp.GetAsync(searchUrl);
                if (!searchResp.IsSuccessStatusCode)
                    return Array.Empty<string>();

                string searchJson = await searchResp.Content.ReadAsStringAsync();
                using JsonDocument searchDoc = JsonDocument.Parse(searchJson);

                if (!searchDoc.RootElement.TryGetProperty("songs", out var songsObj) ||
                    songsObj.ValueKind != JsonValueKind.Object ||
                    !songsObj.TryGetProperty("data", out var dataArr) ||
                    dataArr.ValueKind != JsonValueKind.Array)
                {
                    return Array.Empty<string>();
                }

                string? bestSongId = null;
                int bestRank = -1;

                foreach (var item in dataArr.EnumerateArray())
                {
                    string songId = item.TryGetProperty("id", out var idEl) && idEl.ValueKind == JsonValueKind.String
                        ? idEl.GetString() ?? ""
                        : "";
                    if (string.IsNullOrWhiteSpace(songId))
                        continue;

                    string rawTitle = item.TryGetProperty("title", out var tEl) && tEl.ValueKind == JsonValueKind.String
                        ? WebUtility.HtmlDecode(tEl.GetString() ?? "")
                        : "";

                    if (!IsTrackMatch(cleanTitle, rawTitle))
                        continue;

                    string description = item.TryGetProperty("description", out var dEl) && dEl.ValueKind == JsonValueKind.String
                        ? WebUtility.HtmlDecode(dEl.GetString() ?? "")
                        : "";

                    string primaryArtists = "";
                    bool hasLyrics = false;

                    if (item.TryGetProperty("more_info", out var moreInfo) && moreInfo.ValueKind == JsonValueKind.Object)
                    {
                        if (moreInfo.TryGetProperty("primary_artists", out var paEl) && paEl.ValueKind == JsonValueKind.String)
                            primaryArtists = WebUtility.HtmlDecode(paEl.GetString() ?? "");

                        if (moreInfo.TryGetProperty("has_lyrics", out var hlEl))
                        {
                            hasLyrics = hlEl.ValueKind == JsonValueKind.True ||
                                        (hlEl.ValueKind == JsonValueKind.String &&
                                         string.Equals(hlEl.GetString(), "true", StringComparison.OrdinalIgnoreCase));
                        }
                    }

                    bool artistMatches =
                        string.IsNullOrWhiteSpace(cleanArtist) ||
                        IsTrackMatch(cleanArtist, primaryArtists) ||
                        IsTrackMatch(cleanArtist, description);

                    int rank = (artistMatches ? 4 : 0) + (hasLyrics ? 2 : 0) + 1;
                    if (rank > bestRank)
                    {
                        bestRank = rank;
                        bestSongId = songId;
                    }
                }

                if (string.IsNullOrWhiteSpace(bestSongId))
                    return Array.Empty<string>();

                string lyricsUrl =
                    $"https://www.jiosaavn.com/api.php?__call=lyrics.getLyrics&ctx=web6dot0&api_version=4&_format=json&_marker=0&lyrics_id={Uri.EscapeDataString(bestSongId)}";

                using HttpResponseMessage lyricsResp = await jioSaavnHttp.GetAsync(lyricsUrl);
                if (!lyricsResp.IsSuccessStatusCode)
                    return Array.Empty<string>();

                string lyricsJson = await lyricsResp.Content.ReadAsStringAsync();
                using JsonDocument lyricsDoc = JsonDocument.Parse(lyricsJson);

                if (!lyricsDoc.RootElement.TryGetProperty("lyrics", out var lyrEl) ||
                    lyrEl.ValueKind != JsonValueKind.String)
                {
                    return Array.Empty<string>();
                }

                string rawLyrics = lyrEl.GetString() ?? "";
                if (string.IsNullOrWhiteSpace(rawLyrics))
                    return Array.Empty<string>();

                string withNewlines = Regex.Replace(rawLyrics, @"<br\s*/?>", "\n", RegexOptions.IgnoreCase);
                string decoded = WebUtility.HtmlDecode(withNewlines);
                string stripped = Regex.Replace(decoded, @"<[^>]+>", "");

                string[] lines = stripped
                    .Split('\n', StringSplitOptions.RemoveEmptyEntries)
                    .Select(l => l.Trim())
                    .Where(l => l.Length > 0)
                    .ToArray();

                if (lines.Length == 0)
                    return Array.Empty<string>();

                int nonLatinCount = lines.Count(ContainsIndicOrUrduScript);
                if (nonLatinCount > lines.Length * 0.20)
                    return Array.Empty<string>();

                return lines;
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("[JIOSAAVN] Fetch failed: " + ex.Message);
                return Array.Empty<string>();
            }
        }

        private static async Task<string[]> FetchLyricsOvhPlainAsync(string cleanTitle, string cleanArtist)
        {
            if (string.IsNullOrWhiteSpace(cleanTitle) || string.IsNullOrWhiteSpace(cleanArtist))
                return Array.Empty<string>();

            try
            {
                string ovhUrl =
                    $"https://api.lyrics.ovh/v1/{Uri.EscapeDataString(cleanArtist)}/{Uri.EscapeDataString(cleanTitle)}";
                using HttpResponseMessage ovhResp = await lyricsHttp.GetAsync(ovhUrl);

                if (!ovhResp.IsSuccessStatusCode)
                    return Array.Empty<string>();

                string ovhJson = await ovhResp.Content.ReadAsStringAsync();
                using JsonDocument doc = JsonDocument.Parse(ovhJson);

                if (!doc.RootElement.TryGetProperty("lyrics", out var lyrEl) ||
                    lyrEl.ValueKind != JsonValueKind.String)
                {
                    return Array.Empty<string>();
                }

                string[] lines = lyrEl.GetString()!
                    .Split('\n', StringSplitOptions.RemoveEmptyEntries)
                    .Select(l => l.Trim())
                    .Where(l => l.Length > 0)
                    .ToArray();

                if (lines.Length == 0)
                    return Array.Empty<string>();

                int nonLatinCount = lines.Count(ContainsIndicOrUrduScript);
                if (nonLatinCount > lines.Length * 0.20)
                    return Array.Empty<string>();

                return lines;
            }
            catch
            {
                return Array.Empty<string>();
            }
        }

        private static string SlugifyLyricsMint(string input)
        {
            if (string.IsNullOrWhiteSpace(input))
                return "";

            string s = input.ToLowerInvariant()
                .Replace("'", "")
                .Replace("\u2019", "");
            return Regex.Replace(s, @"[^a-z0-9]+", "-").Trim('-');
        }

        private static string? TryExtractLyricsMintUrlFromDuckDuckGo(string html)
        {
            if (string.IsNullOrWhiteSpace(html))
                return null;

            MatchCollection matches = Regex.Matches(
                html,
                @"href\s*=\s*[""']([^""']+)[""']",
                RegexOptions.IgnoreCase
            );

            foreach (Match m in matches)
            {
                string rawHref = WebUtility.HtmlDecode(m.Groups[1].Value).Trim();
                if (string.IsNullOrEmpty(rawHref))
                    continue;

                string candidateUrl = rawHref;

                // Decode DuckDuckGo uddg= redirect parameter when present
                int uddgIdx = rawHref.IndexOf("uddg=", StringComparison.OrdinalIgnoreCase);
                if (uddgIdx >= 0)
                {
                    string after = rawHref[(uddgIdx + 5)..];
                    int ampIdx = after.IndexOf('&');
                    string encoded = ampIdx >= 0 ? after[..ampIdx] : after;
                    candidateUrl = Uri.UnescapeDataString(encoded);
                }
                else if (candidateUrl.StartsWith("//", StringComparison.Ordinal))
                {
                    candidateUrl = "https:" + candidateUrl;
                }

                if (!Uri.TryCreate(candidateUrl, UriKind.Absolute, out Uri? uri))
                    continue;

                if (!uri.Host.Equals("lyricsmint.com", StringComparison.OrdinalIgnoreCase) &&
                    !uri.Host.Equals("www.lyricsmint.com", StringComparison.OrdinalIgnoreCase))
                {
                    continue;
                }

                string[] segments = uri.AbsolutePath
                    .Split('/', StringSplitOptions.RemoveEmptyEntries);

                // Require lyricsmint.com/<artist-or-movie>/<song-slug> (ignore homepage & taxonomy routes)
                if (segments.Length != 2)
                    continue;

                string firstSeg = segments[0].ToLowerInvariant();
                if (firstSeg is "category" or "tag" or "author" or "page" or "search" or "about" or "contact" or "privacy-policy")
                    continue;

                return $"https://www.lyricsmint.com/{segments[0]}/{segments[1]}";
            }

            return null;
        }

        private static bool IsLyricsMintBoilerplateLine(string line, out bool shouldStopSection)
        {
            shouldStopSection = false;
            if (string.IsNullOrWhiteSpace(line))
                return true;

            string lower = line.ToLowerInvariant().Trim();

            if (lower.StartsWith("related songs", StringComparison.Ordinal) ||
                lower.StartsWith("more songs", StringComparison.Ordinal) ||
                lower.Contains("explore more songs at", StringComparison.Ordinal))
            {
                shouldStopSection = true;
                return true;
            }

            if (lower is "print" or "share" or "copy" or "lyrics" or "advertisement" ||
                lower.StartsWith("print ", StringComparison.Ordinal) ||
                lower.StartsWith("share ", StringComparison.Ordinal) ||
                lower.Contains("select any lyrics text", StringComparison.Ordinal) ||
                lower.StartsWith("lyrics:", StringComparison.Ordinal) ||
                lower.StartsWith("written by:", StringComparison.Ordinal) ||
                lower.StartsWith("music:", StringComparison.Ordinal) ||
                lower.StartsWith("singer:", StringComparison.Ordinal) ||
                lower.StartsWith("singers:", StringComparison.Ordinal) ||
                lower.StartsWith("starring:", StringComparison.Ordinal) ||
                lower.StartsWith("label:", StringComparison.Ordinal) ||
                lower.StartsWith("music label:", StringComparison.Ordinal) ||
                lower.StartsWith("song:", StringComparison.Ordinal) ||
                lower.StartsWith("movie:", StringComparison.Ordinal) ||
                lower.StartsWith("album:", StringComparison.Ordinal) ||
                lower.StartsWith("composer:", StringComparison.Ordinal) ||
                lower.StartsWith("director:", StringComparison.Ordinal) ||
                lower.StartsWith("cast:", StringComparison.Ordinal) ||
                lower.Contains("lyricsmint.com", StringComparison.Ordinal) ||
                lower.StartsWith("http://", StringComparison.Ordinal) ||
                lower.StartsWith("https://", StringComparison.Ordinal) ||
                lower.StartsWith("©", StringComparison.Ordinal))
            {
                return true;
            }

            // Skip long SEO intro/outro prose paragraphs (real lyric lines are concise)
            if (line.Length > 140)
                return true;

            return false;
        }

        private static string[] ParseLyricsMintHtml(string html)
        {
            if (string.IsNullOrWhiteSpace(html))
                return Array.Empty<string>();

            // Strip non-content sections
            string cleaned = Regex.Replace(
                html,
                @"<(script|style|noscript|svg|header|nav|footer|aside|form|button|select)\b[^>]*>[\s\S]*?</\1>",
                " ",
                RegexOptions.IgnoreCase
            );

            // Narrow to <article> or <main> if present
            Match mainMatch = Regex.Match(cleaned, @"<(article|main)\b[^>]*>([\s\S]*?)</\1>", RegexOptions.IgnoreCase);
            string scope = mainMatch.Success ? mainMatch.Groups[2].Value : cleaned;

            static string[] ExtractLinesFromChunks(IEnumerable<string> rawHtmlChunks)
            {
                var result = new List<string>();
                foreach (string chunk in rawHtmlChunks)
                {
                    string withBreaks = Regex.Replace(chunk, @"<br\s*/?>", "\n", RegexOptions.IgnoreCase);
                    withBreaks = Regex.Replace(withBreaks, @"</p\s*>", "\n", RegexOptions.IgnoreCase);
                    string stripped = Regex.Replace(withBreaks, @"<[^>]+>", "");
                    string decoded = WebUtility.HtmlDecode(stripped);

                    bool stopAll = false;
                    foreach (string rawLine in decoded.Split('\n'))
                    {
                        string line = Regex.Replace(rawLine, @"\s+", " ").Trim();
                        if (string.IsNullOrWhiteSpace(line))
                            continue;

                        if (ContainsIndicOrUrduScript(line))
                        {
                            // Stop before the Hindi Devanagari duplicate section once Romanized lyrics were collected
                            if (result.Count >= 4)
                            {
                                stopAll = true;
                                break;
                            }
                            continue;
                        }

                        if (IsLyricsMintBoilerplateLine(line, out bool stopSection))
                        {
                            if (stopSection && result.Count >= 4)
                            {
                                stopAll = true;
                                break;
                            }
                            continue;
                        }

                        result.Add(line);
                    }

                    if (stopAll)
                        break;
                }

                return result.Count >= 4 ? result.ToArray() : Array.Empty<string>();
            }

            // Primary: extract from <p> paragraphs (LyricsMINT wraps each stanza in <p> with <br> line breaks)
            MatchCollection pMatches = Regex.Matches(scope, @"<p\b[^>]*>([\s\S]*?)</p>", RegexOptions.IgnoreCase);
            if (pMatches.Count > 0)
            {
                // Prefer paragraphs containing <br> (stanzas) first; if too few, use all paragraphs in scope
                var brParagraphs = pMatches
                    .Cast<Match>()
                    .Select(m => m.Groups[1].Value)
                    .Where(v => v.Contains("<br", StringComparison.OrdinalIgnoreCase))
                    .ToList();

                if (brParagraphs.Count > 0)
                {
                    string[] fromBr = ExtractLinesFromChunks(brParagraphs);
                    if (fromBr.Length >= 4)
                        return fromBr;
                }

                string[] fromAllP = ExtractLinesFromChunks(pMatches.Cast<Match>().Select(m => m.Groups[1].Value));
                if (fromAllP.Length >= 4)
                    return fromAllP;
            }

            // Fallback: convert <br> and </p> across the cleaned scope
            return ExtractLinesFromChunks(new[] { scope });
        }

        private static async Task<string[]> FetchLyricsMintLyricsAsync(string cleanTitle, string cleanArtist)
        {
            if (string.IsNullOrWhiteSpace(cleanTitle))
                return Array.Empty<string>();

            try
            {
                // 1. Direct slug URL when artist is available: https://www.lyricsmint.com/{artist}/{title}
                if (!string.IsNullOrWhiteSpace(cleanArtist))
                {
                    string artistSlug = SlugifyLyricsMint(cleanArtist);
                    string titleSlug = SlugifyLyricsMint(cleanTitle);
                    if (!string.IsNullOrEmpty(artistSlug) && !string.IsNullOrEmpty(titleSlug))
                    {
                        string directUrl = $"https://www.lyricsmint.com/{artistSlug}/{titleSlug}";
                        using HttpResponseMessage directResp = await lyricsMintHttp.GetAsync(directUrl);
                        if (directResp.StatusCode == HttpStatusCode.OK)
                        {
                            string html = await directResp.Content.ReadAsStringAsync();
                            string[] parsed = ParseLyricsMintHtml(html);
                            if (parsed.Length >= 4)
                            {
                                System.Diagnostics.Debug.WriteLine($"[LYRICSMINT] Direct hit ({parsed.Length} lines): {directUrl}");
                                return parsed;
                            }
                        }
                    }
                }

                // 2. DuckDuckGo HTML search fallback
                string searchTerms = string.IsNullOrWhiteSpace(cleanArtist)
                    ? $"site:lyricsmint.com {cleanTitle} lyrics"
                    : $"site:lyricsmint.com {cleanTitle} {cleanArtist} lyrics";
                string ddgUrl = $"https://html.duckduckgo.com/html/?q={Uri.EscapeDataString(searchTerms)}";

                using HttpResponseMessage ddgResp = await lyricsMintHttp.GetAsync(ddgUrl);
                if (!ddgResp.IsSuccessStatusCode)
                    return Array.Empty<string>();

                string ddgHtml = await ddgResp.Content.ReadAsStringAsync();
                string? songUrl = TryExtractLyricsMintUrlFromDuckDuckGo(ddgHtml);
                if (string.IsNullOrWhiteSpace(songUrl))
                    return Array.Empty<string>();

                using HttpResponseMessage pageResp = await lyricsMintHttp.GetAsync(songUrl);
                if (pageResp.StatusCode != HttpStatusCode.OK)
                    return Array.Empty<string>();

                string pageHtml = await pageResp.Content.ReadAsStringAsync();
                string[] lines = ParseLyricsMintHtml(pageHtml);
                if (lines.Length >= 4)
                {
                    System.Diagnostics.Debug.WriteLine($"[LYRICSMINT] DDG hit ({lines.Length} lines): {songUrl}");
                    return lines;
                }

                return Array.Empty<string>();
            }
            catch (Exception ex)
            {
                System.Diagnostics.Debug.WriteLine("[LYRICSMINT] Fetch failed: " + ex.Message);
                return Array.Empty<string>();
            }
        }

        private static string NormalizeForPhoneticMatch(string s)
        {
            if (string.IsNullOrWhiteSpace(s))
                return "";

            string n = s.ToLowerInvariant();
            n = Regex.Replace(n, @"[^a-z0-9\s]+", " ");

            // Apply doubled-vowel & Hinglish phonetic equivalences before collapsing repeated chars
            n = n.Replace("ee", "i")
                 .Replace("oo", "u")
                 .Replace("ei", "e")
                 .Replace("ai", "e")
                 .Replace("au", "o")
                 .Replace("ph", "f")
                 .Replace("kh", "k")
                 .Replace("gh", "g")
                 .Replace("bh", "b")
                 .Replace("dh", "d")
                 .Replace("th", "t")
                 .Replace("sh", "s")
                 .Replace('v', 'w')
                 .Replace('z', 'j')
                 .Replace('q', 'k');

            // Collapse repeated letters (aa->a, tt->t, etc.) and normalize whitespace
            n = Regex.Replace(n, @"([a-z])\1+", "$1");
            n = Regex.Replace(n, @"\s+", " ").Trim();
            return n;
        }

        private static double TokenJaccard(string normA, string normB)
        {
            if (string.IsNullOrEmpty(normA) || string.IsNullOrEmpty(normB))
                return 0.0;

            var setA = new HashSet<string>(normA.Split(' ', StringSplitOptions.RemoveEmptyEntries));
            var setB = new HashSet<string>(normB.Split(' ', StringSplitOptions.RemoveEmptyEntries));
            if (setA.Count == 0 || setB.Count == 0)
                return 0.0;

            int intersect = 0;
            foreach (string token in setA)
            {
                if (setB.Contains(token))
                    intersect++;
            }

            int union = setA.Count + setB.Count - intersect;
            return union > 0 ? (double)intersect / union : 0.0;
        }

        private static double NormalizedLevenshtein(string a, string b)
        {
            if (string.IsNullOrEmpty(a) && string.IsNullOrEmpty(b))
                return 1.0;
            if (string.IsNullOrEmpty(a) || string.IsNullOrEmpty(b))
                return 0.0;

            int n = a.Length;
            int m = b.Length;
            int[] prev = new int[m + 1];
            int[] curr = new int[m + 1];

            for (int j = 0; j <= m; j++)
                prev[j] = j;

            for (int i = 1; i <= n; i++)
            {
                curr[0] = i;
                char ca = a[i - 1];
                for (int j = 1; j <= m; j++)
                {
                    int cost = ca == b[j - 1] ? 0 : 1;
                    int del = prev[j] + 1;
                    int ins = curr[j - 1] + 1;
                    int sub = prev[j - 1] + cost;
                    curr[j] = Math.Min(Math.Min(del, ins), sub);
                }
                (prev, curr) = (curr, prev);
            }

            int maxLen = Math.Max(n, m);
            return maxLen > 0 ? 1.0 - ((double)prev[m] / maxLen) : 1.0;
        }

        private static double ComputePhoneticSimilarity(string normA, string normB)
        {
            if (string.IsNullOrEmpty(normA) || string.IsNullOrEmpty(normB))
                return 0.0;
            if (normA == normB)
                return 1.0;

            return (0.6 * TokenJaccard(normA, normB)) + (0.4 * NormalizedLevenshtein(normA, normB));
        }

        private static LyricLine[] TransferTimestampsToPlainLyrics(LyricLine[] timedBridge, string[] cleanPlainLines)
        {
            if (timedBridge.Length == 0 || cleanPlainLines.Length == 0)
                return timedBridge;

            string[] normalizedPlain = cleanPlainLines.Select(NormalizeForPhoneticMatch).ToArray();
            var swapped = new LyricLine[timedBridge.Length];

            int plainPtr = 0;
            int matchedCount = 0;

            for (int i = 0; i < timedBridge.Length; i++)
            {
                LyricLine bridgeLine = timedBridge[i];
                string normBridge = NormalizeForPhoneticMatch(bridgeLine.Text);

                if (string.IsNullOrWhiteSpace(normBridge))
                {
                    swapped[i] = new LyricLine { Time = bridgeLine.Time, Text = bridgeLine.Text };
                    continue;
                }

                int bestIdx = -1;
                double bestScore = 0.0;
                bool matchedInWindow = false;

                // 1. Forward local window search (plainPtr .. plainPtr + 6)
                int winEnd = Math.Min(cleanPlainLines.Length - 1, plainPtr + 6);
                for (int j = plainPtr; j <= winEnd; j++)
                {
                    double score = ComputePhoneticSimilarity(normBridge, normalizedPlain[j]);
                    if (score > bestScore)
                    {
                        bestScore = score;
                        bestIdx = j;
                        matchedInWindow = true;
                    }
                }

                // 2. Fallback full scan for repeated choruses / structural rearrangements
                if (bestScore < 0.55)
                {
                    for (int j = 0; j < cleanPlainLines.Length; j++)
                    {
                        double score = ComputePhoneticSimilarity(normBridge, normalizedPlain[j]);
                        if (score > bestScore)
                        {
                            bestScore = score;
                            bestIdx = j;
                            matchedInWindow = j >= plainPtr && j <= winEnd;
                        }
                    }
                }

                if (bestIdx >= 0 && bestScore >= 0.55)
                {
                    swapped[i] = new LyricLine
                    {
                        Time = bridgeLine.Time,
                        Text = cleanPlainLines[bestIdx]
                    };
                    if (matchedInWindow)
                        plainPtr = bestIdx + 1;
                    matchedCount++;
                }
                else
                {
                    swapped[i] = new LyricLine
                    {
                        Time = bridgeLine.Time,
                        Text = bridgeLine.Text
                    };
                }
            }

            int requiredMatches = Math.Max(2, (int)Math.Ceiling(timedBridge.Length * 0.40));
            if (matchedCount >= requiredMatches)
            {
                System.Diagnostics.Debug.WriteLine(
                    $"[LYRICS TRANSFER] Committed {matchedCount}/{timedBridge.Length} matched lines"
                );
                return swapped;
            }

            System.Diagnostics.Debug.WriteLine(
                $"[LYRICS TRANSFER] Rejected ({matchedCount}/{timedBridge.Length} < {requiredMatches}); keeping transliterated bridge"
            );
            return timedBridge;
        }

        private void RequestLyricsForTrack(string sourceId, string title, string artist, double durationSeconds)
        {
            if (string.IsNullOrWhiteSpace(title) ||
                title.Equals("Chrome", StringComparison.OrdinalIgnoreCase) ||
                title.Equals("No media playing", StringComparison.OrdinalIgnoreCase))
            {
                return;
            }

            string key = $"{title.Trim()}|{artist.Trim()}";

            if (lyricsCache.TryGetValue(key, out LyricLine[]? cached))
            {
                _activeLyricsSourceId = sourceId;
                _activeLyricsKey = key;
                _activeLyricsLines = cached;

                if (lastSentLyricsKey != key)
                {
                    lastSentLyricsKey = key;
                    SendToWebView(new
                    {
                        action = "setLyrics",
                        sourceId,
                        status = cached.Length > 0 ? "ok" : "empty",
                        lines = cached
                    });
                }

                UpdateLiveLyricSyncState();
                return;
            }

            if (!lyricsInFlight.Add(key))
                return;

            lastSentLyricsKey = key;
            _activeLyricsSourceId = sourceId;
            _activeLyricsKey = key;
            _activeLyricsLines = Array.Empty<LyricLine>();
            UpdateLiveLyricSyncState();

            SendToWebView(new
            {
                action = "setLyrics",
                sourceId,
                status = "loading",
                lines = Array.Empty<object>()
            });

            _ = Task.Run(async () =>
            {
                LyricLine[] result = Array.Empty<LyricLine>();
                LyricLine[] urduFallback = Array.Empty<LyricLine>();
                bool alreadyProcessedText = false;
                bool fetchFailed = false;

                try
                {
                    string cleanTitle = CleanTrackTitle(title);
                    string cleanArtist = CleanArtistName(artist);
                    bool isBrowserSource =
                        sourceId == ChromeExtensionSourceId ||
                        sourceId.Contains("chrome", StringComparison.OrdinalIgnoreCase) ||
                        sourceId.Contains("edge", StringComparison.OrdinalIgnoreCase) ||
                        sourceId.Contains("firefox", StringComparison.OrdinalIgnoreCase);

                    // Normalize en-dash / em-dash to standard hyphen so YouTube titles split cleanly
                    string normalizedTitle = cleanTitle.Replace('–', '-').Replace('—', '-');
                    if (isBrowserSource && string.IsNullOrWhiteSpace(cleanArtist) && normalizedTitle.Contains(" - "))
                    {
                        var parts = normalizedTitle.Split(" - ", 2, StringSplitOptions.TrimEntries);
                        if (parts.Length == 2)
                        {
                            cleanArtist = parts[0];
                            cleanTitle = parts[1];
                        }
                    }

                    System.Diagnostics.Debug.WriteLine(
                        $"[LYRICS] source={sourceId} | rawTitle='{title}' | rawArtist='{artist}' | cleanTitle='{cleanTitle}' | cleanArtist='{cleanArtist}' | dur={durationSeconds:F1}"
                    );

                    string trackEnc = Uri.EscapeDataString(cleanTitle);
                    string artistEnc = Uri.EscapeDataString(cleanArtist);

                    // 1. Exact match on LRCLIB (hold Urdu as fallback so Step 2 can look for Romanized/Devanagari)
                    string url = $"https://lrclib.net/api/get?track_name={trackEnc}&artist_name={artistEnc}";
                    if (durationSeconds > 0)
                        url += $"&duration={Math.Round(durationSeconds)}";

                    HttpResponseMessage resp = await lyricsHttp.GetAsync(url);
                    if (resp.IsSuccessStatusCode)
                    {
                        string json = await resp.Content.ReadAsStringAsync();
                        using JsonDocument doc = JsonDocument.Parse(json);
                        var el = doc.RootElement;

                        double durDiff = durationSeconds > 0 &&
                                         el.TryGetProperty("duration", out var d) &&
                                         d.ValueKind == JsonValueKind.Number
                            ? Math.Abs(d.GetDouble() - durationSeconds)
                            : 0;

                        if (durDiff <= 5.0)
                        {
                            result = ExtractLyricsFromJson(el);
                        }

                        if (result.Length > 0 && GetScriptPriority(result) == 1)
                        {
                            urduFallback = result;
                            result = Array.Empty<LyricLine>();
                        }
                    }

                    // 2. Search LRCLIB — filter by title/artist/duration and prefer Latin > Devanagari > Urdu
                    if (result.Length == 0)
                    {
                        string searchQuery = string.IsNullOrWhiteSpace(cleanArtist)
                            ? cleanTitle
                            : $"{cleanTitle} {cleanArtist}";
                        string searchUrl =
                            $"https://lrclib.net/api/search?q={Uri.EscapeDataString(searchQuery.Trim())}";
                        System.Diagnostics.Debug.WriteLine($"[LYRICS SEARCH] {searchUrl}");
                        HttpResponseMessage searchResp = await lyricsHttp.GetAsync(searchUrl);

                        if (searchResp.IsSuccessStatusCode)
                        {
                            string searchJson = await searchResp.Content.ReadAsStringAsync();
                            using JsonDocument doc = JsonDocument.Parse(searchJson);

                            if (doc.RootElement.ValueKind == JsonValueKind.Array &&
                                doc.RootElement.GetArrayLength() > 0)
                            {
                                var best = doc.RootElement.EnumerateArray()
                                    .Select(el =>
                                    {
                                        string candTitle = el.TryGetProperty("trackName", out var tn) && tn.ValueKind == JsonValueKind.String
                                            ? tn.GetString() ?? ""
                                            : "";
                                        string candArtist = el.TryGetProperty("artistName", out var an) && an.ValueKind == JsonValueKind.String
                                            ? an.GetString() ?? ""
                                            : "";

                                        var lines = ExtractLyricsFromJson(el);
                                        bool hasSynced = el.TryGetProperty("syncedLyrics", out var s) &&
                                                         s.ValueKind == JsonValueKind.String &&
                                                         !string.IsNullOrWhiteSpace(s.GetString());
                                        double durDiff = durationSeconds > 0 &&
                                                         el.TryGetProperty("duration", out var d) &&
                                                         d.ValueKind == JsonValueKind.Number
                                            ? Math.Abs(d.GetDouble() - durationSeconds)
                                            : double.MaxValue;

                                        bool titleMatches = IsTrackMatch(cleanTitle, candTitle);
                                        bool artistMatches = string.IsNullOrWhiteSpace(cleanArtist) || IsTrackMatch(cleanArtist, candArtist);
                                        int scriptPriority = GetScriptPriority(lines);

                                        return new { lines, hasSynced, durDiff, titleMatches, artistMatches, scriptPriority };
                                    })
                                    .Where(x => x.lines.Length > 0 && x.titleMatches && (isBrowserSource || x.artistMatches))
                                    // Allow a wider duration gap for YouTube music videos (intros/outros)
                                    .Where(x => durationSeconds <= 0 || isBrowserSource || x.durDiff <= 5.0)
                                    // Prefer artist match, then synced, then script (Latin > Indic > Urdu), then closest duration
                                    .OrderByDescending(x => x.artistMatches)
                                    .ThenByDescending(x => x.hasSynced)
                                    .ThenByDescending(x => x.scriptPriority)
                                    .ThenBy(x => x.durDiff)
                                    .FirstOrDefault();

                                if (best != null)
                                {
                                    result = best.lines;
                                    System.Diagnostics.Debug.WriteLine($"[LYRICS RESULT] count={result.Length} for '{cleanTitle}' / '{cleanArtist}'");
                                }
                            }
                        }
                    }

                    // 2b. Word-by-word upgrade: if LRCLIB didn't provide Enhanced LRC word tags,
                    // try LyricsPlus v2 mirrors (apple, lyricsplus, musixmatch-word, musixmatch).
                    bool hasEnhancedWordSync = result.Any(l => l.Words != null && l.Words.Length > 0);
                    if (!hasEnhancedWordSync && !string.IsNullOrWhiteSpace(cleanTitle))
                    {
                        LyricLine[] wordSynced = await FetchWordSyncedLyricsAsync(
                            cleanTitle,
                            cleanArtist,
                            durationSeconds
                        );
                        if (wordSynced.Length >= 3)
                        {
                            result = wordSynced;
                            alreadyProcessedText = true;
                            hasEnhancedWordSync = true;
                        }
                    }

                    // Helper: keep synced timestamps, but prefer written text from JioSaavn -> LyricsMINT -> lyrics.ovh
                    async Task<LyricLine[]> ApplyPreferredWrittenLyricsAsync(LyricLine[] timedSource)
                    {
                        var timedBridge = timedSource
                            .Select(l => new LyricLine
                            {
                                Time = l.Time,
                                Text = ContainsIndicOrUrduScript(l.Text) ? TransliterateToEnglish(l.Text) : l.Text,
                                Words = l.Words
                            })
                            .ToArray();

                        string[] cleanPlainLines = await FetchJioSaavnLyricsAsync(cleanTitle, cleanArtist);
                        if (cleanPlainLines.Length == 0)
                        {
                            cleanPlainLines = await FetchLyricsMintLyricsAsync(cleanTitle, cleanArtist);
                        }
                        if (cleanPlainLines.Length == 0 && !string.IsNullOrWhiteSpace(cleanArtist))
                        {
                            cleanPlainLines = await FetchLyricsOvhPlainAsync(cleanTitle, cleanArtist);
                        }

                        if (cleanPlainLines.Length > 0)
                        {
                            return TransferTimestampsToPlainLyrics(timedBridge, cleanPlainLines);
                        }

                        return timedBridge;
                    }

                    // 3. Priority resolution:
                    //    (a) Word-synced (Enhanced LRC or LyricsPlus) -> keep word-by-word timings intact
                    //    (b) Line-synced LRCLIB / urduFallback -> keep timestamps, prefer JioSaavn -> LyricsMINT -> lyrics.ovh text
                    //    (c) Plain fallback (Whisper live sync) -> JioSaavn -> LyricsMINT -> LRCLIB plain (Latin) -> lyrics.ovh
                    bool hasSyncedResult = result.Length > 0 && result[0].Time >= 0;
                    bool hasUrduSynced = urduFallback.Length > 0 && urduFallback[0].Time >= 0;

                    if (hasEnhancedWordSync)
                    {
                        // Word timings already aligned and transliterated if Indic/Urdu
                        alreadyProcessedText = true;
                    }
                    else if (hasSyncedResult)
                    {
                        result = await ApplyPreferredWrittenLyricsAsync(result);
                        alreadyProcessedText = true;
                    }
                    else if (hasUrduSynced)
                    {
                        result = await ApplyPreferredWrittenLyricsAsync(urduFallback);
                        alreadyProcessedText = true;
                    }
                    else
                    {
                        // No synced lyrics anywhere: JioSaavn -> LyricsMINT -> LRCLIB plain (Latin) -> lyrics.ovh
                        string[] jioPlain = await FetchJioSaavnLyricsAsync(cleanTitle, cleanArtist);
                        if (jioPlain.Length > 0)
                        {
                            result = jioPlain
                                .Select(l => new LyricLine { Time = -1, Text = l })
                                .ToArray();
                            alreadyProcessedText = true;
                        }
                        else
                        {
                            string[] mintPlain = await FetchLyricsMintLyricsAsync(cleanTitle, cleanArtist);
                            if (mintPlain.Length > 0)
                            {
                                result = mintPlain
                                    .Select(l => new LyricLine { Time = -1, Text = l })
                                    .ToArray();
                                alreadyProcessedText = true;
                            }
                            else
                            {
                                LyricLine[] nonLatinLrcPlain = Array.Empty<LyricLine>();
                                if (result.Length > 0 && GetScriptPriority(result) < 3)
                                {
                                    nonLatinLrcPlain = result;
                                    result = Array.Empty<LyricLine>();
                                }

                                if (result.Length == 0 && !string.IsNullOrWhiteSpace(cleanArtist))
                                {
                                    string[] ovhPlain = await FetchLyricsOvhPlainAsync(cleanTitle, cleanArtist);
                                    if (ovhPlain.Length > 0)
                                    {
                                        result = ovhPlain
                                            .Select(l => new LyricLine { Time = -1, Text = l })
                                            .ToArray();
                                        alreadyProcessedText = true;
                                    }
                                }

                                if (result.Length == 0 && nonLatinLrcPlain.Length > 0)
                                {
                                    result = nonLatinLrcPlain;
                                }
                                else if (result.Length == 0 && urduFallback.Length > 0)
                                {
                                    result = urduFallback;
                                }
                            }
                        }
                    }

                    System.Diagnostics.Debug.WriteLine(
                        $"[LYRICS FINAL] count={result.Length} | wordSynced={result.Any(l => l.Words != null && l.Words.Length > 0)} | title='{cleanTitle}'"
                    );
                }
                catch (Exception ex)
                {
                    fetchFailed = true;
                    System.Diagnostics.Debug.WriteLine("Lyrics fetch error: " + ex.Message);
                }

                Dispatcher.Invoke(() =>
                {
                    lyricsInFlight.Remove(key);
                    if (!alreadyProcessedText)
                    {
                        foreach (var line in result)
                        {
                            line.Text = TransliterateToEnglish(line.Text);
                        }
                    }

                    if (!fetchFailed)
                    {
                        lyricsCache[key] = result;
                    }

                    if (lastSentLyricsKey == key)
                    {
                        _activeLyricsSourceId = sourceId;
                        _activeLyricsKey = key;
                        _activeLyricsLines = result;

                        SendToWebView(new
                        {
                            action = "setLyrics",
                            sourceId,
                            status = result.Length > 0 ? "ok" : "empty",
                            lines = result
                        });

                        UpdateLiveLyricSyncState();
                    }
                });
            });
        }

        // ==========================================
        // CLEANUP
        // ==========================================

        private void MainWindow_Closed(
            object? sender,
            EventArgs e
        )
        {
            hoverTimer.Stop();
            mediaRefreshTimer.Stop();
            collapseRegionTimer.Stop();
            systemStatsTimer.Stop();
            audioMeterTimer.Stop();
            _liveLyricSync.Dispose();
            _toastSuppressor?.Dispose();
            _toastSuppressor = null;
            _notificationListener?.Dispose();
            _notificationListener = null;
            ReleaseAudioMeter();
            DisposeNativeBackdrop();
            extensionCts?.Cancel();
            try { extensionListener?.Stop(); extensionListener?.Close(); } catch { }

            if (_trayIcon != null)
            {
                _trayIcon.Visible = false;
                _trayIcon.Dispose();
                _trayIcon = null;
            }
        }
    }
}