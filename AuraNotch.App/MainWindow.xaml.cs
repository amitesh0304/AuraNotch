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

namespace AuraNotch.App
{
    public partial class MainWindow : Window
    {
        private const string AppVersion = "1.0.2"; // Bump this with each release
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
        private long lastBytesReceived;
        private long lastBytesSent;
        private DateTimeOffset lastNetworkSampleTime;

        private GlobalSystemMediaTransportControlsSessionManager? mediaManager;

        private readonly Dictionary<string, MediaCache> mediaCache = new();

        private bool isExpanded = false;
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

        private readonly Dictionary<string, LyricLine[]> lyricsCache = new(StringComparer.OrdinalIgnoreCase);
        private readonly HashSet<string> lyricsInFlight = new(StringComparer.OrdinalIgnoreCase);
        private string? lastSentLyricsKey;

        private sealed class LyricLine
        {
            public double Time { get; set; }
            public string Text { get; set; } = "";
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
        private static extern bool DeleteObject(IntPtr hObject);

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
            Closed += MainWindow_Closed;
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
                Hide();
                if (_pauseMenuItem != null) _pauseMenuItem.Text = "Resume AuraNotch";
                if (_trayIcon != null) _trayIcon.Text = "AuraNotch (Paused)";
            }
            else
            {
                Show();
                if (_pauseMenuItem != null) _pauseMenuItem.Text = "Pause AuraNotch";
                if (_trayIcon != null) _trayIcon.Text = "AuraNotch";
            }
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
            _ = CheckForUpdatesAsync();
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
                                RequestLyricsForTrack(ChromeExtensionSourceId, title, artist, duration);

                                if (extFallbackLines != null && extFallbackLines.Length > 0)
                                {
                                    string lKey = $"{title.Trim()}|{artist.Trim()}";
                                    if (!lyricsCache.TryGetValue(lKey, out var cached) || cached.Length == 0)
                                    {
                                        lyricsCache[lKey] = extFallbackLines;
                                        lastSentLyricsKey = lKey;
                                        SendToWebView(new
                                        {
                                            action = "setLyrics",
                                            sourceId = ChromeExtensionSourceId,
                                            status = "ok",
                                            lines = extFallbackLines
                                        });
                                    }
                                }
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
                        SendToWebView(new
                        {
                            action = "selectSource",
                            sourceId = selectedSourceId
                        });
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

                bool isPlaying = cache.IsPlaying.Value;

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
                        RequestLyricsForTrack(appId, title, artist, durationSeconds);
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
                            if (isPinned && !isExpanded)
                            {
                                isExpanded = true;
                                SetClickThrough(false);
                                HitShield.Visibility = Visibility.Visible;
                                SendToWebView(new { action = "expand" });
                            }
                        }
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

                    bool isPlaying = cache.IsPlaying.Value;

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

            SendToWebView(new
            {
                action = "setScale",
                barScale = _barScale,
                notchScale = _notchScale
            });
        }

        private void HoverTimer_Tick(
            object? sender,
            EventArgs e
        )
        {
            if (!isWebViewReady || isInteractionLocked || _isPaused)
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
                        SendToWebView(new { action = "collapse" });
                    }
                    Hide();
                    return;
                }
                else if (!fullscreen && _isHiddenForFullscreen)
                {
                    _isHiddenForFullscreen = false;
                    Show();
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

            int windowCenterX = (rect.Left + rect.Right) / 2;
            int relX = cursor.X - windowCenterX;
            int relY = cursor.Y - rect.Top;

            bool shouldBeOpen = isExpanded
            ? (
                Math.Abs(relX) <= 285 * _notchScale * scaleX &&
                relY >= 0 &&
                relY <= 174 * _notchScale * scaleY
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
                SetClickThrough(false);
                HitShield.Visibility = Visibility.Visible;

                SendToWebView(new
                {
                    action = "expand"
                });
            }
            else if (!shouldBeOpen && isExpanded && !isPinned)
            {
                isExpanded = false;
                HitShield.Visibility = Visibility.Collapsed;
                SetClickThrough(true);

                SendToWebView(new
                {
                    action = "collapse"
                });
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

        private static LyricLine[] ParseLrc(string lrc)
        {
            var lines = new List<LyricLine>();

            foreach (string rawLine in lrc.Split('\n'))
            {
                Match m = LrcLineRegex.Match(rawLine);
                if (!m.Success)
                    continue;

                int minutes = int.Parse(m.Groups[1].Value);
                int seconds = int.Parse(m.Groups[2].Value);
                double fraction = 0;

                if (m.Groups[3].Success)
                {
                    string ms = m.Groups[3].Value.PadRight(3, '0')[..3];
                    fraction = int.Parse(ms) / 1000.0;
                }

                string text = m.Groups[4].Value.Trim();
                if (string.IsNullOrEmpty(text))
                    continue;

                lines.Add(new LyricLine
                {
                    Time = minutes * 60 + seconds + fraction,
                    Text = text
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

            // Pre-pass for common nukta consonants & your kh/khoo/za preferences
            input = input
                .Replace("ख़ू", "khoo").Replace("\u0959ू", "khoo")
                .Replace("खु", "khoo").Replace("ख़ु", "khoo").Replace("\u0959ु", "khoo")
                .Replace("ज़ा", "za").Replace("\u095Bा", "za")
                .Replace("ज़", "z").Replace("\u095B", "z")
                .Replace("फ़", "f").Replace("\u095E", "f")
                .Replace("क़", "q").Replace("\u0958", "q")
                .Replace("ख़", "kh").Replace("\u0959", "kh")
                .Replace("ग़", "gh").Replace("\u095A", "gh")
                .Replace("ड़", "d").Replace("\u095C", "d")
                .Replace("ढ़", "dh").Replace("\u095D", "dh");

            var vowels = new Dictionary<char, string>
            {
                ['अ'] = "a",
                ['आ'] = "a",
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
                ['\u095E'] = "f"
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
                    sb.Append(cons);

                    int nextIdx = i + 1;
                    if (nextIdx < input.Length && input[nextIdx] == nukta)
                        nextIdx++;

                    char next = nextIdx < input.Length ? input[nextIdx] : '\0';

                    if (matras.TryGetValue(next, out var m))
                    {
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

            // Common English spelling conventions
            result = Regex.Replace(
                result,
                @"\bham\b",
                "hum",
                RegexOptions.IgnoreCase
            );

            result = Regex.Replace(
                result,
                @"\bish(a?[kq])\b",
                "ishq",
                RegexOptions.IgnoreCase
            );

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
                return;
            }

            if (!lyricsInFlight.Add(key))
                return;

            lastSentLyricsKey = key;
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

                    // 3. Final fallback: plain lyrics from lyrics.ovh (no timing to drift)
                    if (result.Length == 0 && !string.IsNullOrWhiteSpace(cleanArtist))
                    {
                        string ovhUrl =
                            $"https://api.lyrics.ovh/v1/{Uri.EscapeDataString(cleanArtist)}/{Uri.EscapeDataString(cleanTitle)}";
                        HttpResponseMessage ovhResp = await lyricsHttp.GetAsync(ovhUrl);

                        if (ovhResp.IsSuccessStatusCode)
                        {
                            string ovhJson = await ovhResp.Content.ReadAsStringAsync();
                            using JsonDocument doc = JsonDocument.Parse(ovhJson);

                            if (doc.RootElement.TryGetProperty("lyrics", out var lyrEl) &&
                                lyrEl.ValueKind == JsonValueKind.String)
                            {
                                result = lyrEl.GetString()!
                                    .Split('\n', StringSplitOptions.RemoveEmptyEntries)
                                    .Select(l => new LyricLine { Time = -1, Text = l.Trim() })
                                    .Where(l => l.Text.Length > 0)
                                    .ToArray();
                            }
                        }
                    }

                    // Restore Urdu fallback if nothing better was found (or if Urdu is synced and fallback is plain)
                    if (urduFallback.Length > 0 &&
                        (result.Length == 0 || (urduFallback[0].Time >= 0 && result[0].Time < 0)))
                    {
                        result = urduFallback;
                    }
                }
                catch (Exception ex)
                {
                    fetchFailed = true;
                    System.Diagnostics.Debug.WriteLine("Lyrics fetch error: " + ex.Message);
                }

                Dispatcher.Invoke(() =>
                {
                    lyricsInFlight.Remove(key);
                    foreach (var line in result)
                    {
                        line.Text = TransliterateToEnglish(line.Text);
                    }

                    if (!fetchFailed)
                    {
                        lyricsCache[key] = result;
                    }

                    if (lastSentLyricsKey == key)
                    {
                        SendToWebView(new
                        {
                            action = "setLyrics",
                            sourceId,
                            status = result.Length > 0 ? "ok" : "empty",
                            lines = result
                        });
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