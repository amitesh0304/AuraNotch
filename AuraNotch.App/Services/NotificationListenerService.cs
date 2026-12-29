using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;
using System.Xml.Linq;
using Windows.Foundation;
using Windows.Storage.Streams;
using Windows.UI.Notifications;
using Windows.UI.Notifications.Management;

namespace AuraNotch.App.Services
{
    internal sealed record NotificationPayload(
        uint Id,
        string AppId,
        string AppName,
        string? AppLogoDataUri,
        string Title,
        string Content);

    internal sealed class NotificationListenerService : IDisposable
    {
        private readonly HashSet<uint> _seenIds = new();
        private readonly HashSet<long> _seenDbIds = new();
        private readonly Dictionary<string, string?> _logoCache = new(StringComparer.OrdinalIgnoreCase);
        private readonly SemaphoreSlim _pollLock = new(1, 1);

        private UserNotificationListener? _listener;
        private Timer? _fallbackPollTimer;
        private FileSystemWatcher? _wpnWatcher;
        private Timer? _wpnDebounceTimer;
        private string? _wpnDir;
        private string? _wpnDbPath;
        private string? _wpnWalPath;
        private string? _wpnShmPath;
        private string? _snapshotDir;
        private bool _usingWpnFallback;
        private bool _wpnSeeded;

        private bool _eventFiredRecently;
        private bool _started;
        private bool _disposed;

        public event Action<NotificationPayload>? NotificationReceived;

        public Task StartAsync()
        {
            if (_disposed || _started)
                return Task.CompletedTask;

            _started = true;

            // AuraNotch is built with <WindowsPackageType>None</WindowsPackageType> (unpackaged Win32).
            // UserNotificationListener.RequestAccessAsync() requires package identity and can hang or
            // return Denied, so use the direct wpndatabase.db reader (+ WAL) via built-in winsqlite3.dll.
            StartWpnDatabaseWatcher();
            return Task.CompletedTask;
        }

        // ============================================================
        // ENGINE 1: WinRT UserNotificationListener (packaged / MSIX)
        // ============================================================

        private async Task SeedExistingNotificationsAsync()
        {
            if (_listener == null)
                return;

            try
            {
                IReadOnlyList<UserNotification> existing =
                    await _listener.GetNotificationsAsync(NotificationKinds.Toast);

                foreach (UserNotification item in existing)
                {
                    _seenIds.Add(item.Id);
                }
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] Seed error: " + ex.Message);
            }
        }

        private void OnNotificationChanged(
            UserNotificationListener sender,
            UserNotificationChangedEventArgs args)
        {
            if (_disposed)
                return;

            _eventFiredRecently = true;

            if (args.ChangeKind == UserNotificationChangedKind.Added)
            {
                _ = CheckForNewWinRtNotificationsAsync();
            }
        }

        private Task PollWinRtFallbackAsync()
        {
            if (_disposed || _listener == null)
                return Task.CompletedTask;

            if (_eventFiredRecently)
            {
                _eventFiredRecently = false;
                return Task.CompletedTask;
            }

            return CheckForNewWinRtNotificationsAsync();
        }

        private async Task CheckForNewWinRtNotificationsAsync()
        {
            if (_disposed || _listener == null)
                return;

            if (!await _pollLock.WaitAsync(0))
                return;

            try
            {
                IReadOnlyList<UserNotification> notifications =
                    await _listener.GetNotificationsAsync(NotificationKinds.Toast);

                var currentIds = new HashSet<uint>(notifications.Count);
                var newItems = new List<UserNotification>();

                foreach (UserNotification item in notifications)
                {
                    currentIds.Add(item.Id);
                    if (_seenIds.Add(item.Id))
                    {
                        newItems.Add(item);
                    }
                }

                _seenIds.IntersectWith(currentIds);

                foreach (UserNotification item in newItems.OrderBy(n => n.CreationTime))
                {
                    NotificationPayload? payload = await BuildWinRtPayloadAsync(item);
                    if (payload != null && !_disposed)
                    {
                        NotificationReceived?.Invoke(payload);
                    }
                }
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] WinRT poll error: " + ex.Message);
            }
            finally
            {
                _pollLock.Release();
            }
        }

        private async Task<NotificationPayload?> BuildWinRtPayloadAsync(UserNotification notification)
        {
            try
            {
                string appName = notification.AppInfo?.DisplayInfo?.DisplayName?.Trim() ?? "";
                if (string.IsNullOrWhiteSpace(appName))
                    appName = "Notification";

                string title = "";
                string content = "";

                NotificationBinding? toastBinding =
                    notification.Notification?.Visual?.GetBinding(KnownNotificationBindings.ToastGeneric);

                if (toastBinding != null)
                {
                    IReadOnlyList<AdaptiveNotificationText> textElements = toastBinding.GetTextElements();
                    var nonEmpty = textElements
                        .Select(t => CollapseWhitespace(t?.Text ?? ""))
                        .Where(s => s.Length > 0)
                        .ToList();

                    if (nonEmpty.Count > 0)
                    {
                        title = nonEmpty[0];
                        if (nonEmpty.Count > 1)
                        {
                            content = string.Join(" ", nonEmpty.Skip(1));
                        }
                    }
                }

                if (string.IsNullOrWhiteSpace(title))
                    title = appName;

                string? logoUri = await GetAppLogoDataUriAsync(notification.AppInfo, appName);

                return new NotificationPayload(
                    notification.Id,
                    notification.AppInfo?.AppUserModelId ?? "",
                    appName,
                    logoUri,
                    title,
                    content);
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] WinRT payload error: " + ex.Message);
                return null;
            }
        }

        private async Task<string?> GetAppLogoDataUriAsync(
            Windows.ApplicationModel.AppInfo? appInfo,
            string fallbackKey)
        {
            if (appInfo?.DisplayInfo == null)
                return null;

            string cacheKey = !string.IsNullOrWhiteSpace(appInfo.AppUserModelId)
                ? appInfo.AppUserModelId
                : fallbackKey;

            if (_logoCache.TryGetValue(cacheKey, out string? cached))
                return cached;

            try
            {
                RandomAccessStreamReference? logoRef =
                    appInfo.DisplayInfo.GetLogo(new Windows.Foundation.Size(64, 64));

                if (logoRef == null)
                {
                    _logoCache[cacheKey] = null;
                    return null;
                }

                using IRandomAccessStreamWithContentType stream = await logoRef.OpenReadAsync();
                if (stream.Size == 0 || stream.Size > 2 * 1024 * 1024)
                {
                    _logoCache[cacheKey] = null;
                    return null;
                }

                using var reader = new DataReader(stream.GetInputStreamAt(0));
                uint size = checked((uint)stream.Size);
                await reader.LoadAsync(size);

                byte[] bytes = new byte[size];
                reader.ReadBytes(bytes);

                string contentType = string.IsNullOrWhiteSpace(stream.ContentType)
                    ? "image/png"
                    : stream.ContentType;

                string dataUri = $"data:{contentType};base64,{Convert.ToBase64String(bytes)}";
                _logoCache[cacheKey] = dataUri;
                return dataUri;
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] Logo load error: " + ex.Message);
                _logoCache[cacheKey] = null;
                return null;
            }
        }

        // ============================================================
        // ENGINE 2: Windows wpndatabase.db watcher (unpackaged Win32)
        // ============================================================

        private void StartWpnDatabaseWatcher()
        {
            try
            {
                string localAppData = Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData);
                _wpnDir = Path.Combine(localAppData, "Microsoft", "Windows", "Notifications");
                _wpnDbPath = Path.Combine(_wpnDir, "wpndatabase.db");
                _wpnWalPath = Path.Combine(_wpnDir, "wpndatabase.db-wal");
                _wpnShmPath = Path.Combine(_wpnDir, "wpndatabase.db-shm");

                if (!File.Exists(_wpnDbPath))
                {
                    Debug.WriteLine($"[NOTIF] wpndatabase.db not found at {_wpnDbPath}");
                    return;
                }

                _snapshotDir = Path.Combine(Path.GetTempPath(), "AuraNotch", "wpn_snap");
                Directory.CreateDirectory(_snapshotDir);

                _usingWpnFallback = true;

                // Seed existing notifications synchronously so old toasts don't fire on startup
                CheckWpnDatabase(seedOnly: true);

                // Watch for instant WAL writes whenever a toast (e.g. WhatsApp) arrives
                _wpnWatcher = new FileSystemWatcher(_wpnDir)
                {
                    Filter = "wpndatabase.db*",
                    NotifyFilter = NotifyFilters.LastWrite | NotifyFilters.Size | NotifyFilters.FileName,
                    EnableRaisingEvents = true
                };
                _wpnWatcher.Changed += OnWpnFileChanged;
                _wpnWatcher.Created += OnWpnFileChanged;

                // Lightweight poll every 400ms (snapshot copy is ~2.5MB; Windows flushes toasts to the WAL immediately)
                _fallbackPollTimer = new Timer(
                    _ => CheckWpnDatabase(seedOnly: false),
                    null,
                    TimeSpan.FromMilliseconds(400),
                    TimeSpan.FromMilliseconds(400));

                Debug.WriteLine("[NOTIF] Using wpndatabase.db reader (winsqlite3.dll).");
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] Failed to start wpndatabase.db watcher: " + ex.Message);
            }
        }

        private void OnWpnFileChanged(object sender, FileSystemEventArgs e)
        {
            if (_disposed)
                return;

            // Debounce briefly so Windows finishes flushing the WAL frame
            if (_wpnDebounceTimer == null)
            {
                _wpnDebounceTimer = new Timer(
                    _ => CheckWpnDatabase(seedOnly: false),
                    null,
                    TimeSpan.FromMilliseconds(120),
                    Timeout.InfiniteTimeSpan);
            }
            else
            {
                try { _wpnDebounceTimer.Change(TimeSpan.FromMilliseconds(120), Timeout.InfiniteTimeSpan); } catch { }
            }
        }

        private void CheckWpnDatabase(bool seedOnly)
        {
            if (_disposed || !_usingWpnFallback || string.IsNullOrEmpty(_wpnDbPath) || string.IsNullOrEmpty(_snapshotDir))
                return;

            if (!_pollLock.Wait(0))
                return;

            try
            {
                // NOTE: Windows keeps wpndatabase.db-wal open, so FileInfo.Length / LastWriteTime are STALE
                // until the handle closes. A size/mtime "changed" gate therefore never fires -> always re-read.
                string snapDb = Path.Combine(_snapshotDir, "wpndatabase.db");
                string snapWal = Path.Combine(_snapshotDir, "wpndatabase.db-wal");
                string snapShm = Path.Combine(_snapshotDir, "wpndatabase.db-shm");

                if (!CopyFileShared(_wpnDbPath, snapDb))
                    return;

                if (!string.IsNullOrEmpty(_wpnWalPath) && File.Exists(_wpnWalPath))
                    CopyFileShared(_wpnWalPath, snapWal);
                else if (File.Exists(snapWal))
                    try { File.Delete(snapWal); } catch { }

                // Always delete any stale -shm index in our private snapshot so SQLite cleanly
                // rebuilds the WAL index from the freshly copied .db + .db-wal files.
                if (File.Exists(snapShm))
                    try { File.Delete(snapShm); } catch { }

                List<(long Id, string AppId, string Payload)> rows = ReadToastRowsFromSnapshot(snapDb);

                if (seedOnly || !_wpnSeeded)
                {
                    foreach (var row in rows)
                    {
                        _seenDbIds.Add(row.Id);
                    }
                    _wpnSeeded = true;
                    Debug.WriteLine($"[NOTIF] Seeded {_seenDbIds.Count} existing toast(s) from wpndatabase.db.");
                    return;
                }

                var currentIds = new HashSet<long>(rows.Count);
                var newRows = new List<(long Id, string AppId, string Payload)>();

                foreach (var row in rows)
                {
                    currentIds.Add(row.Id);
                    if (_seenDbIds.Add(row.Id))
                    {
                        newRows.Add(row);
                    }
                }

                _seenDbIds.IntersectWith(currentIds);

                foreach (var row in newRows)
                {
                    NotificationPayload? payload = ParseWpnToastPayload(row.Id, row.AppId, row.Payload);
                    if (payload != null && !_disposed)
                    {
                        Debug.WriteLine($"[NOTIF] Dispatching toast id={payload.Id} app='{payload.AppName}' title='{payload.Title}'");
                        NotificationReceived?.Invoke(payload);
                    }
                }
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] WPN check error: " + ex.Message);
            }
            finally
            {
                _pollLock.Release();
            }
        }

        private static bool CopyFileShared(string sourcePath, string destPath)
        {
            try
            {
                using var src = new FileStream(sourcePath, FileMode.Open, FileAccess.Read, FileShare.ReadWrite | FileShare.Delete);
                using var dst = new FileStream(destPath, FileMode.Create, FileAccess.Write, FileShare.None);
                src.CopyTo(dst);
                return true;
            }
            catch
            {
                return false;
            }
        }

        private static List<(long Id, string AppId, string Payload)> ReadToastRowsFromSnapshot(string snapshotDbPath)
        {
            var results = new List<(long Id, string AppId, string Payload)>();
            IntPtr db = IntPtr.Zero;
            IntPtr stmt = IntPtr.Zero;

            try
            {
                // SQLITE_OPEN_READWRITE | SQLITE_OPEN_NOMUTEX on our PRIVATE temp snapshot copy
                // so SQLite can cleanly replay wpndatabase.db-wal without SQLITE_READONLY errors.
                int rc = sqlite3_open_v2(snapshotDbPath, out db, 0x00000002 | 0x00010000, IntPtr.Zero);
                if (rc != 0 || db == IntPtr.Zero)
                {
                    Debug.WriteLine($"[NOTIF] sqlite3_open_v2 failed rc={rc}");
                    return results;
                }

                const string sql = @"
                    SELECT n.Id, COALESCE(h.PrimaryId, ''), COALESCE(n.Payload, '')
                    FROM Notification n
                    LEFT JOIN NotificationHandler h ON n.HandlerId = h.RecordId
                    WHERE LOWER(n.Type) = 'toast'
                    ORDER BY n.ArrivalTime ASC, n.Id ASC;";

                rc = sqlite3_prepare_v2(db, sql, -1, out stmt, IntPtr.Zero);
                if (rc != 0 || stmt == IntPtr.Zero)
                {
                    Debug.WriteLine($"[NOTIF] sqlite3_prepare_v2 failed rc={rc}");
                    return results;
                }

                while (sqlite3_step(stmt) == SQLITE_ROW)
                {
                    long id = sqlite3_column_int64(stmt, 0);
                    string appId = GetSqliteColumnText(stmt, 1);
                    string payload = GetSqliteColumnText(stmt, 2);

                    if (!string.IsNullOrWhiteSpace(payload))
                    {
                        results.Add((id, appId, payload));
                    }
                }
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] winsqlite3 read error: " + ex.Message);
            }
            finally
            {
                if (stmt != IntPtr.Zero)
                {
                    try { sqlite3_finalize(stmt); } catch { }
                }
                if (db != IntPtr.Zero)
                {
                    try { sqlite3_close(db); } catch { }
                }
            }

            return results;
        }

        private NotificationPayload? ParseWpnToastPayload(long id, string appId, string xmlPayload)
        {
            try
            {
                XDocument doc = XDocument.Parse(xmlPayload);
                var textNodes = doc.Descendants()
                    .Where(el => el.Name.LocalName.Equals("text", StringComparison.OrdinalIgnoreCase))
                    .Select(el => CollapseWhitespace(el.Value))
                    .Where(s => s.Length > 0)
                    .ToList();

                if (textNodes.Count == 0)
                    return null;

                string appName = GetFriendlyAppNameFromAumid(appId);
                string title = textNodes[0];
                string content = textNodes.Count > 1 ? string.Join(" ", textNodes.Skip(1)) : "";

                if (string.IsNullOrWhiteSpace(title))
                    title = appName;

                string? logoUri = TryExtractToastImageDataUri(doc);

                return new NotificationPayload(
                    unchecked((uint)id),
                    appId ?? "",
                    appName,
                    logoUri,
                    title,
                    content);
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] XML parse error: " + ex.Message);
                return null;
            }
        }

        private string? TryExtractToastImageDataUri(XDocument doc)
        {
            try
            {
                // Prefer appLogoOverride (WhatsApp puts the contact avatar here as an https CDN URL)
                var imageEl = doc.Descendants()
                    .Where(el => el.Name.LocalName.Equals("image", StringComparison.OrdinalIgnoreCase))
                    .OrderByDescending(el =>
                        string.Equals((string?)el.Attribute("placement"), "appLogoOverride", StringComparison.OrdinalIgnoreCase))
                    .FirstOrDefault(el => !string.IsNullOrWhiteSpace((string?)el.Attribute("src")));

                string? src = (string?)imageEl?.Attribute("src");
                if (string.IsNullOrWhiteSpace(src))
                    return null;

                if (src.StartsWith("http://", StringComparison.OrdinalIgnoreCase) ||
                    src.StartsWith("https://", StringComparison.OrdinalIgnoreCase))
                {
                    return DownloadImageDataUri(src);
                }

                string? localPath = null;
                if (src.StartsWith("file:///", StringComparison.OrdinalIgnoreCase))
                {
                    localPath = Uri.UnescapeDataString(src.Substring("file:///".Length)).Replace('/', Path.DirectorySeparatorChar);
                }
                else if (src.StartsWith("file://", StringComparison.OrdinalIgnoreCase))
                {
                    localPath = Uri.UnescapeDataString(src.Substring("file://".Length)).Replace('/', Path.DirectorySeparatorChar);
                }
                else if (Path.IsPathRooted(src))
                {
                    localPath = src;
                }

                if (string.IsNullOrEmpty(localPath) || !File.Exists(localPath))
                    return null;

                var fi = new FileInfo(localPath);
                if (fi.Length == 0 || fi.Length > 2 * 1024 * 1024)
                    return null;

                byte[] bytes = File.ReadAllBytes(localPath);
                string ext = Path.GetExtension(localPath).ToLowerInvariant();
                string mime = ext switch
                {
                    ".jpg" or ".jpeg" => "image/jpeg",
                    ".webp" => "image/webp",
                    ".gif" => "image/gif",
                    ".bmp" => "image/bmp",
                    _ => "image/png"
                };

                return $"data:{mime};base64,{Convert.ToBase64String(bytes)}";
            }
            catch
            {
                return null;
            }
        }

        private static readonly System.Net.Http.HttpClient _imageHttp = new()
        {
            Timeout = TimeSpan.FromSeconds(2)
        };

        private string? DownloadImageDataUri(string url)
        {
            if (_logoCache.TryGetValue(url, out string? cached))
                return cached;

            try
            {
                using var resp = _imageHttp.GetAsync(url).GetAwaiter().GetResult();
                if (!resp.IsSuccessStatusCode)
                {
                    _logoCache[url] = null;
                    return null;
                }

                byte[] bytes = resp.Content.ReadAsByteArrayAsync().GetAwaiter().GetResult();
                if (bytes.Length == 0 || bytes.Length > 2 * 1024 * 1024)
                {
                    _logoCache[url] = null;
                    return null;
                }

                string mime = resp.Content.Headers.ContentType?.MediaType ?? "image/jpeg";
                string dataUri = $"data:{mime};base64,{Convert.ToBase64String(bytes)}";
                _logoCache[url] = dataUri;
                return dataUri;
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[NOTIF] Remote image download failed: " + ex.Message);
                _logoCache[url] = null;
                return null;
            }
        }

        private static string GetFriendlyAppNameFromAumid(string appId)
        {
            if (string.IsNullOrWhiteSpace(appId))
                return "Notification";

            if (appId.Contains("WhatsApp", StringComparison.OrdinalIgnoreCase)) return "WhatsApp";
            if (appId.Contains("gemini", StringComparison.OrdinalIgnoreCase)) return "Gemini";
            if (appId.Contains("Antigravity", StringComparison.OrdinalIgnoreCase)) return "Antigravity";
            if (appId.Contains("Discord", StringComparison.OrdinalIgnoreCase)) return "Discord";
            if (appId.Contains("Telegram", StringComparison.OrdinalIgnoreCase)) return "Telegram";
            if (appId.Contains("Slack", StringComparison.OrdinalIgnoreCase)) return "Slack";
            if (appId.Contains("Chrome", StringComparison.OrdinalIgnoreCase)) return "Chrome";
            if (appId.Contains("Edge", StringComparison.OrdinalIgnoreCase)) return "Edge";
            if (appId.Contains("Firefox", StringComparison.OrdinalIgnoreCase)) return "Firefox";
            if (appId.Contains("Outlook", StringComparison.OrdinalIgnoreCase)) return "Outlook";
            if (appId.Contains("Teams", StringComparison.OrdinalIgnoreCase)) return "Teams";
            if (appId.Contains("Spotify", StringComparison.OrdinalIgnoreCase)) return "Spotify";
            if (appId.Contains("Instagram", StringComparison.OrdinalIgnoreCase)) return "Instagram";

            // Strip publisher prefix / package hash / !App suffix
            string cleaned = appId.Split('!')[0];
            int underscoreIdx = cleaned.IndexOf('_');
            if (underscoreIdx > 0)
                cleaned = cleaned[..underscoreIdx];
            int dotIdx = cleaned.LastIndexOf('.');
            if (dotIdx >= 0 && dotIdx < cleaned.Length - 1)
                cleaned = cleaned[(dotIdx + 1)..];

            cleaned = Regex.Replace(cleaned, @"(Desktop|App|Client)$", "", RegexOptions.IgnoreCase).Trim();
            return string.IsNullOrWhiteSpace(cleaned) ? "Notification" : cleaned;
        }

        private static string CollapseWhitespace(string input)
        {
            if (string.IsNullOrWhiteSpace(input))
                return "";

            return Regex.Replace(input, @"\s+", " ").Trim();
        }

        // ============================================================
        // winsqlite3.dll P/Invoke (built into Windows 10 / 11)
        // ============================================================

        private const int SQLITE_ROW = 100;

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl, CharSet = CharSet.Ansi)]
        private static extern int sqlite3_open_v2(string filename, out IntPtr db, int flags, IntPtr vfs);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl)]
        private static extern int sqlite3_close(IntPtr db);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl, CharSet = CharSet.Ansi)]
        private static extern int sqlite3_prepare_v2(IntPtr db, string sql, int nByte, out IntPtr stmt, IntPtr tail);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl)]
        private static extern int sqlite3_step(IntPtr stmt);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl)]
        private static extern int sqlite3_finalize(IntPtr stmt);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl)]
        private static extern long sqlite3_column_int64(IntPtr stmt, int col);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl)]
        private static extern IntPtr sqlite3_column_text(IntPtr stmt, int col);

        [DllImport("winsqlite3.dll", CallingConvention = CallingConvention.Cdecl)]
        private static extern int sqlite3_column_bytes(IntPtr stmt, int col);

        private static string GetSqliteColumnText(IntPtr stmt, int col)
        {
            IntPtr ptr = sqlite3_column_text(stmt, col);
            if (ptr == IntPtr.Zero)
                return "";

            int len = sqlite3_column_bytes(stmt, col);
            if (len <= 0)
                return "";

            byte[] bytes = new byte[len];
            Marshal.Copy(ptr, bytes, 0, len);
            return Encoding.UTF8.GetString(bytes);
        }

        public void Dispose()
        {
            if (_disposed)
                return;

            _disposed = true;

            try { _wpnDebounceTimer?.Dispose(); } catch { }
            _wpnDebounceTimer = null;

            try { _wpnWatcher?.Dispose(); } catch { }
            _wpnWatcher = null;

            try { _fallbackPollTimer?.Dispose(); } catch { }
            _fallbackPollTimer = null;

            if (_listener != null)
            {
                try { _listener.NotificationChanged -= OnNotificationChanged; } catch { }
                _listener = null;
            }

            _pollLock.Dispose();
            _logoCache.Clear();
            _seenIds.Clear();
            _seenDbIds.Clear();
        }
    }
}
