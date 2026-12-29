using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using NAudio.Wave;
using NAudio.Wave.SampleProviders;
using Whisper.net;
using Whisper.net.Ggml;
using Whisper.net.LibraryLoader;

namespace AuraNotch.App.Services
{
    internal sealed class LiveLyricSyncService : IDisposable
    {
        private enum HardwareTier
        {
            High,
            Mid,
            Low
        }

        private const int TargetSampleRate = 16000;
        private const int WindowSamples = TargetSampleRate * 4; // 4.0s rolling window for singing
        private const float SilenceRmsThreshold = 0.004f;

        private static bool _runtimeOrderConfigured;
        private static readonly object _runtimeOrderLock = new();

        private readonly Func<string, string> _transliterate;
        private readonly Func<string, string> _normalizePhonetic;
        private readonly Func<string, string, double> _scoreSimilarity;
        private readonly Action<string, int> _onLiveIndexChanged;

        private readonly SemaphoreSlim _modelInitLock = new(1, 1);
        private readonly object _stateLock = new();
        private readonly object _ringLock = new();

        private WhisperFactory? _whisperFactory;
        private WhisperProcessor? _whisperProcessor;
        private HardwareTier _activeTier = HardwareTier.Mid;
        private int _stepIntervalMs = 1300;
        private int _slowChunkStreak;
        private int _unmatchedStreak;


#pragma warning disable CS0618
        private WasapiLoopbackCapture? _capture;
#pragma warning restore CS0618
        private BufferedWaveProvider? _captureBuffer;
        private ISampleProvider? _resampledMonoProvider;
        private readonly float[] _ringBuffer = new float[WindowSamples];
        private int _ringWritePos;
        private int _ringValidSamples;

        private CancellationTokenSource? _workerCts;
        private Task? _workerTask;

        private string? _activeSourceId;
        private string? _activeTrackKey;
        private string[] _plainLines = Array.Empty<string>();
        private string[] _normalizedLines = Array.Empty<string>();
        private int _currentLiveIndex = -1;
        private bool _isRunning;
        private bool _disposed;

        public LiveLyricSyncService(
            Func<string, string> transliterate,
            Func<string, string> normalizePhonetic,
            Func<string, string, double> scoreSimilarity,
            Action<string, int> onLiveIndexChanged)
        {
            _transliterate = transliterate;
            _normalizePhonetic = normalizePhonetic;
            _scoreSimilarity = scoreSimilarity;
            _onLiveIndexChanged = onLiveIndexChanged;
        }

        public void StartOrUpdate(string sourceId, string trackKey, string[] plainLines)
        {
            if (_disposed || plainLines == null || plainLines.Length == 0)
            {
                StopCapture();
                return;
            }

            bool needRestart;
            lock (_stateLock)
            {
                bool sameTrack =
                    _isRunning &&
                    string.Equals(_activeSourceId, sourceId, StringComparison.OrdinalIgnoreCase) &&
                    string.Equals(_activeTrackKey, trackKey, StringComparison.OrdinalIgnoreCase) &&
                    _plainLines.Length == plainLines.Length;

                if (sameTrack)
                    return;

                _activeSourceId = sourceId;
                _activeTrackKey = trackKey;
                _plainLines = plainLines;
                _normalizedLines = plainLines.Select(_normalizePhonetic).ToArray();
                _currentLiveIndex = -1;
                _slowChunkStreak = 0;
                _unmatchedStreak = 0;
                needRestart = true;
            }

            if (needRestart)
            {
                StopCaptureInternal(keepTrackState: true);
                StartCaptureInternal();
            }
        }

        public void StopCapture()
        {
            StopCaptureInternal(keepTrackState: false);
        }

        private void StartCaptureInternal()
        {
            lock (_stateLock)
            {
                if (_disposed || _isRunning || _plainLines.Length == 0)
                    return;

                _isRunning = true;
                _workerCts = new CancellationTokenSource();
                CancellationToken ct = _workerCts.Token;
                _workerTask = Task.Run(() => WorkerLoopAsync(ct), ct);
            }
        }

        private void StopCaptureInternal(bool keepTrackState)
        {
            CancellationTokenSource? ctsToCancel;
#pragma warning disable CS0618
            WasapiLoopbackCapture? captureToStop;
#pragma warning restore CS0618

            lock (_stateLock)
            {
                _isRunning = false;
                ctsToCancel = _workerCts;
                _workerCts = null;
                captureToStop = _capture;
                _capture = null;
                _captureBuffer = null;
                _resampledMonoProvider = null;

                if (!keepTrackState)
                {
                    _activeSourceId = null;
                    _activeTrackKey = null;
                    _plainLines = Array.Empty<string>();
                    _normalizedLines = Array.Empty<string>();
                    _currentLiveIndex = -1;
                }
            }

            try { ctsToCancel?.Cancel(); } catch { }
            try { ctsToCancel?.Dispose(); } catch { }

            if (captureToStop != null)
            {
                try { captureToStop.StopRecording(); } catch { }
                try { captureToStop.Dispose(); } catch { }
            }

            lock (_ringLock)
            {
                Array.Clear(_ringBuffer, 0, _ringBuffer.Length);
                _ringWritePos = 0;
                _ringValidSamples = 0;
            }
        }

        private async Task WorkerLoopAsync(CancellationToken ct)
        {
            try
            {
                if (!await EnsureWhisperReadyAsync(ct))
                {
                    StopCaptureInternal(keepTrackState: true);
                    return;
                }

                if (ct.IsCancellationRequested)
                    return;

                if (!TryStartWasapiLoopback())
                {
                    StopCaptureInternal(keepTrackState: true);
                    return;
                }

                float[] snapshot = new float[WindowSamples];
                var sw = new Stopwatch();

                while (!ct.IsCancellationRequested)
                {
                    int waitMs = Volatile.Read(ref _stepIntervalMs);
                    await Task.Delay(waitMs, ct);

                    if (ct.IsCancellationRequested)
                        break;

                    if (!TryCopyRollingWindow(snapshot, out float rms))
                        continue;

                    if (rms < SilenceRmsThreshold)
                        continue;

                    WhisperProcessor? processor = _whisperProcessor;
                    if (processor == null)
                        break;

                    sw.Restart();
                    var heardBuilder = new StringBuilder();

                    try
                    {
                        await foreach (var segment in processor.ProcessAsync(snapshot, ct))
                        {
                            if (!string.IsNullOrWhiteSpace(segment.Text))
                            {
                                if (heardBuilder.Length > 0)
                                    heardBuilder.Append(' ');
                                heardBuilder.Append(segment.Text.Trim());
                            }
                        }
                    }
                    catch (OperationCanceledException)
                    {
                        break;
                    }
                    catch (Exception ex)
                    {
                        Debug.WriteLine("[LIVE SYNC] Whisper inference error: " + ex.Message);
                        continue;
                    }

                    sw.Stop();
                    AdaptStepIntervalForLatency(sw.ElapsedMilliseconds);

                    string rawHeard = heardBuilder.ToString().Trim();
                    // Strip Whisper non-lyric markers like [Music], (singing), [BLANK_AUDIO], ♪
                    rawHeard = System.Text.RegularExpressions.Regex.Replace(
                        rawHeard,
                        @"\[[^\]]*\]|\([^\)]*\)|♪+",
                        " "
                    ).Trim();

                    if (string.IsNullOrWhiteSpace(rawHeard))
                        continue;

                    string romanized = _transliterate(rawHeard);
                    string normalizedHeard = _normalizePhonetic(romanized);
                    if (normalizedHeard.Length < 3)
                        continue;

                    TryMatchAndAdvance(normalizedHeard, rawHeard);
                }
            }
            catch (OperationCanceledException)
            {
                // Clean shutdown
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[LIVE SYNC] Worker error: " + ex.Message);
            }
        }

        private void AdaptStepIntervalForLatency(long elapsedMs)
        {
            int currentStep = Volatile.Read(ref _stepIntervalMs);
            if (elapsedMs > (long)(currentStep * 0.85))
            {
                _slowChunkStreak++;
                if (_slowChunkStreak >= 3)
                {
                    _slowChunkStreak = 0;
                    int nextStep = Math.Min(2500, currentStep + 350);
                    Volatile.Write(ref _stepIntervalMs, nextStep);
                    Debug.WriteLine($"[LIVE SYNC] Adaptive throttle: elapsed={elapsedMs}ms -> step={nextStep}ms");
                }
            }
            else
            {
                _slowChunkStreak = 0;
            }
        }

        private void TryMatchAndAdvance(string normalizedHeard, string rawHeard)
        {
            string? sourceId;
            int matchedIndex = -1;
            double bestScore = 0;
            int bestIdx = -1;
            bool didFullScan = false;

            lock (_stateLock)
            {
                if (!_isRunning || _normalizedLines.Length == 0 || string.IsNullOrWhiteSpace(_activeSourceId))
                    return;

                sourceId = _activeSourceId;

                if (_currentLiveIndex < 0)
                {
                    // Initial lock-on: scan the entire song so starting mid-track still locks on
                    didFullScan = true;
                    for (int i = 0; i < _normalizedLines.Length; i++)
                    {
                        string candidate = _normalizedLines[i];
                        if (string.IsNullOrWhiteSpace(candidate))
                            continue;

                        double score = ComputeLiveMatchScore(normalizedHeard, candidate);
                        if (score > bestScore)
                        {
                            bestScore = score;
                            bestIdx = i;
                        }
                    }

                    if (bestIdx >= 0 && bestScore >= 0.34)
                    {
                        _currentLiveIndex = bestIdx;
                        _unmatchedStreak = 0;
                        matchedIndex = bestIdx;
                    }
                }
                else
                {
                    // Local forward window (next 8 lines)
                    int start = _currentLiveIndex + 1;
                    int end = Math.Min(_normalizedLines.Length - 1, _currentLiveIndex + 8);

                    for (int i = start; i <= end; i++)
                    {
                        string candidate = _normalizedLines[i];
                        if (string.IsNullOrWhiteSpace(candidate))
                            continue;

                        double score = ComputeLiveMatchScore(normalizedHeard, candidate);
                        if (score > bestScore)
                        {
                            bestScore = score;
                            bestIdx = i;
                        }
                    }

                    if (bestIdx >= 0 && bestScore >= 0.30)
                    {
                        _currentLiveIndex = bestIdx;
                        _unmatchedStreak = 0;
                        matchedIndex = bestIdx;
                    }
                    else
                    {
                        _unmatchedStreak++;

                        // After 3 consecutive unmatched vocal chunks (e.g. user seeked or chorus repeated),
                        // run a full-song resync scan with higher confidence
                        if (_unmatchedStreak >= 3)
                        {
                            didFullScan = true;
                            double globalBestScore = 0;
                            int globalBestIdx = -1;

                            for (int i = 0; i < _normalizedLines.Length; i++)
                            {
                                string candidate = _normalizedLines[i];
                                if (string.IsNullOrWhiteSpace(candidate))
                                    continue;

                                double score = ComputeLiveMatchScore(normalizedHeard, candidate);
                                if (score > globalBestScore)
                                {
                                    globalBestScore = score;
                                    globalBestIdx = i;
                                }
                            }

                            if (globalBestIdx >= 0 && globalBestScore >= 0.42 && globalBestIdx != _currentLiveIndex)
                            {
                                bestIdx = globalBestIdx;
                                bestScore = globalBestScore;
                                _currentLiveIndex = globalBestIdx;
                                _unmatchedStreak = 0;
                                matchedIndex = globalBestIdx;
                            }
                        }
                    }
                }
            }

            if (matchedIndex >= 0 && !string.IsNullOrWhiteSpace(sourceId))
            {
                Debug.WriteLine($"[LIVE SYNC] Matched idx={matchedIndex} score={bestScore:F2} full={didFullScan} | heard='{normalizedHeard}'");
                _onLiveIndexChanged(sourceId, matchedIndex);
            }
            else
            {
                Debug.WriteLine($"[LIVE SYNC] No match (bestIdx={bestIdx}, score={bestScore:F2}) | raw='{rawHeard}' | norm='{normalizedHeard}'");
            }
        }

        private double ComputeLiveMatchScore(string heard, string lyricLine)
        {
            double baseScore = _scoreSimilarity(heard, lyricLine);

            // Also compute recall of lyric tokens inside the 2s heard window (a 2s window often
            // captures a portion of a line plus tail of the previous line)
            string[] heardTokens = heard.Split(' ', StringSplitOptions.RemoveEmptyEntries);
            string[] lineTokens = lyricLine.Split(' ', StringSplitOptions.RemoveEmptyEntries);

            if (heardTokens.Length == 0 || lineTokens.Length == 0)
                return baseScore;

            int overlap = 0;
            foreach (string lt in lineTokens)
            {
                if (lt.Length < 2) continue;
                foreach (string ht in heardTokens)
                {
                    if (ht.Length < 2) continue;
                    if (ht == lt ||
                        (lt.Length >= 4 && ht.Length >= 4 && (ht.Contains(lt) || lt.Contains(ht))))
                    {
                        overlap++;
                        break;
                    }
                }
            }

            double tokenCoverage = (double)overlap / Math.Max(1, lineTokens.Length);
            double combined = Math.Max(baseScore, (baseScore * 0.55) + (tokenCoverage * 0.45));
            return combined;
        }

        private bool TryStartWasapiLoopback()
        {
            try
            {
#pragma warning disable CS0618
                var capture = new WasapiLoopbackCapture();
#pragma warning restore CS0618
                var waveFormat = capture.WaveFormat;

                var buffer = new BufferedWaveProvider(waveFormat, TimeSpan.FromSeconds(4))
                {
                    DiscardOnBufferOverflow = true,
                    ReadFully = false
                };

                ISampleProvider sampleProvider = buffer.ToSampleProvider();
                if (sampleProvider.WaveFormat.Channels > 1)
                {
                    sampleProvider = sampleProvider.ToMono();
                }
                if (sampleProvider.WaveFormat.SampleRate != TargetSampleRate)
                {
                    sampleProvider = new WdlResamplingSampleProvider(sampleProvider, TargetSampleRate);
                }

                float[] readScratch = new float[4096];

                capture.DataAvailable += (_, args) =>
                {
                    if (args.BytesRecorded <= 0)
                        return;

                    try
                    {
                        buffer.AddSamples(args.Buffer, 0, args.BytesRecorded);

                        int read;
                        while ((read = sampleProvider.Read(readScratch.AsSpan())) > 0)
                        {
                            AppendToRingBuffer(readScratch, read);
                        }
                    }
                    catch (Exception ex)
                    {
                        Debug.WriteLine("[LIVE SYNC] Capture callback error: " + ex.Message);
                    }
                };

                capture.RecordingStopped += (_, args) =>
                {
                    if (args.Exception != null)
                    {
                        Debug.WriteLine("[LIVE SYNC] Loopback stopped with error: " + args.Exception.Message);
                    }
                };

                lock (_stateLock)
                {
                    if (!_isRunning || _disposed)
                    {
                        capture.Dispose();
                        return false;
                    }
                    _capture = capture;
                    _captureBuffer = buffer;
                    _resampledMonoProvider = sampleProvider;
                }

                capture.StartRecording();
                return true;
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[LIVE SYNC] Failed to start WASAPI loopback: " + ex.Message);
                return false;
            }
        }

        private void AppendToRingBuffer(float[] samples, int count)
        {
            lock (_ringLock)
            {
                for (int i = 0; i < count; i++)
                {
                    _ringBuffer[_ringWritePos] = samples[i];
                    _ringWritePos = (_ringWritePos + 1) % WindowSamples;
                }
                _ringValidSamples = Math.Min(WindowSamples, _ringValidSamples + count);
            }
        }

        private bool TryCopyRollingWindow(float[] destination, out float rms)
        {
            rms = 0f;
            lock (_ringLock)
            {
                if (_ringValidSamples < TargetSampleRate) // Need at least 1.0s of audio
                    return false;

                int firstPart = WindowSamples - _ringWritePos;
                Array.Copy(_ringBuffer, _ringWritePos, destination, 0, firstPart);
                if (_ringWritePos > 0)
                {
                    Array.Copy(_ringBuffer, 0, destination, firstPart, _ringWritePos);
                }
            }

            double sumSq = 0;
            for (int i = 0; i < destination.Length; i++)
            {
                float s = destination[i];
                sumSq += s * s;
            }
            rms = (float)Math.Sqrt(sumSq / destination.Length);
            return true;
        }

        private async Task<bool> EnsureWhisperReadyAsync(CancellationToken ct)
        {
            if (_whisperProcessor != null)
                return true;

            await _modelInitLock.WaitAsync(ct);
            try
            {
                if (_whisperProcessor != null)
                    return true;

                ConfigureRuntimeOrderOnce();

                string modelsDir = Path.Combine(
                    Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData),
                    "AuraNotch",
                    "models"
                );
                Directory.CreateDirectory(modelsDir);

                string baseModelPath = Path.Combine(modelsDir, "ggml-base-q5_1.bin");
                string tinyModelPath = Path.Combine(modelsDir, "ggml-tiny-q5_1.bin");

                // Initial tier heuristic before loading (refined once LoadedLibrary is known)
                int logicalCores = Environment.ProcessorCount;
                HardwareTier initialTier = logicalCores >= 8
                    ? HardwareTier.High
                    : (logicalCores >= 4 ? HardwareTier.Mid : HardwareTier.Low);

                string preferredPath = initialTier == HardwareTier.High ? baseModelPath : tinyModelPath;
                GgmlType preferredType = initialTier == HardwareTier.High ? GgmlType.Base : GgmlType.Tiny;

                // Prefer already-installed local model files without triggering any download
                string? modelPath = null;
                if (IsValidModelFile(preferredPath))
                {
                    modelPath = preferredPath;
                }
                else if (IsValidModelFile(baseModelPath))
                {
                    modelPath = baseModelPath;
                }
                else if (IsValidModelFile(tinyModelPath))
                {
                    modelPath = tinyModelPath;
                }
                else
                {
                    // Runtime fallback for PCs that don't have the pre-installed models yet
                    modelPath = await DownloadModelFallbackAsync(preferredPath, preferredType, ct);
                }

                if (string.IsNullOrEmpty(modelPath) || !IsValidModelFile(modelPath))
                    return false;

                _whisperFactory = WhisperFactory.FromPath(modelPath);

                // Detect actual loaded backend (Vulkan GPU vs AVX CPU vs NoAvx CPU)
                RuntimeLibrary? loaded = RuntimeOptions.LoadedLibrary;
                if (loaded == RuntimeLibrary.Vulkan)
                {
                    _activeTier = HardwareTier.High;
                    Volatile.Write(ref _stepIntervalMs, 1100);
                }
                else if (loaded == RuntimeLibrary.CpuNoAvx || logicalCores <= 3)
                {
                    _activeTier = HardwareTier.Low;
                    Volatile.Write(ref _stepIntervalMs, 2000);
                }
                else if (logicalCores >= 8)
                {
                    _activeTier = HardwareTier.High;
                    Volatile.Write(ref _stepIntervalMs, 1200);
                }
                else
                {
                    _activeTier = HardwareTier.Mid;
                    Volatile.Write(ref _stepIntervalMs, 1500);
                }

                int threads = _activeTier switch
                {
                    HardwareTier.High => Math.Clamp(logicalCores / 2, 2, 6),
                    HardwareTier.Mid => Math.Clamp(logicalCores / 2, 2, 4),
                    _ => Math.Clamp(logicalCores / 2, 1, 2)
                };

                _whisperProcessor = _whisperFactory.CreateBuilder()
                    .WithLanguage("auto")
                    .WithThreads(threads)
                    .Build();

                Debug.WriteLine(
                    $"[LIVE SYNC] Whisper ready | backend={loaded} | tier={_activeTier} | threads={threads} | model={Path.GetFileName(modelPath)}"
                );
                return true;
            }
            catch (OperationCanceledException)
            {
                return false;
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[LIVE SYNC] Whisper init failed: " + ex.Message);
                return false;
            }
            finally
            {
                _modelInitLock.Release();
            }
        }

        private static void ConfigureRuntimeOrderOnce()
        {
            if (_runtimeOrderConfigured)
                return;

            lock (_runtimeOrderLock)
            {
                if (_runtimeOrderConfigured)
                    return;

                RuntimeOptions.RuntimeLibraryOrder =
                [
                    RuntimeLibrary.Vulkan,
                    RuntimeLibrary.Cpu,
                    RuntimeLibrary.CpuNoAvx
                ];
                _runtimeOrderConfigured = true;
            }
        }

        private static bool IsValidModelFile(string path)
        {
            try
            {
                return File.Exists(path) && new FileInfo(path).Length > 1_000_000;
            }
            catch
            {
                return false;
            }
        }

        private static async Task<string?> DownloadModelFallbackAsync(
            string targetPath,
            GgmlType ggmlType,
            CancellationToken ct)
        {
            string tempPath = targetPath + ".part";
            try
            {
                Debug.WriteLine($"[LIVE SYNC] Downloading fallback model {ggmlType} (Q5_1) to {targetPath}...");
                using Stream modelStream = await WhisperGgmlDownloader.Default.GetGgmlModelAsync(
                    ggmlType,
                    QuantizationType.Q5_1,
                    ct
                );
                using (var fileStream = new FileStream(tempPath, FileMode.Create, FileAccess.Write, FileShare.None))
                {
                    await modelStream.CopyToAsync(fileStream, ct);
                }

                if (File.Exists(targetPath))
                    File.Delete(targetPath);

                File.Move(tempPath, targetPath);
                return targetPath;
            }
            catch (Exception ex)
            {
                Debug.WriteLine("[LIVE SYNC] Model download fallback failed: " + ex.Message);
                try { if (File.Exists(tempPath)) File.Delete(tempPath); } catch { }
                return null;
            }
        }

        public void Dispose()
        {
            if (_disposed)
                return;

            _disposed = true;
            StopCaptureInternal(keepTrackState: false);

            try { _whisperProcessor?.Dispose(); } catch { }
            _whisperProcessor = null;

            try { _whisperFactory?.Dispose(); } catch { }
            _whisperFactory = null;

            _modelInitLock.Dispose();
        }
    }
}
