let activeMedia = null;
let lastSent = 0;

function getVisibilityScore(el) {
  const rect = el.getBoundingClientRect();
  if (rect.width === 0 || rect.height === 0) return 0;
  const visibleHeight = Math.max(0, Math.min(rect.bottom, window.innerHeight) - Math.max(rect.top, 0));
  const visibleWidth = Math.max(0, Math.min(rect.right, window.innerWidth) - Math.max(rect.left, 0));
  return (visibleHeight * visibleWidth) / (rect.width * rect.height);
}

function findActiveMedia() {
  const elements = Array.from(document.querySelectorAll("video, audio"));
  if (elements.length === 0) return null;

  let best = null;
  let bestScore = -1;

  for (const el of elements) {
    if (!isFinite(el.duration) || el.duration <= 0) continue;
    const isAudio = el.tagName === "AUDIO";
    const visibility = isAudio ? 0.5 : getVisibilityScore(el);
    if (visibility <= 0.1 && el.paused) continue;

    // Skip paused background Reels when sitting in Instagram DMs
    const onInstagramMessages =
      location.hostname.includes("instagram.com") &&
      location.pathname.startsWith("/direct/");
    if (onInstagramMessages && el.paused) continue;

    // Also skip visually hidden paused videos (opacity: 0, display: none, etc.)
    const style = window.getComputedStyle(el);
    if (el.paused && (style.display === "none" || style.visibility === "hidden" || style.opacity === "0")) {
      continue;
    }

    // Prefer currently playing and most-visible media
    const score = (el.paused ? 0 : 10) + visibility;
    if (score > bestScore) {
      bestScore = score;
      best = el;
    }
  }
  return best;
}

function sendMediaState(force = false) {
  const now = Date.now();
  if (!force && now - lastSent < 250) return;

  const media = findActiveMedia();
  if (!media) return;

  activeMedia = media;
  lastSent = now;

  chrome.runtime.sendMessage({
    type: "mediaUpdate",
    title: document.title || location.hostname,
    artist: location.hostname.replace(/^www\./, ""),
    currentTime: media.currentTime || 0,
    duration: isFinite(media.duration) ? media.duration : 0,
    isPlaying: !media.paused && !media.ended
  }).catch(() => {});
}

// Send updates immediately on playback/timeline events
["play", "pause", "seeking", "seeked", "loadedmetadata", "durationchange", "timeupdate", "ended"].forEach(evt => {
  document.addEventListener(evt, e => {
    if (e.target instanceof HTMLMediaElement) {
      sendMediaState(evt !== "timeupdate");
    }
  }, true);
});

// Detect scrolling between Instagram Reels / Shorts
let scrollTimer = null;
window.addEventListener("scroll", () => {
  clearTimeout(scrollTimer);
  scrollTimer = setTimeout(() => sendMediaState(true), 150);
}, { passive: true, capture: true });

// Receive commands from AuraNotch
chrome.runtime.onMessage.addListener(msg => {
  // A swiped-away Reel can be removed from the page; never control a detached element.
  const media = activeMedia?.isConnected ? activeMedia : findActiveMedia();
  if (!media) return;

  if (msg.action === "playPause") {
    if (media.paused) media.play().catch(() => {});
    else media.pause();
    setTimeout(() => sendMediaState(true), 100);
  } else if (msg.action === "seek" && typeof msg.position === "number") {
    if (isFinite(media.duration) && media.duration > 0) {
      media.currentTime = Math.max(0, Math.min(msg.position, media.duration));
      sendMediaState(true);
    }
  }
});

// Paused media fires no events, so report it once a second.
// Otherwise AuraNotch drops the extension source after 3 seconds.
const heartbeat = setInterval(() => {
  // The extension was reloaded: this old script can no longer send.
  if (!chrome.runtime?.id) {
    clearInterval(heartbeat);
    return;
  }

  const media = findActiveMedia();
  // Ignore videos that have never been played.
  if (!media || (media.paused && media.played.length === 0)) return;

  sendMediaState(true);
}, 1000);