const WS_URL = "ws://127.0.0.1:49152/";
let socket = null;

// Track media state per tab: tabId -> { msg, playingSince, lastPlayedAt, lastUpdated }
const tabStates = new Map();
let activeMediaTabId = null;

function connect() {
  if (socket && (socket.readyState === WebSocket.OPEN || socket.readyState === WebSocket.CONNECTING)) {
    return;
  }

  try {
    socket = new WebSocket(WS_URL);

    socket.onmessage = event => {
      try {
        const msg = JSON.parse(event.data);
        if (activeMediaTabId !== null) {
          chrome.tabs.sendMessage(activeMediaTabId, msg).catch(() => {});
        }
      } catch (_) {}
    };

    socket.onclose = () => {
      socket = null;
      setTimeout(connect, 2000);
    };

    socket.onerror = () => {
      if (socket) socket.close();
    };
  } catch (_) {
    setTimeout(connect, 2000);
  }
}

function pickWinningTab() {
  let winnerId = null;
  let winner = null;
  const now = Date.now();

  for (const [tabId, state] of tabStates.entries()) {
    // A tab that stopped reporting (navigated away, frozen) can't win
    if (now - state.lastUpdated > 3000) continue;

    if (!winner) {
      winnerId = tabId;
      winner = state;
      continue;
    }

    // 1. Playing always beats paused
    if (state.msg.isPlaying && !winner.msg.isPlaying) {
      winnerId = tabId;
      winner = state;
    } else if (state.msg.isPlaying && winner.msg.isPlaying) {
      // 2. Both playing: whichever started playing first wins
      if (state.playingSince < winner.playingSince) {
        winnerId = tabId;
        winner = state;
      }
    } else if (!state.msg.isPlaying && !winner.msg.isPlaying) {
      // 3. Both paused: most recently played wins
      if (state.lastPlayedAt > winner.lastPlayedAt) {
        winnerId = tabId;
        winner = state;
      }
    }
  }

  return winnerId;
}

chrome.runtime.onMessage.addListener((msg, sender) => {
  if (msg.type !== "mediaUpdate" || !sender.tab || sender.tab.id === undefined) return;

  const tabId = sender.tab.id;
  const now = Date.now();
  const prev = tabStates.get(tabId);

  let playingSince = prev ? prev.playingSince : Infinity;
  if (msg.isPlaying) {
    if (!prev || !prev.msg.isPlaying) {
      playingSince = now; // just started playing
    }
  } else {
    playingSince = Infinity; // paused
  }

  const lastPlayedAt = msg.isPlaying ? now : (prev?.lastPlayedAt ?? 0);

  tabStates.set(tabId, { msg, playingSince, lastPlayedAt, lastUpdated: now });

  const winnerId = pickWinningTab();
  if (winnerId === null) return;

  const winnerChanged = winnerId !== activeMediaTabId;
  activeMediaTabId = winnerId;

  // Don't resend the winner's old position because another tab reported
  if (tabId !== winnerId && !winnerChanged) return;
  const winningMsg = tabStates.get(winnerId).msg;

  connect();
  if (socket && socket.readyState === WebSocket.OPEN) {
    socket.send(JSON.stringify(winningMsg));
  }
});

// Clean up closed tabs so they can never win
chrome.tabs.onRemoved.addListener(tabId => {
  tabStates.delete(tabId);
  if (activeMediaTabId === tabId) {
    activeMediaTabId = pickWinningTab();
  }
});

connect();