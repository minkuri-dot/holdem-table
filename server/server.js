'use strict';
// 멀티플레이 홀덤 서버 — 외부 의존성 없음. HTTP POST로 명령을 받고 SSE로 상태를 보낸다.
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const { Table } = require('../engine');

const PORT = +process.env.PORT || 3000;
const FAST = process.env.HOLDEM_FAST === '1';
const MAX_ROOMS = 200, IDLE_MS = 30 * 60 * 1000;
const rooms = new Map(); // code -> { table, tokens: Map<token,id>, names: Map<id,name>, clients: Set, last }

const INDEX = path.join(__dirname, 'public', 'index.html');
const ENGINE = path.join(__dirname, '..', 'engine.js'); // 화면의 승률 계산에도 같은 엔진을 쓴다
const HOST_GRACE_MS = +process.env.HOLDEM_HOST_GRACE_MS || 15000; // 방장이 이만큼 끊겨 있으면 다른 사람에게 방장을 넘긴다
const newCode = () => { const A = 'ABCDEFGHJKLMNPQRSTUVWXYZ'; let c; do { c = ''; for (let i = 0; i < 4; i++) c += A[crypto.randomInt(A.length)]; } while (rooms.has(c)); return c; };
const cleanName = n => String(n || '').replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, 12);

function createRoom() {
  const code = newCode();
  const room = { tokens: new Map(), clients: new Set(), last: Date.now() };
  room.table = new Table(code, () => broadcast(room), { fast: FAST, turnSecs: process.env.HOLDEM_TURN_SECS });
  rooms.set(code, room); return room;
}
function broadcast(room) {
  room.last = Date.now();
  for (const c of room.clients) { try { c.res.write('data: ' + JSON.stringify(room.table.view(c.id)) + '\n\n'); } catch { } }
}
function setConnected(room, id) {
  const t = room.table, i = t.idx(id); if (i < 0) return;
  const on = [...room.clients].some(c => c.id === id);
  if (t.seats[i].connected !== on) { t.seats[i].connected = on; if (!on) t.disconnected(i); broadcast(room); }
  checkHost(room);
}
// 방장이 오래 끊겨 있으면 접속 중인 사람에게 방장을 넘긴다 (서버가 게임을 쥐고 있으므로 판은 그대로 이어진다)
function checkHost(room) {
  const t = room.table, h = t.seats.find(p => p && p.id === t.host);
  clearTimeout(room.hostTimer); room.hostTimer = null;
  if (h && h.connected) return;
  room.hostTimer = setTimeout(() => {
    room.hostTimer = null;
    const cur = t.seats.find(p => p && p.id === t.host);
    if (cur && cur.connected) return;
    const next = t.seats.find(p => p && !p.bot && p.connected && !p.leaving && p.id !== t.host);
    if (!next) return;
    t.host = next.id; t.addLog(next.name + ' 님이 방장을 이어받았습니다', 1); t.changed();
  }, HOST_GRACE_MS);
}
// 한 번도 접속하지 못한 채 자리만 잡고 있는 참가자를 정리한다 (핸드 중이면 엔진의 시간 초과 처리가 맡는다)
function reapIfNeverConnected(room, id) {
  setTimeout(() => {
    const t = room.table, i = t.idx(id);
    if (i < 0 || t.seats[i].connected || t.phase === 'hand') return;
    for (const [k, v] of room.tokens) if (v === id) room.tokens.delete(k);
    t.remove(i); checkHost(room);
  }, 60000).unref();
}
function join(room, name) {
  const id = 'p' + crypto.randomBytes(6).toString('hex'), token = crypto.randomBytes(18).toString('hex');
  const seat = room.table.sit({ id, name, connected: false });
  if (seat < 0) return null;
  room.tokens.set(token, id); room.table.changed(); reapIfNeverConnected(room, id);
  return { room: room.table.code, token };
}

function json(res, code, obj) { res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' }); res.end(JSON.stringify(obj)); }
function body(req) {
  return new Promise((ok, bad) => {
    let s = ''; req.on('data', d => { s += d; if (s.length > 4096) { bad(new Error('too big')); req.destroy(); } });
    req.on('end', () => { try { ok(s ? JSON.parse(s) : {}); } catch (e) { bad(e); } });
  });
}

async function api(req, res, route) {
  let b; try { b = await body(req); } catch { return json(res, 400, { error: '잘못된 요청' }); }
  if (!b || typeof b !== 'object' || Array.isArray(b)) return json(res, 400, { error: '잘못된 요청' });
  if (route === 'create') {
    const name = cleanName(b.name); if (!name) return json(res, 400, { error: '이름을 입력하세요.' });
    if (rooms.size >= MAX_ROOMS) return json(res, 503, { error: '서버에 방이 너무 많습니다.' });
    return json(res, 200, join(createRoom(), name));
  }
  const room = rooms.get(String(b.room || '').toUpperCase());
  if (!room) return json(res, 404, { error: '방을 찾을 수 없습니다.' });
  if (route === 'join') {
    const name = cleanName(b.name); if (!name) return json(res, 400, { error: '이름을 입력하세요.' });
    if (room.table.seats.some(p => p && p.name === name)) return json(res, 409, { error: '같은 이름이 이미 있습니다.' });
    const r = join(room, name); return r ? json(res, 200, r) : json(res, 409, { error: '자리가 꽉 찼습니다 (최대 11명).' });
  }
  if (route !== 'cmd' && route !== 'check') return json(res, 404, { error: 'not found' });
  const id = room.tokens.get(String(b.token || '')), t = room.table;
  if (!id || t.idx(id) < 0) return json(res, 403, { error: '이 방의 플레이어가 아닙니다.' });
  if (route === 'check') return json(res, 200, { ok: true });
  const isHost = t.host === id, me = t.idx(id);
  let err = null;
  switch (b.cmd) {
    case 'act': err = t.act(id, b.type, b.amount); break;
    case 'addBot': if (!isHost) err = '방장만 할 수 있습니다.'; else if (t.addBot() < 0) err = '자리가 꽉 찼습니다.'; else t.changed(); break;
    case 'kick': {
      const s = t.seats[b.seat | 0];
      if (!isHost) err = '방장만 할 수 있습니다.'; else if (!s || !s.bot) err = '봇만 내보낼 수 있습니다.'; else t.remove(b.seat | 0); break;
    }
    case 'start': if (!isHost) err = '방장만 시작할 수 있습니다.'; else if (t.phase === 'hand' || t.phase === 'between') err = '이미 진행 중입니다.'; else if (t.phase === 'over' && b.reset) t.restart(); else { t.newHand(); } break;
    case 'chips': if (!isHost || t.phase !== 'lobby' || t.handNo) err = '게임 시작 전 방장만 바꿀 수 있습니다.'; else { const v = Math.max(10000, Math.min(10000000, b.value | 0)); t.startChips = v; t.seats.forEach(p => { if (p) p.chips = v; }); t.changed(); } break;
    case 'rebuy': if (!t.rebuy(me)) err = '칩이 0일 때, 핸드 밖에서만 리바이할 수 있습니다.'; break;
    case 'leave': t.remove(me); for (const [k, v] of room.tokens) if (v === id) room.tokens.delete(k); break;
    default: err = '알 수 없는 명령';
  }
  room.last = Date.now();
  json(res, err ? 400 : 200, err ? { error: err } : { ok: true });
}

function events(req, res, q) {
  const room = rooms.get(String(q.get('room') || '').toUpperCase());
  const id = room && room.tokens.get(String(q.get('token') || ''));
  if (!id || room.table.idx(id) < 0) return json(res, 403, { error: '방 정보가 없습니다.' });
  res.writeHead(200, { 'Content-Type': 'text/event-stream; charset=utf-8', 'Cache-Control': 'no-cache, no-transform', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
  res.write('retry: 2000\n\n');
  const c = { res, id }; room.clients.add(c);
  setConnected(room, id); res.write('data: ' + JSON.stringify(room.table.view(id)) + '\n\n');
  const ping = setInterval(() => res.write(': ping\n\n'), 20000);
  req.on('close', () => { clearInterval(ping); room.clients.delete(c); setConnected(room, id); });
}

const server = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  if (req.method === 'GET' && (u.pathname === '/' || u.pathname === '/index.html')) {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
    return fs.createReadStream(INDEX).on('error', () => res.destroy()).pipe(res);
  }
  if (req.method === 'GET' && u.pathname === '/engine.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-cache' });
    return fs.createReadStream(ENGINE).on('error', () => res.destroy()).pipe(res);
  }
  if (req.method === 'GET' && u.pathname === '/events') return events(req, res, u.searchParams);
  if (req.method === 'GET' && u.pathname === '/health') return json(res, 200, { ok: true, rooms: rooms.size });
  if (req.method === 'POST' && u.pathname.startsWith('/api/')) return api(req, res, u.pathname.slice(5)).catch(e => { console.error('api error', e && e.stack || e); if (!res.headersSent) json(res, 500, { error: '서버 오류' }); });
  json(res, 404, { error: 'not found' });
});

setInterval(() => {
  const now = Date.now();
  for (const [code, r] of rooms) if (!r.clients.size && now - r.last > IDLE_MS) { clearTimeout(r.hostTimer); r.table.destroy(); rooms.delete(code); }
}, 60000).unref();

// 한 방의 예상 못 한 오류가 모든 방을 죽이지 않게 기록만 남긴다
process.on('uncaughtException', e => console.error('uncaughtException', e && e.stack || e));
process.on('unhandledRejection', e => console.error('unhandledRejection', e && e.stack || e));
if (require.main === module) server.listen(PORT, () => console.log('홀덤 서버 실행 중: http://localhost:' + PORT));
module.exports = { server, rooms };
