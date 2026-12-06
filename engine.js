'use strict';
// 텍사스 홀덤 게임 엔진 — 서버가 모든 판을 진행하고, 각 플레이어에게는 자기 카드만 보여준다.
const C = globalThis.crypto || require('crypto').webcrypto;
const randomInt = n => { const a = new Uint32Array(1); C.getRandomValues(a); return a[0] % n; };
const randomHex = n => { const a = new Uint8Array(n); C.getRandomValues(a); return Array.from(a, b => b.toString(16).padStart(2, '0')).join(''); };

const SU = ['♠', '♥', '♦', '♣'], RN = { 10: '10', 11: 'J', 12: 'Q', 13: 'K', 14: 'A' };
const CAT = ['하이카드', '원페어', '투페어', '트리플', '스트레이트', '플러시', '풀하우스', '포카드', '스트레이트 플러시'];
// 블라인드 단계 (10핸드마다 한 단계). 시작 칩 100,000 기준으로 처음 100BB 깊이에서 시작한다
const BL = [[500, 1000], [1000, 2000], [1500, 3000], [2500, 5000], [5000, 10000], [7500, 15000], [10000, 20000], [15000, 30000], [20000, 40000], [30000, 60000], [50000, 100000]];
const BOT_NAMES = ['민준', '서연', '지호', '하은', '도윤', '수아'];
const MAX = 11, HANDS_PER_LEVEL = 10;

const rn = r => RN[r] || String(r);
const fmt = c => rn(c.r) + SU[c.s];
const cid = c => c.r * 4 + c.s;
const fullDeck = () => { const d = []; for (let r = 2; r <= 14; r++) for (let s = 0; s < 4; s++) d.push({ r, s }); return d; };
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; }

function eval5(c) {
  const rs = c.map(x => x.r).sort((a, b) => b - a), fl = c.every(x => x.s === c[0].s), u = [...new Set(rs)];
  let st = 0; if (u.length === 5) { if (u[0] - u[4] === 4) st = u[0]; else if (u[0] === 14 && u[1] === 5) st = 5; }
  const cnt = {}; rs.forEach(r => cnt[r] = (cnt[r] || 0) + 1);
  const g = Object.entries(cnt).map(([r, n]) => [+r, n]).sort((a, b) => b[1] - a[1] || b[0] - a[0]), k0 = g.map(x => x[0]);
  let cat, k;
  if (st && fl) { cat = 8; k = [st]; } else if (g[0][1] === 4) { cat = 7; k = k0; } else if (g[0][1] === 3 && g[1][1] === 2) { cat = 6; k = k0; }
  else if (fl) { cat = 5; k = rs; } else if (st) { cat = 4; k = [st]; } else if (g[0][1] === 3) { cat = 3; k = k0; }
  else if (g[0][1] === 2 && g[1][1] === 2) { cat = 2; k = k0; } else if (g[0][1] === 2) { cat = 1; k = k0; } else { cat = 0; k = rs; }
  let v = cat; for (let i = 0; i < 5; i++) v = v * 15 + (k[i] || 0); return v;
}
const CMB = {};
function combos(n) { if (CMB[n]) return CMB[n]; const o = [], rec = (s, a) => { if (a.length === 5) { o.push(a.slice()); return; } for (let i = s; i < n; i++) { a.push(i); rec(i + 1, a); a.pop(); } }; rec(0, []); return CMB[n] = o; }
const RL = r => r === 14 ? 'A' : r === 13 ? 'K' : r === 12 ? 'Q' : r === 11 ? 'J' : String(r);
// 족보 이름에 어떤 숫자인지 덧붙인다: "K 원페어", "A 하이카드", "9 하이 스트레이트" …
function describe(c5, cat) {
  const rs = c5.map(x => x.r), cnt = {}; rs.forEach(r => cnt[r] = (cnt[r] || 0) + 1);
  const g = Object.entries(cnt).map(([r, n]) => [+r, n]).sort((a, b) => b[1] - a[1] || b[0] - a[0]);
  const top = Math.max(...rs), wheel = top === 14 && rs.includes(5) && rs.includes(2), st = wheel ? 5 : top;
  switch (cat) {
    case 0: return RL(top) + ' 하이카드';
    case 1: return RL(g[0][0]) + ' 원페어';
    case 2: return RL(g[0][0]) + '·' + RL(g[1][0]) + ' 투페어';
    case 3: return RL(g[0][0]) + ' 트리플';
    case 4: return RL(st) + ' 하이 스트레이트';
    case 5: return RL(top) + ' 하이 플러시';
    case 6: return RL(g[0][0]) + ' 풀하우스 (' + RL(g[1][0]) + ' 페어)';
    case 7: return RL(g[0][0]) + ' 포카드';
    default: return st === 14 ? '로열 플러시' : RL(st) + ' 하이 스트레이트 플러시';
  }
}
function best(cards) { let bv = -1, bc = null; for (const ix of combos(cards.length)) { const h = ix.map(i => cards[i]), v = eval5(h); if (v > bv) { bv = v; bc = h; } } const cat = Math.floor(bv / 759375); return { v: bv, cards: bc, name: CAT[cat], desc: describe(bc, cat) }; }
function equity(hand, bd, nOpp, iters) {
  const used = new Set(hand.concat(bd).map(cid)), rest = fullDeck().filter(c => !used.has(cid(c))), need = 5 - bd.length + 2 * nOpp;
  let win = 0;
  for (let t = 0; t < iters; t++) {
    for (let i = 0; i < need; i++) { const j = i + Math.floor(Math.random() * (rest.length - i)); [rest[i], rest[j]] = [rest[j], rest[i]]; }
    const b = bd.concat(rest.slice(0, 5 - bd.length)), me = best(hand.concat(b)).v; let k = 5 - bd.length, res = 1;
    for (let o = 0; o < nOpp; o++) { const v = best([rest[k], rest[k + 1]].concat(b)).v; k += 2; if (v > me) { res = 0; break; } if (v === me) res = .5; }
    win += res;
  }
  return win / iters;
}

// 시작 핸드 169가지를 '상대 1명이 무작위 핸드일 때의 승률' 순으로 정렬한 순위 (몬테카를로, 핸드당 250만 판).
// 같은 방식으로 계산한 공개 순위표와 상위권이 일치한다 (AA 85.2%, KK 82.4%, QQ 79.9% … 32o 32.3%).
const HAND_ORDER = (
  'AA KK QQ JJ TT 99 88 AKs 77 AQs AJs AKo ATs ' +
  'AQo AJo KQs 66 A9s ATo KJs A8s KTs KQo A7s A9o KJo ' +
  '55 QJs K9s A5s A6s A8o KTo QTs A4s A7o K8s A3s QJo ' +
  'K9o A5o A6o Q9s K7s JTs A2s QTo 44 A4o K6s Q8s K8o ' +
  'A3o K5s J9s Q9o JTo K7o K4s A2o Q7s K6o K3s T9s J8s ' +
  '33 Q6s Q8o K5o J9o K2s Q5s T8s J7s K4o Q4s Q7o T9o ' +
  'J8o K3o Q6o Q3s 98s T7s J6s K2o 22 Q2s Q5o J5s J7o ' +
  'T8o 97s Q4o J4s T6s J3s Q3o 98o T7o 87s J6o 96s J2s ' +
  'Q2o T5s J5o T4s 97o 86s J4o T6o 95s T3s 76s J3o 87o ' +
  'T2s 85s 96o J2o T5o 94s 75s T4o 93s 86o 65s 84s 95o ' +
  'T3o 92s 76o 74s T2o 85o 54s 64s 83s 94o 75o 82s 73s ' +
  '93o 65o 53s 63s 84o 92o 43s 74o 54o 72s 64o 52s 62s ' +
  '83o 82o 42s 73o 53o 63o 32s 43o 72o 52o 62o 42o 32o'
).split(' ');
const HAND_INFO = (() => {
  const m = {}; let cum = 0;
  HAND_ORDER.forEach((k, i) => { cum += k.length === 2 ? 6 : k[2] === 's' ? 4 : 12; m[k] = { rank: i + 1, topPct: cum / 1326 * 100 }; });
  return m;
})();
const RK = '23456789TJQKA';
// 내 두 장 → { key:'AKs', rank:4, of:169, topPct:3.5 }
function startingRank(c1, c2) {
  if (!c1 || !c2) return null;
  const hi = Math.max(c1.r, c2.r), lo = Math.min(c1.r, c2.r);
  const key = RK[hi - 2] + RK[lo - 2] + (hi === lo ? '' : c1.s === c2.s ? 's' : 'o');
  const i = HAND_INFO[key]; return i ? { key, rank: i.rank, of: HAND_ORDER.length, topPct: i.topPct } : null;
}

const live = p => p && p.inHand;
const canAct = p => live(p) && !p.folded && !p.allIn;

class Table {
  constructor(code, onChange, opts = {}) {
    Object.assign(this, {
      code, onChange, seats: Array(MAX).fill(null), phase: 'lobby', handNo: 0, dealer: -1, board: [], deck: [],
      cur: -1, curBet: 0, minRaise: 20, sb: 10, bb: 20, street: 0, log: [], result: '', timer: null, deadline: 0, nextAt: 0,
      startChips: 100000, turnSecs: +opts.turnSecs > 0 ? +opts.turnSecs : 30, host: null, fast: !!opts.fast,
    });
  }
  changed() { if (this.onChange) this.onChange(); }
  addLog(t, h) { this.log.push({ t, h: !!h }); if (this.log.length > 80) this.log.shift(); }
  idx(id) { return this.seats.findIndex(p => p && p.id === id); }
  nextIdx(i, f) { for (let k = 1; k <= MAX; k++) { const j = (i + k) % MAX; if (f(this.seats[j])) return j; } return -1; }
  pot() { return this.seats.reduce((a, p) => a + (p ? p.total : 0), 0); }
  delay(ms) { return this.fast ? 0 : ms; }

  sit(player) {
    const i = this.seats.findIndex(s => !s); if (i < 0) return -1;
    this.seats[i] = Object.assign({ chips: this.startChips, inHand: false, hand: [], bet: 0, total: 0, folded: true, allIn: false, acted: false, last: '', win: false, won: 0, res: null, connected: true }, player);
    if (!player.bot && !this.host) this.host = player.id;
    this.addLog(player.name + (player.bot ? ' (봇) 착석' : ' 입장'));
    return i;
  }
  addBot() {
    const used = new Set(this.seats.filter(Boolean).map(p => p.name));
    const name = BOT_NAMES.find(n => !used.has(n)) || ('봇' + randomInt(100));
    return this.sit({ id: 'b' + randomHex(4), name, bot: true, agg: 0.8 + Math.random() * 0.5 });
  }
  remove(i) {
    const p = this.seats[i]; if (!p) return;
    if (this.host === p.id) { const h = this.seats.find(q => q && q !== p && !q.bot && !q.leaving); this.host = h ? h.id : null; }
    if (this.phase === 'hand' && live(p)) {
      p.leaving = true;
      if (!p.folded) {
        if (this.cur === i) return this.doAct(p, 'fold');
        p.folded = true; p.last = '퇴장'; this.addLog(p.name + ' 퇴장 (폴드)'); this.step();
      }
    } else { this.seats[i] = null; this.addLog(p.name + ' 퇴장'); }
    this.changed();
  }
  restart() {
    clearTimeout(this.timer);
    this.seats.forEach(p => { if (p) Object.assign(p, { chips: this.startChips, inHand: false, folded: true, hand: [], bet: 0, total: 0, last: '', win: false }); });
    this.handNo = 0; this.dealer = -1; this.log = []; this.addLog('새 게임 — 각자 ' + this.startChips + '칩', 1);
    this.newHand();
  }
  rebuy(i) {
    const p = this.seats[i];
    if (!p || p.chips > 0 || (this.phase === 'hand' && live(p) && !p.folded)) return false;
    p.chips = this.startChips; this.addLog(p.name + ' 리바이 ' + this.startChips, 1);
    if (this.phase === 'over') this.phase = 'lobby';
    this.changed(); return true;
  }

  newHand() {
    clearTimeout(this.timer);
    const S = this.seats;
    S.forEach((p, i) => { if (p && p.leaving) S[i] = null; });
    S.forEach(p => { if (p && p.inHand && p.chips <= 0) this.addLog(p.name + ' 칩 소진', 1); });
    const elig = p => p && p.chips > 0;
    if (S.filter(elig).length < 2 || !S.some(p => elig(p) && !p.bot)) {
      this.phase = 'over'; this.cur = -1; this.deadline = 0;
      const w = S.filter(elig);
      this.result = w.length === 1 ? w[0].name + ' 우승!' : '사람 플레이어가 2명 이상(또는 봇 포함 2자리 이상) 칩을 가지고 있어야 합니다.';
      S.forEach(p => { if (p) p.inHand = false; });
      this.addLog(this.result, 1); return this.changed();
    }
    this.handNo++;
    const lvl = Math.min(BL.length - 1, Math.floor((this.handNo - 1) / HANDS_PER_LEVEL));
    [this.sb, this.bb] = BL[lvl];
    if (this.handNo > 1 && (this.handNo - 1) % HANDS_PER_LEVEL === 0) this.addLog('블라인드 인상: ' + this.sb + '/' + this.bb, 1);
    this.deck = shuffle(fullDeck()); this.board = []; this.street = 0; this.result = ''; this.phase = 'hand';
    S.forEach(p => { if (p) Object.assign(p, { inHand: elig(p), hand: [], bet: 0, total: 0, folded: !elig(p), allIn: false, acted: false, last: '', win: false, won: 0, res: null }); });
    this.dealer = this.nextIdx(this.dealer < 0 ? randomInt(MAX) : this.dealer, live);
    const n = S.filter(live).length, sI = n === 2 ? this.dealer : this.nextIdx(this.dealer, live), bI = this.nextIdx(sI, live);
    this.put(S[sI], this.sb); S[sI].last = 'SB'; this.put(S[bI], this.bb); S[bI].last = 'BB';
    for (let r = 0; r < 2; r++) { let i = this.dealer; do { i = this.nextIdx(i, live); S[i].hand.push(this.deck.pop()); } while (i !== this.dealer); }
    this.curBet = this.bb; this.minRaise = this.bb; this.cur = this.nextIdx(bI, canAct);
    this.addLog('— 핸드 #' + this.handNo + ' · 딜러 ' + S[this.dealer].name + ' · 블라인드 ' + this.sb + '/' + this.bb + ' —', 1);
    this.step();
  }
  put(p, a) { a = Math.min(a, p.chips); p.chips -= a; p.bet += a; p.total += a; if (p.chips === 0) p.allIn = true; }
  roundDone() { const a = this.seats.filter(canAct); return a.every(p => p.bet === this.curBet && (p.acted || a.length === 1)); }
  step() {
    clearTimeout(this.timer); this.deadline = 0;
    if (this.seats.filter(p => live(p) && !p.folded).length === 1) return this.finish();
    if (this.roundDone()) return this.endStreet();
    const p = this.seats[this.cur];
    if (p.bot) this.timer = setTimeout(() => this.botAct(p), this.delay(900));
    else this.armTurn(p, p.connected ? this.turnSecs : 8);
    this.changed();
  }
  armTurn(p, secs) {
    clearTimeout(this.timer);
    this.deadline = Date.now() + secs * 1000;
    this.timer = setTimeout(() => { if (this.seats[this.cur] === p) { p.timeouts = (p.timeouts || 0) + 1; this.doAct(p, this.curBet === p.bet ? 'call' : 'fold'); } }, this.delay(secs * 1000));
  }
  // 차례인 사람의 연결이 끊기면 남은 시간을 8초로 줄인다 (모두가 30초씩 기다리지 않게)
  disconnected(i) {
    const p = this.seats[i];
    if (!p || p.bot || this.phase !== 'hand' || this.cur !== i || !this.deadline || this.deadline - Date.now() <= 8000) return;
    this.armTurn(p, 8); this.changed();
  }
  // 사람 플레이어의 액션 (검증 포함)
  act(id, type, amount) {
    const i = this.idx(id);
    if (this.phase !== 'hand' || i < 0 || i !== this.cur) return '지금은 내 차례가 아닙니다.';
    const p = this.seats[i];
    if (!['fold', 'call', 'raise'].includes(type)) return '잘못된 액션';
    p.timeouts = 0;
    if (type === 'raise') {
      const max = p.bet + p.chips, min = Math.min(max, this.curBet + this.minRaise);
      let to = Math.floor(Number(amount)); if (!Number.isFinite(to)) return '금액 오류';
      if (max <= this.curBet || p.acted) type = 'call'; else to = Math.max(min, Math.min(max, to));
      return this.doAct(p, type, to), null;
    }
    this.doAct(p, type); return null;
  }
  doAct(p, type, to) {
    const toCall = this.curBet - p.bet, before = this.curBet;
    if (type === 'fold') { p.folded = true; p.last = '폴드'; this.addLog(p.name + ': 폴드'); }
    else if (type === 'call') {
      this.put(p, toCall);
      p.last = toCall === 0 ? '체크' : p.allIn ? '올인' : '콜';
      this.addLog(p.name + ': ' + (toCall === 0 ? '체크' : '콜 ' + p.bet + (p.allIn ? ' (올인)' : '')));
    } else {
      to = Math.min(to, p.bet + p.chips); this.put(p, to - p.bet); const inc = p.bet - this.curBet;
      // 최소 레이즈 이상일 때만 액션을 다시 연다 (짧은 올인은 재레이즈 권한을 열지 않음)
      if (inc >= this.minRaise) { this.minRaise = inc; this.seats.forEach(q => { if (q && q !== p) q.acted = false; }); }
      this.curBet = Math.max(this.curBet, p.bet);
      p.last = p.allIn ? '올인' : (before === 0 ? '벳' : '레이즈'); this.addLog(p.name + ': ' + p.last + ' ' + p.bet);
    }
    p.acted = true; this.cur = this.nextIdx(this.seats.indexOf(p), canAct); this.step();
  }
  endStreet() {
    clearTimeout(this.timer);
    this.seats.forEach(p => { if (p) { p.bet = 0; p.acted = false; if (canAct(p)) p.last = ''; } }); this.curBet = 0; this.minRaise = this.bb;
    if (this.street === 3) return this.showdown();
    this.street++;
    if (this.street === 1) this.board.push(this.deck.pop(), this.deck.pop(), this.deck.pop()); else this.board.push(this.deck.pop());
    this.addLog(['', '플랍', '턴', '리버'][this.street] + ': ' + this.board.map(fmt).join(' '));
    this.cur = this.nextIdx(this.dealer, canAct);
    if (this.seats.filter(canAct).length <= 1) { this.cur = -1; this.deadline = 0; this.changed(); this.timer = setTimeout(() => this.endStreet(), this.delay(1300)); return; }
    this.step();
  }
  award(ws, amt) {
    // 나머지 칩은 딜러 왼쪽부터
    const order = ws.slice().sort((a, b) => ((this.seats.indexOf(a) - this.dealer - 1 + MAX) % MAX) - ((this.seats.indexOf(b) - this.dealer - 1 + MAX) % MAX));
    const sh = Math.floor(amt / ws.length); let rem = amt - sh * ws.length;
    order.forEach(w => { const a = sh + (rem-- > 0 ? 1 : 0); w.chips += a; w.won += a; w.win = true; });
  }
  finish() {
    const w = this.seats.find(p => live(p) && !p.folded); this.award([w], this.pot());
    this.endHand(w.name + '이(가) 팟 ' + w.won + '을 가져갑니다.', 3500);
  }
  showdown() {
    this.street = 4; const con = this.seats.filter(p => live(p) && !p.folded);
    con.forEach(p => { p.res = best(p.hand.concat(this.board)); p.last = p.res.desc; this.addLog(p.name + ': ' + p.hand.map(fmt).join(' ') + ' — ' + p.res.desc); });
    const lv = [...new Set(this.seats.filter(live).map(p => p.total).filter(t => t > 0))].sort((a, b) => a - b); let prev = 0;
    for (const L of lv) {
      let amt = 0; this.seats.forEach(p => { if (p) amt += Math.max(0, Math.min(p.total, L) - prev); }); prev = L;
      let el = con.filter(p => p.total >= L); if (!el.length) el = con;
      const top = Math.max(...el.map(p => p.res.v)); this.award(el.filter(p => p.res.v === top), amt);
    }
    this.endHand('쇼다운: ' + con.filter(p => p.win).map(p => p.name + ' +' + p.won + ' (' + p.res.desc + ')').join(', '), 7000);
  }
  endHand(msg, ms) {
    clearTimeout(this.timer);
    this.phase = 'between'; this.cur = -1; this.deadline = 0; this.result = msg; this.addLog(msg, 1);
    // 연속 타임아웃 2회면 자리 비움으로 간주하고 내보낸다
    this.seats.forEach((p, i) => { if (p && !p.bot && p.timeouts >= 2) { this.addLog(p.name + ' 자리 비움으로 퇴장', 1); this.seats[i] = null; if (this.host === p.id) { const h = this.seats.find(q => q && !q.bot); this.host = h ? h.id : null; } } });
    this.nextAt = Date.now() + this.delay(ms);
    this.timer = setTimeout(() => this.newHand(), this.delay(ms));
    this.changed();
  }
  botAct(p) {
    if (this.seats[this.cur] !== p || this.phase !== 'hand') return;
    const toCall = this.curBet - p.bet, opp = this.seats.filter(q => live(q) && !q.folded && q !== p).length, pot = this.pot();
    let eq = equity(p.hand, this.board, opp, this.fast ? 30 : 260);
    eq *= 1 - .25 * Math.min(1, toCall / Math.max(pot, 1));
    const fair = 1 / (opp + 1), str = eq / fair, odds = toCall / (pot + toCall), r = Math.random(), a = p.agg, stack = p.bet + p.chips;
    // 반올림해도 최소 레이즈보다 작아지지 않게 한다 (올림 후 하한 적용)
    const size = f => Math.min(stack, Math.max(this.curBet + this.minRaise, Math.ceil((this.curBet + Math.max(this.minRaise, (pot + toCall) * f)) / this.sb) * this.sb));
    if (toCall === 0) {
      if (str > 2.2 && r < .15 * a) return this.doAct(p, 'raise', stack);
      if ((str > 1.35 && r < .65 * a) || r < .07 * a) return this.doAct(p, 'raise', size(.45 + Math.random() * .5));
      return this.doAct(p, 'call');
    }
    if (eq < odds * .95 && !(r < .04 * a) && toCall > this.bb / 2) return this.doAct(p, 'fold');
    if (stack > this.curBet && !p.acted) { // 짧은 올인 뒤에는 재레이즈 불가
      if (str > 2.4 && r < .25 * a) return this.doAct(p, 'raise', stack);
      if (str > 1.6 && r < .45 * a) return this.doAct(p, 'raise', size(.6 + Math.random() * .5));
    }
    this.doAct(p, 'call');
  }

  // 플레이어 한 명에게 보낼 화면 상태. 남의 카드는 쇼다운 때만 공개한다.
  view(id) {
    const me = this.idx(id), now = Date.now();
    const wins = new Set(); this.seats.forEach(p => { if (p && p.win && p.res) p.res.cards.forEach(c => wins.add(cid(c))); });
    const seats = this.seats.map((p, i) => {
      if (!p) return null;
      const reveal = i === me || (this.street === 4 && live(p) && !p.folded && this.phase !== 'hand');
      return {
        name: p.name, bot: !!p.bot, chips: p.chips, bet: p.bet, last: p.last, folded: p.folded, allIn: p.allIn, inHand: !!p.inHand,
        win: p.win, won: p.won, connected: p.bot || p.connected, host: p.id === this.host,
        cards: p.inHand ? p.hand.map(c => reveal ? { ...c, hi: this.street === 4 && p.win && wins.has(cid(c)) } : null) : [],
      };
    });
    const v = {
      code: this.code, phase: this.phase, handNo: this.handNo, sb: this.sb, bb: this.bb, pot: this.pot(), street: this.street,
      board: this.board.map(c => ({ ...c, hi: this.street === 4 && wins.has(cid(c)) })), dealer: this.dealer, cur: this.cur,
      turnIn: this.deadline ? Math.max(0, this.deadline - now) : 0, nextIn: this.phase === 'between' ? Math.max(0, this.nextAt - now) : 0,
      seats, me, isHost: this.host === id, result: this.result, log: this.log.slice(-40), startChips: this.startChips,
    };
    const p = this.seats[me];
    if (p && this.phase === 'hand' && me === this.cur) {
      const max = p.bet + p.chips;
      v.turn = { toCall: Math.min(this.curBet - p.bet, p.chips), allInCall: this.curBet - p.bet >= p.chips, curBet: this.curBet, min: Math.min(max, this.curBet + this.minRaise), max, canRaise: !p.acted && max > this.curBet && this.seats.some(q => q && q !== p && canAct(q)), sb: this.sb, bb: this.bb };
    }
    if (p && live(p) && p.hand.length) { const b = this.board.length >= 3 ? best(p.hand.concat(this.board)) : null; v.myHand = b ? b.name : null; v.myDesc = b ? b.desc : null; }
    return v;
  }
  // 방장 이어받기용: 게임 전체 상태를 직렬화/복원한다 (타이머는 복원 후 resume()으로 다시 건다)
  snapshot() {
    const o = {};
    for (const k of ['code', 'seats', 'phase', 'handNo', 'dealer', 'board', 'deck', 'cur', 'curBet', 'minRaise', 'sb', 'bb', 'street', 'log', 'result', 'startChips', 'turnSecs', 'host']) o[k] = this[k];
    o.nextIn = this.phase === 'between' ? Math.max(0, this.nextAt - Date.now()) : 0;
    return JSON.parse(JSON.stringify(o));
  }
  static restore(s, onChange, opts) {
    const t = new Table(s.code, onChange, opts), { nextIn, ...rest } = s;
    Object.assign(t, rest); t.nextAt = Date.now() + (nextIn || 0); t.deadline = 0;
    return t;
  }
  resume() {
    clearTimeout(this.timer);
    if (this.phase === 'hand') {
      if (this.cur >= 0 && this.seats[this.cur]) return this.step();
      this.timer = setTimeout(() => this.endStreet(), this.delay(1300));
    } else if (this.phase === 'between') {
      const ms = Math.min(8000, Math.max(1500, this.nextAt - Date.now())); this.nextAt = Date.now() + ms;
      this.timer = setTimeout(() => this.newHand(), this.delay(ms));
    }
    this.changed();
  }
  destroy() { clearTimeout(this.timer); this.onChange = null; }
}

const API = { Table, best, eval5, equity, startingRank, HAND_ORDER, MAX, randomHex };
if (typeof module !== 'undefined' && module.exports) module.exports = API; else globalThis.HoldemEngine = API;
