/* ============================================================
   Модуль F_p / F_p module: curve over a finite field, ECDLP,
   the secp256k1 family. Bilingual (S.lang = 'ru' | 'en').
   ============================================================ */
(function () {
'use strict';
const A = window.APP, S = A.S, COL = A.COL, mod1 = A.mod1, clamp = A.clamp, ease = A.ease;
const { FpCurve, O, isPrime, SECP, secpCheck } = window.FpMath;
const $ = id => document.getElementById(id);
if (!S.lang) S.lang = 'ru';

// ---------- strings ----------------------------------------------------------
const L = window.FP_STRINGS;
function t(key, ...args) {
  const d = L[S.lang] || L.ru; let s = d[key]; if (s === undefined) s = L.ru[key];
  if (typeof s === 'function') return s(...args);
  return s;
}
function sub(n) { return String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[+d]); }

const PRESETS = { like: [43, 67, 79, 97, 163, 211, 349, 433, 577], anom: [61, 127, 397, 547], ss: [59, 101, 113, 227] };
const F = S.fp = { p: 97, a: 0, b: 7, curve: null, mode: 'add', P: null, Q: null, k: 23, gsel: null,
  view: { zoom: 1, px: 0, py: 0 }, planCache: null, bsgsCache: null, bitsCache: null, inflCache: null, bitColor: null };
const UNIT = { add: 2.2, kg: 2.6, log: 1.1, endo: 2.6, bits: 2.4 };
const CB = { baby: '#ffa94d', giant: '#3bc9db', endo: '#f783ac', tower: '#a9e34b', alt: '#da77f2', peel: '#63e6be', bit0: '#4dabf7', bit1: '#ffd43b' };
const LAM_TUBE = 12;

// ---------- curve & points ---------------------------------------------------
function setCurve(p, a, b, keep) {
  F.p = p; F.a = a; F.b = b;
  F.curve = new FpCurve(p, a, b, F.gsel ? F.gsel.x : null, F.gsel ? F.gsel.y : null);
  if (F.gsel) { const g = F.curve.pt(F.gsel.x, F.gsel.y); if (g) F.curve.setG(g.x, g.y); else F.gsel = null; }
  F.planCache = null; F.bsgsCache = null; F.bitsCache = null; F.inflCache = null;
  const C = F.curve;
  if (!C.G) { F.P = F.Q = null; return; }
  const keepPt = q => (keep && q) ? C.pt(q.x, q.y) : null;
  F.P = keepPt(F.P) || C.G;
  F.Q = keepPt(F.Q) || pickQ(C, F.P);
  if (C.n > 2) F.k = clamp(F.k, 2, C.n - 1); else F.k = 1;
  S.dirty = true; S.staticDirty = true;
}
function pickQ(C, P) {
  let best = null, bl = Infinity, bd = -1;
  for (const q of C.points) {
    if (q === P || q.x === P.x || !Number.isFinite(q.theta)) continue;
    const d = C.add(P, q); if (d.lambda === null) continue;
    const dx = Math.abs(q.x - P.x);
    if (d.lambda < bl || (d.lambda === bl && dx > bd)) { bl = d.lambda; bd = dx; best = q; }
  }
  return best || C.mulPt(C.G, 2);
}
function cur(id) { const C = F.curve; if (id === 'G') return C.G; const q = F[id]; return (q && C.pt(q.x, q.y)) || C.G; }
function getPlan() {
  const C = F.curve, key = [C.p, C.a, C.b, C.G.x, C.G.y, F.k].join('|');
  if (F.planCache && F.planCache.key === key) return F.planCache.plan;
  const plan = C.plan(C.G, F.k); F.planCache = { key, plan }; return plan;
}
function getBsgs() {
  const C = F.curve, key = [C.p, C.a, C.b, C.G.x, C.G.y, F.k].join('|');
  if (F.bsgsCache && F.bsgsCache.key === key) return F.bsgsCache.r;
  const Q = C.mulPt(C.G, F.k), r = C.bsgs(Q); r.Q = Q; r.k = F.k;
  F.bsgsCache = { key, r }; return r;
}
function curveKey() { const C = F.curve; return [C.p, C.a, C.b, C.G.x, C.G.y].join('|'); }
function getBits() {
  const key = curveKey() + '|' + F.k;
  if (F.bitsCache && F.bitsCache.key === key) return F.bitsCache.plan;
  const plan = F.curve.bitPlan(F.k); F.bitsCache = { key, plan }; return plan;
}
function getInfl() {
  const key = curveKey();
  if (F.inflCache && F.inflCache.key === key) return F.inflCache.st;
  const st = F.curve.bitInfluence(); F.inflCache = { key, st }; return st;
}
// фазы режима «биты»: башня (L−1 удвоений), сумма (L битов), сдвиг бита (L), снятие битов (L, если n нечётно)
function bitsPhases(pl) {
  const L = pl.L, list = [];
  let s = 0;
  const push = (id, len) => { if (len > 0) { list.push({ id, start: s, len }); s += len; } };
  push('tower', L - 1); push('sum', L); push('flip', L); push('peel', pl.nOdd ? L : 0);
  return { list, total: Math.max(1, s), L };
}
function modeInfo() {
  const m = F.mode, title = t('mode_' + m); let T = 3;
  if (!F.curve || !F.curve.G) return { T: 1, unitSec: 2, title };
  if (m === 'kg') T = Math.max(1, getPlan().ops.length);
  else if (m === 'log') { const r = getBsgs(); T = r.m + (r.found ? r.found.i + 1 : r.giant.length) + 1; }
  else if (m === 'bits') T = bitsPhases(getBits()).total;
  return { T, unitSec: UNIT[m], title };
}

// ---------- frames -----------------------------------------------------------
function newFrame(tt) { return { t: tt, fp: true, ncomp: 1, base: [], lines: [], inters: [], refl: [], results: [], marks: [], arrows: [], group: [], arcs: [], caption: '', phase: '', det: null }; }
const gm = (id, pt, color, label, alpha) => (pt && !pt.isO && Number.isFinite(pt.theta)) ? { id, theta: pt.theta, comp: 0, color, label, alpha: alpha === undefined ? 1 : alpha } : null;
function pushG(fr, m) { if (m) fr.group.push(m); }
const lg = pt => pt.isO ? 0 : pt.log;
function frameEmpty(tt, msg) { const fr = newFrame(tt); fr.phase = msg; fr.caption = msg; return fr; }

function frameAdd(tt) {
  const C = F.curve, P = cur('P'), Q = cur('Q'), det = C.add(P, Q), n = C.n;
  const ph = Math.min(2, Math.floor(tt)), f = clamp(tt - ph, 0, 1), fr = newFrame(tt);
  const same = P === Q, tangent = det.kind === 'tangent';
  fr.P = P; fr.Q = Q; fr.det = det;
  fr.base.push({ id: 'P', pt: P, color: COL.P, label: 'P', drag: true });
  fr.base.push({ id: 'Q', pt: Q, color: COL.Q, label: same ? t('lab_QeqP') : 'Q', drag: true });
  fr.lines.push({ id: 'L', P, lam: det.lambda, vertical: det.vertical, progress: ph >= 1 ? 1 : ease(f), color: tangent ? '#ffe066' : COL.line, kind: det.kind, alpha: 1 });
  const sumLabel = same ? t('lab_2P') : t('lab_sum'), interLabel = same ? t('lab_PP') : t('lab_PQ');
  if (det.vertical) {
    if (ph >= 1) fr.results.push({ id: 'S', pt: O, label: sumLabel + t('eqO'), color: COL.S, alpha: ph === 1 ? ease(f) : 1, isO: true, x: P.x });
    fr.phase = t('add_vert_phase', ph, P.x); fr.caption = t('add_vert_cap', P.x);
  } else {
    if (ph >= 1) fr.inters.push({ id: 'X', pt: det.R, label: interLabel, color: COL.X, alpha: ph === 1 ? ease(f) : 1 });
    if (ph >= 2) {
      fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: ease(f), color: COL.S, alpha: 1 });
      fr.results.push({ id: 'S', pt: det.S, label: sumLabel, color: COL.S, alpha: f >= 0.999 ? 1 : 0.35 + 0.65 * ease(f) });
    }
    const lname = tangent ? t('tangentP') : t('secantPQ');
    fr.phase = t('add_phase', ph, lname, det.lambda, C.p, { label: interLabel, x: det.R.x, y: det.R.y }, sumLabel, det.S);
    fr.caption = [t('add_cap1', lname, det, C.p, LAM_TUBE), t('add_cap2', det, C.p, interLabel), t('add_cap3', sumLabel, det.S, lg(P), lg(Q), n, lg(det.S))][ph];
  }
  pushG(fr, gm('P', P, COL.P, 'P')); if (!same) pushG(fr, gm('Q', Q, COL.Q, 'Q'));
  if (ph >= 1 && !det.S.isO) pushG(fr, gm('S', det.S, COL.S, sumLabel, ph === 1 ? ease(f) : 1));
  if (Number.isFinite(P.theta)) { fr.arcs.push({ from: 0, to: P.theta, color: COL.P, r: 0 }); if (Number.isFinite(Q.theta)) fr.arcs.push({ from: P.theta, to: P.theta + Q.theta, color: COL.Q, r: 1 }); }
  return fr;
}

function frameKg(tt) {
  const C = F.curve, plan = getPlan(), ops = plan.ops, G = plan.G, n = ops.length, fr = newFrame(tt);
  if (!n) { fr.base.push({ id: 'G', pt: G, color: COL.P, label: 'G', drag: true }); fr.phase = t('kg_k1'); fr.plan = plan; return fr; }
  tt = clamp(tt, 0, n);
  const step = Math.min(n - 1, Math.floor(tt)), f = clamp(tt - step, 0, 1), op = ops[step], det = op.det;
  fr.P = G; fr.det = det; fr.plan = plan; fr.step = step; fr.f = f; fr.op = op;
  fr.base.push({ id: 'G', pt: G, color: COL.P, label: 'G', drag: true });
  for (let j = 0; j < step; j++) { const o = ops[j]; if (!o.out.isO) fr.results.push({ id: 'K' + j, pt: o.out, label: o.mOut + 'G', color: COL.S, alpha: j === step - 1 ? 1 : 0.6, hue: true }); }
  const lineProg = ease(f / 0.4), interA = ease((f - 0.35) / 0.2), reflP = ease((f - 0.55) / 0.4), outLabel = op.mOut + 'G';
  if (op.A.isO) fr.results.push({ id: 'S', pt: op.out, label: outLabel + (op.out.isO ? t('eqO') : t('eqG')), color: COL.S, alpha: 1, isO: op.out.isO, x: G.x });
  else {
    fr.lines.push({ id: 'L', P: op.A, lam: det.lambda, vertical: det.vertical, progress: lineProg, color: op.type === 'dbl' ? '#ffe066' : COL.line, kind: det.kind, alpha: 1 });
    if (det.vertical) { if (f > 0.35) fr.results.push({ id: 'S', pt: O, label: outLabel + t('eqO'), color: COL.S, alpha: interA, isO: true, x: op.A.x }); }
    else {
      if (f > 0.35) fr.inters.push({ id: 'X', pt: det.R, label: '−' + outLabel, color: COL.X, alpha: interA });
      if (f > 0.55) { fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: reflP, color: COL.S, alpha: 1 }); fr.results.push({ id: 'S', pt: det.S, label: outLabel, color: COL.S, alpha: f >= 0.999 ? 1 : 0.3 + 0.7 * reflP, hue: true }); }
    }
  }
  const what = op.type === 'dbl' ? t('kg_dbl', op.mIn, op.mOut) : t('kg_addg', op.mIn, op.mOut);
  fr.phase = t('kg_phase', step + 1, n, what);
  fr.caption = t('kg_cap', plan.k, plan.bits, op.bit + 1, plan.bits[op.bit], op.type === 'dbl', det.lambda === null ? '—' : det.lambda, op.mOut, lg(G), C.n);
  pushG(fr, gm('G', G, COL.P, 'G'));
  for (let j = 0; j <= step; j++) { const o = ops[j]; if (o.out.isO || (j === step && f <= 0.55)) continue; pushG(fr, gm('K' + j, o.out, COL.S, o.mOut + 'G', j === step ? reflP : 1)); }
  if (!op.A.isO && Number.isFinite(op.A.theta)) fr.arcs.push({ from: op.A.theta, to: op.A.theta + (op.type === 'dbl' ? op.A.theta : G.theta), color: op.type === 'dbl' ? '#ffe066' : COL.Q, r: 1 });
  return fr;
}

function frameLog(tt) {
  const C = F.curve, r = getBsgs(), m = r.m, G = C.G, Q = r.Q, n = C.n, fr = newFrame(tt);
  const gi = r.found ? r.found.i : r.giant.length - 1, T = m + gi + 2;
  tt = clamp(tt, 0, T);
  fr.bsgs = r; fr.P = G; fr.Q = Q;
  fr.base.push({ id: 'G', pt: G, color: COL.P, label: 'G', drag: true });
  fr.results.push({ id: 'Q', pt: Q, label: t('log_Qlabel'), color: COL.Q, alpha: 1, isO: Q.isO, x: G.x });
  let phase, caption;
  const nb = tt < m ? Math.floor(tt) : m - 1, fb = tt < m ? clamp(tt - Math.floor(tt), 0, 1) : 1;
  for (let j = 1; j <= nb && j < m; j++) fr.marks.push({ pt: r.baby[j], color: CB.baby, label: t('log_jG', j), shape: 'square', alpha: j === nb ? 0.4 + 0.6 * ease(fb) : 1 });
  if (tt < m) { phase = t('log_baby_phase', Math.min(nb, m - 1), m); caption = t('log_baby_cap', n, m); }
  else {
    const ig = Math.min(gi, Math.floor(tt - m)), fg = tt >= T - 1 ? 1 : clamp(tt - m - Math.floor(tt - m), 0, 1);
    for (let i = 0; i <= ig; i++) {
      const Y = r.giant[i], last = i === ig;
      fr.marks.push({ pt: Y, color: CB.giant, label: i === 0 ? 'Q' : t('log_Qi', i, m), shape: 'ring', alpha: last ? 1 : 0.45 });
      if (i > 0) fr.arrows.push({ from: r.giant[i - 1], to: Y, color: CB.giant, alpha: last ? 0.9 : 0.3, progress: last ? ease(fg) : 1 });
      pushG(fr, gm('Y' + i, Y, CB.giant, i === 0 ? 'Q' : `Q−${i}mG`, last ? 1 : 0.45));
    }
    if (tt < T - 1 || !r.found) { phase = t('log_giant_phase', ig, gi); caption = t('log_giant_cap', m, ig); }
    else {
      const { i, j, k } = r.found, hit = r.giant[i];
      fr.marks.push({ pt: hit, color: '#ffffff', label: t('log_hit', j), shape: 'hit', alpha: 1 });
      phase = t('log_found_phase', i, m, j, k); caption = t('log_found_cap', k, m, i);
    }
  }
  fr.phase = phase; fr.caption = caption;
  pushG(fr, gm('G', G, COL.P, 'G')); pushG(fr, gm('Q', Q, COL.Q, 'Q'));
  if (nb >= 1) fr.arcs.push({ from: 0, to: Math.min(nb, m - 1) / n, color: CB.baby, r: 0 });
  return fr;
}

function frameEndo(tt) {
  const C = F.curve, P = cur('P'), fr = newFrame(tt), n = C.n;
  fr.P = P; fr.base.push({ id: 'P', pt: P, color: COL.P, label: 'P', drag: true });
  if (C.beta === null) {
    fr.phase = C.a !== 0 ? t('endo_none_a') : t('endo_none_p', C.p % 3);
    fr.caption = C.a !== 0 ? t('endo_none_cap_a') : t('endo_none_cap_p', C.N);
    pushG(fr, gm('P', P, COL.P, 'P')); return fr;
  }
  const P1 = C.phi(P), P2 = C.phi(P1), lam = C.lambda;
  const ph = Math.min(2, Math.floor(tt)), f = clamp(tt - ph, 0, 1);
  fr.endo = { P1, P2 };
  fr.arrows.push({ from: P, to: P1, color: CB.endo, alpha: 1, progress: ph >= 1 ? 1 : ease(f), horizontal: true });
  if (ph >= 1) fr.arrows.push({ from: P1, to: P2, color: CB.endo, alpha: 1, progress: ph >= 2 ? 1 : ease(f), horizontal: true });
  if (ph >= 1 || f > 0.6) fr.results.push({ id: 'E1', pt: P1, label: t('endo_l1'), color: CB.endo, alpha: ph >= 1 ? 1 : ease((f - 0.6) / 0.4) });
  if (ph >= 2 || (ph === 1 && f > 0.6)) fr.results.push({ id: 'E2', pt: P2, label: t('endo_l2'), color: CB.endo, alpha: ph >= 2 ? 1 : ease((f - 0.6) / 0.4) });
  if (ph >= 2) { const al = 0.35 * ease(f); for (const q of C.points) { if (q.y === 0 || q.y > C.p / 2) continue; const q1 = C.phi(q); if (q1 && q1 !== q) fr.arrows.push({ from: q, to: q1, color: CB.endo, alpha: al, progress: 1, horizontal: true, faint: true }); } }
  fr.phase = t('endo_phase', ph); fr.caption = t('endo_cap', ph, C, P, P1, lam, n, lg);
  pushG(fr, gm('P', P, COL.P, 'P'));
  if (ph >= 1 || f > 0.6) pushG(fr, gm('E1', P1, CB.endo, t('endo_g1')));
  if (ph >= 2 || (ph === 1 && f > 0.6)) pushG(fr, gm('E2', P2, CB.endo, t('endo_g2')));
  return fr;
}
// режим «биты»: куда уходит каждый бит ключа k в точке Q = k·G
function frameBits(tt) {
  const C = F.curve, pl = getBits(), G = C.G, n = C.n, L = pl.L, k = pl.k, fr = newFrame(tt);
  const PH = bitsPhases(pl), T = PH.total;
  tt = clamp(tt, 0, T);
  let P = PH.list[PH.list.length - 1];
  for (const x of PH.list) if (tt < x.start + x.len) { P = x; break; }
  const local = clamp(tt - P.start, 0, P.len), step = Math.min(P.len - 1, Math.floor(local)), f = clamp(local - step, 0, 1);
  fr.plan = pl; fr.phaseId = P.id; fr.step = step; fr.f = f; fr.P = G; fr.phases = PH;
  const reg = { L, bits: pl.bits, k, mode: P.id, cur: null, lit: L, alt: null, altBits: null, wrapped: false, known: L, m: null };
  fr.register = reg;
  const Tl = i => 'T' + sub(i), tw = pl.tower;
  const bitsOf = v => { const a = []; for (let i = 0; i < L; i++) a.push((v >> i) & 1); return a; };
  // хорда через A и B → пересечение → отражение → результат (ff — прогресс шага 0..1)
  const construct = (Apt, det, outLabel, outColor, lineColor, hueOut, ff) => {
    const lineProg = ease(ff / 0.4), interA = ease((ff - 0.35) / 0.2), reflP = ease((ff - 0.55) / 0.4);
    if (Apt.isO) { if (ff > 0.3) fr.results.push({ id: 'S', pt: det.S, label: outLabel, color: outColor, alpha: ease((ff - 0.3) / 0.4), hue: hueOut }); return ff > 0.3 ? ease((ff - 0.3) / 0.4) : 0; }
    fr.lines.push({ id: 'L', P: Apt, lam: det.lambda, vertical: det.vertical, progress: lineProg, color: lineColor, kind: det.kind, alpha: 1 });
    if (det.vertical) { if (ff > 0.35) fr.results.push({ id: 'S', pt: O, label: outLabel + t('eqO'), color: outColor, alpha: interA, isO: true, x: Apt.x }); return 0; }
    if (ff > 0.35) fr.inters.push({ id: 'X', pt: det.R, label: '−' + outLabel, color: COL.X, alpha: interA });
    if (ff > 0.55) { fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: reflP, color: outColor, alpha: 1 }); fr.results.push({ id: 'S', pt: det.S, label: outLabel, color: outColor, alpha: ff >= 0.999 ? 1 : 0.3 + 0.7 * reflP, hue: hueOut }); }
    return ff > 0.55 ? reflP : 0;
  };
  const towerMarks = (upto, hl, alpha) => { for (let i = 1; i <= upto && i < L; i++) { const q = tw[i].pt; if (q.isO) continue; fr.results.push({ id: 'T' + i, pt: q, label: Tl(i), color: CB.tower, alpha: i === hl ? 1 : alpha, small: i !== hl }); } };
  fr.base.push({ id: 'G', pt: G, color: COL.P, label: 'G = T₀', drag: true });
  pushG(fr, gm('G', G, COL.P, 'G'));
  let bitColor = null;
  if (P.id === 'tower') {
    const j = step, A0 = tw[j].pt, det = tw[j + 1].det;
    reg.cur = j + 1; reg.lit = 0;
    towerMarks(j, -1, 0.85);
    for (let i = 1; i <= j; i++) pushG(fr, gm('T' + i, tw[i].pt, CB.tower, Tl(i)));
    if (det) {
      const doneP = construct(A0, det, Tl(j + 1) + ' = ' + (1 << (j + 1)) + 'G', CB.tower, '#ffe066', false, f);
      if (doneP > 0 && !det.S.isO) pushG(fr, gm('T' + (j + 1), det.S, CB.tower, Tl(j + 1), doneP));
      if (Number.isFinite(A0.theta)) fr.arcs.push({ from: A0.theta, to: 2 * A0.theta, color: '#ffe066', r: 1 });
    }
    fr.phase = t('bits_tower_phase', j + 1, L - 1, j);
    fr.caption = t('bits_tower_cap', j, det ? det.lambda : '—', (1 << (j + 1)) % n, n, L);
  } else if (P.id === 'sum') {
    const i = step, s = pl.sum[i];
    reg.cur = i; reg.lit = i + 1; reg.m = s.mOut;
    towerMarks(L - 1, i, 0.4);
    for (let j = 1; j < L; j++) pushG(fr, gm('T' + j, tw[j].pt, CB.tower, Tl(j), j === i ? 1 : 0.3));
    if (!s.A.isO) { fr.results.push({ id: 'A', pt: s.A, label: s.mIn + 'G', color: COL.S, alpha: 1, hue: true }); pushG(fr, gm('A', s.A, COL.S, s.mIn + 'G')); }
    let doneP = 0;
    if (s.bit) {
      doneP = construct(s.A, s.det, s.mOut + 'G' + (s.A.isO ? ' = ' + Tl(i) : ''), COL.S, COL.line, true, f);
      if (doneP > 0 && !s.out.isO) pushG(fr, gm('S', s.out, COL.S, s.mOut + 'G', doneP));
      if (!s.A.isO && Number.isFinite(s.A.theta) && Number.isFinite(s.T.theta)) fr.arcs.push({ from: s.A.theta, to: s.A.theta + s.T.theta, color: CB.tower, r: 1 });
    } else if (!s.T.isO) fr.marks.push({ pt: s.T, color: '#adb5bd', label: '×0', shape: 'skip', alpha: 1 });
    const finished = i === L - 1 && f > 0.95;
    fr.phase = t('bits_sum_phase', i, L, s.bit, s.mIn, s.mOut);
    fr.caption = t('bits_sum_cap', i, s.bit, s.mIn, s.mOut, (1 << i) % n, k, L, finished, lg(pl.Q), n);
  } else if (P.id === 'flip') {
    const c = step, fl = pl.flips[c], i = fl.i, Q = pl.Q;
    reg.cur = i; reg.alt = fl.k2; reg.altBits = bitsOf(fl.k2); reg.wrapped = fl.wrapped;
    bitColor = i; fr.ringBit = i; fr.ringN = n; fr.ringLabel = t('ring_bit', i);
    fr.results.push({ id: 'Q', pt: Q, label: 'Q = ' + k + 'G', color: COL.Q, alpha: 1 });
    pushG(fr, gm('Q', Q, COL.Q, 'Q'));
    for (let c2 = 0; c2 < c; c2++) { const f2 = pl.flips[c2]; if (f2.out.isO) continue; fr.marks.push({ pt: f2.out, color: CB.alt, label: f2.k2 + 'G', shape: 'ring', alpha: 0.55 }); pushG(fr, gm('F' + c2, f2.out, CB.alt, f2.k2 + 'G', 0.45)); }
    if (!fl.T.isO) {
      fr.results.push({ id: 'T', pt: fl.T, label: Tl(i), color: CB.tower, alpha: 1, small: true });
      if (fl.bit && !fl.B.isO) fr.results.push({ id: 'B', pt: fl.B, label: '−' + Tl(i), color: CB.tower, alpha: 0.9, small: true, hollow: true });
      pushG(fr, gm('T', fl.T, CB.tower, Tl(i), 0.8));
    }
    const doneP = construct(Q, fl.det, fl.k2 + 'G', CB.alt, COL.line, false, f);
    if (doneP > 0 && !fl.out.isO) pushG(fr, gm('F' + c, fl.out, CB.alt, fl.k2 + 'G', doneP));
    if (Number.isFinite(Q.theta)) fr.arcs.push({ from: Q.theta, to: Q.theta + (fl.bit ? -1 : 1) * ((1 << i) % n) / n, color: CB.alt, r: 1 });
    fr.phase = t('bits_flip_phase', i, L, fl.bit);
    fr.caption = t('bits_flip_cap', i, fl.bit, k, fl.k2, fl.wrapped, fl.raw, n, L, (1 << i) % n);
  } else {
    const d = step, pe = pl.peel[d], Y = pe.Y, read = f > 0.15;
    reg.cur = d; reg.known = d + (read ? 1 : 0);
    const colY = d === 0 ? COL.Q : CB.peel;
    for (let j = 0; j < d; j++) { const Yj = pl.peel[j].Y; if (Yj.isO) continue; fr.marks.push({ pt: Yj, color: j === 0 ? COL.Q : CB.peel, label: j === 0 ? 'Q' : 'Y' + sub(j), shape: 'ring', alpha: 0.45 }); pushG(fr, gm('Yp' + j, Yj, j === 0 ? COL.Q : CB.peel, j === 0 ? 'Q' : 'Y' + sub(j), 0.4)); }
    if (!Y.isO) { fr.results.push({ id: 'Y', pt: Y, label: 'Y' + sub(d) + (d === 0 ? ' = Q' : ''), color: colY, alpha: 1 }); pushG(fr, gm('Y', Y, colY, 'Y' + sub(d))); }
    let fromPt = Y;
    if (pe.bit) {
      const negG = C.neg(G);
      if (!negG.isO) fr.results.push({ id: 'NG', pt: negG, label: '−G', color: COL.P, alpha: 0.85, small: true, hollow: true });
      const ff = clamp(f / 0.55, 0, 1);
      const doneP = Y.isO ? 1 : construct(Y, pe.detSub, 'Y' + sub(d) + ' − G', CB.peel, COL.line, false, ff);
      if (doneP > 0 && !pe.Y1.isO) pushG(fr, gm('Y1', pe.Y1, CB.peel, 'Y' + sub(d) + '−G', doneP));
      if (!Y.isO && Number.isFinite(Y.theta)) fr.arcs.push({ from: Y.theta, to: Y.theta - G.theta, color: COL.P, r: 0 });
      fromPt = pe.Y1;
    }
    const hf = pe.bit ? ease((f - 0.6) / 0.4) : ease((f - 0.2) / 0.6);
    if (hf > 0 && !fromPt.isO && !pe.H.isO) {
      fr.arrows.push({ from: fromPt, to: pe.H, color: CB.peel, alpha: 0.9, progress: hf });
      fr.results.push({ id: 'H', pt: pe.H, label: 'Y' + sub(d + 1) + ' = ' + pl.halfScalar + '·(' + (pe.bit ? 'Y' + sub(d) + '−G' : 'Y' + sub(d)) + ')', color: CB.peel, alpha: hf });
      pushG(fr, gm('H', pe.H, CB.peel, 'Y' + sub(d + 1), hf));
      if (Number.isFinite(fromPt.theta)) fr.arcs.push({ from: fromPt.theta, to: pe.H.theta, color: CB.peel, r: 1, faint: hf < 1 });
    }
    const finished = d === L - 1 && f > 0.95;
    fr.phase = t('bits_peel_phase', d, L, read ? pe.bit : null);
    fr.caption = t('bits_peel_cap', d, pe.logY, read ? pe.bit : null, pe.logY1, pl.halfScalar, pe.logH, n, finished, k, pe.H.isO, Y.isO, L);
  }
  if (bitColor !== F.bitColor) { F.bitColor = bitColor; S.staticDirty = true; }
  return fr;
}
function computeFrame(tt) {
  const C = F.curve;
  if (F.mode !== 'bits' && F.bitColor !== null) { F.bitColor = null; S.staticDirty = true; }
  if (!C || C.singular) return frameEmpty(tt, t('singular', F.p));
  if (!C.G) return frameEmpty(tt, t('nopoints'));
  switch (F.mode) { case 'add': return frameAdd(tt); case 'kg': return frameKg(tt); case 'log': return frameLog(tt); case 'endo': return frameEndo(tt); case 'bits': return frameBits(tt); }
}

// ---------- 2D ---------------------------------------------------------------
const c2d = $('c2d');
let W = 300, H = 300, ox = 0, oy = 0, cell = 1, regH = 0;
function geom() {
  W = c2d.clientWidth; H = c2d.clientHeight;
  regH = F.mode === 'bits' ? (H < 460 ? 96 : 122) : 0;
  const capEl = $('caption2d'), capMeasured = capEl ? capEl.offsetHeight + 16 : 0;
  const p = F.p, capH = Math.min(Math.max(Math.min(120, H * 0.22), capMeasured), H * 0.45), top = regH + 30, bottom = H - capH;
  const Lw = Math.max(80, Math.min(W - 60, bottom - top - 10)) * F.view.zoom;
  cell = Lw / p; ox = (W - Lw) / 2 + F.view.px; oy = (top + bottom + Lw) / 2 + F.view.py;
}
const l2s = (x, y) => [ox + (x + 0.5) * cell, oy - (y + 0.5) * cell];
const s2l = (sx, sy) => [(sx - ox) / cell - 0.5, (oy - sy) / cell - 0.5];
function halo(g, x, y, r, color) { g.save(); g.beginPath(); g.arc(x, y, r, 0, Math.PI * 2); g.fillStyle = color; g.globalAlpha = 0.25; g.fill(); g.globalAlpha = 0.9; g.lineWidth = 2; g.strokeStyle = color; g.stroke(); g.restore(); }
function textHalo(g, txt, x, y, color, font, align) { g.font = font || '13px system-ui, sans-serif'; g.textAlign = align || 'left'; g.textBaseline = 'middle'; g.lineWidth = 4; g.strokeStyle = 'rgba(7,10,16,0.9)'; g.lineJoin = 'round'; g.strokeText(txt, x, y); g.fillStyle = color; g.fillText(txt, x, y); }
function disc(g, x, y, r, color, alpha, hollow) {
  g.save(); g.globalAlpha = alpha; g.beginPath(); g.arc(x, y, r, 0, Math.PI * 2);
  if (hollow) { g.fillStyle = 'rgba(7,10,16,0.75)'; g.fill(); g.lineWidth = 2.5; g.strokeStyle = color; g.stroke(); }
  else { g.fillStyle = color; g.fill(); g.lineWidth = 2; g.strokeStyle = '#fff'; g.stroke(); }
  g.restore();
}
function ptColor(q) {
  if (q.isO) return COL.S;
  if (F.bitColor !== null) return q.log >= 0 ? (((q.log >> F.bitColor) & 1) ? CB.bit1 : CB.bit0) : '#55637a';
  if (S.colorMode === 'theta' && Number.isFinite(q.theta)) return A.hsl(A.hueOf(q.theta), 85, 58);
  if (S.colorMode === 'theta') return '#55637a';
  return COL.curve;
}
function linePieces(P, lam, s) {
  const p = F.p, pieces = [];
  if (lam === 0) { pieces.push([[P.x - s, P.y], [P.x + s, P.y]]); return pieces.flatMap(wrapSeg); }
  const xa = P.x - s, xb = P.x + s, yAt = x => P.y + lam * (x - P.x);
  const ya = yAt(xa), yb = yAt(xb), k0 = Math.ceil(Math.min(ya, yb) / p), k1 = Math.floor(Math.max(ya, yb) / p);
  const cuts = [xa];
  for (let k = k0; k <= k1; k++) { const x = P.x + (k * p - P.y) / lam; if (x > xa && x < xb) cuts.push(x); }
  cuts.push(xb); cuts.sort((u, v) => u - v);
  for (let i = 0; i + 1 < cuts.length; i++) { const x0 = cuts[i], x1 = cuts[i + 1]; if (x1 - x0 < 1e-9) continue; pieces.push([[x0, yAt(x0)], [x1, yAt(x1)]]); }
  return pieces.flatMap(wrapSeg);
}
function wrapSeg(seg) {
  const p = F.p, out = [];
  let [[x0, y0], [x1, y1]] = seg;
  const ky = Math.floor((Math.min(y0, y1) + 1e-9) / p); y0 -= ky * p; y1 -= ky * p;
  const kx0 = Math.floor(x0 / p), kx1 = Math.floor((x1 - 1e-9) / p);
  if (kx0 === kx1) { out.push([[x0 - kx0 * p, y0], [x1 - kx0 * p, y1]]); return out; }
  let xa = x0, ya = y0; const slope = (y1 - y0) / (x1 - x0);
  for (let k = kx0 + 1; k <= kx1; k++) { const xc = k * p, yc = y0 + slope * (xc - x0); out.push([[xa - (k - 1) * p, ya], [xc - (k - 1) * p, yc]]); xa = xc; ya = yc; }
  out.push([[xa - kx1 * p, ya], [x1 - kx1 * p, y1]]);
  return out;
}
function drawLine(g, Ln) {
  const C = F.curve, p = F.p, s = Math.max(0, Ln.progress) * p / 2;
  if (s <= 0) return;
  g.save(); g.globalAlpha = Ln.alpha;
  if (Ln.vertical) {
    const [sx] = l2s(Ln.P.x, 0);
    const yl = Math.max(-0.5, Ln.P.y - s), yh = Math.min(p - 0.5, Ln.P.y + s);
    const [, a] = l2s(0, yl), [, b] = l2s(0, yh);
    g.strokeStyle = Ln.color; g.lineWidth = 1.8; g.setLineDash([6, 5]); g.beginPath(); g.moveTo(sx, a); g.lineTo(sx, b); g.stroke(); g.setLineDash([]);
  } else {
    const lam = Ln.lam;
    if (lam <= LAM_TUBE) {
      g.strokeStyle = Ln.color; g.lineWidth = 1.3; g.globalAlpha = Ln.alpha * 0.75; g.beginPath();
      for (const seg of linePieces(Ln.P, lam, s)) { const [a, b] = l2s(seg[0][0], seg[0][1]), [c, d] = l2s(seg[1][0], seg[1][1]); g.moveTo(a, b); g.lineTo(c, d); }
      g.stroke();
    }
    g.globalAlpha = Ln.alpha; g.fillStyle = Ln.color;
    const pts = C.linePoints(Ln.P, lam, false), r = Math.max(1.3, Math.min(3.2, cell * 0.24));
    for (const [x, y] of pts) { let d = Math.abs(x - Ln.P.x); d = Math.min(d, p - d); if (d > s) continue; const [sx, sy] = l2s(x, y); g.beginPath(); g.arc(sx, sy, r, 0, Math.PI * 2); g.fill(); }
  }
  g.restore();
}
function drawArrow(g, a, b, color, alpha, progress, dashed) {
  const [ax, ay] = l2s(a.x, a.y), [bx0, by0] = l2s(b.x, b.y);
  const bx = ax + (bx0 - ax) * progress, by = ay + (by0 - ay) * progress;
  g.save(); g.globalAlpha = alpha; g.strokeStyle = color; g.fillStyle = color; g.lineWidth = 1.6; if (dashed) g.setLineDash([5, 4]);
  g.beginPath(); g.moveTo(ax, ay); g.lineTo(bx, by); g.stroke(); g.setLineDash([]);
  const ang = Math.atan2(by - ay, bx - ax), Lg = Math.hypot(bx - ax, by - ay);
  if (Lg > 8) { g.beginPath(); g.moveTo(bx, by); g.lineTo(bx - 9 * Math.cos(ang - 0.4), by - 9 * Math.sin(ang - 0.4)); g.lineTo(bx - 9 * Math.cos(ang + 0.4), by - 9 * Math.sin(ang + 0.4)); g.closePath(); g.fill(); }
  g.restore();
}
// регистр битов ключа (полоса над решёткой в режиме «биты»)
function drawRegister(g, fr) {
  const reg = fr.register; if (!reg) return;
  const L = reg.L, pad = 10, gap = 3, small = regH < 100, two = reg.mode === 'flip';
  const maxW = W - 2 * pad - (small ? 96 : 124);   // справа остаётся место для мини-окружности
  const bw = Math.max(15, Math.min(34, (maxW - gap * (L - 1)) / L)), bh = small ? 18 : 22;
  const yW = small ? 22 : 28, yB = yW + 8, yT = small ? 0 : yB + bh + 11, yB2 = small ? yB + bh + 6 : yT + 8, yTxt = yB2 + bh + (small ? 12 : 13);
  const font = (sz, b) => `${b ? 'bold ' : ''}${sz}px system-ui, sans-serif`;
  g.save();
  g.fillStyle = 'rgba(7,10,16,0.55)'; g.fillRect(0, 0, W, regH + 4);
  const boxX = i => pad + (L - 1 - i) * (bw + gap);
  const cur = reg.cur;
  for (let i = L - 1; i >= 0; i--) {
    const bx = boxX(i), isCur = i === cur;
    const lit = reg.mode === 'tower' ? false : reg.mode === 'sum' ? i < reg.lit : reg.mode === 'peel' ? i < reg.known : true;
    g.font = font(9.5); g.textAlign = 'center'; g.textBaseline = 'alphabetic'; g.fillStyle = isCur ? '#fff' : '#8b9bb4';
    g.fillText(i < 10 ? '2' + '⁰¹²³⁴⁵⁶⁷⁸⁹'[i] : '2^' + i, bx + bw / 2, yW);
    const val = reg.mode === 'peel' ? (i < reg.known ? String(reg.bits[i]) : '?') : String(reg.bits[i]);
    const isOne = val === '1';
    g.fillStyle = isCur ? (reg.mode === 'tower' ? 'rgba(169,227,75,0.25)' : 'rgba(43,74,124,0.95)') : lit ? (isOne ? 'rgba(255,212,59,0.18)' : 'rgba(77,171,247,0.14)') : 'rgba(255,255,255,0.04)';
    g.fillRect(bx, yB, bw, bh);
    g.strokeStyle = isCur ? '#fff' : lit ? (isOne ? CB.bit1 : CB.bit0) : '#3a4a63'; g.lineWidth = isCur ? 1.6 : 1; g.strokeRect(bx + 0.5, yB + 0.5, bw - 1, bh - 1);
    g.font = font(bh - 7, true); g.textBaseline = 'middle'; g.fillStyle = val === '?' ? '#8b9bb4' : lit || isCur ? '#fff' : '#55637a';
    g.fillText(val, bx + bw / 2, yB + bh / 2 + 1);
    if (!small) {
      g.font = font(9.5); g.textBaseline = 'alphabetic';
      g.fillStyle = reg.mode === 'tower' ? (i <= cur ? (i === cur ? '#fff' : CB.tower) : '#3a4a63') : (isCur ? CB.tower : '#5b6b84');
      g.fillText('T' + sub(i), bx + bw / 2, yT);
    }
    if (two && reg.altBits) {
      const v2 = String(reg.altBits[i]), diff = v2 !== val;
      g.fillStyle = diff ? 'rgba(218,119,242,0.3)' : 'rgba(255,255,255,0.04)'; g.fillRect(bx, yB2, bw, bh);
      g.strokeStyle = diff ? CB.alt : '#3a4a63'; g.lineWidth = diff ? 1.6 : 1; g.strokeRect(bx + 0.5, yB2 + 0.5, bw - 1, bh - 1);
      g.font = font(bh - 7, true); g.textBaseline = 'middle'; g.fillStyle = diff ? '#fff' : '#8b9bb4'; g.fillText(v2, bx + bw / 2, yB2 + bh / 2 + 1);
      g.textBaseline = 'alphabetic';
    }
  }
  // подписи: слева от второго ряда (k′) и строкой под регистром
  const rx = boxX(0) + bw + 8;
  g.textAlign = 'left'; g.textBaseline = 'middle';
  if (two) { g.font = font(11.5, true); g.fillStyle = '#e9ecef'; g.fillText('k', rx, yB + bh / 2); g.fillStyle = CB.alt; g.fillText('k′', rx, yB2 + bh / 2); }
  g.textBaseline = 'alphabetic'; g.font = font(small ? 11 : 12, true); g.fillStyle = '#e9ecef';
  let line;
  if (reg.mode === 'peel') line = `k = ${'?'.repeat(L - reg.known)}${reg.bits.slice(0, reg.known).reverse().join('')}₂`;
  else line = `k = ${reg.k} = ${reg.bits.slice().reverse().join('')}₂`;
  g.fillText(line, pad, yTxt);
  const lw = g.measureText(line).width;
  g.font = font(small ? 10 : 10.5);
  if (two && reg.alt !== null) { g.fillStyle = CB.alt; g.fillText(`k′ = ${reg.alt} = ${reg.altBits.slice().reverse().join('')}₂${reg.wrapped ? t('reg_wrap') : ''}`, pad + lw + 12, yTxt); }
  else { g.fillStyle = '#8b9bb4'; const hint = reg.mode === 'sum' && reg.m !== null ? t('reg_sum', reg.m) : reg.mode === 'tower' ? t('reg_tower') : reg.mode === 'peel' ? t('reg_peel', reg.known, L) : ''; if (hint) g.fillText('· ' + hint, pad + lw + 8, yTxt); }
  g.restore();
}
function render2d(frame) {
  const g = c2d.getContext('2d'); geom();
  if (!W || !H) return;
  const dpr = c2d.width / W; g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const C = F.curve, p = F.p;
  const [x0s, y0s] = l2s(-0.5, -0.5), [x1s, y1s] = l2s(p - 0.5, p - 0.5);
  g.fillStyle = '#0a0f19'; g.fillRect(x0s, y1s, x1s - x0s, y0s - y1s);
  const step = p <= 40 ? 5 : p <= 120 ? 10 : p <= 300 ? 25 : 50;
  g.lineWidth = 1; g.strokeStyle = COL.grid;
  for (let vv = 0; vv <= p; vv += step) { const [sx] = l2s(vv - 0.5, 0), [, sy] = l2s(0, vv - 0.5); g.beginPath(); g.moveTo(sx, y0s); g.lineTo(sx, y1s); g.stroke(); g.beginPath(); g.moveTo(x0s, sy); g.lineTo(x1s, sy); g.stroke(); if (vv < p) { textHalo(g, String(vv), sx + 2, y0s + 10, '#5b6b84', '10px system-ui'); textHalo(g, String(vv), x0s - 4, sy - 2, '#5b6b84', '10px system-ui', 'right'); } }
  g.strokeStyle = COL.axis; g.strokeRect(x0s, y1s, x1s - x0s, y0s - y1s);
  textHalo(g, t('latt', p, C ? C.points.length : 0), x0s + 4, y1s - 10, '#8b9bb4', '12px system-ui');
  if (!C || C.singular || !C.G) { textHalo(g, frame.phase, 12, 30, '#ffa94d', '13px system-ui'); return; }
  { const [, sy] = l2s(0, (p - 1) / 2); g.save(); g.setLineDash([3, 5]); g.strokeStyle = 'rgba(255,255,255,0.35)'; g.beginPath(); g.moveTo(x0s, sy); g.lineTo(x1s, sy); g.stroke(); g.restore(); textHalo(g, t('refl_axis'), x1s + 4, sy, '#8b9bb4', '11px system-ui'); }
  const r = Math.max(1.6, Math.min(6, cell * 0.33));
  for (const q of C.points) { const [sx, sy] = l2s(q.x, q.y); g.beginPath(); g.arc(sx, sy, r, 0, Math.PI * 2); g.fillStyle = ptColor(q); g.fill(); }
  for (const ar of frame.arrows) drawArrow(g, ar.from, ar.to, ar.color, ar.alpha, ar.progress, !ar.horizontal);
  for (const Ln of frame.lines) drawLine(g, Ln);
  for (const rf of frame.refl) {
    const [fx, fy] = l2s(rf.from.x, rf.from.y), [tx, ty] = l2s(rf.to.x, rf.to.y);
    g.save(); g.globalAlpha = rf.alpha; g.strokeStyle = COL.vert; g.lineWidth = 1.2; g.setLineDash([4, 4]); g.beginPath(); g.moveTo(fx, fy); g.lineTo(tx, ty); g.stroke(); g.setLineDash([]);
    const my = fy + (ty - fy) * rf.progress; if (rf.progress < 0.999) disc(g, fx, my, 5, rf.color, 0.9); g.restore();
  }
  for (const mk of frame.marks) {
    if (mk.pt.isO) continue;
    const [sx, sy] = l2s(mk.pt.x, mk.pt.y);
    g.save(); g.globalAlpha = mk.alpha;
    if (mk.shape === 'square') { g.fillStyle = mk.color; g.strokeStyle = '#fff'; g.lineWidth = 1.2; g.beginPath(); g.rect(sx - 5, sy - 5, 10, 10); g.fill(); g.stroke(); }
    else if (mk.shape === 'ring') { g.strokeStyle = mk.color; g.lineWidth = 2.5; g.beginPath(); g.arc(sx, sy, 8, 0, Math.PI * 2); g.stroke(); }
    else if (mk.shape === 'skip') { g.strokeStyle = mk.color; g.lineWidth = 2; g.beginPath(); g.moveTo(sx - 7, sy - 7); g.lineTo(sx + 7, sy + 7); g.moveTo(sx + 7, sy - 7); g.lineTo(sx - 7, sy + 7); g.stroke(); }
    else halo(g, sx, sy, 14, '#fff');
    if (mk.label && (mk.alpha > 0.5 || mk.shape === 'hit')) textHalo(g, mk.label, sx + 10, sy - 11, mk.color, '11.5px system-ui');
    g.restore();
  }
  for (const x of frame.inters) { const [sx, sy] = l2s(x.pt.x, x.pt.y); if (S.hl === 'X') halo(g, sx, sy, 14, x.color); disc(g, sx, sy, 6, x.color, x.alpha, true); textHalo(g, x.label, sx + 10, sy - 12, x.color, 'italic 13px serif'); }
  for (const rs of frame.results) {
    if (rs.isO) { const [sx] = l2s(rs.x, 0); g.save(); g.globalAlpha = rs.alpha; g.strokeStyle = COL.S; g.setLineDash([3, 5]); g.beginPath(); g.moveTo(sx, y0s); g.lineTo(sx, y1s); g.stroke(); g.restore(); textHalo(g, rs.label + t('atInf'), sx + 8, y1s + 14, COL.S, '12px system-ui'); continue; }
    const [sx, sy] = l2s(rs.pt.x, rs.pt.y), col = rs.hue && S.colorMode === 'theta' && F.bitColor === null ? ptColor(rs.pt) : rs.color;
    if ((S.hl === 'S' && rs.id === 'S') || S.hl === rs.id) halo(g, sx, sy, 15, col);
    disc(g, sx, sy, rs.small ? 4.5 : 6.5, col, rs.alpha, rs.hollow); textHalo(g, rs.label, sx + (rs.small ? 7 : 10), sy + (rs.small ? 11 : 14), col, rs.small ? 'italic 11.5px serif' : 'italic 13px serif');
  }
  for (const b of frame.base) { const [sx, sy] = l2s(b.pt.x, b.pt.y); if (S.hl === b.id) halo(g, sx, sy, 16, b.color); disc(g, sx, sy, S.drag && S.drag.id === b.id ? 9 : 7.5, b.color, 1); textHalo(g, b.label, sx + 11, sy - 13, b.color, 'italic 15px serif'); }
  if (frame.register) drawRegister(g, frame);
  const cg = $('cgroup');
  if (S.mini) { cg.style.display = ''; A.drawGroup(cg, frame, false); } else cg.style.display = 'none';
  const tg = $('tab-group'); if (tg && tg.classList.contains('on')) A.drawGroup($('cgroupbig'), frame, true);
}

// pointer interaction
const pointers = new Map(); let pan = null, pinch = null;
function hitBase(fr, sx, sy) { let best = null, bd = 18 * 18; for (const b of fr.base) { if (!b.drag) continue; const [px, py] = l2s(b.pt.x, b.pt.y); const d = (px - sx) ** 2 + (py - sy) ** 2; if (d < bd) { bd = d; best = b; } } return best; }
function nearestPoint(lx, ly) { let best = null, bd = Infinity; for (const q of F.curve.points) { const d = (q.x - lx) ** 2 + (q.y - ly) ** 2; if (d < bd) { bd = d; best = q; } } return best; }
function pointer(type, e) {
  const rct = c2d.getBoundingClientRect(), sx = e.clientX - rct.left, sy = e.clientY - rct.top;
  if (type === 'wheel') { e.preventDefault(); const k = Math.exp(-e.deltaY * 0.0012), z0 = F.view.zoom; F.view.zoom = clamp(z0 * k, 0.5, 12); const kk = F.view.zoom / z0; F.view.px = sx - W / 2 - (sx - W / 2 - F.view.px) * kk; F.view.py = sy - H / 2 - (sy - H / 2 - F.view.py) * kk; S.dirty = true; return; }
  if (type === 'down') {
    c2d.setPointerCapture(e.pointerId); pointers.set(e.pointerId, { sx, sy });
    if (pointers.size === 2) { const [p1, p2] = [...pointers.values()]; pinch = { d0: Math.hypot(p1.sx - p2.sx, p1.sy - p2.sy), z0: F.view.zoom }; S.drag = null; pan = null; return; }
    const fr = A.currentFrame; const b = fr && fr.fp ? hitBase(fr, sx, sy) : null;
    if (b) { S.drag = { id: b.id, pointerId: e.pointerId }; c2d.classList.add('drag'); }
    else { pan = { sx, sy, px: F.view.px, py: F.view.py }; c2d.classList.add('drag'); }
    S.dirty = true; return;
  }
  if (type === 'move') {
    if (pointers.has(e.pointerId)) pointers.set(e.pointerId, { sx, sy });
    if (pinch && pointers.size === 2) { const [p1, p2] = [...pointers.values()]; const d = Math.hypot(p1.sx - p2.sx, p1.sy - p2.sy); F.view.zoom = clamp(pinch.z0 * d / Math.max(1, pinch.d0), 0.5, 12); S.dirty = true; return; }
    if (S.drag && S.drag.pointerId === e.pointerId) {
      const [lx, ly] = s2l(sx, sy), q = nearestPoint(lx, ly); if (!q) return;
      if (S.drag.id === 'G') { if (q !== F.curve.G) { F.curve.setG(q.x, q.y); F.gsel = { x: q.x, y: q.y }; F.planCache = F.bsgsCache = null; if (F.curve.n > 2) F.k = clamp(F.k, 2, F.curve.n - 1); S.t = 0; S.staticDirty = true; A.fpParamsRefresh && A.fpParamsRefresh(); } }
      else F[S.drag.id] = q;
      S.dirty = true; S.staticDirty = true; return;
    }
    if (pan) { F.view.px = pan.px + (sx - pan.sx); F.view.py = pan.py + (sy - pan.sy); S.dirty = true; return; }
    const fr = A.currentFrame; if (fr && fr.fp) c2d.style.cursor = hitBase(fr, sx, sy) ? 'pointer' : 'grab';
    return;
  }
  pointers.delete(e.pointerId); if (pointers.size < 2) pinch = null;
  if (S.drag && S.drag.pointerId === e.pointerId) { S.drag = null; S.dirty = true; }
  if (!pointers.size) { pan = null; c2d.classList.remove('drag'); }
}

// ---------- 3D ---------------------------------------------------------------
let lineCache = { key: '', objs: [], segsF: 0, segsB: 0, pts: null };
function torusMap(h) {
  const p = F.p, Z = h.zScale(), R = 0.3 * p, r = 0.13 * p, cx = p / 2, cy = p / 2, cz = Z / 2;
  return { R, r, at: (x, y) => { const u = 2 * Math.PI * x / p, v2 = 2 * Math.PI * y / p; const w = R + r * Math.cos(v2); return new h.THREE.Vector3(cx + w * Math.cos(u), cy + w * Math.sin(u), cz + r * Math.sin(v2)); } };
}
function wiresMap(h) {
  const p = F.p, Z = h.zScale(), Rc = 0.42 * p, cx = p / 2, cy = p / 2;
  return { Z, Rc, base: (x, y) => new h.THREE.Vector3(x, y, 0), top: th => { const a = Math.PI / 2 - 2 * Math.PI * th; return new h.THREE.Vector3(cx + Rc * Math.cos(a), cy + Rc * Math.sin(a), Z); } };
}
function clearLineCache(h) {
  for (const o of lineCache.objs) { h.dynGroup.remove(o); if (o.geometry) o.geometry.dispose(); if (o.material) o.material.dispose(); }
  lineCache = { key: '', objs: [], segsF: 0, segsB: 0, pts: null };
}
function buildStatic3d(h) {
  const C = F.curve, p = F.p, T = h.THREE, sg = h.staticGroup;
  clearLineCache(h);
  if (!C || !C.G) return;
  const hue = q => h.css(ptColor(q));
  if (S.kgView === 'wires') {
    const m = wiresMap(h), Wd = p;
    sg.add(h.lineObj([m.base(0, 0), m.base(p, 0), m.base(p, p), m.base(0, p), m.base(0, 0)], '#3a4a63', 1));
    const circ = [], cols = []; for (let i = 0; i <= 96; i++) { circ.push(m.top(i / 96)); cols.push(h.css(A.hsl(A.hueOf(i / 96), 80, 56))); }
    sg.add(new T.Mesh(h.tubeGeometry(circ, 0.008 * Wd, cols, 7), new T.MeshLambertMaterial({ vertexColors: true })));
    const im = new T.InstancedMesh(new T.SphereGeometry(1, 7, 5), new T.MeshLambertMaterial({ color: 0xffffff }), C.points.length);
    im.userData.own = true; const m4 = new T.Matrix4(), q4 = new T.Quaternion(), sc = new T.Vector3(1, 1, 1).multiplyScalar(0.006 * Wd);
    C.points.forEach((q, i) => { m4.compose(m.base(q.x, q.y), q4, sc); im.setMatrixAt(i, m4); im.setColorAt(i, hue(q)); });
    sg.add(im);
    const pos = [], col = [];
    for (const q of C.points) { if (!Number.isFinite(q.theta)) continue; const a = m.base(q.x, q.y), b = m.top(q.theta), c = hue(q); pos.push(a.x, a.y, a.z, b.x, b.y, b.z); col.push(c.r, c.g, c.b, c.r, c.g, c.b); }
    const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new T.Float32BufferAttribute(col, 3));
    sg.add(new T.LineSegments(g, new T.LineBasicMaterial({ vertexColors: true, transparent: true, opacity: 0.42 })));
    let sp = h.makeSprite(t('s3_pts', p), '#cbd5e1'); sp.position.set(0, -0.06 * p, 0); h.sizeSprite(sp, 0.045 * p); sg.add(sp);
    sp = h.makeSprite(t('s3_circle'), '#cbd5e1'); sp.position.copy(m.top(0.5)).add(new T.Vector3(0, -0.1 * p, 0.04 * p)); h.sizeSprite(sp, 0.045 * p); sg.add(sp);
    sp = h.makeSprite(t('s3_O'), '#e9ecef'); sp.position.copy(m.top(0)).add(new T.Vector3(0.02 * p, 0.04 * p, 0)); h.sizeSprite(sp, 0.04 * p); sg.add(sp);
    return;
  }
  const tm = torusMap(h);
  const torus = new T.Mesh(new T.TorusGeometry(tm.R, tm.r, 36, 96), new T.MeshBasicMaterial({ color: 0x1b2a44, transparent: true, opacity: 0.22, side: T.DoubleSide, depthWrite: false }));
  torus.userData.own = true; torus.position.set(p / 2, p / 2, h.zScale() / 2); sg.add(torus);
  const gstep = p <= 120 ? 10 : p <= 300 ? 25 : 50;
  for (let vv = 0; vv < p; vv += gstep) { const mer = [], par = []; for (let i = 0; i <= 64; i++) { mer.push(tm.at(vv, p * i / 64)); par.push(tm.at(p * i / 64, vv)); } sg.add(h.lineObj(mer, vv === 0 ? '#3a4a63' : '#1f2a3a', 1)); sg.add(h.lineObj(par, vv === 0 ? '#3a4a63' : '#1f2a3a', 1)); }
  const eq1 = []; for (let i = 0; i <= 96; i++) eq1.push(tm.at(p * i / 96, p / 2));
  sg.add(h.lineObj(eq1, '#ffffff', 0.35));
  const im = new T.InstancedMesh(new T.SphereGeometry(1, 8, 6), new T.MeshLambertMaterial({ color: 0xffffff }), C.points.length);
  im.userData.own = true; const m4 = new T.Matrix4(), q4 = new T.Quaternion(), sc = new T.Vector3(1, 1, 1).multiplyScalar(Math.max(0.004, Math.min(0.012, 1.2 / p)) * p);
  C.points.forEach((q, i) => { m4.compose(tm.at(q.x, q.y), q4, sc); im.setMatrixAt(i, m4); im.setColorAt(i, hue(q)); });
  sg.add(im);
  let sp = h.makeSprite(t('s3_tor'), '#9aa9c0'); sp.position.copy(tm.at(0, 0)).add(new T.Vector3(0.03 * p, 0, -0.05 * p)); h.sizeSprite(sp, 0.04 * p); sg.add(sp);
  sp = h.makeSprite(t('s3_eq'), '#cbd5e1'); sp.position.copy(tm.at(p / 4, p / 2)); h.sizeSprite(sp, 0.035 * p); sg.add(sp);
}
function lineTube(h, Ln, tm) {
  const p = F.p, T = h.THREE, key = [Ln.P.x, Ln.P.y, Ln.lam, Ln.vertical, S.kgView, Ln.color].join('|');
  if (lineCache.key === key) return lineCache;
  clearLineCache(h);
  const objs = [];
  if (!Ln.vertical && Ln.lam > LAM_TUBE) {
    const pts = F.curve.linePoints(Ln.P, Ln.lam, false).map(([x, y]) => { let d = Math.abs(x - Ln.P.x); d = Math.min(d, p - d); return { x, y, d }; }).sort((u, v2) => u.d - v2.d);
    const im = new T.InstancedMesh(new T.SphereGeometry(1, 6, 5), new T.MeshBasicMaterial({ color: h.css(Ln.color), transparent: true, opacity: 0.85 }), pts.length);
    im.userData.own = true; const m4 = new T.Matrix4(), q4 = new T.Quaternion(), sc = new T.Vector3(1, 1, 1).multiplyScalar(0.0045 * p);
    pts.forEach((q, i) => { m4.compose(tm.at(q.x, q.y), q4, sc); im.setMatrixAt(i, m4); });
    h.dynGroup.add(im); objs.push(im);
    lineCache = { key, objs, segsF: 0, segsB: 0, pts }; return lineCache;
  }
  const mk = (dir) => {
    const wraps = Ln.vertical ? 1 : Math.max(1, Ln.lam), N = Math.min(3000, Math.max(48, Math.ceil(wraps * 20)));
    const pts = [];
    for (let i = 0; i <= N; i++) { const s = (p / 2) * i / N * dir; pts.push(Ln.vertical ? tm.at(Ln.P.x, Ln.P.y + s) : tm.at(Ln.P.x + s, Ln.P.y + Ln.lam * s)); }
    const g = h.tubeGeometry(pts, 0.0035 * p, null, 6);
    const mesh = new T.Mesh(g, new T.MeshBasicMaterial({ color: h.css(Ln.color), transparent: true, opacity: 0.9 }));
    mesh.userData.own = true; h.dynGroup.add(mesh); objs.push(mesh); return N;
  };
  const segsF = mk(1), segsB = mk(-1);
  lineCache = { key, objs, segsF, segsB, pts: null }; return lineCache;
}
function updateDynamic3d(frame, h) {
  const C = F.curve, p = F.p, T = h.THREE;
  h.nowPlane.visible = h.nowPlaneEdge.visible = h.timeLabel.visible = false;
  let ci = 0, si = 0, li = 0;
  if (!C || !C.G) { h.hidePools(0, 0, 0); return; }
  const wires = S.kgView === 'wires';
  const tm = wires ? null : torusMap(h), wm = wires ? wiresMap(h) : null;
  const at = q => wires ? wm.base(q.x, q.y) : tm.at(q.x, q.y);
  const sphere = (pos, rad, color, alpha) => { const m = h.getSphere(si++); m.visible = true; m.position.copy(pos); m.scale.setScalar(rad); m.material.color.setStyle(color); m.material.transparent = alpha < 1; m.material.opacity = alpha; };
  const label = (pos, text, color) => { const sp = h.getSprite(li++); sp.visible = true; h.setSprite(sp, text, color); sp.position.copy(pos).add(new T.Vector3(0.015 * p, 0.015 * p, 0.02 * p)); h.sizeSprite(sp, 0.045 * p); };
  const wire = (q, color, rad, alpha) => { if (!Number.isFinite(q.theta)) return; h.placeCyl(h.getCyl(ci++), wm.base(q.x, q.y), wm.top(q.theta), rad, color, alpha); sphere(wm.top(q.theta), 0.012 * p, color, 1); };
  if (!wires) {
    let any = false;
    for (const Ln of frame.lines) {
      if (Ln.id !== 'L' || Ln.progress <= 0) continue; any = true;
      const lc = lineTube(h, Ln, tm);
      if (lc.pts) { const s = Ln.progress * p / 2; let cnt = 0; while (cnt < lc.pts.length && lc.pts[cnt].d <= s) cnt++; lc.objs[0].visible = true; lc.objs[0].count = cnt; lc.objs[0].material.opacity = 0.85 * Ln.alpha; continue; }
      const kF = Math.floor(Ln.progress * lc.segsF), kB = Math.floor(Ln.progress * lc.segsB);
      lc.objs[0].visible = true; lc.objs[0].geometry.setDrawRange(0, kF * 6 * 6);
      lc.objs[1].visible = true; lc.objs[1].geometry.setDrawRange(0, kB * 6 * 6);
      lc.objs[0].material.opacity = lc.objs[1].material.opacity = 0.9 * Ln.alpha;
    }
    if (!any) for (const o of lineCache.objs) o.visible = false;
    for (const rf of frame.refl) { const a = tm.at(rf.from.x, rf.from.y), b = tm.at(rf.to.x, rf.to.y); h.placeCyl(h.getCyl(ci++), a, b, 0.002 * p, COL.vert, 0.6 * rf.alpha); }
    for (const ar of frame.arrows) { if (ar.faint) continue; const pts = []; const N = 24; for (let i = 0; i <= N; i++) { const s = i / N * ar.progress; pts.push(tm.at(ar.from.x + (ar.to.x - ar.from.x) * s, ar.from.y + (ar.to.y - ar.from.y) * s)); } for (let i = 0; i < N; i++) if (i % 2 === 0) h.placeCyl(h.getCyl(ci++), pts[i], pts[i + 1], 0.0025 * p, ar.color, ar.alpha); }
  } else for (const o of lineCache.objs) o.visible = false;
  const rP = Math.max(0.012, 1.6 / p) * p;
  for (const mk of frame.marks) { if (mk.pt.isO) continue; if (wires) wire(mk.pt, mk.color, 0.0025 * p, mk.alpha); sphere(at(mk.pt), mk.shape === 'hit' ? rP * 1.3 : rP * 0.7, mk.color, mk.alpha); if (mk.shape === 'hit') label(at(mk.pt), mk.label, mk.color); }
  for (const x of frame.inters) { sphere(at(x.pt), rP * 0.75, x.color, x.alpha); label(at(x.pt), x.label, x.color); }
  for (const rs of frame.results) { if (rs.isO) continue; const col = rs.hue && S.colorMode === 'theta' && F.bitColor === null ? ptColor(rs.pt) : rs.color; if (wires && rs.alpha > 0.5 && !rs.small) wire(rs.pt, col, 0.004 * p, 1); sphere(at(rs.pt), rP * (rs.small ? 0.6 : 0.9), col, rs.alpha); if (!rs.small || rs.alpha > 0.9) label(at(rs.pt), rs.label, col); }
  for (const b of frame.base) { if (wires) wire(b.pt, b.color, 0.004 * p, 1); sphere(at(b.pt), rP, b.color, 1); label(at(b.pt), b.label, b.color); }
  h.hidePools(ci, si, li);
}

// ---------- panels -------------------------------------------------------------
const h = (key, text) => `<span class="hl" data-hl="${key}">${text}</span>`;
const v = id => `<span class="v" id="fpv-${id}">—</span>`;
const set = (id, txt) => { const e = $('fpv-' + id); if (e && e.innerHTML !== String(txt)) e.innerHTML = String(txt); };
// тепловая карта: как часто смена бита i ключа меняет бит j координаты x(Q)
let heatKey = '';
function drawHeat() {
  const cv = $('fp-heat'), C = F.curve; if (!cv || !C || !C.G) return;
  const key = curveKey(); if (heatKey === key) return; heatKey = key;
  const st = getInfl(), L = st.L, B = st.B;
  const cw = Math.max(200, cv.parentElement.clientWidth - 4), left = 54, topPad = 26, cs = Math.max(12, Math.min(26, (cw - left - 8) / B));
  const ch = topPad + L * cs + 30, d = Math.min(2, window.devicePixelRatio || 1);
  cv.width = Math.round(cw * d); cv.height = Math.round(ch * d); cv.style.height = ch + 'px';
  const g = cv.getContext('2d'); g.setTransform(d, 0, 0, d, 0, 0); g.clearRect(0, 0, cw, ch);
  g.font = '10.5px system-ui, sans-serif'; g.fillStyle = '#8b9bb4'; g.textAlign = 'center'; g.textBaseline = 'alphabetic';
  g.fillText(t('heat_cols'), left + B * cs / 2, 11);
  for (let j = 0; j < B; j++) g.fillText(String(B - 1 - j), left + j * cs + cs / 2, topPad - 4);
  g.save(); g.translate(12, topPad + L * cs / 2); g.rotate(-Math.PI / 2); g.fillText(t('heat_rows'), 0, 0); g.restore();
  for (let i = 0; i < L; i++) {
    const row = L - 1 - i, y = topPad + i * cs;
    g.fillStyle = '#8b9bb4'; g.textAlign = 'right'; g.fillText(String(row), left - 5, y + cs / 2 + 4);
    for (let j = 0; j < B; j++) {
      const col = B - 1 - j, pr = st.prob[row][col], x = left + j * cs;
      g.fillStyle = `hsl(${pr < 0.5 ? 215 : 45},${Math.round(30 + 60 * Math.abs(pr - 0.5) * 2)}%,${Math.round(18 + 62 * pr)}%)`;
      g.fillRect(x, y, cs - 1, cs - 1);
      if (cs >= 20) { g.fillStyle = pr > 0.55 ? '#111' : '#dfe6f2'; g.textAlign = 'center'; g.font = '9px system-ui, sans-serif'; g.fillText(Math.round(pr * 100), x + cs / 2, y + cs / 2 + 3); g.font = '10.5px system-ui, sans-serif'; }
    }
  }
  const ham = st.avgHam.map(v => v.toFixed(1)).reverse().join(', ');
  const mean = st.prob.flat().reduce((a, b) => a + b, 0) / (L * B);
  const el = $('fpv-heatnote'); if (el) el.innerHTML = t('heat_note', L, B, mean, ham, Math.min(...st.pairs), Math.max(...st.pairs), C.p);
}
function curveBlock() {
  return `<h3>${t('f_curve')}</h3>
  <div class="eq">y² ≡ x³ + a·x + b (mod p), &nbsp;a = ${v('a')}, b = ${v('b')}, p = ${v('p')}</div>
  <div class="eq">N = #E(F<sub>p</sub>) = ${v('N')} &nbsp;<span class="small">(${t('f_hasse')}: |N − (p + 1)| ≤ 2√p: ${v('hasse')})</span></div>
  <div class="eq">n = ord G = ${v('n')}, &nbsp;${t('f_cof')} h = N/n = ${v('h')} ${v('nflag')}</div>`;
}
function buildFormulas(container) {
  const m = F.mode; let html = curveBlock();
  if (m === 'add') html += `<h3>${t('f_addh')}</h3>
    <div class="eq">${h('P', '<span class="cP">P</span> = (x₁, y₁)')} = (${v('px')}, ${v('py')}), &nbsp;${h('Q', '<span class="cQ">Q</span> = (x₂, y₂)')} = (${v('qx')}, ${v('qy')})</div>
    <div class="eq" id="fpeq-sec"><span class="tag">${t('f_sec')}</span>λ ≡ (y₂ − y₁)·(x₂ − x₁)⁻¹ &nbsp;⇒&nbsp; (${v('invof')})⁻¹ ≡ ${v('inv')}, &nbsp;λ ≡ ${v('num')}·${v('inv2')} ≡ <b>${v('lam')}</b></div>
    <div class="eq" id="fpeq-tan"><span class="tag">${t('f_tan')}</span>λ ≡ (3x₁² + a)·(2y₁)⁻¹</div>
    <p class="small">${t('f_divnote')}</p>
    <div class="eq">${h('x3', 'x₃ ≡ λ² − x₁ − x₂')} ≡ ${v('x3')}, &nbsp;${h('S', 'y₃ ≡ λ(x₁ − x₃) − y₁')} ≡ ${v('y3')}</div>
    <h3>${t('f_logs')}</h3>
    <div class="eq">log P = ${v('lp')}, log Q = ${v('lq')}, (log P + log Q) mod n = ${v('lsum')}, log(P + Q) = ${v('ls')} ${v('lok')}</div>
    <p class="small">${t('f_lognote').replace('${n}', v('nsteps'))}</p>`;
  else if (m === 'kg') html += `<h3>Q = k·G</h3>
    <div class="eq">${h('G', '<span class="cP">G</span>')} = (${v('gx')}, ${v('gy')}), &nbsp;k = ${v('k')} = <span class="mono" id="fpv-bits"></span><sub>2</sub></div>
    <div class="row" style="margin:6px 0"><label>k =</label><input type="number" id="fpk" min="2" step="1" style="width:76px"><input type="range" id="fpkr" min="2" step="1" style="flex:1;min-width:90px"></div>
    <div class="eq">${h('S', '<span class="cS">Q</span>')} = (${v('qx')}, ${v('qy')}), &nbsp;log Q = ${v('lq')} ≡ k·log G = ${v('klg')} (mod n) ${v('lok')}</div>
    <div class="eq">${t('f_kg_step')}: ${v('stepdesc')}, &nbsp;λ ≡ ${v('lam')}</div>
    <h3>${t('f_kg_steps')}</h3><div id="fp-multable"></div>
    <div class="eq small">${v('opcount')}</div>
    <p class="small">${t('f_kg_note')}</p>`;
  else if (m === 'log') html += `<h3>${t('f_log_title')}</h3>
    <div class="eq">G = (${v('gx')}, ${v('gy')}), &nbsp;Q = (${v('qx')}, ${v('qy')}), &nbsp;n = ${v('n2')}</div>
    <div class="row" style="margin:6px 0"><label>${t('f_hidden')}</label><input type="number" id="fpk" min="2" step="1" style="width:76px"><input type="range" id="fpkr" min="2" step="1" style="flex:1;min-width:90px"><span class="small">${t('f_hidden_note')}</span></div>
    <div class="eq">m = ⌈√n⌉ = ${v('m')}; &nbsp;${t('f_log_m')}</div>
    <div class="eq">Y<sub>i</sub> = j·G &nbsp;⇒&nbsp; k ≡ i·m + j. &nbsp;${t('f_found')} ${v('found')}</div>
    <h3>${t('f_scale')}</h3>
    <div class="kv"><span>${t('f_brute')}</span><span>${v('brute')}</span><span>BSGS</span><span>${v('bsgsv')}</span><span>secp256k1, n ≈ 2²⁵⁶</span><span>${t('f_secp_v')}</span></div>
    <p class="small">${t('f_log_note')}</p>`;
  else if (m === 'endo') html += `<h3>${t('f_endo_title')}</h3>
    <div class="eq">β = ${v('beta')}, &nbsp;β³ ≡ 1 (mod p); &nbsp;λ = ${v('lambda')}, &nbsp;λ³ ≡ 1 (mod n)</div>
    <div class="eq">${h('P', '<span class="cP">P</span>')} = (${v('px')}, ${v('py')}), log P = ${v('lp')}</div>
    <div class="eq">φ(P) = (${v('e1x')}, ${v('e1y')}), log = ${v('le1')} ≡ λ·log P = ${v('lle1')} ${v('ok1')}</div>
    <div class="eq">φ²(P) = (${v('e2x')}, ${v('e2y')}), log = ${v('le2')} ≡ λ²·log P = ${v('lle2')} ${v('ok2')}</div>
    <p class="small">${t('f_endo_note')}</p>
    <div class="eq small">${v('endonote')}</div>`;
  else if (m === 'bits') html += `<h3>${t('f_bits_title')}</h3>
    <div class="eq">${h('G', '<span class="cP">G</span>')} = (${v('gx')}, ${v('gy')}), &nbsp;k = ${v('k')} = <span class="mono" id="fpv-bits"></span><sub>2</sub>, &nbsp;L = ${v('L')} ${t('f_bits_L')} (n − 1 = ${v('nm1')} = <span class="mono">${v('nm1b')}</span><sub>2</sub>)</div>
    <div class="row" style="margin:6px 0"><label>k =</label><input type="number" id="fpk" min="2" step="1" style="width:76px"><input type="range" id="fpkr" min="2" step="1" style="flex:1;min-width:90px"></div>
    <div class="row phasebtns" id="fp-phasebtns"></div>
    <div class="eq" id="fpv-bitsnow"></div>
    <div class="eq">${h('S', '<span class="cS">Q</span>')} = Σ k<sub>i</sub>·T<sub>i</sub> = Σ<sub>k<sub>i</sub> = 1</sub> 2<sup>i</sup>·G = (${v('qx')}, ${v('qy')}), &nbsp;log Q = ${v('lq')} = k·log G ${v('lok')}</div>
    <p class="small">${t('f_bits_sumnote')}</p>
    <h3>${t('f_bits_bytable')}</h3><div id="fp-bittable"></div>
    <p class="small">${t('f_bits_flipnote')}</p>
    <h3>${t('f_bits_peel')}</h3><div id="fp-peeltable"></div>
    <p class="small">${t('f_bits_peelnote')}</p>
    <h3>${t('f_bits_stat')}</h3>
    <canvas id="fp-heat" style="width:100%;height:auto;display:block"></canvas>
    <div class="small" id="fpv-heatnote"></div>
    <p class="small">${t('f_bits_note')}</p>`;
  container.innerHTML = html;
  if (m === 'bits') {
    const pb = $('fp-phasebtns');
    pb.innerHTML = ['tower', 'sum', 'flip', 'peel'].map(id => `<button data-phase="${id}">${t('ph_' + id)}</button>`).join('');
    pb.querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const PH = bitsPhases(getBits()); const ph = PH.list.find(x => x.id === b.dataset.phase); if (!ph) return; S.t = ph.start; S.playing = true; S.dir = 1; S.dirty = true; }));
    heatKey = ''; drawHeat();
  }
  const kin = $('fpk'), kr = $('fpkr');
  if (kin) {
    const C = F.curve, kmax = Math.max(2, C.n - 1);
    kin.max = kmax; kr.max = Math.min(kmax, 400); kin.value = F.k; kr.value = Math.min(F.k, 400);
    const setK = val => { val = clamp(Math.round(val) || 2, 2, kmax); F.k = val; kin.value = val; kr.value = Math.min(val, 400); S.t = 0; S.playing = true; S.dirty = true; S.staticDirty = true; };
    kin.addEventListener('change', () => setK(+kin.value)); kr.addEventListener('input', () => setK(+kr.value));
  }
}
const dmodn = (a, b, n) => ((a - b) % n + n) % n === 0;
const okm = ok => ok ? '<span class="okmark">✓</span>' : '<span class="warnmark">≠</span>';
function updateFormulas(fr) {
  const C = F.curve; if (!C) return;
  set('a', C.a); set('b', C.b); set('p', C.p); set('N', `${C.N}${C.Nprime ? ' ' + t('f_prime') : ' = ' + C.Nfactors.join('·')}`);
  set('hasse', `|${C.trace}| ≤ ${C.hasse.toFixed(1)} ✓`); set('n', C.n); set('h', C.cofactor);
  set('nflag', C.n === C.N ? `<span class="pill ok">${t('f_genall')}</span>` : `<span class="pill">${t('f_sub', C.n)}</span>`);
  if (!C.G || C.singular) return;
  const m = F.mode, n = C.n;
  if (m === 'add') {
    const P = fr.P, Q = fr.Q, det = fr.det;
    set('px', P.x); set('py', P.y); set('qx', Q.x); set('qy', Q.y);
    const tan = det.kind === 'tangent'; $('fpeq-sec').classList.toggle('inactive', tan || det.vertical); $('fpeq-tan').classList.toggle('inactive', !tan); $('fpeq-sec').classList.toggle('active', !tan && !det.vertical); $('fpeq-tan').classList.toggle('active', tan);
    if (det.vertical) { for (const id of ['invof', 'inv', 'num', 'inv2', 'lam', 'x3', 'y3']) set(id, '—'); set('ls', '0 (O)'); set('lok', ''); }
    else { set('invof', det.invOf); set('inv', det.invVal); set('num', det.num); set('inv2', det.invVal); set('lam', det.lambda); set('x3', det.x3); set('y3', det.y3); set('ls', lg(det.S)); set('lok', okm(dmodn(lg(P) + lg(Q), lg(det.S), n))); }
    set('lp', lg(P)); set('lq', lg(Q)); set('lsum', (lg(P) + lg(Q)) % n); set('nsteps', n);
  } else if (m === 'kg') {
    const plan = fr.plan, G = fr.P; set('gx', G.x); set('gy', G.y); set('k', F.k);
    if (!plan || !fr.op) { set('bits', '1'); return; }
    const op = fr.op;
    set('bits', plan.bits.split('').map((ch, i) => i < op.bit ? `<span style="color:#8ce99a">${ch}</span>` : i === op.bit ? `<b style="color:#fff;background:#2b4a7c;padding:0 3px;border-radius:3px">${ch}</b>` : `<span style="opacity:.45">${ch}</span>`).join(''));
    set('qx', plan.Q.isO ? 'O' : plan.Q.x); set('qy', plan.Q.isO ? '' : plan.Q.y); set('lq', lg(plan.Q)); set('klg', (F.k * lg(G)) % n); set('lok', dmodn(F.k * lg(G), lg(plan.Q), n) ? '<span class="okmark">✓</span>' : '');
    set('stepdesc', op.type === 'dbl' ? t('f_kg_dbl', op) : t('f_kg_add', op)); set('lam', fr.det.lambda === null ? '—' : fr.det.lambda);
    let rows = `<table class="mul"><tr><th>${t('f_op')}</th><th>m</th><th>m·G</th><th>log</th><th>m·log G mod n</th><th></th></tr>`;
    const cell = q => q.isO ? 'O' : `(${q.x}, ${q.y})`;
    rows += `<tr><td>${t('f_start')}</td><td>1</td><td>${cell(G)}</td><td>${lg(G)}</td><td>${lg(G)}</td><td></td></tr>`;
    plan.ops.forEach((o, j) => { const built = j < fr.step || (j === fr.step && fr.f > 0.55); rows += `<tr class="${j === fr.step ? 'cur' : ''}" style="opacity:${built ? 1 : 0.35}"><td>${o.type === 'dbl' ? '×2' : '+G'}</td><td>${o.mOut}</td><td>${cell(o.out)}</td><td>${lg(o.out)}</td><td>${(o.mOut * lg(G)) % n}</td><td>${dmodn(o.mOut * lg(G), lg(o.out), n) ? '✓' : '≠'}</td></tr>`; });
    rows += '</table>'; const tb = $('fp-multable'); if (tb && tb.innerHTML !== rows) tb.innerHTML = rows;
    const nd = plan.ops.filter(o => o.type === 'dbl').length; set('opcount', t('f_opcount', plan.ops.length, nd, F.k));
  } else if (m === 'log') {
    const r = fr.bsgs, G = C.G; set('gx', G.x); set('gy', G.y); set('qx', r.Q.isO ? 'O' : r.Q.x); set('qy', r.Q.isO ? '' : r.Q.y); set('n2', n); set('m', r.m); set('brute', t('f_brute_v', n)); set('bsgsv', t('f_bsgs_v', 2 * r.m));
    const done = fr.t >= modeInfo().T - 1 && r.found;
    set('found', done ? `<b>i = ${r.found.i}, j = ${r.found.j}, k = ${r.found.i}·${r.m} + ${r.found.j} = ${r.found.k}</b> <span class="okmark">${r.found.k === F.k ? t('f_match') : t('f_matchmod', F.k)}</span>` : (r.found ? t('f_searching') : t('f_notfound')));
  } else if (m === 'endo') {
    set('beta', C.beta === null ? '—' : C.beta); set('lambda', C.lambda === null ? '—' : C.lambda);
    const P = fr.P; set('px', P.x); set('py', P.y); set('lp', lg(P));
    if (!fr.endo) { for (const id of ['e1x', 'e1y', 'le1', 'lle1', 'e2x', 'e2y', 'le2', 'lle2']) set(id, '—'); set('ok1', ''); set('ok2', ''); set('endonote', fr.caption); return; }
    const { P1, P2 } = fr.endo, Lm = C.lambda;
    set('e1x', P1.x); set('e1y', P1.y); set('le1', lg(P1)); set('lle1', (Lm * lg(P)) % n); set('ok1', dmodn(Lm * lg(P), lg(P1), n) ? '<span class="okmark">✓</span>' : '');
    set('e2x', P2.x); set('e2y', P2.y); set('le2', lg(P2)); set('lle2', (Lm * Lm % n * lg(P)) % n); set('ok2', dmodn(Lm * Lm % n * lg(P), lg(P2), n) ? '<span class="okmark">✓</span>' : '');
    set('endonote', t('f_endo_l', (Lm * Lm + Lm + 1) % n));
  } else if (m === 'bits') {
    const pl = fr.plan, G = C.G; if (!pl || !fr.register) return;
    const L = pl.L, B = Math.max(1, (C.p - 1).toString(2).length), cur = fr.register.cur;
    set('gx', G.x); set('gy', G.y); set('k', F.k); set('L', L); set('nm1', n - 1); set('nm1b', (n - 1).toString(2));
    set('bits', pl.bits.slice().reverse().map((b, idx) => { const i = L - 1 - idx; return i === cur && fr.phaseId !== 'peel' ? `<b style="color:#fff;background:#2b4a7c;padding:0 3px;border-radius:3px">${b}</b>` : `<span style="color:${b ? CB.bit1 : CB.bit0}">${b}</span>`; }).join(''));
    set('qx', pl.Q.isO ? 'O' : pl.Q.x); set('qy', pl.Q.isO ? '' : pl.Q.y); set('lq', lg(pl.Q)); set('lok', okm(dmodn(F.k * lg(G), lg(pl.Q), n)));
    set('bitsnow', `<span class="tag">${t('ph_' + fr.phaseId)}</span>${fr.phase}`);
    document.querySelectorAll('#fp-phasebtns button').forEach(b => b.classList.toggle('on', b.dataset.phase === fr.phaseId));
    const cell = q => q.isO ? 'O' : `(${q.x}, ${q.y})`;
    const PH = fr.phases, phIdx = id => PH.list.findIndex(x => x.id === id), curIdx = phIdx(fr.phaseId);
    const towerBuilt = i => i === 0 || curIdx > phIdx('tower') || (fr.phaseId === 'tower' && (i - 1 < fr.step || (i - 1 === fr.step && fr.f > 0.55)));
    const flipBuilt = i => { const fi = phIdx('flip'); if (curIdx > fi) return true; if (curIdx < fi) return false; const c = L - 1 - i; return c < fr.step || (c === fr.step && fr.f > 0.55); };
    const qx = pl.Q.isO ? 0 : pl.Q.x;
    const hamming = (a, b) => { let d = a ^ b, c = 0; while (d) { c += d & 1; d >>= 1; } return c; };
    let rows = `<table class="mul"><tr><th>i</th><th>k<sub>i</sub></th><th>T<sub>i</sub> = 2<sup>i</sup>G</th><th>log T<sub>i</sub></th><th>k′</th><th>Q′ = k′·G</th><th>Δx</th></tr>`;
    for (let i = L - 1; i >= 0; i--) {
      const tw = pl.tower[i], fl = pl.flips[L - 1 - i], tb = towerBuilt(i), fb = flipBuilt(i), isCur = cur === i && fr.phaseId !== 'peel';
      rows += `<tr class="${isCur ? 'cur' : ''}"><td>${i}</td><td style="color:${pl.bits[i] ? CB.bit1 : CB.bit0}"><b>${pl.bits[i]}</b></td><td style="opacity:${tb ? 1 : 0.35}">${cell(tw.pt)}</td><td style="opacity:${tb ? 1 : 0.35}">${(1 << i) % n}</td><td style="opacity:${fb ? 1 : 0.35}">${fl.k2}${fl.wrapped ? '*' : ''}</td><td style="opacity:${fb ? 1 : 0.35}">${cell(fl.out)}</td><td style="opacity:${fb ? 1 : 0.35}">${fl.out.isO ? '—' : hamming(qx, fl.out.x) + '/' + B}</td></tr>`;
    }
    rows += `</table><div class="small">${t('f_bits_tablenote', B)}${pl.flips.some(x => x.wrapped) ? ' ' + t('f_bits_wrapnote', n) : ''}</div>`;
    const tb = $('fp-bittable'); if (tb && tb.innerHTML !== rows) tb.innerHTML = rows;
    let prow;
    if (!pl.nOdd) prow = `<p class="small">${t('f_bits_peel_even', n)}</p>`;
    else {
      const pi = phIdx('peel');
      prow = `<table class="mul"><tr><th>d</th><th>Y<sub>d</sub></th><th>log Y<sub>d</sub></th><th>k<sub>d</sub></th><th>Y<sub>d</sub> − k<sub>d</sub>·G</th><th>Y<sub>d+1</sub> = ${pl.halfScalar}·(…)</th><th>log</th></tr>`;
      pl.peel.forEach((pe, d) => {
        const built = curIdx > pi || (fr.phaseId === 'peel' && (d < fr.step || (d === fr.step && fr.f > 0.15)));
        const done = curIdx > pi || (fr.phaseId === 'peel' && (d < fr.step || (d === fr.step && fr.f > 0.95)));
        prow += `<tr class="${fr.phaseId === 'peel' && d === fr.step ? 'cur' : ''}" style="opacity:${built ? 1 : 0.35}"><td>${d}</td><td>${cell(pe.Y)}</td><td>${pe.logY}</td><td style="color:${pe.bit ? CB.bit1 : CB.bit0}"><b>${built ? pe.bit : '?'}</b></td><td>${cell(pe.Y1)}</td><td style="opacity:${done ? 1 : 0.5}">${cell(pe.H)}</td><td style="opacity:${done ? 1 : 0.5}">${pe.logH}</td></tr>`;
      });
      prow += '</table>';
    }
    const pt = $('fp-peeltable'); if (pt && pt.innerHTML !== prow) pt.innerHTML = prow;
    drawHeat();
  }
}
function buildParams(container) {
  const pb = (arr, cls) => arr.map(p => `<button data-fp="${p}" class="${cls}">${p}</button>`).join('');
  container.innerHTML = `<h3>${t('p_title')}</h3>
    <div class="grid2">
      <label>${t('p_prime')}</label><div class="row"><input type="number" id="fp-p" min="5" max="1200" step="1" value="${F.p}"><span class="small" id="fp-pwarn"></span></div>
      <label>a</label><input type="number" id="fp-a" step="1" value="${F.a}">
      <label>b</label><input type="number" id="fp-b" step="1" value="${F.b}">
    </div>
    <p class="small" style="margin-top:8px">${t('p_family')}</p>
    <div class="row presets"><span class="small" style="width:100%">${t('p_like')}</span>${pb(PRESETS.like, 'ok')}</div>
    <div class="row presets" style="margin-top:4px"><span class="small" style="width:100%">${t('p_anom')}</span>${pb(PRESETS.anom, '')}</div>
    <div class="row presets" style="margin-top:4px"><span class="small" style="width:100%">${t('p_ss')}</span>${pb(PRESETS.ss, '')}</div>
    <div class="kv" id="fp-info" style="margin-top:10px"></div>
    <p class="small">${t('p_drag')}</p>
    <h3>${t('p_real')}</h3>
    <div class="small mono" style="word-break:break-all;line-height:1.5">
      p = 2²⁵⁶ − 2³² − 977<br>n = ${SECP.n.toString(16)}<br>G<sub>x</sub> = ${SECP.Gx.toString(16)}<br>β = ${SECP.beta.toString(16)}<br>λ = ${SECP.lambda.toString(16)}
    </div>
    <div class="row" style="margin-top:6px"><button id="fp-secp">${t('p_check')}</button></div>
    <div class="small" id="fp-secpres"></div>
    <p class="small">${t('p_realnote')}</p>`;
  const apply = () => {
    const p = +$('fp-p').value, a = +$('fp-a').value, b = +$('fp-b').value, warn = $('fp-pwarn');
    if (!isPrime(p) || p < 5 || p > 1200) { warn.textContent = t('p_pwarn'); return; }
    warn.textContent = ''; F.gsel = null; setCurve(p, a, b, false); S.t = 0; S.playing = true; refreshInfo(); A.fpAfterCurve && A.fpAfterCurve();
  };
  $('fp-p').addEventListener('change', apply); $('fp-a').addEventListener('change', apply); $('fp-b').addEventListener('change', apply);
  container.querySelectorAll('button[data-fp]').forEach(b => b.addEventListener('click', () => { $('fp-p').value = b.dataset.fp; $('fp-a').value = 0; $('fp-b').value = 7; apply(); }));
  $('fp-secp').addEventListener('click', () => { $('fp-secpres').innerHTML = t('p_res', secpCheck()); });
  refreshInfo();
}
function refreshInfo() {
  const C = F.curve, el = $('fp-info'); if (!el || !C) return;
  const rows = [[t('i_disc'), C.singular ? t('i_sing') : C.disc], [t('i_N'), `${C.N}${C.Nprime ? ' ' + t('f_prime') : ' = ' + C.Nfactors.join('·')}`], [t('i_trace'), `${C.trace} (|t| ≤ 2√p = ${C.hasse.toFixed(1)})`]];
  if (C.G) rows.push([t('i_G'), `(${C.G.x}, ${C.G.y}), ${t('i_order', C.n, C.nprime, C.cofactor)}`]);
  rows.push([t('i_pmod3'), `${C.p % 3}${C.p % 3 === 1 ? t('i_pmod3_1') : C.a === 0 ? t('i_pmod3_2') : ''}`]);
  if (C.beta !== null) rows.push(['β, λ', `${C.beta}, ${C.lambda === null ? '—' : C.lambda}`]);
  rows.push([t('i_anom'), C.anomalous ? t('i_anom_y') : t('i_no')]);
  rows.push([t('i_emb'), C.emb === null ? t('i_emb_none') : `${C.emb}${C.emb <= 6 ? t('i_emb_small') : ''}`]);
  rows.push([t('i_j'), C.a === 0 ? t('i_j0') : t('i_jother')]);
  el.innerHTML = rows.map(r => `<span>${r[0]}</span><span>${r[1]}</span>`).join('');
}
function updateGroupInfo(fr) {
  const C = F.curve, el = $('groupinfo'); if (!el || !C || !C.G) return;
  const rows = [[t('g_group'), t('g_elems', C.N, C.n === C.N, C.n)], [t('g_circle'), t('g_circle_v')]];
  for (const g of fr.group) if (Number.isFinite(g.theta)) rows.push([`log ${g.label}`, `${Math.round(g.theta * C.n)} ${t('g_of')} ${C.n}`]);
  el.innerHTML = rows.map(r => `<span>${r[0]}</span><span>${r[1]}</span>`).join('');
}
function setMode(m) { F.mode = m; S.t = 0; S.playing = true; S.dirty = true; S.staticDirty = true; F.planCache = F.bsgsCache = null; document.body.classList.toggle('mode-bits', m === 'bits'); }

setCurve(F.p, F.a, F.b, false);
// высота подписи влияет на раскладку решётки: перерисовать, когда она меняется
if (typeof ResizeObserver !== 'undefined' && $('caption2d')) new ResizeObserver(() => { S.dirty = true; }).observe($('caption2d'));
window.FP = { F, PRESETS, L, t, setCurve, setMode, modeInfo, computeFrame, render2d, pointer, buildStatic3d, updateDynamic3d, buildFormulas, updateFormulas, buildParams, refreshInfo, updateGroupInfo };
})();
