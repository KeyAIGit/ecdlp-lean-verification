/* ============================================================
   Ядро приложения: состояние, режимы, вычисление кадра
   ============================================================ */
(function () {
'use strict';
const { Curve, O, mod1 } = window.ECMath;

const COL = {
  P: '#ff6b6b', Q: '#4dabf7', R: '#cc5de8', X: '#ffd43b', S: '#51cf66',
  line: '#e9ecef', vert: '#adb5bd', A: '#ffa94d', B: '#3bc9db', grid: '#1b2536', axis: '#3a4a63',
  curve: '#74c0fc', oval: '#ffa94d', phys: '#f783ac'
};

const S = {
  a: -3, b: 1, curve: new Curve(-3, 1),
  mode: 'add',
  pts: { P: { comp: 1, theta: 0.86 }, Q: { comp: 1, theta: 0.44 }, R: { comp: 0, theta: 0.38 } },
  n: 5, k: 11, kgView: 'ladder', kgInit: false, field: 'real',
  t: 0, playing: false, speed: 1, dir: 1, loop: true,
  view: { cx: 0.5, cy: 0, scale: 70 },
  viewMode: (typeof window !== 'undefined' && window.innerWidth < 1000) ? '2d' : 'both',
  colorMode: 'theta', trails: true, sheet: true, secSheet: true, worldlines: true, torsion: true,
  mini: true, phys: false, ortho: false, zscale: 1, histN: 64,
  hl: null, drag: null, dirty: true, staticDirty: true,
  lastResolved: {},
  samples: null, sampleKey: ''
};

const MODES = {
  add:   { T: 3, unitSec: 2.0, pts: ['P', 'Q'], title: 'Сложение P + Q' },
  dbl:   { T: 3, unitSec: 2.0, pts: ['P'],      title: 'Удвоение 2P' },
  sweep: { T: 1, unitSec: 7.0, pts: ['P', 'Q'], title: 'Переход: секущая → касательная' },
  mul:   { T: 1, unitSec: 2.5, pts: ['P'],      title: 'Кратные точки nP' },
  assoc: { T: 2, unitSec: 4.0, pts: ['P', 'Q', 'R'], title: 'Ассоциативность' },
  kg:    { T: 1, unitSec: 2.8, pts: ['P'], title: 'Скалярное умножение Q = k·G' }
};
function modeInfo() {
  if (S.field === 'fp' && window.FP) return window.FP.modeInfo();
  const T = S.mode === 'mul' ? Math.max(1, S.n - 1) : S.mode === 'kg' ? Math.max(1, kgPlan().ops.length) : MODES[S.mode].T;
  return { T, unitSec: MODES[S.mode].unitSec, title: MODES[S.mode].title };
}
function modeT() { return modeInfo().T; }
function clamp(v, a, b) { return v < a ? a : v > b ? b : v; }
function ease(f) { f = clamp(f, 0, 1); return f * f * (3 - 2 * f); }

// ---------- кривая и выборка -------------------------------------------
function placeDefaultPoints() {
  const C = S.curve;
  if (C.ncomp === 2) { S.pts.P = { comp: 1, theta: 0.86 }; S.pts.Q = { comp: 1, theta: 0.44 }; S.pts.R = { comp: 0, theta: 0.38 }; }
  else { S.pts.P = { comp: 0, theta: 0.30 }; S.pts.Q = { comp: 0, theta: 0.45 }; S.pts.R = { comp: 0, theta: 0.72 }; }
  S.dirty = true; S.staticDirty = true;
}
function setCurve(a, b) {
  S.a = a; S.b = b; S.curve.set(a, b);
  S.sampleKey = ''; S.dirty = true; S.staticDirty = true;
  if (S.curve.ncomp < 2) for (const k in S.pts) S.pts[k].comp = 0;
}

function viewBox() {
  const el = document.getElementById('c2d');
  let w = el.clientWidth, h = el.clientHeight;
  if (S.field === 'fp' && S.fp) { const p = S.fp.p; return { xmin: 0, xmax: p, ymin: 0, ymax: p, w: w || 800, h: h || 600 }; }
  if (!w || !h) { if (S.view.w) { w = S.view.w; h = S.view.h; } else { const e3 = document.getElementById('c3d'); w = e3.clientWidth || 800; h = e3.clientHeight || 600; } }
  else { S.view.w = w; S.view.h = h; }
  const hw = w / 2 / S.view.scale, hh = h / 2 / S.view.scale;
  return { xmin: S.view.cx - hw, xmax: S.view.cx + hw, ymin: S.view.cy - hh, ymax: S.view.cy + hh, w, h };
}

function getSamples() {
  const C = S.curve, vb = viewBox();
  const xmaxRaw = Math.max(vb.xmax + 1, (C.e1 || 0) + 2);
  const xmax = (C.e1 || 0) + Math.ceil((xmaxRaw - (C.e1 || 0)) * 2) / 2;   // квантование, чтобы не пересчитывать каждый кадр
  const key = `${S.a}|${S.b}|${xmax}|${S.colorMode}`;
  if (S.samples && S.sampleKey === key) return S.samples;
  let arr;
  if (C.singular) arr = C.sampleSingular(vb.xmin - 2, xmax, 600);
  else {
    arr = [C.sampleComp0(xmax, 420)];
    if (C.ncomp === 2) arr.push(C.sampleComp1(260));
  }
  // цвета
  for (const s of arr) {
    s.col = new Array(s.n); s.theta = new Float64Array(s.n);
    for (let i = 0; i < s.n; i++) {
      let th = NaN;
      if (!C.singular) th = C.thetaOf({ isO: false, x: s.x[i], y: s.y[i], comp: s.comp });
      s.theta[i] = th;
      s.col[i] = colorFor(s.x[i], s.y[i], s.comp, th);
    }
  }
  S.samples = arr; S.sampleKey = key;
  return arr;
}

function hsl(h, s, l) { return `hsl(${((h % 360) + 360) % 360},${s}%,${l}%)`; }
function hueOf(theta) { return theta * 360; }
function colorFor(x, y, comp, theta) {
  const C = S.curve;
  switch (S.colorMode) {
    case 'theta':
      if (!Number.isFinite(theta)) return COL.curve;
      return hsl(hueOf(theta), 85, comp === 1 ? 70 : 57);
    case 'slope': {
      const lam = (3 * x * x + C.a) / (2 * y);
      const c = Math.atan(lam) / Math.PI + 0.5;      // 0..1
      return lerpColor3('#4dabf7', '#e9ecef', '#ff6b6b', c);
    }
    case 'comp': return comp === 1 ? COL.oval : COL.curve;
    default: return COL.curve;
  }
}
function hexToRgb(h) { const n = parseInt(h.slice(1), 16); return [(n >> 16) & 255, (n >> 8) & 255, n & 255]; }
function lerpColor3(c0, c1, c2, t) {
  const A = hexToRgb(c0), B = hexToRgb(c1), Cc = hexToRgb(c2);
  let r;
  if (t < 0.5) { const u = t * 2; r = A.map((v, i) => v + (B[i] - v) * u); }
  else { const u = (t - 0.5) * 2; r = B.map((v, i) => v + (Cc[i] - v) * u); }
  return `rgb(${r.map(v => Math.round(v)).join(',')})`;
}
function pointColor(pt) {   // цвет точки по текущей кодировке (для 3D и группы)
  return colorFor(pt.x, pt.y, pt.comp, pt.theta);
}

// ---------- точки -------------------------------------------------------
function resolve(name) {
  const rec = S.pts[name], C = S.curve;
  if (C.singular) {
    const last = S.lastResolved[name];
    const samples = getSamples();
    const p = C.nearest(last ? last.x : 0, last ? last.y : 1, samples);
    const r = p || { isO: false, x: 0, y: 0, comp: 0, theta: NaN };
    S.lastResolved[name] = r; return r;
  }
  let comp = rec.comp; if (C.ncomp < 2) comp = 0;
  let p = C.pointFromTheta(comp, rec.theta);
  if (p.isO) { rec.theta = 2e-4; p = C.pointFromTheta(comp, rec.theta); }
  S.lastResolved[name] = p;
  return p;
}
function setPointFromCurvePoint(name, p) {
  if (!p) return;
  S.pts[name].comp = p.comp;
  if (Number.isFinite(p.theta)) S.pts[name].theta = p.theta;
  S.lastResolved[name] = p;
  S.dirty = true; S.staticDirty = true;
}

// ---------- геометрия прямой -------------------------------------------
function mkLine(id, P, Q, det, progress, color) {
  const L = { id, kind: det.kind, progress, color, alpha: 1, vertical: det.vertical, x0: P.x, y0: P.y, slope: det.lambda, origin: P, other: Q };
  if (det.S && det.S.isO && !det.vertical) L.vertical = true;
  return L;
}

// ---------- кадры режимов ----------------------------------------------
function newFrame(t) {
  return { t, base: [], lines: [], inters: [], refl: [], results: [], caption: '', phase: '', group: [], arcs: [], det: null };
}
function bp(id, pt, label) { return { id, pt, color: COL[id] || COL.S, label: label || id, drag: true }; }

function frameAdd(t, isDbl) {
  const C = S.curve;
  const P = resolve('P'), Q = isDbl ? P : resolve('Q');
  const det = C.add(P, Q);
  const ph = Math.min(2, Math.floor(t)), f = clamp(t - ph, 0, 1);
  const fr = newFrame(t);
  fr.P = P; fr.Q = Q; fr.det = det;
  fr.base.push(bp('P', P));
  if (!isDbl) fr.base.push(bp('Q', Q));
  const tangent = det.kind === 'tangent';
  const lineName = det.vertical ? 'вертикальная прямая' : tangent ? 'касательная в P' : 'секущая через P и Q';
  fr.lines.push(mkLine('L', P, Q, det, ph >= 1 ? 1 : ease(f), COL.line));
  const sumLabel = isDbl ? '2P' : (tangent ? '2P' : 'P + Q');
  const interLabel = (isDbl || tangent) ? 'P∗P' : 'P∗Q';
  if (det.S.isO) {
    if (ph >= 1) fr.results.push({ id: 'S', pt: O, label: sumLabel + ' = O', color: COL.S, alpha: ph === 1 ? ease(f) : 1, isO: true, x: P.x });
    fr.phase = ph === 0 ? 'Шаг 1 из 3: проводим прямую' : ph === 1 ? 'Шаг 2 из 3: третья точка — O на бесконечности' : 'Шаг 3 из 3: −O = O, сумма равна O';
    fr.caption = det.vertical && Math.abs(P.y) < 1e-9 && isDbl
      ? '<b>y = 0:</b> касательная вертикальна, 2P = O — точка P имеет порядок 2.'
      : '<b>Q = −P:</b> прямая вертикальна, третья точка — O, поэтому P + Q = O.';
  } else {
    if (ph >= 1 && det.R && !det.R.isO) fr.inters.push({ id: 'X', pt: det.R, label: interLabel, color: COL.X, alpha: ph === 1 ? ease(f) : 1 });
    if (ph >= 2) {
      fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: ease(f), color: COL.S, alpha: 1 });
      fr.results.push({ id: 'S', pt: det.S, label: sumLabel, color: COL.S, alpha: f >= 0.999 ? 1 : 0.35 + 0.65 * ease(f) });
    }
    const steps = [
      `Шаг 1 из 3: ${lineName}`,
      `Шаг 2 из 3: третья точка пересечения ${interLabel}`,
      `Шаг 3 из 3: отражение ${interLabel} → ${sumLabel}`
    ];
    fr.phase = steps[ph];
    fr.caption = [
      `Проводим <b>${lineName}</b>. Наклон λ = ${fmt(det.lambda)}.`,
      `Прямая пересекает кубику ровно в трёх точках: x-координата третьей находится из теоремы Виета: x₃ = λ² − x₁ − x₂ = ${fmt(det.x3)}.`,
      `Отражаем ${interLabel} относительно оси x: получаем <b>${sumLabel}</b> = (${fmt(det.S.x)}, ${fmt(det.S.y)}). Отражение — взятие обратного элемента.`
    ][ph];
  }
  // группа
  fr.group.push({ id: 'P', theta: P.theta, comp: P.comp, color: COL.P, label: 'P', alpha: 1 });
  if (!isDbl) fr.group.push({ id: 'Q', theta: Q.theta, comp: Q.comp, color: COL.Q, label: 'Q', alpha: 1 });
  if (!det.S.isO && ph >= 1) fr.group.push({ id: 'S', theta: det.S.theta, comp: det.S.comp, color: COL.S, label: sumLabel, alpha: ph === 1 ? ease(f) : 1 });
  fr.arcs.push({ from: 0, to: P.theta, color: COL.P, r: 0 });
  fr.arcs.push({ from: P.theta, to: P.theta + Q.theta, color: COL.Q, r: 1 });
  return fr;
}

function frameSweep(t) {
  const C = S.curve;
  const P = resolve('P');
  const thP = P.theta, thQ0 = S.pts.Q.theta;
  t = clamp(t, 0, 1);
  const th = thQ0 + t * (thP - thQ0);
  const Q = C.singular ? resolve('Q') : (t >= 1 ? P : C.pointFromTheta(P.comp, th));
  const det = C.add(P, Q);
  const fr = newFrame(t);
  fr.P = P; fr.Q = Q; fr.det = det;
  fr.base.push(bp('P', P));
  fr.base.push({ id: 'Q', pt: Q, color: COL.Q, label: t >= 1 ? 'Q = P' : 'Q', drag: true, moving: true });
  fr.lines.push(mkLine('L', P, Q, det, 1, COL.line));
  const tangent = det.kind === 'tangent';
  const sumLabel = tangent ? '2P' : 'P + Q';
  if (det.S.isO) {
    fr.results.push({ id: 'S', pt: O, label: sumLabel + ' = O', color: COL.S, alpha: 1, isO: true, x: P.x });
  } else {
    if (det.R && !det.R.isO) { fr.inters.push({ id: 'X', pt: det.R, label: tangent ? 'P∗P' : 'P∗Q', color: COL.X, alpha: 1 });
    fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: 1, color: COL.S, alpha: 0.9, static: true }); }
    fr.results.push({ id: 'S', pt: det.S, label: sumLabel, color: COL.S, alpha: 1 });
  }
  const dl = Math.abs(det.lambdaSec - det.lambdaTan);
  fr.phase = tangent ? 'Предел достигнут: секущая стала касательной, P + Q перешло в 2P'
    : `Q движется к P равномерно по θ: θ(Q) = ${th.toFixed(4)} → θ(P) = ${thP.toFixed(4)}`;
  fr.caption = tangent
    ? `<b>Касательная.</b> λ = (3x₁² + a)/(2y₁) = ${fmt(det.lambdaTan)}. Единая формула даёт то же: ${fmt(det.lambdaUni)}. Точка P∗P — третья точка пересечения касательной (P считается дважды).`
    : `<b>Секущая.</b> λ<sub>сек</sub> = ${fmt(det.lambdaSec)}, λ<sub>кас</sub>(P) = ${fmt(det.lambdaTan)}, разность ${dl < 1e-4 ? dl.toExponential(2) : fmt(dl)}. Третья точка и сумма движутся непрерывно — скачка при Q = P не будет.`;
  if (C.singular) { fr.phase = 'Δ = 0: групповой параметр θ не определён'; fr.caption = 'На особой кривой переход Q → P по θ не определён; показана прямая через P и Q. Выберите a, b с Δ ≠ 0.'; }
  fr.sweep = { thQ0, thP, th, lamSec: det.lambdaSec, lamTan: det.lambdaTan, lamUni: det.lambdaUni, dl };
  fr.group.push({ id: 'P', theta: P.theta, comp: P.comp, color: COL.P, label: 'P', alpha: 1 });
  fr.group.push({ id: 'Q', theta: mod1(th), comp: P.comp, color: COL.Q, label: 'Q', alpha: 1 });
  if (!det.S.isO) fr.group.push({ id: 'S', theta: det.S.theta, comp: det.S.comp, color: COL.S, label: sumLabel, alpha: 1 });
  fr.arcs.push({ from: 0, to: P.theta, color: COL.P, r: 0 });
  fr.arcs.push({ from: P.theta, to: P.theta + th, color: COL.Q, r: 1 });
  return fr;
}

function frameMul(t) {
  const C = S.curve, n = S.n;
  const P = resolve('P');
  const chain = C.mul(P, n);                 // chain[k-1] = kP
  const T = n - 1;
  t = clamp(t, 0, T);
  const step = Math.min(n - 2, Math.floor(t)), f = clamp(t - step, 0, 1);
  const fr = newFrame(t);
  fr.P = P; fr.chain = chain; fr.step = step;
  fr.base.push(bp('P', P));
  const kCur = step + 1;                     // складываем P и kCur·P
  const det = chain[step + 1].det;
  fr.det = det; fr.Q = chain[kCur - 1].pt;
  // уже построенные кратные
  for (let k = 2; k <= kCur; k++) {
    const pt = chain[k - 1].pt;
    if (pt.isO) fr.results.push({ id: 'M' + k, pt: O, label: k + 'P = O', color: COL.S, alpha: 0.9, isO: true, x: P.x });
    else fr.results.push({ id: 'M' + k, pt, label: k + 'P', color: COL.S, alpha: 1, hue: true });
  }
  // предыдущие прямые (история)
  if (S.trails) for (let s = 0; s < step; s++) {
    const d = chain[s + 1].det, A = chain[s].pt;
    if (A.isO) continue;
    const L = mkLine('H' + s, P, A, d, 1, COL.line); L.alpha = 0.18; fr.lines.push(L);
  }
  const A = chain[kCur - 1].pt;
  const lineProg = ease(f / 0.4), interA = ease((f - 0.35) / 0.2), reflP = ease((f - 0.55) / 0.4);
  if (!A.isO) {
    fr.lines.push(mkLine('L', P, A, det, lineProg, COL.line));
    if (det.S.isO) {
      if (f > 0.35) fr.results.push({ id: 'S', pt: O, label: (kCur + 1) + 'P = O', color: COL.S, alpha: interA, isO: true, x: P.x });
    } else {
      if (f > 0.35) fr.inters.push({ id: 'X', pt: det.R, label: kCur === 1 ? 'P∗P' : `P∗${kCur}P`, color: COL.X, alpha: interA });
      if (f > 0.55) {
        fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: reflP, color: COL.S, alpha: 1 });
        fr.results.push({ id: 'S', pt: det.S, label: (kCur + 1) + 'P', color: COL.S, alpha: f >= 0.999 ? 1 : 0.3 + 0.7 * reflP, hue: true });
      }
    }
  } else {
    // kP = O: следующая точка снова P
    fr.results.push({ id: 'S', pt: P, label: (kCur + 1) + 'P = P', color: COL.S, alpha: 1 });
  }
  const kind = kCur === 1 ? 'касательная в P (удвоение)' : `секущая через P и ${kCur}P`;
  fr.phase = `Шаг ${step + 1} из ${T}: ${kind} → ${kCur + 1}P`;
  const thN = mod1((kCur + 1) * P.theta);
  fr.caption = C.singular ? `Строим <b>${kCur + 1}P = P + ${kCur}P</b> (на особой кривой θ не определён).`
    : `Строим <b>${kCur + 1}P = P + ${kCur}P</b>. На окружности группы это поворот на угол θ(P) = ${P.theta.toFixed(4)}: θ(${kCur + 1}P) = ${kCur + 1}·θ(P) mod 1 = ${thN.toFixed(4)}${det.S.isO ? '' : ` (вычислено по формулам: ${det.S.theta.toFixed(4)})`}.`;
  fr.group.push({ id: 'P', theta: P.theta, comp: P.comp, color: COL.P, label: 'P', alpha: 1 });
  for (let k = 2; k <= kCur + (f > 0.55 ? 1 : 0); k++) {
    const pt = chain[k - 1].pt;
    if (!pt.isO) fr.group.push({ id: 'M' + k, theta: pt.theta, comp: pt.comp, color: COL.S, label: k + 'P', alpha: k === kCur + 1 ? reflP : 1 });
  }
  fr.arcs.push({ from: kCur * P.theta, to: (kCur + 1) * P.theta, color: COL.Q, r: 1 });
  fr.arcs.push({ from: 0, to: kCur * P.theta, color: COL.P, r: 0, faint: true });
  return fr;
}

function frameAssoc(t) {
  const C = S.curve;
  const P = resolve('P'), Q = resolve('Q'), R = resolve('R');
  const d1 = C.add(P, Q), A = d1.S, d2 = C.add(A, R), S1 = d2.S;
  const d3 = C.add(Q, R), B = d3.S, d4 = C.add(P, B), S2 = d4.S;
  t = clamp(t, 0, 2);
  const c1 = clamp(t, 0, 1), c2 = clamp(t - 1, 0, 1);
  const fr = newFrame(t);
  fr.P = P; fr.Q = Q; fr.R = R; fr.assoc = { A, B, S1, S2, d1, d2, d3, d4 };
  fr.det = t < 1 ? (c1 < 0.5 ? d1 : d2) : (c2 < 0.5 ? d3 : d4);
  fr.base.push(bp('P', P), bp('Q', Q), bp('R', R));
  const dim1 = c2 > 0 ? 0.45 : 1;
  const construct = (c, dA, mid, dB, col, labMid, labFin, idp, alphaMul, finalId) => {
    const s1 = clamp(c / 0.5, 0, 1), s2 = clamp((c - 0.5) / 0.5, 0, 1);
    if (c <= 0) return;
    const L1 = mkLine(idp + 'L1', dA.P, dA.Q, dA, ease(s1), col); L1.alpha = alphaMul; fr.lines.push(L1);
    if (s1 > 0.6 && !dA.S.isO) fr.inters.push({ id: idp + 'X1', pt: dA.R, label: '', color: col, alpha: alphaMul * ease((s1 - 0.6) / 0.4) });
    if (s1 >= 1) {
      if (!dA.S.isO) { fr.refl.push({ id: idp + 'F1', from: dA.R, to: dA.S, progress: 1, color: col, alpha: alphaMul * 0.8, static: true }); }
      fr.results.push({ id: idp + 'M', pt: mid, label: labMid, color: col, alpha: alphaMul, isO: mid.isO, x: dA.P.x });
    }
    if (s2 > 0 && !mid.isO) {
      const L2 = mkLine(idp + 'L2', dB.P, dB.Q, dB, ease(s2), col); L2.alpha = alphaMul; fr.lines.push(L2);
      if (s2 > 0.6 && !dB.S.isO) fr.inters.push({ id: idp + 'X2', pt: dB.R, label: '', color: col, alpha: alphaMul * ease((s2 - 0.6) / 0.4) });
      if (s2 >= 1) {
        if (!dB.S.isO) fr.refl.push({ id: idp + 'F2', from: dB.R, to: dB.S, progress: 1, color: COL.S, alpha: alphaMul * 0.8, static: true });
        fr.results.push({ id: finalId, pt: dB.S, label: labFin, color: COL.S, alpha: 1, isO: dB.S.isO, x: dB.P.x, ring: finalId === 'S2' });
      }
    }
  };
  d1.P = P; d1.Q = Q; d2.P = A; d2.Q = R; d3.P = Q; d3.Q = R; d4.P = P; d4.Q = B;
  construct(c1, d1, A, d2, COL.A, 'P + Q', '(P + Q) + R', 'a', dim1, 'S1');
  construct(c2, d3, B, d4, COL.B, 'Q + R', 'P + (Q + R)', 'b', 1, 'S2');
  const diff = (S1.isO || S2.isO) ? (S1.isO && S2.isO ? 0 : NaN) : Math.hypot(S1.x - S2.x, S1.y - S2.y);
  fr.assoc.diff = diff;
  if (t < 1) { fr.phase = c1 < 0.5 ? 'Построение 1, шаг 1: P + Q' : 'Построение 1, шаг 2: (P + Q) + R'; fr.caption = 'Сначала складываем P и Q (оранжевые прямые), затем результат складываем с R.'; }
  else if (t < 2) { fr.phase = c2 < 0.5 ? 'Построение 2, шаг 1: Q + R' : 'Построение 2, шаг 2: P + (Q + R)'; fr.caption = 'Теперь другой порядок: сначала Q + R (голубые прямые), затем прибавляем P. Прямые совсем другие — а результат?'; }
  else { fr.phase = 'Оба построения завершены'; fr.caption = `<b>(P+Q)+R = P+(Q+R)</b>: расстояние между результатами ${Number.isFinite(diff) ? diff.toExponential(1) : '—'}. Геометрически это неочевидно (теорема Кэли–Бахараха), а в параметре θ тривиально: (θ<sub>P</sub>+θ<sub>Q</sub>)+θ<sub>R</sub> = θ<sub>P</sub>+(θ<sub>Q</sub>+θ<sub>R</sub>).`; }
  fr.group.push({ id: 'P', theta: P.theta, comp: P.comp, color: COL.P, label: 'P', alpha: 1 });
  fr.group.push({ id: 'Q', theta: Q.theta, comp: Q.comp, color: COL.Q, label: 'Q', alpha: 1 });
  fr.group.push({ id: 'R', theta: R.theta, comp: R.comp, color: COL.R, label: 'R', alpha: 1 });
  if (c1 >= 0.5 && !A.isO) fr.group.push({ id: 'A', theta: A.theta, comp: A.comp, color: COL.A, label: 'P+Q', alpha: dim1 });
  if (c2 >= 0.5 && !B.isO) fr.group.push({ id: 'B', theta: B.theta, comp: B.comp, color: COL.B, label: 'Q+R', alpha: 1 });
  if ((c1 >= 1 || c2 >= 1) && !S1.isO) fr.group.push({ id: 'S', theta: S1.theta, comp: S1.comp, color: COL.S, label: 'сумма', alpha: 1 });
  fr.arcs.push({ from: 0, to: P.theta, color: COL.P, r: 0 });
  fr.arcs.push({ from: P.theta, to: P.theta + Q.theta, color: COL.Q, r: 1 });
  fr.arcs.push({ from: P.theta + Q.theta, to: P.theta + Q.theta + R.theta, color: COL.R, r: 2 });
  return fr;
}

// ---------- скалярное умножение k·G (удвоение–сложение) -------------------
let kgCache = { key: '', plan: null };
function kgPlan() {
  const C = S.curve, G = resolve('P');
  const key = [S.a, S.b, S.pts.P.comp, S.pts.P.theta, S.k, G.x, G.y].join('|');
  if (kgCache.key === key) return kgCache.plan;
  const bits = S.k.toString(2), ops = [];
  let acc = G, m = 1;
  for (let i = 1; i < bits.length; i++) {
    let det = C.add(acc, acc);
    ops.push({ type: 'dbl', bit: i, A: acc, B: acc, det, out: det.S, mIn: m, mOut: 2 * m }); acc = det.S; m *= 2;
    if (bits[i] === '1') {
      det = C.add(acc, G);
      ops.push({ type: 'add', bit: i, A: acc, B: G, det, out: det.S, mIn: m, mOut: m + 1 }); acc = det.S; m += 1;
    }
  }
  const plan = { G, bits, ops, Q: acc, k: S.k };
  kgCache = { key, plan };
  return plan;
}
// список операций для «лестницы» и «спирали» в 3D (режимы nP и k·G)
function ladderOps() {
  if (S.field === 'fp') { if (window.FP && S.fp.mode === 'kg' && S.fp.curve && S.fp.curve.G) { const p = S.fp.curve.plan(S.fp.curve.G, S.fp.k); return { G: p.G, ops: p.ops }; } return null; }
  if (S.mode === 'kg') { const p = kgPlan(); return { G: p.G, ops: p.ops }; }
  if (S.mode === 'mul') {
    const P = resolve('P'), chain = S.curve.mul(P, S.n), ops = [];
    for (let j = 0; j < chain.length - 1; j++) ops.push({ type: j === 0 ? 'dbl' : 'add', A: chain[j].pt, B: P, det: chain[j + 1].det, out: chain[j + 1].pt, mIn: j + 1, mOut: j + 2 });
    return { G: P, ops };
  }
  return null;
}
function frameKg(t) {
  const C = S.curve, plan = kgPlan(), ops = plan.ops, n = ops.length, G = plan.G;
  t = clamp(t, 0, n);
  const step = Math.min(n - 1, Math.floor(t)), f = clamp(t - step, 0, 1);
  const op = ops[step], det = op.det;
  const fr = newFrame(t);
  fr.P = G; fr.Q = op.A.isO ? G : op.A; fr.det = det; fr.plan = plan; fr.step = step; fr.f = f; fr.op = op;
  fr.base.push({ id: 'P', pt: G, color: COL.P, label: 'G', drag: true });
  for (let j = 0; j < step; j++) {
    const o = ops[j];
    if (S.trails && !o.A.isO && o.det.kind !== 'identity' && o.det.kind !== 'none') { const L = mkLine('H' + j, o.A, o.B, o.det, 1, o.type === 'dbl' ? '#ffe066' : COL.line); L.alpha = 0.16; fr.lines.push(L); }
    if (!o.out.isO) fr.results.push({ id: 'K' + j, pt: o.out, label: o.mOut + 'G', color: COL.S, alpha: j === step - 1 ? 1 : 0.6, hue: true });
  }
  const lineProg = ease(f / 0.4), interA = ease((f - 0.35) / 0.2), reflP = ease((f - 0.55) / 0.4);
  const outLabel = op.mOut + 'G';
  if (op.A.isO) {
    if (op.out.isO) fr.results.push({ id: 'S', pt: O, label: outLabel + ' = O', color: COL.S, alpha: 1, isO: true, x: G.x });
    else fr.results.push({ id: 'S', pt: op.out, label: outLabel + ' = G', color: COL.S, alpha: 1 });
  } else {
    fr.lines.push(mkLine('L', op.A, op.B, det, lineProg, op.type === 'dbl' ? '#ffe066' : COL.line));
    if (det.S.isO) { if (f > 0.35) fr.results.push({ id: 'S', pt: O, label: outLabel + ' = O', color: COL.S, alpha: interA, isO: true, x: op.A.x }); }
    else {
      if (f > 0.35 && det.R && !det.R.isO) fr.inters.push({ id: 'X', pt: det.R, label: '−' + outLabel, color: COL.X, alpha: interA });
      if (f > 0.55) {
        fr.refl.push({ id: 'F', from: det.R, to: det.S, progress: reflP, color: COL.S, alpha: 1 });
        fr.results.push({ id: 'S', pt: det.S, label: outLabel, color: COL.S, alpha: f >= 0.999 ? 1 : 0.3 + 0.7 * reflP, hue: true });
      }
    }
  }
  const what = op.type === 'dbl' ? `удвоение ${op.mIn}G → ${op.mOut}G (касательная в ${op.mIn}G)` : `прибавляем G: ${op.mIn}G + G → ${op.mOut}G (секущая)`;
  fr.phase = `Шаг ${step + 1} из ${n}: ${what}`;
  fr.caption = `<b>Q = ${plan.k}·G</b>, k = ${plan.bits}₂. Бит № ${op.bit + 1} равен ${plan.bits[op.bit]}: ${op.type === 'dbl' ? 'сначала удваиваем накопленную точку' : 'бит единичный — прибавляем G'}. ` +
    (C.singular ? '' : `На окружности группы: θ(${op.mOut}G) = ${op.mOut}·θ(G) mod 1 = ${mod1(op.mOut * G.theta).toFixed(4)}.`);
  fr.group.push({ id: 'P', theta: G.theta, comp: G.comp, color: COL.P, label: 'G', alpha: 1 });
  for (let j = 0; j <= step; j++) {
    const o = ops[j]; if (o.out.isO) continue;
    if (j === step && f <= 0.55) continue;
    fr.group.push({ id: 'K' + j, theta: o.out.theta, comp: o.out.comp, color: COL.S, label: o.mOut + 'G', alpha: j === step ? reflP : 1 });
  }
  if (!op.A.isO && Number.isFinite(op.A.theta)) {
    const add = op.type === 'dbl' ? op.A.theta : G.theta;
    fr.arcs.push({ from: op.A.theta, to: op.A.theta + add, color: op.type === 'dbl' ? '#ffe066' : COL.Q, r: 1 });
  }
  return fr;
}

function computeFrame(t) {
  if (S.field === 'fp' && window.FP) return window.FP.computeFrame(t);
  switch (S.mode) {
    case 'add': return frameAdd(t, false);
    case 'dbl': return frameAdd(t, true);
    case 'sweep': return frameSweep(t);
    case 'mul': return frameMul(t);
    case 'assoc': return frameAssoc(t);
    case 'kg': return frameKg(t);
  }
}

// история кадров для 3D и шлейфов
let histCache = { key: '', frames: [] };
function historyKey() {
  const p = S.pts;
  return [S.mode, S.a, S.b, p.P.comp, p.P.theta, p.Q.comp, p.Q.theta, p.R.comp, p.R.theta, S.n, S.k, S.histN, S.trails].join('|');
}
function getHistory() {
  const key = historyKey();
  if (histCache.key === key) return histCache.frames;
  const T = modeT(), K = S.histN;
  const frames = [];
  for (let k = 0; k < K; k++) frames.push(computeFrame(T * k / (K - 1)));
  histCache = { key, frames };
  return frames;
}

function fmt(v, d) {
  if (v === undefined || v === null || Number.isNaN(v)) return '—';
  if (!Number.isFinite(v)) return v > 0 ? '∞' : '−∞';
  d = d === undefined ? 4 : d;
  const a = Math.abs(v);
  let s = (a >= 1e5 || (a < 1e-4 && a > 0)) ? a.toExponential(3) : a.toFixed(d);
  return (v < 0 ? '−' : '') + s;
}

window.APP = { S, COL, MODES, modeT, modeInfo, clamp, ease, setCurve, placeDefaultPoints, viewBox, getSamples, resolve, setPointFromCurvePoint,
  computeFrame, getHistory, kgPlan, ladderOps, fmt, hsl, hueOf, colorFor, pointColor, O, mod1 };
})();
