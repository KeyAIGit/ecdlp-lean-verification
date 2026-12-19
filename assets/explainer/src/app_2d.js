/* ============================================================
   2D-вид: Canvas, взаимодействие, окружность группы
   ============================================================ */
(function () {
'use strict';
const A = window.APP, S = A.S, COL = A.COL, O = A.O, mod1 = A.mod1, fmt = A.fmt;

const c2d = document.getElementById('c2d');
const ctx = c2d.getContext('2d');
const cg = document.getElementById('cgroup');
const cgBig = document.getElementById('cgroupbig');
let W = 300, H = 300, dpr = 1;

function resize2d() {
  dpr = Math.min(window.devicePixelRatio || 1, 2);
  W = c2d.clientWidth; H = c2d.clientHeight;
  if (W === 0 || H === 0) return;
  c2d.width = Math.round(W * dpr); c2d.height = Math.round(H * dpr);
  for (const c of [cg]) { const w = c.clientWidth, h = c.clientHeight; c.width = Math.round(w * dpr); c.height = Math.round(h * dpr); }
  S.dirty = true; S.staticDirty = true;
}
const w2s = (x, y) => [(x - S.view.cx) * S.view.scale + W / 2, H / 2 - (y - S.view.cy) * S.view.scale];
const s2w = (sx, sy) => [(sx - W / 2) / S.view.scale + S.view.cx, S.view.cy - (sy - H / 2) / S.view.scale];

function niceStep(pxPerUnit, targetPx) {
  const raw = targetPx / pxPerUnit, p = Math.pow(10, Math.floor(Math.log10(raw)));
  const m = raw / p;
  return p * (m < 1.5 ? 1 : m < 3.5 ? 2 : m < 7.5 ? 5 : 10);
}

function textHalo(txt, x, y, color, font, align) {
  ctx.font = font || '13px system-ui, sans-serif';
  ctx.textAlign = align || 'left'; ctx.textBaseline = 'middle';
  ctx.lineWidth = 4; ctx.strokeStyle = 'rgba(7,10,16,0.9)'; ctx.lineJoin = 'round';
  ctx.strokeText(txt, x, y); ctx.fillStyle = color; ctx.fillText(txt, x, y);
}

// отрезок прямой внутри окна: возвращает [A, B] в мировых координатах или null
function clipLine(L, box, pad) {
  pad = pad || 0;
  const xmin = box.xmin - pad, xmax = box.xmax + pad, ymin = box.ymin - pad, ymax = box.ymax + pad;
  if (L.vertical || !Number.isFinite(L.slope) || Math.abs(L.slope) > 1e7) {
    const x = L.vertical ? L.x0 : L.x0;
    if (x < xmin || x > xmax) return null;
    return [[x, ymin], [x, ymax]];
  }
  const pts = [];
  const yAt = x => L.y0 + L.slope * (x - L.x0), xAt = y => L.x0 + (y - L.y0) / L.slope;
  let y = yAt(xmin); if (y >= ymin && y <= ymax) pts.push([xmin, y]);
  y = yAt(xmax); if (y >= ymin && y <= ymax) pts.push([xmax, y]);
  if (Math.abs(L.slope) > 1e-12) {
    let x = xAt(ymin); if (x > xmin && x < xmax) pts.push([x, ymin]);
    x = xAt(ymax); if (x > xmin && x < xmax) pts.push([x, ymax]);
  }
  if (pts.length < 2) return null;
  pts.sort((p, q) => p[0] - q[0] || p[1] - q[1]);
  return [pts[0], pts[pts.length - 1]];
}
// часть отрезка, выросшая из origin на долю progress
function growSegment(seg, L, progress) {
  if (progress >= 1) return seg;
  const [Apt, Bpt] = seg;
  const dx = Bpt[0] - Apt[0], dy = Bpt[1] - Apt[1], len = Math.hypot(dx, dy);
  if (len < 1e-12) return seg;
  const ux = dx / len, uy = dy / len;
  const o = L.origin && !L.origin.isO ? L.origin : { x: L.x0, y: L.y0 };
  const so = (o.x - Apt[0]) * ux + (o.y - Apt[1]) * uy;      // положение origin вдоль отрезка
  const Lmax = Math.max(so, len - so);
  const s1 = Math.max(0, so - progress * Lmax), s2 = Math.min(len, so + progress * Lmax);
  return [[Apt[0] + ux * s1, Apt[1] + uy * s1], [Apt[0] + ux * s2, Apt[1] + uy * s2]];
}
A.clipLine = clipLine; A.growSegment = growSegment;

// точки кручения θ = k/n (кэш)
let torsCache = { key: '', pts: [] };
function torsionPoints() {
  const C = S.curve, key = `${S.a}|${S.b}`;
  if (torsCache.key === key) return torsCache.pts;
  const out = [];
  if (!C.singular) {
    const gcd = (a, b) => b ? gcd(b, a % b) : a;
    for (const n of [2, 3, 4]) for (let k = 0; k < n; k++) {
      if (k === 0 && n !== 2) continue;
      if (gcd(k, n) !== 1 && !(k === 0)) continue;
      for (let comp = 0; comp < C.ncomp; comp++) {
        if (k === 0 && comp === 0) continue;                 // это O
        const p = C.pointFromTheta(comp, k / n);
        if (!p.isO) out.push({ p, n, k, comp });
      }
    }
  }
  torsCache = { key, pts: out };
  return out;
}
A.torsionPoints = torsionPoints;

function drawPointDisc(x, y, r, color, alpha, hollow, ring) {
  ctx.save(); ctx.globalAlpha = alpha;
  ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2);
  if (hollow) { ctx.lineWidth = 2.5; ctx.strokeStyle = color; ctx.stroke(); ctx.fillStyle = 'rgba(7,10,16,0.75)'; ctx.fill(); ctx.stroke(); }
  else { ctx.fillStyle = color; ctx.fill(); ctx.lineWidth = 2; ctx.strokeStyle = '#fff'; ctx.stroke(); }
  if (ring) { ctx.beginPath(); ctx.arc(x, y, r + 5, 0, Math.PI * 2); ctx.lineWidth = 2; ctx.strokeStyle = color; ctx.setLineDash([3, 3]); ctx.stroke(); ctx.setLineDash([]); }
  ctx.restore();
}
function halo(x, y, r, color) {
  ctx.save(); ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fillStyle = color; ctx.globalAlpha = 0.25; ctx.fill(); ctx.globalAlpha = 0.9; ctx.lineWidth = 2; ctx.strokeStyle = color; ctx.stroke(); ctx.restore();
}

function offscreen(sx, sy) { return sx < -4 || sx > W + 4 || sy < -4 || sy > H + 4; }
function edgeMarker(sx, sy, pt, label, color, alpha) {
  const m = 16, ex = Math.min(Math.max(sx, m), W - m), ey = Math.min(Math.max(sy, m + 14), H - m);
  const ang = Math.atan2(sy - ey, sx - ex);
  ctx.save(); ctx.globalAlpha = Math.max(0.55, alpha === undefined ? 1 : alpha); ctx.translate(ex, ey); ctx.rotate(ang);
  ctx.beginPath(); ctx.moveTo(9, 0); ctx.lineTo(-5, -6); ctx.lineTo(-5, 6); ctx.closePath(); ctx.fillStyle = color; ctx.fill(); ctx.restore();
  const left = ex < W / 2;
  textHalo(`${label ? label + ' ' : ''}(${fmt(pt.x, 2)}; ${fmt(pt.y, 2)}) — за краем окна`, left ? ex + 12 : ex - 12, ey + (ey < H / 2 ? 15 : -15), color, '11.5px system-ui', left ? 'left' : 'right');
}

function render2d(frame) {
  if (W === 0) return;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, W, H);
  const box = A.viewBox(), C = S.curve, sc = S.view.scale;

  // сетка
  const step = niceStep(sc, 80);
  ctx.lineWidth = 1;
  const x0 = Math.floor(box.xmin / step) * step, y0 = Math.floor(box.ymin / step) * step;
  for (let x = x0; x <= box.xmax; x += step) {
    const [sx] = w2s(x, 0); const major = Math.abs(x) < 1e-9;
    ctx.strokeStyle = major ? COL.axis : COL.grid; ctx.beginPath(); ctx.moveTo(Math.round(sx) + 0.5, 0); ctx.lineTo(Math.round(sx) + 0.5, H); ctx.stroke();
    if (!major) textHalo(fmtTick(x), sx + 3, H - 10, '#5b6b84', '11px system-ui');
  }
  for (let y = y0; y <= box.ymax; y += step) {
    const [, sy] = w2s(0, y); const major = Math.abs(y) < 1e-9;
    ctx.strokeStyle = major ? COL.axis : COL.grid; ctx.beginPath(); ctx.moveTo(0, Math.round(sy) + 0.5); ctx.lineTo(W, Math.round(sy) + 0.5); ctx.stroke();
    if (!major) textHalo(fmtTick(y), 6, sy - 8, '#5b6b84', '11px system-ui');
  }
  { const [sx, sy] = w2s(0, 0); textHalo('x', W - 14, sy - 10, '#8b9bb4', 'italic 13px serif'); textHalo('y', sx + 8, 12, '#8b9bb4', 'italic 13px serif'); }

  const samples = A.getSamples();

  // физическая аналогия: потенциал и разрешённые области
  if (S.phys) drawPhysics(frame, box);

  // кривая
  ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  for (const s of samples) {
    ctx.lineWidth = s.comp === 1 ? 2.6 : 2.8;
    let px = NaN, py = NaN;
    for (let i = 0; i < s.n; i++) {
      const [sx, sy] = w2s(s.x[i], s.y[i]);
      if (i > 0) {
        const out = (sx < -50 && px < -50) || (sx > W + 50 && px > W + 50) || (sy < -50 && py < -50) || (sy > H + 50 && py > H + 50);
        if (!out) { ctx.strokeStyle = s.col[i]; ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(sx, sy); ctx.stroke(); }
      }
      px = sx; py = sy;
    }
    if (s.closed && s.n > 1) { const [ax, ay] = w2s(s.x[0], s.y[0]); ctx.strokeStyle = s.col[0]; ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(ax, ay); ctx.stroke(); }
  }

  // точки кручения
  if (S.torsion && !C.singular) for (const tp of torsionPoints()) {
    const [sx, sy] = w2s(tp.p.x, tp.p.y);
    if (sx < -20 || sx > W + 20 || sy < -20 || sy > H + 20) continue;
    ctx.save(); ctx.translate(sx, sy); ctx.rotate(Math.PI / 4);
    ctx.fillStyle = '#0b0f17'; ctx.strokeStyle = '#c0cbe0'; ctx.lineWidth = 1.3;
    ctx.beginPath(); ctx.rect(-3.5, -3.5, 7, 7); ctx.fill(); ctx.stroke(); ctx.restore();
    textHalo(String(tp.comp === 1 && tp.n % 2 === 1 ? 2 * tp.n : tp.n), sx + 6, sy - 8, '#9aa9c0', '10px system-ui');
  }

  // шлейфы (история) — прозрачность = давность
  if (S.trails && S.mode === 'sweep') {
    const hist = A.getHistory();
    const past = hist.filter(h => h.t < frame.t - 1e-9);
    const Nsh = Math.min(14, past.length);
    for (let j = 0; j < Nsh; j++) {
      const h = past[past.length - 1 - Math.round(j * (past.length - 1) / Math.max(1, Nsh - 1))];
      const al = 0.32 * (1 - j / Nsh) + 0.03;
      for (const L of h.lines) {
        const seg = clipLine(L, box, 1); if (!seg) continue;
        const [a, b] = seg, [ax, ay] = w2s(a[0], a[1]), [bx, by] = w2s(b[0], b[1]);
        ctx.save(); ctx.globalAlpha = al; ctx.strokeStyle = COL.line; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx, by); ctx.stroke(); ctx.restore();
      }
      for (const r of h.results) if (!r.isO) { const [sx, sy] = w2s(r.pt.x, r.pt.y); drawPointDisc(sx, sy, 3.5, COL.S, al * 1.6, false); }
      for (const b of h.base) if (b.id === 'Q' && !b.pt.isO) { const [sx, sy] = w2s(b.pt.x, b.pt.y); drawPointDisc(sx, sy, 3.5, COL.Q, al * 1.6, false); }
      for (const x of h.inters) { const [sx, sy] = w2s(x.pt.x, x.pt.y); drawPointDisc(sx, sy, 3, COL.X, al * 1.4, true); }
    }
  }

  // прямые
  const hlLine = S.hl === 'lambda' || S.hl === 'line' || S.hl === 'sec' || S.hl === 'tan';
  for (const L of frame.lines) {
    const seg = clipLine(L, box, 1); if (!seg) continue;
    const g = growSegment(seg, L, L.progress);
    const [ax, ay] = w2s(g[0][0], g[0][1]), [bx, by] = w2s(g[1][0], g[1][1]);
    ctx.save(); ctx.globalAlpha = L.alpha;
    if (hlLine && L.id === 'L') { ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 7; ctx.globalAlpha = 0.25; ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx, by); ctx.stroke(); ctx.globalAlpha = L.alpha; }
    ctx.strokeStyle = L.color; ctx.lineWidth = L.kind === 'tangent' ? 2.2 : 1.8;
    if (L.vertical) ctx.setLineDash([6, 5]);
    ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx, by); ctx.stroke(); ctx.setLineDash([]);
    ctx.restore();
    if (L.id === 'L' && L.progress >= 0.999 && !L.vertical) {
      const lab = L.kind === 'tangent' ? 'касательная' : 'секущая';
      const len = Math.hypot(bx - ax, by - ay) || 1, ux = (bx - ax) / len, uy = (by - ay) / len;
      let ex = bx - ux * 46, ey = by - uy * 46;
      if (ex > W - 140 && ey < 140 && S.mini) { ex = ax + ux * 46; ey = ay + uy * 46; }
      textHalo(lab, Math.min(Math.max(ex, 50), W - 50), Math.min(Math.max(ey - 12, 14), H - 14), '#cbd5e1', '12px system-ui', 'center');
    }
  }

  // отражения
  for (const r of frame.refl) {
    const [fx, fy] = w2s(r.from.x, r.from.y), [tx, ty] = w2s(r.to.x, r.to.y);
    ctx.save(); ctx.globalAlpha = r.alpha * (r.static ? 0.7 : 1);
    ctx.strokeStyle = COL.vert; ctx.lineWidth = 1.2; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(fx, fy); ctx.lineTo(tx, ty); ctx.stroke(); ctx.setLineDash([]);
    // ось x — зеркало
    const [, sy0] = w2s(0, 0);
    if (!r.static) {
      ctx.strokeStyle = 'rgba(255,255,255,0.35)'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(fx - 18, sy0); ctx.lineTo(fx + 18, sy0); ctx.stroke();
      const my = fy + (ty - fy) * r.progress;
      if (r.progress < 0.999) drawPointDisc(fx, my, 6, r.color, 0.9, false);
      textHalo('y → −y', fx + 10, (fy + ty) / 2, '#cbd5e1', '12px system-ui');
    }
    ctx.restore();
  }

  // подсветка x₃ / y₃
  if (S.hl === 'x3' || S.hl === 'y3') {
    const det = frame.det;
    if (det && det.S && !det.S.isO) {
      ctx.save(); ctx.strokeStyle = '#ffd43b'; ctx.setLineDash([2, 4]); ctx.lineWidth = 1.2;
      if (S.hl === 'x3') { const [sx] = w2s(det.S.x, 0); ctx.beginPath(); ctx.moveTo(sx, 0); ctx.lineTo(sx, H); ctx.stroke(); textHalo('x₃ = ' + fmt(det.S.x), sx + 6, H - 44, '#ffd43b', '12px system-ui'); }
      else { const [, sy] = w2s(0, det.S.y); ctx.beginPath(); ctx.moveTo(0, sy); ctx.lineTo(W, sy); ctx.stroke(); textHalo('y₃ = ' + fmt(det.S.y), W - 8, sy - 10, '#ffd43b', '12px system-ui', 'right'); }
      ctx.restore();
    }
  }

  // точки пересечения
  for (const x of frame.inters) {
    const [sx, sy] = w2s(x.pt.x, x.pt.y);
    if (offscreen(sx, sy)) { if (x.alpha > 0.5) edgeMarker(sx, sy, x.pt, x.label, x.color, x.alpha); continue; }
    if (S.hl === 'X') halo(sx, sy, 14, x.color);
    drawPointDisc(sx, sy, 6, x.color, x.alpha, true);
    if (x.label) textHalo(x.label, sx + 10, sy - 12, x.color, 'italic 13px serif');
  }
  // результаты
  for (const r of frame.results) {
    if (r.isO) { drawOLabel(r, box); continue; }
    const [sx, sy] = w2s(r.pt.x, r.pt.y);
    const col = r.hue && S.colorMode === 'theta' ? A.pointColor(r.pt) : r.color;
    if (offscreen(sx, sy)) { if (r.alpha > 0.5) edgeMarker(sx, sy, r.pt, r.label, col, r.alpha); continue; }
    if (S.hl === 'S' && (r.id === 'S' || r.id === 'S1' || r.id === 'S2')) halo(sx, sy, 15, col);
    if (r.ring) { ctx.save(); ctx.globalAlpha = r.alpha; ctx.beginPath(); ctx.arc(sx, sy, 11, 0, Math.PI * 2); ctx.lineWidth = 2.5; ctx.strokeStyle = COL.B; ctx.stroke(); ctx.restore(); textHalo(r.label, sx + 14, sy + 14, COL.B, 'italic 13px serif'); continue; }
    drawPointDisc(sx, sy, 6.5, col, r.alpha, false);
    textHalo(r.label, sx + 10, sy + 14, col, 'italic 13.5px serif');
  }
  // базовые точки
  for (const b of frame.base) {
    if (b.pt.isO) continue;
    const [sx, sy] = w2s(b.pt.x, b.pt.y);
    if (S.hl === b.id) halo(sx, sy, 16, b.color);
    const dragging = S.drag && S.drag.id === b.id;
    drawPointDisc(sx, sy, dragging ? 9 : 7.5, b.color, 1, false);
    textHalo(b.label, sx + 11, sy - 13, b.color, 'italic 15px serif');
  }

  // мини-окружность группы
  if (S.mini && !C.singular) { cg.style.display = ''; drawGroup(cg, frame, false); } else cg.style.display = 'none';
  if (document.getElementById('tab-group').classList.contains('on')) drawGroup(cgBig, frame, true);

  if (C.singular) textHalo('Δ = 0: кривая сингулярна (' + (C.kind === 'cusp' ? 'касп' : 'узел') + '), группа и θ не определены', 12, 30, '#ffa94d', '13px system-ui');
}
function fmtTick(v) { const a = Math.abs(v); const s = a >= 100 ? a.toFixed(0) : a >= 10 ? a.toFixed(1).replace(/\.0$/, '') : (+a.toFixed(3)).toString(); return (v < 0 ? '−' : '') + s; }

function drawOLabel(r, box) {
  const x = r.x !== undefined ? r.x : (r.pt && Number.isFinite(r.pt.x) ? r.pt.x : S.view.cx);
  const [sx] = w2s(x, 0);
  ctx.save(); ctx.globalAlpha = r.alpha;
  ctx.strokeStyle = COL.S; ctx.lineWidth = 1.2; ctx.setLineDash([3, 5]);
  ctx.beginPath(); ctx.moveTo(sx, 0); ctx.lineTo(sx, H); ctx.stroke(); ctx.setLineDash([]);
  ctx.beginPath(); ctx.moveTo(sx, 8); ctx.lineTo(sx - 6, 20); ctx.lineTo(sx + 6, 20); ctx.closePath(); ctx.fillStyle = COL.S; ctx.fill();
  ctx.beginPath(); ctx.moveTo(sx, H - 8); ctx.lineTo(sx - 6, H - 20); ctx.lineTo(sx + 6, H - 20); ctx.closePath(); ctx.fill();
  textHalo(r.label + ' — точка на бесконечности: вертикальная прямая уходит в O (верх и низ — одна точка)', Math.min(sx + 10, W - 330), 58, COL.S, '12.5px system-ui');
  ctx.restore();
  void box;
}

function drawPhysics(frame, box) {
  const C = S.curve;
  // разрешённые области на оси x: f(x) ≥ 0
  const [, sy0] = w2s(0, 0);
  ctx.save();
  ctx.strokeStyle = COL.phys; ctx.lineWidth = 1.6; ctx.globalAlpha = 0.9;
  ctx.beginPath(); let started = false;
  const N = 300;
  for (let i = 0; i <= N; i++) {
    const x = box.xmin + (box.xmax - box.xmin) * i / N, v = C.V(x);
    const [sx, sy] = w2s(x, v);
    if (sy < -H || sy > 2 * H) { started = false; continue; }
    if (!started) { ctx.moveTo(sx, sy); started = true; } else ctx.lineTo(sx, sy);
  }
  ctx.stroke();
  // полоса разрешённого движения
  ctx.globalAlpha = 0.28; ctx.fillStyle = COL.phys;
  let inside = false, xs = 0;
  for (let i = 0; i <= N; i++) {
    const x = box.xmin + (box.xmax - box.xmin) * i / N, ok = C.f(x) >= 0;
    if (ok && !inside) { inside = true; xs = x; }
    if ((!ok || i === N) && inside) { inside = false; const [a] = w2s(xs, 0), [b] = w2s(x, 0); ctx.fillRect(a, sy0 - 4, b - a, 8); }
  }
  ctx.globalAlpha = 1;
  // частица
  const Pm = frame.Q && !frame.Q.isO ? frame.Q : frame.P;
  if (Pm && !Pm.isO) {
    const [px, py] = w2s(Pm.x, Pm.y);
    ctx.strokeStyle = COL.phys; ctx.setLineDash([2, 3]); ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(px, sy0); ctx.stroke(); ctx.setLineDash([]);
    ctx.beginPath(); ctx.arc(px, sy0, 5.5, 0, Math.PI * 2); ctx.fillStyle = COL.phys; ctx.fill(); ctx.strokeStyle = '#fff'; ctx.lineWidth = 1.5; ctx.stroke();
    textHalo('частица: x = ' + fmt(Pm.x, 3) + ', скорость ẋ = y = ' + fmt(Pm.y, 3), px + 10, sy0 + 16, COL.phys, '12px system-ui');
  }
  textHalo('V(x) = −(x³ + a·x + b)/2 — потенциал; полоса на оси x — где ẋ² = x³+ax+b ≥ 0', 12, 48, COL.phys, '12px system-ui');
  ctx.restore();
}

// ---------- окружность группы ------------------------------------------
function drawGroup(canvas, frame, big) {
  const g = canvas.getContext('2d');
  const cw = canvas.clientWidth || 300, ch = canvas.clientHeight || 300;
  const d = Math.min(window.devicePixelRatio || 1, 2);
  if (canvas.width !== Math.round(cw * d) || canvas.height !== Math.round(ch * d)) { canvas.width = Math.round(cw * d); canvas.height = Math.round(ch * d); }
  g.setTransform(d, 0, 0, d, 0, 0); g.clearRect(0, 0, cw, ch);
  const C = S.curve;
  const cx = cw / 2, cy = ch / 2, R0 = Math.min(cw, ch) / 2 - (big ? 30 : 10);
  const two = (frame.ncomp !== undefined ? frame.ncomp : C.ncomp) === 2;
  const rings = two ? [R0, R0 * 0.66] : [R0];
  const ang = th => Math.PI / 2 - 2 * Math.PI * th;   // θ=0 сверху, по часовой стрелке
  if (!big) { g.fillStyle = 'rgba(7,10,16,0.72)'; g.beginPath(); g.arc(cx, cy, R0 + 8, 0, Math.PI * 2); g.fill(); }
  // кольца с оттенком (или двуцветные — по биту логарифма в режиме «биты»)
  const bitRing = frame.fp && frame.ringBit != null && frame.ringN;
  for (let ci = 0; ci < rings.length; ci++) {
    const r = rings[ci]; const N = bitRing ? frame.ringN : 90;
    g.lineWidth = big ? 9 : 5;
    for (let i = 0; i < N; i++) {
      const t0 = i / N, t1 = (i + 1) / N;
      g.strokeStyle = bitRing ? (((i >> frame.ringBit) & 1) ? '#ffd43b' : '#4dabf7') : S.colorMode === 'theta' ? A.hsl(A.hueOf((t0 + t1) / 2), 80, ci === 1 ? 68 : 56) : (ci === 1 ? COL.oval : COL.curve);
      g.beginPath(); g.arc(cx, cy, r, ang(t0), ang(t1), true); g.stroke();
    }
  }
  if (bitRing && big && frame.ringLabel) { g.font = '11px system-ui'; g.textAlign = 'right'; g.fillStyle = '#c0cbe0'; g.fillText(frame.ringLabel, cx + 8, cy - 8); g.textAlign = 'left'; g.fillStyle = '#4dabf7'; g.fillText('0', cx + 14, cy - 8); g.fillStyle = '#ffd43b'; g.fillText('1', cx + 26, cy - 8); }
  // засечки кручения
  if (big && !frame.fp) for (const n of [2, 3, 4, 6]) for (let k = 0; k < n; k++) {
    const th = k / n, a = ang(th);
    for (let ci = 0; ci < rings.length; ci++) {
      const r = rings[ci];
      g.strokeStyle = '#c0cbe0'; g.lineWidth = 1;
      g.beginPath(); g.moveTo(cx + (r - 7) * Math.cos(a), cy - (r - 7) * Math.sin(a)); g.lineTo(cx + (r + 7) * Math.cos(a), cy - (r + 7) * Math.sin(a)); g.stroke();
    }
    if (n === 2 || k === 1 || (n === 3 && k === 2) || (n === 4 && k === 3) || (n === 6 && k === 5)) {
      g.fillStyle = '#8b9bb4'; g.font = '10.5px system-ui'; g.textAlign = 'center';
      const rr = R0 + 16; g.fillText(th === 0 ? 'θ=0 (O)' : `${k}/${n}`, cx + rr * Math.cos(a), cy - rr * Math.sin(a) + 4);
    }
  }
  // дуги сложения
  for (const arc of frame.arcs || []) {
    const r = R0 * (two ? 0.83 : 0.86) - (arc.r || 0) * (big ? 9 : 5);
    g.strokeStyle = arc.color; g.lineWidth = big ? 4 : 2.5; g.globalAlpha = arc.faint ? 0.35 : 0.85;
    const a0 = ang(arc.from), a1 = ang(arc.to);
    g.beginPath(); g.arc(cx, cy, r, a0, a1, arc.to >= arc.from); g.stroke();
    // стрелка
    const ex = cx + r * Math.cos(a1), ey = cy - r * Math.sin(a1);
    g.beginPath(); g.arc(ex, ey, big ? 3.5 : 2.2, 0, Math.PI * 2); g.fillStyle = arc.color; g.fill();
    g.globalAlpha = 1;
  }
  // маркеры
  for (const m of frame.group || []) {
    if (!Number.isFinite(m.theta)) continue;
    const ci = (two && m.comp === 1) ? 1 : 0, r = rings[ci], a = ang(m.theta);
    const x = cx + r * Math.cos(a), y = cy - r * Math.sin(a);
    g.globalAlpha = m.alpha === undefined ? 1 : m.alpha;
    g.beginPath(); g.arc(x, y, big ? 7 : 4.5, 0, Math.PI * 2); g.fillStyle = m.color; g.fill(); g.lineWidth = big ? 2 : 1.5; g.strokeStyle = '#fff'; g.stroke();
    if (S.hl === 'theta' || S.hl === m.id) { g.beginPath(); g.arc(x, y, big ? 13 : 8, 0, Math.PI * 2); g.strokeStyle = m.color; g.stroke(); }
    if (big) { g.fillStyle = m.color; g.font = 'italic 13px serif'; const inward = x > cx; g.textAlign = inward ? 'right' : 'left'; const lx = x - (inward ? 1 : -1) * 11, ly = y + (y > cy ? -10 : 14); g.fillText(m.label, lx, ly); }
    g.globalAlpha = 1;
  }
  if (!big) { g.fillStyle = '#8b9bb4'; g.font = '10px system-ui'; g.textAlign = 'center'; g.fillText(frame.fp ? 'log' : 'θ', cx, cy + 4); }
}
A.drawGroup = drawGroup;

// ---------- взаимодействие ----------------------------------------------
const pointers = new Map();
let pan = null, pinch = null;
function hitBase(frame, sx, sy) {
  let best = null, bd = 18 * 18;
  for (const b of frame.base) {
    if (!b.drag || b.pt.isO) continue;
    const [px, py] = w2s(b.pt.x, b.pt.y);
    const d = (px - sx) ** 2 + (py - sy) ** 2;
    if (d < bd) { bd = d; best = b; }
  }
  return best;
}
c2d.addEventListener('pointerdown', e => {
  if (S.field === 'fp') return window.FP.pointer('down', e);
  c2d.setPointerCapture(e.pointerId);
  const r = c2d.getBoundingClientRect(), sx = e.clientX - r.left, sy = e.clientY - r.top;
  pointers.set(e.pointerId, { sx, sy });
  if (pointers.size === 2) {
    const [p1, p2] = [...pointers.values()];
    pinch = { d0: Math.hypot(p1.sx - p2.sx, p1.sy - p2.sy), scale0: S.view.scale, mx: (p1.sx + p2.sx) / 2, my: (p1.sy + p2.sy) / 2, cx: S.view.cx, cy: S.view.cy };
    S.drag = null; pan = null; return;
  }
  const fr = A.currentFrame || A.computeFrame(S.t);
  const b = hitBase(fr, sx, sy);
  if (b) {
    S.drag = { id: b.id, pointerId: e.pointerId };
    if (S.mode === 'sweep' && b.id === 'Q') { S.t = 0; S.playing = false; A.onTimeChanged && A.onTimeChanged(); }
    c2d.classList.add('drag');
  } else {
    pan = { sx, sy, cx: S.view.cx, cy: S.view.cy }; c2d.classList.add('drag');
  }
  S.dirty = true;
});
c2d.addEventListener('pointermove', e => {
  if (S.field === 'fp') return window.FP.pointer('move', e);
  const r = c2d.getBoundingClientRect(), sx = e.clientX - r.left, sy = e.clientY - r.top;
  if (pointers.has(e.pointerId)) pointers.set(e.pointerId, { sx, sy });
  if (pinch && pointers.size === 2) {
    const [p1, p2] = [...pointers.values()];
    const d = Math.hypot(p1.sx - p2.sx, p1.sy - p2.sy);
    const mx = (p1.sx + p2.sx) / 2, my = (p1.sy + p2.sy) / 2;
    const k = Math.max(0.2, Math.min(5, d / Math.max(1, pinch.d0)));
    const newScale = Math.max(8, Math.min(2000, pinch.scale0 * k));
    // точка под центром щипка остаётся на месте
    const wx = (pinch.mx - W / 2) / pinch.scale0 + pinch.cx, wy = pinch.cy - (pinch.my - H / 2) / pinch.scale0;
    S.view.scale = newScale;
    S.view.cx = wx - (mx - W / 2) / newScale; S.view.cy = wy + (my - H / 2) / newScale;
    S.dirty = true; S.staticDirty = true; S.sampleKey = '';
    return;
  }
  if (S.drag && S.drag.pointerId === e.pointerId) {
    const [wx, wy] = s2w(sx, sy);
    const samples = A.getSamples();
    let allow;
    if (S.mode === 'sweep' && S.drag.id === 'Q') allow = A.resolve('P').comp;
    const p = S.curve.nearest(wx, wy, samples, allow);
    if (p) {
      A.setPointFromCurvePoint(S.drag.id, p);
      if (S.mode === 'sweep' && S.drag.id === 'P' && S.curve.ncomp === 2 && S.pts.Q.comp !== p.comp) S.pts.Q.comp = p.comp;
    }
    return;
  }
  if (pan) {
    S.view.cx = pan.cx - (sx - pan.sx) / S.view.scale; S.view.cy = pan.cy + (sy - pan.sy) / S.view.scale;
    S.dirty = true; S.staticDirty = true; S.sampleKey = '';
    return;
  }
  // курсор
  const fr = A.currentFrame;
  if (fr) c2d.style.cursor = hitBase(fr, sx, sy) ? 'pointer' : 'grab';
});
function endPointer(e) {
  if (S.field === 'fp') return window.FP.pointer('up', e);
  pointers.delete(e.pointerId);
  if (pointers.size < 2) pinch = null;
  if (S.drag && S.drag.pointerId === e.pointerId) { S.drag = null; S.dirty = true; }
  if (pointers.size === 0) { pan = null; c2d.classList.remove('drag'); }
}
c2d.addEventListener('pointerup', endPointer);
c2d.addEventListener('pointercancel', endPointer);
c2d.addEventListener('wheel', e => {
  if (S.field === 'fp') return window.FP.pointer('wheel', e);
  e.preventDefault();
  const r = c2d.getBoundingClientRect(), sx = e.clientX - r.left, sy = e.clientY - r.top;
  const k = Math.exp(-e.deltaY * 0.0012);
  const [wx, wy] = s2w(sx, sy);
  S.view.scale = Math.max(8, Math.min(2000, S.view.scale * k));
  S.view.cx = wx - (sx - W / 2) / S.view.scale; S.view.cy = wy + (sy - H / 2) / S.view.scale;
  S.dirty = true; S.staticDirty = true; S.sampleKey = '';
}, { passive: false });

function fitView() {
  const C = S.curve, r = C.roots;
  const e1 = Math.max(...r);
  const xl = Math.min(...r) - 0.9, xr = e1 + (C.ncomp === 1 ? 3.8 : 2.0);
  const ymax = Math.max(1.5, Math.sqrt(Math.max(C.f(xr - 0.5), 0)) * 0.98);
  const sx = W / (xr - xl), sy = H / (2 * ymax);
  S.view.scale = Math.max(8, Math.min(sx, sy) * 0.9);
  S.view.cx = (xl + xr) / 2; S.view.cy = 0;
  S.dirty = true; S.staticDirty = true; S.sampleKey = '';
}
A.render2d = render2d; A.resize2d = resize2d; A.fitView = fitView; A.w2s = w2s;
})();
