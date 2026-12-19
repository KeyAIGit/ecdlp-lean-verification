/* ============================================================
   3D-вид (Three.js): ось z = время анимации
   ============================================================ */
(function () {
'use strict';
const A = window.APP, S = A.S, COL = A.COL, mod1 = A.mod1;
let ladder = [], helixSteps = [], helix = null, helixOn = false, wiresOn = false;
const canvas = document.getElementById('c3d');
let renderer, scene, camPersp, camOrtho, camera;
let W3 = 300, H3 = 300, ok3d = true;
const orbit = { theta: -0.55, phi: 0.95, distFactor: 1.75, pan: new THREE.Vector3() };
const staticGroup = new THREE.Group(), sliceGroup = new THREE.Group(), dynGroup = new THREE.Group();
const pools = { spheres: [], cyls: [], sprites: [] };
const texCache = new Map();
let nowPlane, nowPlaneEdge, timeLabel;
const tmpColor = new THREE.Color();
const matCache = new Map();

function css(c) { tmpColor.setStyle(c); return tmpColor.clone(); }
function mat(kind, color, opacity) {
  const key = kind + '|' + color + '|' + opacity;
  if (matCache.has(key)) return matCache.get(key);
  let m;
  const transparent = opacity < 1;
  if (kind === 'lambert') m = new THREE.MeshLambertMaterial({ color: css(color), transparent, opacity, depthWrite: !transparent });
  else if (kind === 'basic') m = new THREE.MeshBasicMaterial({ color: css(color), transparent, opacity, side: THREE.DoubleSide, depthWrite: false });
  else if (kind === 'line') m = new THREE.LineBasicMaterial({ color: css(color), transparent, opacity });
  matCache.set(key, m); return m;
}

function init3d() {
  try {
    renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true, powerPreference: 'high-performance' });
  } catch (e) { ok3d = false; console.warn('WebGL недоступен', e); return; }
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
  scene = new THREE.Scene();
  camPersp = new THREE.PerspectiveCamera(42, 1, 0.01, 5000);
  camOrtho = new THREE.OrthographicCamera(-1, 1, 1, -1, -5000, 5000);
  camera = camPersp;
  scene.add(new THREE.AmbientLight(0xffffff, 0.85));
  const dl = new THREE.DirectionalLight(0xffffff, 0.5); dl.position.set(2, 3, 6); scene.add(dl);
  scene.add(staticGroup); scene.add(sliceGroup); scene.add(dynGroup);
  nowPlane = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.MeshBasicMaterial({ color: 0x7cc4ff, transparent: true, opacity: 0.07, side: THREE.DoubleSide, depthWrite: false }));
  dynGroup.add(nowPlane);
  const eg = new THREE.BufferGeometry().setFromPoints([new THREE.Vector3(-0.5, -0.5, 0), new THREE.Vector3(0.5, -0.5, 0), new THREE.Vector3(0.5, 0.5, 0), new THREE.Vector3(-0.5, 0.5, 0), new THREE.Vector3(-0.5, -0.5, 0)]);
  nowPlaneEdge = new THREE.Line(eg, new THREE.LineBasicMaterial({ color: 0x7cc4ff, transparent: true, opacity: 0.5 }));
  dynGroup.add(nowPlaneEdge);
  timeLabel = makeSprite('t'); dynGroup.add(timeLabel);
}

function resize3d() {
  if (!ok3d) return;
  W3 = canvas.clientWidth; H3 = canvas.clientHeight;
  if (W3 === 0 || H3 === 0) return;
  renderer.setSize(W3, H3, false);
  S.dirty = true;
}

function zScale() { const vb = A.viewBox(); return S.zscale * 0.6 * (vb.xmax - vb.xmin); }

function updateCamera() {
  const vb = A.viewBox(), Wd = vb.xmax - vb.xmin, Z = zScale();
  const Hd = vb.ymax - vb.ymin;
  const tgt = new THREE.Vector3((vb.xmin + vb.xmax) / 2, (vb.ymin + vb.ymax) / 2, Z / 2).add(orbit.pan);
  const aspect0 = W3 / Math.max(1, H3);
  const d = orbit.distFactor * Math.max(Wd / Math.min(1, aspect0), 0.85 * Hd, 0.9 * Z);
  const sp = Math.sin(orbit.phi);
  const off = new THREE.Vector3(sp * Math.sin(orbit.theta), -sp * Math.cos(orbit.theta), Math.cos(orbit.phi)).multiplyScalar(d);
  camera = S.ortho ? camOrtho : camPersp;
  camera.position.copy(tgt).add(off);
  camera.up.set(0, 0, 1);
  if (orbit.phi < 0.02) camera.up.set(0, 1, 0);
  camera.lookAt(tgt);
  const aspect = W3 / Math.max(1, H3);
  if (S.ortho) {
    const hh = d * Math.tan(21 * Math.PI / 180), hw = hh * aspect;
    camOrtho.left = -hw; camOrtho.right = hw; camOrtho.top = hh; camOrtho.bottom = -hh;
    camOrtho.updateProjectionMatrix();
  } else { camPersp.aspect = aspect; camPersp.updateProjectionMatrix(); }
}

// ---------- геометрические помощники -----------------------------------
function tubeGeometry(pts, radius, colors, radial) {
  radial = radial || 7;
  const n = pts.length; if (n < 2) return null;
  const tangents = [], normals = [], binormals = [];
  for (let i = 0; i < n; i++) {
    const a = pts[Math.max(0, i - 1)], b = pts[Math.min(n - 1, i + 1)];
    const t = new THREE.Vector3().subVectors(b, a); if (t.lengthSq() < 1e-20) t.set(0, 0, 1); t.normalize(); tangents.push(t);
  }
  let nrm = new THREE.Vector3();
  const t0 = tangents[0];
  const ref = Math.abs(t0.z) < 0.9 ? new THREE.Vector3(0, 0, 1) : new THREE.Vector3(1, 0, 0);
  nrm.crossVectors(t0, ref).normalize();
  for (let i = 0; i < n; i++) {
    if (i > 0) { const t = tangents[i]; nrm = nrm.clone().sub(t.clone().multiplyScalar(nrm.dot(t))); if (nrm.lengthSq() < 1e-12) nrm.crossVectors(t, ref); nrm.normalize(); }
    normals.push(nrm.clone()); binormals.push(new THREE.Vector3().crossVectors(tangents[i], nrm));
  }
  const pos = new Float32Array(n * (radial + 1) * 3), nor = new Float32Array(n * (radial + 1) * 3), col = new Float32Array(n * (radial + 1) * 3);
  const idx = [];
  let k = 0;
  for (let i = 0; i < n; i++) {
    const c = colors ? colors[Math.min(i, colors.length - 1)] : null;
    for (let j = 0; j <= radial; j++) {
      const ang = j / radial * Math.PI * 2, cs = Math.cos(ang), sn = Math.sin(ang);
      const nx = cs * normals[i].x + sn * binormals[i].x, ny = cs * normals[i].y + sn * binormals[i].y, nz = cs * normals[i].z + sn * binormals[i].z;
      pos[k] = pts[i].x + radius * nx; pos[k + 1] = pts[i].y + radius * ny; pos[k + 2] = pts[i].z + radius * nz;
      nor[k] = nx; nor[k + 1] = ny; nor[k + 2] = nz;
      if (c) { col[k] = c.r; col[k + 1] = c.g; col[k + 2] = c.b; }
      k += 3;
    }
  }
  for (let i = 0; i < n - 1; i++) for (let j = 0; j < radial; j++) {
    const a = i * (radial + 1) + j, b = a + radial + 1;
    idx.push(a, b, a + 1, b, b + 1, a + 1);
  }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(pos, 3));
  g.setAttribute('normal', new THREE.BufferAttribute(nor, 3));
  if (colors) g.setAttribute('color', new THREE.BufferAttribute(col, 3));
  g.setIndex(idx);
  return g;
}
function ribbonGeometry(Apts, Bpts, colors) {
  const n = Math.min(Apts.length, Bpts.length); if (n < 2) return null;
  const pos = new Float32Array(n * 2 * 3), col = new Float32Array(n * 2 * 3); const idx = [];
  for (let i = 0; i < n; i++) {
    const c = colors ? colors[Math.min(i, colors.length - 1)] : null;
    pos.set([Apts[i].x, Apts[i].y, Apts[i].z, Bpts[i].x, Bpts[i].y, Bpts[i].z], i * 6);
    if (c) col.set([c.r, c.g, c.b, c.r, c.g, c.b], i * 6);
  }
  for (let i = 0; i < n - 1; i++) { const a = i * 2; idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2); }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(pos, 3));
  if (colors) g.setAttribute('color', new THREE.BufferAttribute(col, 3));
  g.setIndex(idx); g.computeVertexNormals();
  return g;
}
function lineObj(pts, color, opacity, colors) {
  const g = new THREE.BufferGeometry().setFromPoints(pts);
  let m;
  if (colors) { const arr = new Float32Array(pts.length * 3); colors.forEach((c, i) => arr.set([c.r, c.g, c.b], i * 3)); g.setAttribute('color', new THREE.BufferAttribute(arr, 3)); m = new THREE.LineBasicMaterial({ vertexColors: true, transparent: opacity < 1, opacity }); }
  else m = mat('line', color, opacity);
  return new THREE.Line(g, m);
}
function disposeGroup(gr) {
  for (let i = gr.children.length - 1; i >= 0; i--) {
    const o = gr.children[i];
    o.traverse(c => {
      if (c.geometry && !c.isSprite) c.geometry.dispose();
      if (c.material && (c.material.vertexColors || c.userData.own || c.isSprite)) c.material.dispose();
    });
    gr.remove(o);
  }
}
function makeSprite(text, color) {
  const key = text + '|' + (color || '#fff');
  let tex = texCache.get(key);
  if (!tex) {
    const c = document.createElement('canvas');
    const g = c.getContext('2d');
    const font = 'italic 44px serif';
    g.font = font; const tw = Math.ceil(g.measureText(text).width) + 16;
    c.width = Math.max(32, tw); c.height = 60;
    g.font = font; g.textAlign = 'left'; g.textBaseline = 'middle';
    g.lineWidth = 8; g.strokeStyle = 'rgba(7,10,16,0.95)'; g.lineJoin = 'round'; g.strokeText(text, 8, 30);
    g.fillStyle = color || '#fff'; g.fillText(text, 8, 30);
    tex = new THREE.CanvasTexture(c); tex.minFilter = THREE.LinearFilter; tex.userData = { aspect: c.width / c.height }; texCache.set(key, tex);
  }
  const sp = new THREE.Sprite(new THREE.SpriteMaterial({ map: tex, transparent: true, depthTest: false }));
  sp.center.set(0, 0.5);
  sp.userData.key = key; sp.userData.aspect = tex.userData.aspect;
  return sp;
}
function setSprite(sp, text, color) {
  const key = text + '|' + (color || '#fff');
  if (sp.userData.key === key) return;
  const tmp = makeSprite(text, color);
  sp.material.map = tmp.material.map; sp.material.needsUpdate = true; sp.userData.key = key; sp.userData.aspect = tmp.userData.aspect;
  tmp.material.dispose();
}

function sizeSprite(sp, h) { sp.scale.set(h * (sp.userData.aspect || 4), h, 1); }
// ---------- статическая сцена -----------------------------------------
function clipPolyline(s, vb, pad) {
  // куски полилинии внутри расширенного окна
  const pieces = []; let cur = null;
  const ymin = vb.ymin - pad, ymax = vb.ymax + pad, xmin = vb.xmin - pad, xmax = vb.xmax + pad;
  for (let i = 0; i < s.n; i++) {
    const inside = s.y[i] >= ymin && s.y[i] <= ymax && s.x[i] >= xmin && s.x[i] <= xmax;
    if (inside) { if (!cur) { cur = []; pieces.push(cur); } cur.push(i); }
    else cur = null;
  }
  return pieces;
}

function buildStatic() {
  if (!ok3d) return;
  disposeGroup(staticGroup); disposeGroup(sliceGroup);
  const vb = A.viewBox(), C = S.curve, T = A.modeT(), Z = zScale(), Wd = vb.xmax - vb.xmin, Hd = vb.ymax - vb.ymin;
  const toZ = t => t / T * Z;
  const pad = 0.02 * Wd;
  const lad = A.ladderOps();
  helixOn = !!(lad && S.kgView === 'helix');
  wiresOn = S.kgView === 'wires';
  ladder = []; helixSteps = []; helix = null;
  if (S.field === 'fp') {
    if (helixOn) buildHelix(lad, vb, Z, Wd, Hd, { two: false, oval: false, singular: false });
    else window.FP.buildStatic3d(A.h3);
    S.staticDirty = false; return;
  }
  if (helixOn) { buildHelix(lad, vb, Z, Wd, Hd); S.staticDirty = false; return; }
  if (wiresOn) { buildWiresReal(vb, Z, Wd, Hd); S.staticDirty = false; return; }
  // сетка z = 0
  {
    const pts = [], step = niceStep(Wd);
    for (let x = Math.ceil(vb.xmin / step) * step; x <= vb.xmax; x += step) pts.push(new THREE.Vector3(x, vb.ymin, 0), new THREE.Vector3(x, vb.ymax, 0));
    for (let y = Math.ceil(vb.ymin / step) * step; y <= vb.ymax; y += step) pts.push(new THREE.Vector3(vb.xmin, y, 0), new THREE.Vector3(vb.xmax, y, 0));
    const g = new THREE.BufferGeometry().setFromPoints(pts);
    staticGroup.add(new THREE.LineSegments(g, mat('line', '#1b2536', 1)));
    const ax = [new THREE.Vector3(vb.xmin, 0, 0), new THREE.Vector3(vb.xmax, 0, 0), new THREE.Vector3(0, vb.ymin, 0), new THREE.Vector3(0, vb.ymax, 0)];
    staticGroup.add(new THREE.LineSegments(new THREE.BufferGeometry().setFromPoints(ax), mat('line', '#3a4a63', 1)));
    // рамка окна на z=0 и z=Z
    for (const z of [0, Z]) {
      const fr = [new THREE.Vector3(vb.xmin, vb.ymin, z), new THREE.Vector3(vb.xmax, vb.ymin, z), new THREE.Vector3(vb.xmax, vb.ymax, z), new THREE.Vector3(vb.xmin, vb.ymax, z), new THREE.Vector3(vb.xmin, vb.ymin, z)];
      staticGroup.add(lineObj(fr, '#2c3b55', 0.9));
    }
    // ось времени
    const tx = vb.xmin, ty = vb.ymax;
    staticGroup.add(lineObj([new THREE.Vector3(tx, ty, 0), new THREE.Vector3(tx, ty, Z)], '#9aa9c0', 0.9));
    const nt = Math.max(1, Math.round(T));
    for (let k = 0; k <= nt; k++) {
      const z = toZ(T * k / nt);
      staticGroup.add(lineObj([new THREE.Vector3(tx - 0.015 * Wd, ty, z), new THREE.Vector3(tx + 0.015 * Wd, ty, z)], '#9aa9c0', 0.9));
      const sp = makeSprite('t = ' + (T * k / nt).toFixed(T >= 2 ? 0 : 1), '#9aa9c0'); sp.position.set(tx + 0.02 * Wd, ty, z); sizeSprite(sp, 0.028 * Wd); staticGroup.add(sp);
    }
    const spz = makeSprite('время t', '#cbd5e1'); spz.position.set(tx - 0.02 * Wd, ty, Z + 0.03 * Wd); sizeSprite(spz, 0.028 * Wd); staticGroup.add(spz);
    const spx = makeSprite('x', '#8b9bb4'); spx.position.set(vb.xmax + 0.01 * Wd, 0, 0); sizeSprite(spx, 0.03 * Wd); staticGroup.add(spx);
    const spy = makeSprite('y', '#8b9bb4'); spy.position.set(0.01 * Wd, vb.ymax, 0); sizeSprite(spy, 0.03 * Wd); staticGroup.add(spy);
  }
  // кривая: поверхность кривая×время, срезы и текущий срез
  const samples = A.getSamples();
  for (const s of samples) {
    const pieces = clipPolyline(s, vb, pad);
    for (const piece of pieces) {
      const pts0 = piece.map(i => new THREE.Vector3(s.x[i], s.y[i], 0));
      const ptsZ = piece.map(i => new THREE.Vector3(s.x[i], s.y[i], Z));
      const cols = piece.map(i => css(s.col[i]));
      if (S.sheet) {
        const g = ribbonGeometry(pts0, ptsZ, cols);
        if (g) staticGroup.add(new THREE.Mesh(g, new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, opacity: 0.07, side: THREE.DoubleSide, depthWrite: false })));
      }
      staticGroup.add(lineObj(pts0, null, 0.55, cols));
      staticGroup.add(lineObj(ptsZ, null, 0.35, cols));
      // текущий срез — труба (двигается по z)
      const tg = tubeGeometry(pts0, 0.006 * Wd, cols, 7);
      if (tg) sliceGroup.add(new THREE.Mesh(tg, new THREE.MeshLambertMaterial({ vertexColors: true })));
    }
  }
  if (lad) buildLadder(lad, vb, Z, T, Wd, pad, samples);
  // история: мировые линии и листы прямых
  const hist = A.getHistory();
  if (S.worldlines && !lad) {
    const ids = new Map();
    const bx0 = vb.xmin - 0.25 * Wd, bx1 = vb.xmax + 0.25 * Wd, by0 = vb.ymin - 0.25 * Hd, by1 = vb.ymax + 0.25 * Hd;
    const collect = (id, pt, t, color) => {
      if (!pt || pt.isO || !Number.isFinite(pt.x) || pt.x < bx0 || pt.x > bx1 || pt.y < by0 || pt.y > by1) { if (ids.has(id)) ids.get(id).push(null); return; }
      if (!ids.has(id)) ids.set(id, []);
      ids.get(id).push({ v: new THREE.Vector3(pt.x, pt.y, toZ(t)), color });
    };
    for (const fr of hist) {
      for (const b of fr.base) collect(b.id, b.pt, fr.t, b.color);
      for (const x of fr.inters) collect('X' + x.id, x.pt, fr.t, x.color);
      for (const r of fr.results) if (r.alpha > 0.5) collect('R' + r.id, r.pt, fr.t, (r.hue && S.colorMode === 'theta') ? A.pointColor(r.pt) : r.color);
    }
    for (const [id, arr] of ids) {
      // разбиение на непрерывные куски
      let seg = [];
      const flush = () => { if (seg.length >= 2) { const g = tubeGeometry(seg.map(e => e.v), 0.0045 * Wd, seg.map(e => css(e.color)), 6); if (g) staticGroup.add(new THREE.Mesh(g, new THREE.MeshLambertMaterial({ vertexColors: true }))); } seg = []; };
      for (let i = 0; i < arr.length; i++) {
        const e = arr[i];
        if (!e) { flush(); continue; }
        if (seg.length && e.v.distanceTo(seg[seg.length - 1].v) > 0.35 * Wd) flush();
        seg.push(e);
      }
      flush();
      void id;
    }
  }
  if (S.secSheet && !lad) {
    const byId = new Map();
    for (const fr of hist) for (const L of fr.lines) {
      if (L.alpha < 0.5) continue;
      const seg = A.clipLine(L, vb, 0); if (!seg) { if (byId.has(L.id)) byId.get(L.id).push(null); continue; }
      const g = A.growSegment(seg, L, L.progress);
      if (!byId.has(L.id)) byId.set(L.id, []);
      byId.get(L.id).push({ a: new THREE.Vector3(g[0][0], g[0][1], toZ(fr.t)), b: new THREE.Vector3(g[1][0], g[1][1], toZ(fr.t)), color: L.color, kind: L.kind });
    }
    for (const [id, arr] of byId) {
      let As = [], Bs = [], cols = [];
      const flush = () => { if (As.length >= 2) { const g = ribbonGeometry(As, Bs, cols); if (g) staticGroup.add(new THREE.Mesh(g, new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, opacity: id === 'L' ? 0.22 : 0.16, side: THREE.DoubleSide, depthWrite: false }))); } As = []; Bs = []; cols = []; };
      for (const e of arr) {
        if (!e) { flush(); continue; }
        if (As.length) {
          const pa = As[As.length - 1], pb = Bs[Bs.length - 1];
          const d1 = pa.distanceTo(e.a) + pb.distanceTo(e.b), d2 = pa.distanceTo(e.b) + pb.distanceTo(e.a);
          if (d2 < d1) { const t = e.a; e.a = e.b; e.b = t; }
          if (Math.min(d1, d2) > 1.2 * (Wd + Hd)) flush();
        }
        As.push(e.a); Bs.push(e.b); cols.push(css(e.kind === 'tangent' ? '#ffe066' : e.color));
      }
      flush();
    }
  }
  S.staticDirty = false;
}
function cylStatic(a, b, r, color, opacity) {
  const m = new THREE.Mesh(new THREE.CylinderGeometry(1, 1, 1, 8, 1, true), new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity }));
  m.userData.own = true; placeCyl(m, a, b, r, color, opacity); return m;
}
function sphStatic(p, r, color) {
  const m = new THREE.Mesh(new THREE.SphereGeometry(1, 14, 10), new THREE.MeshLambertMaterial({ color: css(color) }));
  m.userData.own = true; m.position.copy(p); m.scale.setScalar(r); return m;
}
// «Лестница»: каждая операция (удвоение / прибавление G) — свой уровень по z
function buildLadder(lad, vb, Z, T, Wd, pad, samples) {
  const ops = lad.ops, G = lad.G;
  const inBox = p => p && !p.isO && Number.isFinite(p.x) && p.x >= vb.xmin - pad && p.x <= vb.xmax + pad && p.y >= vb.ymin - pad && p.y <= vb.ymax + pad;
  const V = (p, z) => new THREE.Vector3(p.x, p.y, z);
  const colOf = p => (S.colorMode === 'theta' && Number.isFinite(p.theta)) ? A.pointColor(p) : COL.S;
  if (inBox(G)) staticGroup.add(lineObj([V(G, 0), V(G, Z)], COL.P, 0.45));
  ops.forEach((op, j) => {
    const g = new THREE.Group(), z = (j + 1) / T * Z, z0 = j / T * Z, det = op.det;
    for (const s of samples) for (const piece of clipPolyline(s, vb, pad)) if (piece.length > 1)
      g.add(lineObj(piece.map(i => new THREE.Vector3(s.x[i], s.y[i], z)), null, 0.45, piece.map(i => css(s.col[i]))));
    if (!op.A.isO && det.kind !== 'identity' && det.kind !== 'none') {
      const L = { vertical: det.vertical || det.S.isO, x0: op.A.x, y0: op.A.y, slope: det.lambda };
      const seg = A.clipLine(L, vb, 0);
      if (seg) g.add(cylStatic(new THREE.Vector3(seg[0][0], seg[0][1], z), new THREE.Vector3(seg[1][0], seg[1][1], z), 0.0028 * Wd, op.type === 'dbl' ? '#ffe066' : '#e9ecef', 0.85));
    }
    if (inBox(op.A)) { g.add(sphStatic(V(op.A, z), 0.007 * Wd, colOf(op.A))); g.add(lineObj([V(op.A, z0), V(op.A, z)], colOf(op.A), 0.85)); }
    if (op.type === 'add' && inBox(G)) g.add(sphStatic(V(G, z), 0.007 * Wd, COL.P));
    if (det.R && !det.R.isO && !det.S.isO) {
      if (inBox(det.R)) g.add(sphStatic(V(det.R, z), 0.006 * Wd, COL.X));
      if (inBox(det.R) && inBox(det.S)) g.add(lineObj([V(det.R, z), V(det.S, z)], COL.vert, 0.6));
    }
    if (inBox(op.out)) {
      g.add(sphStatic(V(op.out, z), 0.011 * Wd, colOf(op.out)));
      const sp = makeSprite(op.mOut + 'G', colOf(op.out)); sp.position.set(op.out.x + 0.015 * Wd, op.out.y + 0.015 * Wd, z); sizeSprite(sp, 0.048 * Wd); g.add(sp);
    }
    g.visible = false; staticGroup.add(g); ladder.push(g);
  });
}
// «Спираль логарифма»: угол = θ на окружности группы, высота = множитель m
function buildHelix(lad, vb, Z, Wd, Hd, info) {
  const C = S.curve, G = lad.G, ops = lad.ops;
  info = info || { two: C.ncomp === 2, oval: C.ncomp === 2 && G.comp === 1, singular: C.singular };
  if (info.singular || !Number.isFinite(G.theta) || !ops.length) return;
  const kmax = ops[ops.length - 1].mOut, thG = G.theta;
  const cx = (vb.xmin + vb.xmax) / 2, cy = (vb.ymin + vb.ymax) / 2;
  const R = 0.46 * Math.min(Wd, Hd), two = info.two, Rin = R * 0.6, oval = info.oval;
  const at = (th, r, z) => { const phi = Math.PI / 2 - 2 * Math.PI * th; return new THREE.Vector3(cx + r * Math.cos(phi), cy + r * Math.sin(phi), z); };
  const pos = (s, r) => at(s * thG, r, s / kmax * Z);
  const rOf = m => (oval && m % 2 === 1) ? Rin : R;
  const hue = th => css(S.colorMode === 'theta' ? A.hsl(A.hueOf(mod1(th)), 85, 57) : COL.curve);
  helix = { pos, rOf, R, kmax, thG, at };
  // окружность(и) группы в основании и прозрачный цилиндр
  for (const r of (two ? [R, Rin] : [R])) {
    const pts = [], cols = [];
    for (let i = 0; i <= 96; i++) { pts.push(at(i / 96, r, 0)); cols.push(hue(i / 96)); }
    staticGroup.add(new THREE.Mesh(tubeGeometry(pts, 0.011 * Wd, cols, 8), new THREE.MeshLambertMaterial({ vertexColors: true })));
    const top = pts.map(p => new THREE.Vector3(p.x, p.y, Z));
    staticGroup.add(new THREE.Mesh(ribbonGeometry(pts, top, cols), new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, opacity: 0.05, side: THREE.DoubleSide, depthWrite: false })));
    staticGroup.add(lineObj(top, null, 0.3, cols));
  }
  staticGroup.add(lineObj([at(0, R, 0), at(0, R, Z)], '#e9ecef', 0.4));
  const fpT = (S.field === 'fp' && window.FP) ? window.FP.t : null;
  let sp = makeSprite(fpT ? fpT('helix_O') : 'O (θ = 0)', '#e9ecef'); sp.position.copy(at(0, R * 1.08, 0)); sizeSprite(sp, 0.045 * Wd); staticGroup.add(sp);
  sp = makeSprite(fpT ? fpT('helix_h') : 'высота = множитель m', '#9aa9c0'); sp.position.copy(at(0, R * 1.08, Z * 0.55)); sizeSprite(sp, 0.04 * Wd); staticGroup.add(sp);
  sp = makeSprite(fpT ? fpT('helix_c') : 'окружность группы: угол = θ', '#9aa9c0'); sp.position.copy(at(0.3, R * 1.12, 0)); sizeSprite(sp, 0.04 * Wd); staticGroup.add(sp);
  { const disc = new THREE.Mesh(new THREE.CircleGeometry(R * 1.02, 64), new THREE.MeshBasicMaterial({ color: 0x0f1a2e, transparent: true, opacity: 0.75, side: THREE.DoubleSide, depthWrite: false })); disc.userData.own = true; disc.position.set(cx, cy, -0.002 * Wd); staticGroup.add(disc); }
  // сама спираль s ↦ (θ = s·θ(G), высота s)
  const N = Math.min(6000, Math.max(240, Math.ceil(kmax * thG * 72)));
  const hp = [], hc = [];
  for (let i = 0; i <= N; i++) { const s = kmax * i / N; hp.push(pos(s, R)); hc.push(hue(s * thG)); }
  staticGroup.add(new THREE.Mesh(tubeGeometry(hp, 0.0028 * Wd, hc, 5), new THREE.MeshLambertMaterial({ vertexColors: true })));
  // все целые кратные m·G
  if (kmax <= 400) {
    const im = new THREE.InstancedMesh(new THREE.SphereGeometry(1, 8, 6), new THREE.MeshLambertMaterial({ color: 0xffffff }), kmax);
    im.userData.own = true;
    const m4 = new THREE.Matrix4(), q = new THREE.Quaternion(), sc = new THREE.Vector3(1, 1, 1).multiplyScalar(0.0055 * Wd);
    for (let m = 1; m <= kmax; m++) { m4.compose(pos(m, R), q, sc); im.setMatrixAt(m - 1, m4); im.setColorAt(m - 1, hue(m * thG)); }
    staticGroup.add(im);
  }
  const visit = (g, m, label) => {
    const p = pos(m, R), col = A.hsl(A.hueOf(mod1(m * thG)), 85, 60);
    g.add(sphStatic(p, 0.016 * Wd, col));
    const foot = at(m * thG, rOf(m), 0);     // тень: настоящая точка кривой на окружности группы (внутреннее кольцо — овал)
    g.add(lineObj([p, new THREE.Vector3(p.x, p.y, 0), foot], col, 0.6)); g.add(sphStatic(foot, 0.013 * Wd, col));
    const s2 = makeSprite(label, col); s2.position.set(p.x + 0.022 * Wd, p.y, p.z + 0.016 * Wd); sizeSprite(s2, 0.055 * Wd); g.add(s2);
  };
  const g0 = new THREE.Group(); visit(g0, 1, 'G'); staticGroup.add(g0);
  ops.forEach((op, j) => {
    const g = new THREE.Group();
    g.add(cylStatic(pos(op.mIn, R), pos(op.mOut, R), 0.004 * Wd, op.type === 'dbl' ? '#ffe066' : '#e9ecef', 0.9));
    visit(g, op.mOut, j === ops.length - 1 ? 'Q = ' + op.mOut + 'G' : op.mOut + 'G');
    g.visible = false; staticGroup.add(g); helixSteps.push(g);
  });
}
// «θ-отображение»: кривая внизу, окружность группы вверху, лента точек → их θ
function buildWiresReal(vb, Z, Wd, Hd) {
  const C = S.curve; if (C.singular) return;
  const samples = A.getSamples(), pad = 0.02 * Wd;
  const cx = (vb.xmin + vb.xmax) / 2, cy = (vb.ymin + vb.ymax) / 2, R = 0.42 * Math.min(Wd, Hd), Rin = R * 0.62;
  const top = (th, r) => { const a = Math.PI / 2 - 2 * Math.PI * th; return new THREE.Vector3(cx + r * Math.cos(a), cy + r * Math.sin(a), Z); };
  const rings = C.ncomp === 2 ? [R, Rin] : [R];
  rings.forEach((r, ci) => {
    const pts = [], cols = []; for (let i = 0; i <= 96; i++) { pts.push(top(i / 96, r)); cols.push(css(A.hsl(A.hueOf(i / 96), 80, ci === 1 ? 68 : 56))); }
    staticGroup.add(new THREE.Mesh(tubeGeometry(pts, 0.007 * Wd, cols, 7), new THREE.MeshLambertMaterial({ vertexColors: true })));
  });
  const fr = [new THREE.Vector3(vb.xmin, vb.ymin, 0), new THREE.Vector3(vb.xmax, vb.ymin, 0), new THREE.Vector3(vb.xmax, vb.ymax, 0), new THREE.Vector3(vb.xmin, vb.ymax, 0), new THREE.Vector3(vb.xmin, vb.ymin, 0)];
  staticGroup.add(lineObj(fr, '#2c3b55', 0.9));
  for (const s of samples) for (const piece of clipPolyline(s, vb, pad)) {
    if (piece.length < 2) continue;
    const r = s.comp === 1 ? Rin : R;
    const base = piece.map(i => new THREE.Vector3(s.x[i], s.y[i], 0)), tops = piece.map(i => top(s.theta[i], r)), cols = piece.map(i => css(s.col[i]));
    staticGroup.add(lineObj(base, null, 0.9, cols));
    // лента: режем там, где θ прыгает через 0 (ветвь с O)
    let a = [], b = [], c = [];
    const flush = () => { if (a.length >= 2) { const g = ribbonGeometry(a, b, c); if (g) staticGroup.add(new THREE.Mesh(g, new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, opacity: 0.16, side: THREE.DoubleSide, depthWrite: false }))); } a = []; b = []; c = []; };
    for (let k = 0; k < piece.length; k++) {
      if (k > 0 && Math.abs(s.theta[piece[k]] - s.theta[piece[k - 1]]) > 0.5) flush();
      a.push(base[k]); b.push(tops[k]); c.push(cols[k]);
      if (k % 6 === 0) staticGroup.add(lineObj([base[k], tops[k]], null, 0.5, [cols[k], cols[k]]));
    }
    flush();
  }
  let sp = makeSprite('O (θ = 0)', '#e9ecef'); sp.position.copy(top(0, R)).add(new THREE.Vector3(0.02 * Wd, 0.03 * Wd, 0)); sizeSprite(sp, 0.035 * Wd); staticGroup.add(sp);
  sp = makeSprite('окружность группы: угол = θ', '#cbd5e1'); sp.position.copy(top(0.5, R)).add(new THREE.Vector3(0, -0.08 * Hd, 0.03 * Wd)); sizeSprite(sp, 0.035 * Wd); staticGroup.add(sp);
  wiresGeom = { top, R, Rin };
}
let wiresGeom = null;
function niceStep(Wd) { const raw = Wd / 8, p = Math.pow(10, Math.floor(Math.log10(raw))), m = raw / p; return p * (m < 1.5 ? 1 : m < 3.5 ? 2 : m < 7.5 ? 5 : 10); }

// ---------- динамическая часть ------------------------------------------
function getSphere(i) {
  while (pools.spheres.length <= i) { const m = new THREE.Mesh(new THREE.SphereGeometry(1, 18, 12), new THREE.MeshLambertMaterial({ color: 0xffffff })); dynGroup.add(m); pools.spheres.push(m); }
  return pools.spheres[i];
}
function getCyl(i) {
  while (pools.cyls.length <= i) { const m = new THREE.Mesh(new THREE.CylinderGeometry(1, 1, 1, 8, 1, true), new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0.95 })); dynGroup.add(m); pools.cyls.push(m); }
  return pools.cyls[i];
}
function getSprite(i) {
  while (pools.sprites.length <= i) { const sp = makeSprite(' '); dynGroup.add(sp); pools.sprites.push(sp); }
  return pools.sprites[i];
}
const upY = new THREE.Vector3(0, 1, 0);
function placeCyl(m, a, b, r, color, opacity) {
  const dir = new THREE.Vector3().subVectors(b, a), len = dir.length();
  if (len < 1e-9) { m.visible = false; return; }
  m.visible = true;
  m.position.copy(a).add(b).multiplyScalar(0.5);
  m.scale.set(r, len, r);
  m.quaternion.setFromUnitVectors(upY, dir.normalize());
  m.material.color.setStyle(color); m.material.opacity = opacity;
}

function updateDynamicHelix(frame) {
  nowPlane.visible = nowPlaneEdge.visible = timeLabel.visible = false;
  const vb = A.viewBox(), Wd = vb.xmax - vb.xmin;
  let ci = 0, si = 0, li = 0;
  if (helix) {
    const ops = A.ladderOps().ops, n = ops.length, t = Math.max(0, Math.min(n, frame.t));
    const step = Math.min(n - 1, Math.floor(t)), f = A.ease(t - step), op = ops[step];
    helixSteps.forEach((g, j) => { g.visible = t >= j + 1 - 1e-6; });
    const s = op.mIn + f * (op.mOut - op.mIn), p = helix.pos(s, helix.R), foot = new THREE.Vector3(p.x, p.y, 0);
    const m = getSphere(si++); m.visible = true; m.position.copy(p); m.scale.setScalar(0.013 * Wd); m.material.color.setStyle('#ffffff'); m.material.transparent = false; m.material.opacity = 1;
    const b = getSphere(si++); b.visible = true; b.position.copy(foot); b.scale.setScalar(0.011 * Wd); b.material.color.setStyle('#ffffff'); b.material.transparent = false; b.material.opacity = 1;
    placeCyl(getCyl(ci++), p, foot, 0.002 * Wd, '#ffffff', 0.7);
    const sp = getSprite(li++); sp.visible = true; setSprite(sp, 'm = ' + s.toFixed(1), '#ffffff'); sp.position.set(p.x - 0.02 * Wd, p.y, p.z + 0.05 * Wd); sizeSprite(sp, 0.05 * Wd);
  }
  for (let i = ci; i < pools.cyls.length; i++) pools.cyls[i].visible = false;
  for (let i = si; i < pools.spheres.length; i++) pools.spheres[i].visible = false;
  for (let i = li; i < pools.sprites.length; i++) pools.sprites[i].visible = false;
}
function updateDynamicWires(frame) {
  nowPlane.visible = nowPlaneEdge.visible = timeLabel.visible = false;
  const vb = A.viewBox(), Wd = vb.xmax - vb.xmin;
  let ci = 0, si = 0, li = 0;
  if (wiresGeom) {
    const put = (pt, color, label, rad, alpha) => {
      if (!pt || pt.isO || !Number.isFinite(pt.theta) || pt.x < vb.xmin || pt.x > vb.xmax || pt.y < vb.ymin || pt.y > vb.ymax) return;
      const a = new THREE.Vector3(pt.x, pt.y, 0), b = wiresGeom.top(pt.theta, pt.comp === 1 && S.curve.ncomp === 2 ? wiresGeom.Rin : wiresGeom.R);
      placeCyl(getCyl(ci++), a, b, rad, color, alpha);
      for (const q of [a, b]) { const m = getSphere(si++); m.visible = true; m.position.copy(q); m.scale.setScalar(0.012 * Wd); m.material.color.setStyle(color); m.material.transparent = alpha < 1; m.material.opacity = alpha; }
      if (label) { const sp = getSprite(li++); sp.visible = true; setSprite(sp, label, color); sp.position.copy(a).add(new THREE.Vector3(0.015 * Wd, 0.015 * Wd, 0)); sizeSprite(sp, 0.045 * Wd); }
    };
    for (const b of frame.base) put(b.pt, b.color, b.label, 0.004 * Wd, 1);
    for (const r of frame.results) if (r.alpha > 0.5) put(r.pt, (r.hue && S.colorMode === 'theta') ? A.pointColor(r.pt) : r.color, r.label, 0.004 * Wd, 1);
    for (const x of frame.inters) if (x.alpha > 0.5) put(x.pt, x.color, x.label, 0.0025 * Wd, 0.9);
  }
  hidePools(ci, si, li);
}
function hidePools(ci, si, li) {
  for (let i = ci; i < pools.cyls.length; i++) pools.cyls[i].visible = false;
  for (let i = si; i < pools.spheres.length; i++) pools.spheres[i].visible = false;
  for (let i = li; i < pools.sprites.length; i++) pools.sprites[i].visible = false;
}
function updateDynamic(frame) {
  if (!ok3d) return;
  nowPlane.visible = nowPlaneEdge.visible = timeLabel.visible = true;
  ladder.forEach((g, j) => { g.visible = frame.t >= j + 1 - 1e-6; });
  const vb = A.viewBox(), T = A.modeT(), Z = zScale(), Wd = vb.xmax - vb.xmin, Hd = vb.ymax - vb.ymin;
  const z = frame.t / T * Z;
  sliceGroup.position.z = z;
  nowPlane.position.set((vb.xmin + vb.xmax) / 2, (vb.ymin + vb.ymax) / 2, z); nowPlane.scale.set(Wd, Hd, 1);
  nowPlaneEdge.position.copy(nowPlane.position); nowPlaneEdge.scale.copy(nowPlane.scale);
  setSprite(timeLabel, 't = ' + frame.t.toFixed(2), '#ffffff');
  timeLabel.position.set(vb.xmin + 0.02 * Wd, vb.ymax - 0.06 * Hd, z); sizeSprite(timeLabel, 0.03 * Wd);
  let ci = 0, si = 0, li = 0;
  const rP = 0.011 * Wd;
  // прямые
  for (const L of frame.lines) {
    const seg = A.clipLine(L, vb, 0); if (!seg) continue;
    const g = A.growSegment(seg, L, L.progress);
    placeCyl(getCyl(ci++), new THREE.Vector3(g[0][0], g[0][1], z), new THREE.Vector3(g[1][0], g[1][1], z), 0.0035 * Wd, L.kind === 'tangent' ? '#ffe066' : L.color, 0.95 * L.alpha);
  }
  for (const r of frame.refl) {
    placeCyl(getCyl(ci++), new THREE.Vector3(r.from.x, r.from.y, z), new THREE.Vector3(r.to.x, r.to.y, z), 0.002 * Wd, COL.vert, 0.6 * r.alpha);
  }
  const putPoint = (pt, color, rad, label, alpha) => {
    if (!pt || pt.isO || !Number.isFinite(pt.x)) return;
    const m = getSphere(si++); m.visible = true; m.position.set(pt.x, pt.y, z); m.scale.setScalar(rad);
    m.material.color.setStyle(color); m.material.transparent = alpha < 1; m.material.opacity = alpha;
    if (label) { const sp = getSprite(li++); sp.visible = true; setSprite(sp, label, color); sp.position.set(pt.x + rad * 1.3, pt.y + rad * 1.3, z); sizeSprite(sp, 0.046 * Wd); }
  };
  for (const b of frame.base) putPoint(b.pt, b.color, rP, b.label, 1);
  for (const x of frame.inters) putPoint(x.pt, x.color, rP * 0.75, x.label, x.alpha);
  for (const r of frame.results) putPoint(r.pt, (r.hue && S.colorMode === 'theta') ? A.pointColor(r.pt) : r.color, rP * 0.9, r.label, r.alpha);
  for (const r of frame.refl) if (!r.static && r.progress < 0.999) {
    const y = r.from.y + (r.to.y - r.from.y) * r.progress;
    putPoint({ x: r.from.x, y, isO: false }, r.color, rP * 0.7, null, 0.9);
  }
  for (let i = ci; i < pools.cyls.length; i++) pools.cyls[i].visible = false;
  for (let i = si; i < pools.spheres.length; i++) pools.spheres[i].visible = false;
  for (let i = li; i < pools.sprites.length; i++) pools.sprites[i].visible = false;
}

function render3d(frame) {
  if (!ok3d || W3 === 0) return;
  if (S.staticDirty) buildStatic();
  if (helixOn) updateDynamicHelix(frame); else if (S.field === 'fp') window.FP.updateDynamic3d(frame, A.h3); else if (wiresOn) updateDynamicWires(frame); else updateDynamic(frame);
  updateCamera();
  renderer.render(scene, camera);
}

// ---------- орбитальное управление ---------------------------------------
const ptrs = new Map(); let pinch3 = null, last = null;
canvas.addEventListener('pointerdown', e => {
  canvas.setPointerCapture(e.pointerId);
  ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY, button: e.button, shift: e.shiftKey });
  if (ptrs.size === 2) { const [p1, p2] = [...ptrs.values()]; pinch3 = { d0: Math.hypot(p1.x - p2.x, p1.y - p2.y), f0: orbit.distFactor, mx: (p1.x + p2.x) / 2, my: (p1.y + p2.y) / 2, pan0: orbit.pan.clone() }; }
  last = { x: e.clientX, y: e.clientY };
  canvas.classList.add('drag');
});
canvas.addEventListener('pointermove', e => {
  if (!ptrs.has(e.pointerId)) return;
  const p = ptrs.get(e.pointerId); const dx = e.clientX - p.x, dy = e.clientY - p.y;
  ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY, button: p.button, shift: p.shift });
  if (pinch3 && ptrs.size === 2) {
    const [p1, p2] = [...ptrs.values()];
    const d = Math.hypot(p1.x - p2.x, p1.y - p2.y);
    orbit.distFactor = Math.max(0.3, Math.min(8, pinch3.f0 * pinch3.d0 / Math.max(1, d)));
    const mx = (p1.x + p2.x) / 2, my = (p1.y + p2.y) / 2;
    panBy(mx - pinch3.mx, my - pinch3.my, pinch3.pan0);
    S.dirty = true; return;
  }
  if (p.button === 2 || p.shift) { panBy(dx, dy, orbit.pan.clone()); }
  else { orbit.theta += dx * 0.008; orbit.phi = Math.max(0.001, Math.min(Math.PI - 0.001, orbit.phi - dy * 0.008)); }
  S.dirty = true;
});
function panBy(dx, dy, pan0) {
  const vb = A.viewBox(), Wd = vb.xmax - vb.xmin, Hd = vb.ymax - vb.ymin, d = orbit.distFactor * Math.max(Wd, 0.85 * Hd, 0.9 * zScale());
  const k = d * 2 * Math.tan(21 * Math.PI / 180) / Math.max(1, H3);
  const right = new THREE.Vector3(), up = new THREE.Vector3();
  camera.matrixWorld.extractBasis(right, up, new THREE.Vector3());
  orbit.pan.copy(pan0).add(right.multiplyScalar(-dx * k)).add(up.multiplyScalar(dy * k));
}
function end3(e) { ptrs.delete(e.pointerId); if (ptrs.size < 2) pinch3 = null; if (!ptrs.size) canvas.classList.remove('drag'); }
canvas.addEventListener('pointerup', end3); canvas.addEventListener('pointercancel', end3);
canvas.addEventListener('contextmenu', e => e.preventDefault());
canvas.addEventListener('wheel', e => { e.preventDefault(); orbit.distFactor = Math.max(0.3, Math.min(8, orbit.distFactor * Math.exp(e.deltaY * 0.0012))); S.dirty = true; }, { passive: false });

function setCam(name) {
  orbit.pan.set(0, 0, 0);
  if (name === 'iso') { orbit.theta = -0.55; orbit.phi = 0.95; orbit.distFactor = 1.75; }
  else if (name === 'xy') { orbit.theta = 0; orbit.phi = 0.0005; orbit.distFactor = 1.5; }
  else if (name === 'xt') { orbit.theta = 0; orbit.phi = Math.PI / 2; orbit.distFactor = 1.7; }
  else if (name === 'yt') { orbit.theta = Math.PI / 2; orbit.phi = Math.PI / 2; orbit.distFactor = 1.7; }
  S.dirty = true;
}
A.init3d = init3d; A.resize3d = resize3d; A.render3d = render3d; A.setCam = setCam; A.ok3d = () => ok3d;
A.h3 = { THREE, get staticGroup() { return staticGroup; }, get dynGroup() { return dynGroup; }, lineObj, tubeGeometry, ribbonGeometry, makeSprite, sizeSprite, setSprite, sphStatic, cylStatic, placeCyl, getSphere, getCyl, getSprite, hidePools, css, zScale,
  get nowPlane() { return nowPlane; }, get nowPlaneEdge() { return nowPlaneEdge; }, get timeLabel() { return timeLabel; } };
})();
