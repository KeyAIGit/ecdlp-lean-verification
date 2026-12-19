/* ============================================================
   UI controller for the F_p-only build (ECDLP Lab), EN/RU
   ============================================================ */
(function () {
'use strict';
const A = window.APP, S = A.S, FP = window.FP, F = FP.F, t = FP.t;
const $ = id => document.getElementById(id);
const el = { formulas: $('tab-formulas'), caption2d: $('caption2d'), caption3d: $('caption3d'), phase: $('phase'), tval: $('tval'), tslider: $('tslider') };

S.field = 'fp'; S.kgView = 'torus'; S.colorMode = 'theta'; S.mini = true; S.trails = false;
const UI = {
  en: { tag2d: '2D · lattice F_p × F_p', dirF: 'Play forward (R — reverse)', dirB: 'Play backward (R — forward)' },
  ru: { tag2d: '2D · решётка F_p × F_p', dirF: 'Воспроизведение вперёд (R — реверс)', dirB: 'Обратная прокрутка (R — вперёд)' }
};
const u = k => UI[S.lang][k];

// ---------- language ---------------------------------------------------------
function detectLang() {
  const h = (location.hash || '').replace('#', '').toLowerCase();
  if (h === 'ru' || h === 'en') return h;
  try { const s = localStorage.getItem('ecdlp-explainer-lang'); if (s === 'ru' || s === 'en') return s; } catch (e) { /* storage unavailable */ }
  return (navigator.language || '').toLowerCase().startsWith('ru') ? 'ru' : 'en';
}
function setLang(lang, fromInit) {
  S.lang = lang;
  document.body.classList.toggle('lang-ru', lang === 'ru'); document.body.classList.toggle('lang-en', lang === 'en');
  document.documentElement.lang = lang;
  document.querySelectorAll('.langtoggle button').forEach(b => b.classList.toggle('on', b.dataset.lang === lang));
  try { localStorage.setItem('ecdlp-explainer-lang', lang); } catch (e) { /* ignore */ }
  if (!fromInit && location.hash !== '#' + lang) history.replaceState(null, '', '#' + lang);
  $('tag2d').textContent = u('tag2d');
  FP.buildFormulas(el.formulas); FP.buildParams($('fpparams'));
  setCaption3d(); touch();
}
document.querySelectorAll('.langtoggle button').forEach(b => b.addEventListener('click', () => setLang(b.dataset.lang)));

// ---------- 3D views -----------------------------------------------------------
function viewList() { return F.mode === 'kg' ? ['torus', 'wires', 'helix'] : ['torus', 'wires']; }
function setCaption3d() {
  const vl = viewList(); if (!vl.includes(S.kgView)) S.kgView = 'torus';
  $('view3dbtns').innerHTML = vl.map(vk => `<button data-kgview="${vk}" class="${vk === S.kgView ? 'on' : ''}">${t('v_' + vk)}</button>`).join('');
  $('view3dbtns').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { S.kgView = b.dataset.kgview; setCaption3d(); touch(); }));
  document.querySelector('#view3d .tag').textContent = t('tag_' + S.kgView);
  el.caption3d.innerHTML = t('c3_' + S.kgView);
}
document.querySelectorAll('[data-cam]').forEach(b => b.addEventListener('click', () => A.setCam(b.dataset.cam)));

// ---------- modes, tabs, view mode ---------------------------------------------
function touch() { S.dirty = true; S.staticDirty = true; }
function setMode(m) {
  FP.setMode(m); S.dir = 1; S.loop = false;
  document.querySelectorAll('#modesFp button').forEach(b => b.classList.toggle('on', b.dataset.fmode === m));
  el.tslider.max = A.modeT();
  FP.buildFormulas(el.formulas); setCaption3d(); touch();
}
document.querySelectorAll('#modesFp button').forEach(b => b.addEventListener('click', () => setMode(b.dataset.fmode)));
document.querySelectorAll('.tabs button').forEach(b => b.addEventListener('click', () => {
  document.querySelectorAll('.tabs button').forEach(x => x.classList.toggle('on', x === b));
  document.querySelectorAll('.tabpage').forEach(p => p.classList.toggle('on', p.dataset.tab === b.dataset.tab));
  S.dirty = true;
}));
function applyViewMode() {
  const vm = S.viewMode;
  $('view2d').classList.toggle('hidden', vm === '3d'); $('view3d').classList.toggle('hidden', vm === '2d');
  $('views').classList.toggle('col', vm === 'both' && window.innerWidth < 1000);
  document.querySelectorAll('.viewtoggle button').forEach(b => b.classList.toggle('on', b.dataset.view === vm));
  requestAnimationFrame(() => { A.resize2d(); A.resize3d(); touch(); });
}
document.querySelectorAll('.viewtoggle button').forEach(b => b.addEventListener('click', () => { S.viewMode = b.dataset.view; applyViewMode(); }));
A.fpParamsRefresh = () => FP.refreshInfo();
A.fpAfterCurve = () => { FP.buildFormulas(el.formulas); el.tslider.max = A.modeT(); };

$('btnRandom').addEventListener('click', () => { const C = F.curve; if (C && C.points.length) { const pick = () => C.points[Math.floor(Math.random() * C.points.length)]; F.P = pick(); F.Q = pick(); S.t = 0; S.playing = true; touch(); } });
$('btnFit').addEventListener('click', () => { F.view = { zoom: 1, px: 0, py: 0 }; A.setCam('iso'); S.dirty = true; });
$('optColor').addEventListener('change', () => { S.colorMode = $('optColor').checked ? 'theta' : 'mono'; touch(); });
$('optMini').addEventListener('change', () => { S.mini = $('optMini').checked; S.dirty = true; });

// hover-sync between formulas and drawing
el.formulas.addEventListener('pointerover', e => { const x = e.target.closest('.hl'); if (x) { S.hl = x.dataset.hl; S.dirty = true; } });
el.formulas.addEventListener('pointerout', e => { const x = e.target.closest('.hl'); if (x && !x.classList.contains('on')) { S.hl = null; S.dirty = true; } });
el.formulas.addEventListener('click', e => {
  const x = e.target.closest('.hl'); if (!x) return;
  const was = x.classList.contains('on');
  el.formulas.querySelectorAll('.hl.on').forEach(y => y.classList.remove('on'));
  if (!was) { x.classList.add('on'); S.hl = x.dataset.hl; } else S.hl = null;
  S.dirty = true;
});

// ---------- timeline -------------------------------------------------------------
function updateTimelineUI(fr) {
  const T = A.modeT();
  el.tslider.max = T;
  if (Math.abs(+el.tslider.value - S.t) > 1e-6) el.tslider.value = S.t;
  el.tval.textContent = `t = ${S.t.toFixed(3)} / ${T}`;
  el.phase.innerHTML = `<b>${A.modeInfo().title}.</b> ${fr.phase}`;
  el.caption2d.innerHTML = fr.caption;
  $('btnPlay').textContent = S.playing ? '❚❚' : '▶';
  $('btnDir').textContent = S.dir > 0 ? '⟶' : '⟵'; $('btnDir').title = S.dir > 0 ? u('dirF') : u('dirB');
  $('btnLoop').classList.toggle('on', S.loop);
}
function setT(v) { S.t = A.clamp(v, 0, A.modeT()); S.dirty = true; }
const FRAME = 1 / 60;
$('btnPlay').addEventListener('click', () => { const T = A.modeT(); if (!S.playing) { if (S.dir > 0 && S.t >= T - 1e-9) S.t = 0; if (S.dir < 0 && S.t <= 1e-9) S.t = T; } S.playing = !S.playing; S.dirty = true; });
$('btnPrev').addEventListener('click', () => { S.playing = false; setT(S.t - FRAME); });
$('btnNext').addEventListener('click', () => { S.playing = false; setT(S.t + FRAME); });
$('btnStart').addEventListener('click', () => { S.playing = false; setT(0); });
$('btnEnd').addEventListener('click', () => { S.playing = false; setT(A.modeT()); });
$('btnDir').addEventListener('click', () => { S.dir = -S.dir; S.dirty = true; });
$('btnLoop').addEventListener('click', () => { S.loop = !S.loop; S.dirty = true; });
el.tslider.addEventListener('input', () => { S.playing = false; setT(+el.tslider.value); });
$('speed').addEventListener('input', () => { S.speed = Math.pow(10, +$('speed').value); $('speedval').textContent = S.speed.toFixed(S.speed < 1 ? 2 : 1) + '×'; });
window.addEventListener('keydown', e => {
  if (['INPUT', 'SELECT', 'TEXTAREA'].includes(document.activeElement.tagName)) return;
  if (e.code === 'Space') { e.preventDefault(); $('btnPlay').click(); }
  else if (e.code === 'ArrowRight') { e.preventDefault(); $('btnNext').click(); }
  else if (e.code === 'ArrowLeft') { e.preventDefault(); $('btnPrev').click(); }
  else if (e.key === 'r' || e.key === 'R' || e.key === 'к' || e.key === 'К') $('btnDir').click();
  else if (e.key === 'l' || e.key === 'L' || e.key === 'д' || e.key === 'Д') $('btnLoop').click();
  else if (e.code === 'Home') $('btnStart').click();
  else if (e.code === 'End') $('btnEnd').click();
});

// ---------- main loop ---------------------------------------------------------------
let lastTs = 0;
function loop(ts) {
  const dt = Math.min(0.1, (ts - lastTs) / 1000 || 0); lastTs = ts;
  if (S.playing) {
    const info = A.modeInfo(), T = info.T, unit = info.unitSec;
    S.t += S.dir * S.speed * dt / unit;
    if (S.t > T) { if (S.loop) S.t -= T; else { S.t = T; S.playing = false; } }
    if (S.t < 0) { if (S.loop) S.t += T; else { S.t = 0; S.playing = false; } }
    S.dirty = true;
  }
  if (S.dirty) {
    S.dirty = false;
    try {
      const fr = A.computeFrame(S.t);
      A.currentFrame = fr;
      FP.render2d(fr);
      if (S.viewMode !== '2d') A.render3d(fr);
      FP.updateFormulas(fr); updateTimelineUI(fr);
      if ($('tab-group').classList.contains('on')) FP.updateGroupInfo(fr);
    } catch (e) { console.error(e); }
  }
  requestAnimationFrame(loop);
}
function init() {
  A.init3d();
  const ro = new ResizeObserver(() => { A.resize2d(); A.resize3d(); touch(); });
  ro.observe($('view2d')); ro.observe($('view3d'));
  window.addEventListener('resize', () => applyViewMode());
  window.addEventListener('hashchange', () => { const h = location.hash.replace('#', ''); if ((h === 'ru' || h === 'en') && h !== S.lang) setLang(h, true); });
  setLang(detectLang(), true);
  applyViewMode();
  setMode('add');
  requestAnimationFrame(() => { A.resize2d(); A.resize3d(); requestAnimationFrame(loop); });
  if (!A.ok3d()) el.caption3d.textContent = S.lang === 'ru' ? 'WebGL недоступен в этом браузере — 3D-вид отключён.' : 'WebGL is not available in this browser — the 3D view is disabled.';
}
init();
})();
