/* ============================================================
   ECMath — математика эллиптической кривой y² = x³ + a x + b над ℝ
   Корни кубики, компоненты, закон сложения (хорда–касательная),
   групповой параметр θ (нормированный интеграл Абеля ∫ dx/y),
   обратное отображение θ → точка, выборка кривой для рисования.
   ============================================================ */
(function (root) {
  'use strict';

  // 8-точечная квадратура Гаусса–Лежандра на [-1,1]
  const GLX = [-0.9602898564975363, -0.7966664774136267, -0.5255324099163290, -0.1834346424956498,
                0.1834346424956498,  0.5255324099163290,  0.7966664774136267,  0.9602898564975363];
  const GLW = [ 0.1012285362903763,  0.2223810344533745,  0.3137066458778873,  0.3626837833783620,
                0.3626837833783620,  0.3137066458778873,  0.2223810344533745,  0.1012285362903763];

  function integrate(fn, a, b, n) {
    const h = (b - a) / n;
    let s = 0;
    for (let i = 0; i < n; i++) {
      const c = a + h * (i + 0.5);
      for (let k = 0; k < 8; k++) s += GLW[k] * fn(c + 0.5 * h * GLX[k]);
    }
    return s * 0.5 * h;
  }

  function agm(x, y) {
    for (let i = 0; i < 60; i++) {
      const m = 0.5 * (x + y), g = Math.sqrt(x * y);
      if (Math.abs(m - g) < 1e-15 * Math.abs(m)) return m;
      x = m; y = g;
    }
    return 0.5 * (x + y);
  }

  function mod1(t) { t = t % 1; return t < 0 ? t + 1 : t; }

  // Корни x³ + a x + b (вещественные), отсортированы по возрастанию
  function cubicRoots(a, b) {
    const D = -(4 * a * a * a + 27 * b * b);
    const scale = Math.max(1, Math.abs(a) ** 3, b * b);
    const singular = Math.abs(D) < 1e-9 * scale;
    let roots;
    if (singular) {
      if (Math.abs(a) < 1e-12) roots = [0, 0, 0];
      else {
        const r = -3 * b / (2 * a), s = 3 * b / a;
        roots = [r, r, s].sort((p, q) => p - q);
      }
      return { roots, D, singular, nreal: roots.length };
    }
    if (D > 0) {
      const r = 2 * Math.sqrt(-a / 3);
      let arg = (3 * b / (2 * a)) * Math.sqrt(-3 / a);
      arg = Math.max(-1, Math.min(1, arg));
      const phi = Math.acos(arg) / 3;
      roots = [0, 1, 2].map(k => r * Math.cos(phi - 2 * Math.PI * k / 3));
    } else {
      let x;
      if (Math.abs(a) < 1e-300) x = Math.cbrt(-b);
      else {
        const Dp = b * b / 4 + a * a * a / 27;
        const sq = Math.sqrt(Dp);
        const big = (b >= 0) ? (-b / 2 - sq) : (-b / 2 + sq);
        const C = Math.cbrt(big);
        x = C + (Math.abs(C) > 1e-300 ? (-a / 3) / C : 0);
      }
      roots = [x];
    }
    // полировка Ньютоном
    roots = roots.map(x => {
      for (let i = 0; i < 4; i++) {
        const f = x * x * x + a * x + b, fp = 3 * x * x + a;
        if (Math.abs(fp) < 1e-14) break;
        const dx = f / fp; x -= dx;
        if (Math.abs(dx) < 1e-16 * Math.max(1, Math.abs(x))) break;
      }
      return x;
    }).sort((p, q) => p - q);
    return { roots, D, singular, nreal: roots.length };
  }

  const O = Object.freeze({ isO: true, x: Infinity, y: Infinity, comp: 0, theta: 0 });

  class Curve {
    constructor(a, b) { this.set(a, b); }

    set(a, b) {
      this.a = a; this.b = b;
      const cr = cubicRoots(a, b);
      this.roots = cr.roots;
      this.discCubic = cr.D;                  // -(4a³+27b²)
      this.disc = 16 * cr.D;                  // Δ = -16(4a³+27b²)
      this.singular = cr.singular;
      this.j = (Math.abs(4 * a * a * a + 27 * b * b) < 1e-300) ? NaN : 1728 * 4 * a * a * a / (4 * a * a * a + 27 * b * b);
      if (this.singular) {
        this.ncomp = 0;
        this.e1 = cr.roots[cr.roots.length - 1];
        this.e2 = cr.roots.length === 3 ? cr.roots[1] : NaN;
        this.e3 = cr.roots.length === 3 ? cr.roots[0] : NaN;
        this.Omega = Infinity;
        this.kind = (Math.abs(a) < 1e-12 && Math.abs(b) < 1e-12) ? 'cusp' : 'node';
        return this;
      }
      this.kind = 'smooth';
      if (cr.D > 0) {
        this.ncomp = 2;
        this.e3 = cr.roots[0]; this.e2 = cr.roots[1]; this.e1 = cr.roots[2];
      } else {
        this.ncomp = 1;
        this.e1 = cr.roots[0]; this.e2 = NaN; this.e3 = NaN;
      }
      this.Omega = 2 * this.Gu(0);            // полный вещественный период (для ω = dx/y)
      if (this.ncomp === 2) {
        this.OmegaOval = 2 * this.Hphi(Math.PI / 2);    // должен совпасть с Omega (тождество периодов)
        this.OmegaAGM = 2 * Math.PI / agm(Math.sqrt(this.e1 - this.e3), Math.sqrt(this.e1 - this.e2));
      } else { this.OmegaOval = NaN; this.OmegaAGM = NaN; }
      return this;
    }

    f(x) { return x * x * x + this.a * x + this.b; }
    fp(x) { return 3 * x * x + this.a; }
    // q(t) = t² + e1 t + e1² + a, так что f(t) = (t − e1) q(t)
    q(t) { const e = this.e1; return t * t + e * t + e * e + this.a; }

    // G(u0) = ∫_{x0}^{∞} dt/√f(t), где x0 = e1 + u0²  (подстановка t = e1 + u², гладкая)
    Gu(u0) {
      const self = this;
      const L = Math.max(1, u0);                 // масштаб подстановки: при больших u0 подынтегральная функция ≈ const
      return integrate(s => {
        const om = 1 - s, u = u0 + L * s / om;
        const qq = self.q(self.e1 + u * u);
        return 2 * L / Math.sqrt(Math.max(qq, 1e-300)) / (om * om);
      }, 0, 1, 24);
    }
    G(x) { return this.Gu(Math.sqrt(Math.max(x - this.e1, 0))); }

    // H(φ) = ∫_{e3}^{x(φ)} dt/√f(t) на овале, x = e3 + (e2−e3) sin²φ, φ∈[0,π/2]
    Hphi(phi) {
      const self = this, d = this.e2 - this.e3;
      if (phi <= 0) return 0;
      return integrate(p => {
        const sn = Math.sin(p), t = self.e3 + d * sn * sn;
        return 2 / Math.sqrt(Math.max(self.e1 - t, 1e-300));
      }, 0, phi, 16);
    }
    phiOfX(x) {
      const r = (x - this.e3) / (this.e2 - this.e3);
      return Math.asin(Math.sqrt(Math.max(0, Math.min(1, r))));
    }
    H(x) { return this.Hphi(this.phiOfX(x)); }

    // |y| по x с хорошей точностью
    absY(x, comp) {
      if (comp === 1 && this.ncomp === 2) {
        const v = (x - this.e3) * (this.e2 - x) * (this.e1 - x);
        return Math.sqrt(Math.max(v, 0));
      }
      const v = (x - this.e1) * this.q(x);
      return Math.sqrt(Math.max(v, 0));
    }

    compOfX(x) {
      if (this.ncomp === 2 && x <= this.e2 + 1e-9) return 1;
      return 0;
    }

    makePoint(x, y, comp) {
      if (comp === undefined) comp = this.compOfX(x);
      const p = { isO: false, x, y, comp, theta: 0 };
      p.theta = this.singular ? NaN : this.thetaOf(p);
      return p;
    }
    pointOnCurve(x, sign, comp) {
      if (comp === undefined) comp = this.compOfX(x);
      return this.makePoint(x, sign * this.absY(x, comp), comp);
    }

    // θ ∈ [0,1): групповой параметр (ω = −dx/y, нормировка на период Ω)
    thetaOf(P) {
      if (P.isO) return 0;
      if (this.singular) return NaN;
      if (P.comp === 1 && this.ncomp === 2) {
        const h = this.H(P.x) / this.Omega;          // ∈ [0, 1/2]
        return mod1(P.y >= 0 ? 1 - h : h);
      }
      const g = this.G(P.x) / this.Omega;            // ∈ [0, 1/2]
      return mod1(P.y >= 0 ? g : 1 - g);
    }

    // Обратное отображение: θ → точка на компоненте comp
    pointFromTheta(comp, th) {
      th = mod1(th);
      if (this.singular) return O;
      if (comp === 1 && this.ncomp === 2) {
        const lower = th <= 0.5;
        const target = (lower ? th : 1 - th) * this.Omega;     // = H(φ)
        let lo = 0, hi = Math.PI / 2;
        if (target >= this.Hphi(hi)) { lo = hi; }
        else for (let i = 0; i < 48; i++) {
          const mid = 0.5 * (lo + hi);
          if (this.Hphi(mid) < target) lo = mid; else hi = mid;
        }
        const phi = 0.5 * (lo + hi), d = this.e2 - this.e3;
        const sn = Math.sin(phi), cs = Math.cos(phi);
        const x = this.e3 + d * sn * sn;
        const ay = d * sn * cs * Math.sqrt(Math.max(this.e1 - x, 0));
        return { isO: false, x, y: lower ? -ay : ay, comp: 1, theta: th };
      }
      // компонента с O
      const upper = th <= 0.5;
      const thh = upper ? th : 1 - th;
      if (thh < 1.5e-5) return O;
      const target = thh * this.Omega;                            // = Gu(u0)
      if (target >= this.Omega / 2) {
        return { isO: false, x: this.e1, y: 0, comp: 0, theta: 0.5 };
      }
      let lo = 0, hi = Math.max(10, 4 / target);
      while (this.Gu(hi) > target) hi *= 2;
      for (let i = 0; i < 48; i++) {
        const mid = 0.5 * (lo + hi);
        if (this.Gu(mid) > target) lo = mid; else hi = mid;
      }
      const u0 = 0.5 * (lo + hi);
      const x = this.e1 + u0 * u0;
      const ay = u0 * Math.sqrt(Math.max(this.q(x), 0));
      return { isO: false, x, y: upper ? ay : -ay, comp: 0, theta: th };
    }

    neg(P) {
      if (P.isO) return O;
      return { isO: false, x: P.x, y: -P.y, comp: P.comp, theta: this.singular ? NaN : mod1(-P.theta) };
    }

    // Закон сложения с подробностями построения
    add(P, Q) {
      const res = { S: O, R: null, lambda: NaN, kind: 'none', vertical: false,
                    lambdaSec: NaN, lambdaTan: NaN, lambdaUni: NaN, x3: NaN, y3: NaN };
      if (P.isO && Q.isO) return res;
      if (P.isO) { res.S = Q; res.R = this.neg(Q); res.kind = 'identity'; res.vertical = true; return res; }
      if (Q.isO) { res.S = P; res.R = this.neg(P); res.kind = 'identity'; res.vertical = true; return res; }
      const x1 = P.x, y1 = P.y, x2 = Q.x, y2 = Q.y, a = this.a;
      const dx = x2 - x1, sy = y1 + y2;
      const scale = Math.max(1, Math.abs(x1), Math.abs(x2));
      const same = Math.abs(dx) < 1e-9 * scale;
      res.lambdaTan = (3 * x1 * x1 + a) / (2 * y1);
      if (!same) res.lambdaSec = (y2 - y1) / dx;
      if (Math.abs(sy) > 1e-14) res.lambdaUni = (x1 * x1 + x1 * x2 + x2 * x2 + a) / sy;
      if (same && Math.abs(sy) < 1e-9 * Math.max(1, Math.abs(y1))) {
        // P = −Q (включая удвоение точки порядка 2): вертикальная прямая, сумма O
        res.kind = same && Math.abs(y1) < 1e-9 ? 'tangent' : 'secant';
        res.vertical = true; res.S = O; res.R = O;
        return res;
      }
      let lam;
      if (same) { lam = res.lambdaTan; res.kind = 'tangent'; }
      else {
        // единая формула устойчивее при сближении точек; при y1+y2≈0 — обычная секущая
        lam = (Math.abs(sy) > 1e-6 * Math.max(1, Math.abs(y1))) ? res.lambdaUni : res.lambdaSec;
        res.kind = 'secant';
      }
      const x3 = lam * lam - x1 - x2;
      const yR = y1 + lam * (x3 - x1);       // точка на прямой (третье пересечение P∗Q)
      const comp = this.compOfX(x3);
      res.lambda = lam; res.x3 = x3; res.y3 = -yR;
      res.R = this.makePoint(x3, yR, comp);
      res.S = this.makePoint(x3, -yR, comp);
      return res;
    }

    mul(P, n) {
      const out = [{ k: 1, pt: P, det: null }];
      let acc = P;
      for (let k = 2; k <= n; k++) {
        const det = this.add(P, acc);
        acc = det.S;
        out.push({ k, pt: acc, det });
      }
      return out;
    }

    // ---- выборка кривой для рисования -----------------------------------
    // comp 0: параметр v ∈ [-V, V]: x = e1 + v², y = sign(v)·√f
    // comp 1: параметр ψ ∈ [0, π]: x = e3 + (e2−e3) sin²ψ, y>0 при ψ<π/2
    sampleComp0(xmax, n) {
      const V = Math.sqrt(Math.max(xmax - this.e1, 1e-6));
      const xs = new Float64Array(n), ys = new Float64Array(n), ps = new Float64Array(n);
      for (let i = 0; i < n; i++) {
        const v = -V + 2 * V * i / (n - 1);
        const x = this.e1 + v * v;
        const ay = Math.abs(v) * Math.sqrt(Math.max(this.q(x), 0));
        xs[i] = x; ys[i] = v >= 0 ? ay : -ay; ps[i] = v;
      }
      return { comp: 0, closed: false, x: xs, y: ys, par: ps, n };
    }
    sampleComp1(n) {
      const d = this.e2 - this.e3;
      const xs = new Float64Array(n), ys = new Float64Array(n), ps = new Float64Array(n);
      for (let i = 0; i < n; i++) {
        const psi = Math.PI * i / (n - 1);
        const sn = Math.sin(psi), cs = Math.cos(psi);
        const x = this.e3 + d * sn * sn;
        const ay = d * Math.abs(sn * cs) * Math.sqrt(Math.max(this.e1 - x, 0));
        xs[i] = x; ys[i] = psi <= Math.PI / 2 ? ay : -ay; ps[i] = psi;
      }
      return { comp: 1, closed: true, x: xs, y: ys, par: ps, n };
    }
    // сингулярная кривая: прямая выборка по x там, где f ≥ 0
    sampleSingular(xmin, xmax, n) {
      const out = [];
      const r = this.roots;
      // интервалы, где f ≥ 0
      const pts = [];
      const lo = Math.min(xmin, r[0] - 1), hi = Math.max(xmax, r[r.length - 1] + 1);
      for (let i = 0; i <= n; i++) {
        const x = lo + (hi - lo) * i / n;
        const v = this.f(x);
        if (v >= 0) pts.push([x, Math.sqrt(v)]);
      }
      const xs = new Float64Array(pts.length * 2), ys = new Float64Array(pts.length * 2);
      for (let i = 0; i < pts.length; i++) { xs[i] = pts[i][0]; ys[i] = pts[i][1]; }
      for (let i = 0; i < pts.length; i++) { xs[pts.length + i] = pts[pts.length - 1 - i][0]; ys[pts.length + i] = -pts[pts.length - 1 - i][1]; }
      out.push({ comp: 0, closed: false, x: xs, y: ys, par: null, n: xs.length, singular: true });
      return out;
    }

    pointFromParam(comp, v) {
      if (comp === 1) {
        const d = this.e2 - this.e3, sn = Math.sin(v), cs = Math.cos(v);
        const x = this.e3 + d * sn * sn;
        const ay = d * Math.abs(sn * cs) * Math.sqrt(Math.max(this.e1 - x, 0));
        return this.makePoint(x, (mod1(v / (2 * Math.PI)) * 2 * Math.PI) <= Math.PI / 2 ? ay : -ay, 1);
      }
      const x = this.e1 + v * v;
      const ay = Math.abs(v) * Math.sqrt(Math.max(this.q(x), 0));
      return this.makePoint(x, v >= 0 ? ay : -ay, 0);
    }

    // ближайшая точка кривой к (wx, wy) среди выборок samples (массив объектов sample)
    nearest(wx, wy, samples, allowComp) {
      let best = null, bd = Infinity;
      for (const s of samples) {
        if (allowComp !== undefined && s.comp !== allowComp) continue;
        for (let i = 0; i < s.n; i++) {
          const dx = s.x[i] - wx, dy = s.y[i] - wy, d = dx * dx + dy * dy;
          if (d < bd) { bd = d; best = { s, i }; }
        }
      }
      if (!best || this.singular || !best.s.par) {
        if (!best) return null;
        return this.makePoint(best.s.x[best.i], best.s.y[best.i], best.s.comp);
      }
      // уточнение золотым сечением по параметру
      const s = best.s, i = best.i;
      let lo = s.par[Math.max(0, i - 1)], hi = s.par[Math.min(s.n - 1, i + 1)];
      const dist = v => { const p = this.pointFromParamRaw(s.comp, v); const dx = p.x - wx, dy = p.y - wy; return dx * dx + dy * dy; };
      const gr = 0.6180339887498949;
      let c = hi - gr * (hi - lo), d = lo + gr * (hi - lo), fc = dist(c), fd = dist(d);
      for (let k = 0; k < 30; k++) {
        if (fc < fd) { hi = d; d = c; fd = fc; c = hi - gr * (hi - lo); fc = dist(c); }
        else { lo = c; c = d; fc = fd; d = lo + gr * (hi - lo); fd = dist(d); }
      }
      const v = 0.5 * (lo + hi);
      const p = this.pointFromParamRaw(s.comp, v);
      return this.makePoint(p.x, p.y, s.comp);
    }
    pointFromParamRaw(comp, v) {
      if (comp === 1) {
        const d = this.e2 - this.e3, sn = Math.sin(v), cs = Math.cos(v);
        const x = this.e3 + d * sn * sn;
        const ay = d * Math.abs(sn * cs) * Math.sqrt(Math.max(this.e1 - x, 0));
        return { x, y: v <= Math.PI / 2 ? ay : -ay };
      }
      const x = this.e1 + v * v;
      const ay = Math.abs(v) * Math.sqrt(Math.max(this.q(x), 0));
      return { x, y: v >= 0 ? ay : -ay };
    }

    // Наклон касательной в точке
    tangentSlope(P) { return P.isO ? NaN : (3 * P.x * P.x + this.a) / (2 * P.y); }

    // Потенциал физической аналогии: ẋ²/2 + V(x) = 0  ⇒ V(x) = −f(x)/2
    V(x) { return -0.5 * this.f(x); }
  }

  root.ECMath = { Curve, cubicRoots, integrate, agm, mod1, O };
})(typeof window !== 'undefined' ? window : globalThis);
