/* ============================================================
   FpMath — эллиптическая кривая y² = x³ + a x + b над полем F_p
   (малые p: полный перебор точек, порядок, таблица логарифмов,
   эндоморфизм семейства j = 0, baby-step giant-step)
   ============================================================ */
(function (root) {
  'use strict';
  const mod = (v, p) => { v %= p; return v < 0 ? v + p : v; };
  function egcd(a, b) { let [x0, x1] = [1, 0]; while (b) { const q = Math.floor(a / b); [a, b] = [b, a - q * b]; [x0, x1] = [x1, x0 - q * x1]; } return { g: a, x: x0 }; }
  function inv(v, p) { v = mod(v, p); if (v === 0) return null; const r = egcd(v, p); return r.g === 1 ? mod(r.x, p) : null; }
  function mulmod(a, b, p) { return (a * b) % p; }   // p < 2^26, произведение < 2^52
  function isPrime(n) { if (n < 2) return false; if (n % 2 === 0) return n === 2; for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return false; return true; }
  function factor(n) { const f = []; let d = 2; while (d * d <= n) { while (n % d === 0) { f.push(d); n /= d; } d++; } if (n > 1) f.push(n); return f; }
  const O = Object.freeze({ isO: true, x: -1, y: -1, log: 0, theta: 0 });

  class FpCurve {
    constructor(p, a, b, gx) { this.set(p, a, b, gx); }
    set(p, a, b, gx) {
      this.p = p; this.a = mod(a, p); this.b = mod(b, p);
      const roots = new Int32Array(p).fill(-1);
      for (let y = 0; y < p; y++) { const v = mulmod(y, y, p); if (roots[v] < 0) roots[v] = y; }
      this.points = []; this.index = new Map();
      const push = (x, y) => { this.index.set(x * p + y, this.points.length); this.points.push({ isO: false, x, y, log: -1, theta: NaN }); };
      for (let x = 0; x < p; x++) {
        const v = mod(mulmod(mulmod(x, x, p), x, p) + mulmod(this.a, x, p) + this.b, p);
        const r = roots[v]; if (r < 0) continue;
        if (r === 0) push(x, 0); else { push(x, r); push(x, p - r); }
      }
      this.N = this.points.length + 1;
      this.trace = p + 1 - this.N;
      this.hasse = 2 * Math.sqrt(p);
      this.disc = mod(-16 * (4 * mulmod(mulmod(this.a, this.a, p), this.a, p) + 27 * mulmod(this.b, this.b, p)), p);
      this.singular = this.disc === 0;
      this.Nprime = isPrime(this.N);
      this.Nfactors = factor(this.N);
      this.supersingular = (this.trace === 0);
      // генератор G: заданный x или точка максимального порядка с наименьшим x
      this.G = null; this.n = 0; this.beta = null; this.lambda = null;
      if (!this.singular && this.points.length) this.setG(gx);
      // эндоморфизм семейства j = 0
      if (this.a === 0 && p % 3 === 1) {
        for (let z = 2; z < p; z++) if (mulmod(mulmod(z, z, p), z, p) === 1) { this.beta = z; break; }
        if (this.beta !== null && this.G) {
          const phiG = this.pt(mulmod(this.beta, this.G.x, p), this.G.y);
          if (phiG && phiG.log >= 0) this.lambda = phiG.log;
        }
      }
      return this;
    }
    pt(x, y) { const i = this.index.get(x * this.p + y); return i === undefined ? null : this.points[i]; }
    neg(P) { return P.isO ? O : this.pt(P.x, mod(-P.y, this.p)); }
    add(P, Q) {
      const p = this.p, res = { S: O, R: O, lambda: null, kind: 'none', vertical: false, invOf: null, invVal: null, num: null, x3: null, y3: null };
      if (P.isO && Q.isO) return res;
      if (P.isO) { res.S = Q; res.R = this.neg(Q); res.kind = 'identity'; res.vertical = true; return res; }
      if (Q.isO) { res.S = P; res.R = this.neg(P); res.kind = 'identity'; res.vertical = true; return res; }
      let lam;
      if (P.x === Q.x) {
        if (mod(P.y + Q.y, p) === 0) { res.kind = P.y === Q.y ? 'tangent' : 'secant'; res.vertical = true; return res; }
        res.kind = 'tangent'; res.num = mod(3 * mulmod(P.x, P.x, p) + this.a, p); res.invOf = mod(2 * P.y, p);
      } else { res.kind = 'secant'; res.num = mod(Q.y - P.y, p); res.invOf = mod(Q.x - P.x, p); }
      res.invVal = inv(res.invOf, p);
      lam = mulmod(res.num, res.invVal, p);
      const x3 = mod(mulmod(lam, lam, p) - P.x - Q.x, p);
      const yR = mod(P.y + mulmod(lam, mod(x3 - P.x, p), p), p);   // точка на прямой
      res.lambda = lam; res.x3 = x3; res.y3 = mod(-yR, p);
      res.R = this.pt(x3, yR) || { isO: false, x: x3, y: yR, log: -1, theta: NaN };
      res.S = this.pt(x3, res.y3) || { isO: false, x: x3, y: res.y3, log: -1, theta: NaN };
      return res;
    }
    mulPt(P, k) { let acc = O, base = P; k = mod(k, this.n || 1e9) || k; while (k > 0) { if (k & 1) acc = this.add(acc, base).S; base = this.add(base, base).S; k >>= 1; } return acc; }
    orderOf(P) { let k = 1, acc = P; while (!acc.isO && k <= this.N + 1) { acc = this.add(acc, P).S; k++; } return k; }
    embDegree(limit) {
      // степень вложения: наименьшее k с p^k ≡ 1 (mod n)
      if (!this.n || this.n < 2) return null;
      let v = 1; const n = this.n, p = this.p % n;
      for (let k = 1; k <= (limit || 400); k++) { v = (v * p) % n; if (v === 1) return k; }
      return null;
    }
    setG(gx, gy) {
      for (const q of this.points) { q.log = -1; q.theta = NaN; }
      let G = null;
      if (gx !== undefined && gx !== null) { for (const q of this.points) if (q.x === gx && (gy === undefined || gy === null ? (!G || q.y < G.y) : q.y === gy)) G = q; }
      if (!G) {
        // точка максимального порядка (для простого N — любая); среди них с наименьшим x
        let best = 0;
        for (const q of this.points) { const o = this.orderOf(q); if (o > best) { best = o; G = q; } if (best === this.N) break; }
      }
      this.G = G; this.n = this.orderOf(G);
      this.byLog = new Array(this.n); this.byLog[0] = O;
      let acc = G, k = 1;
      while (!acc.isO) { acc.log = k; acc.theta = k / this.n; this.byLog[k] = acc; acc = this.add(acc, G).S; k++; }
      this.cofactor = this.N / this.n;
      this.nprime = isPrime(this.n);
      this.emb = this.embDegree(400);
      this.anomalous = (this.N === this.p);
      // λ пересчитывается в set(); при смене G — здесь
      if (this.beta !== null) { const phiG = this.pt(mulmod(this.beta, G.x, this.p), G.y); this.lambda = (phiG && phiG.log >= 0) ? phiG.log : null; }
      return G;
    }
    phi(P) { return P.isO || this.beta === null ? P : this.pt(mulmod(this.beta, P.x, this.p), P.y); }
    // удвоение–сложение с протоколом
    plan(G, k) {
      const bits = k.toString(2), ops = []; let acc = G, m = 1;
      for (let i = 1; i < bits.length; i++) {
        let det = this.add(acc, acc); ops.push({ type: 'dbl', bit: i, A: acc, B: acc, det, out: det.S, mIn: m, mOut: 2 * m }); acc = det.S; m *= 2;
        if (bits[i] === '1') { det = this.add(acc, G); ops.push({ type: 'add', bit: i, A: acc, B: G, det, out: det.S, mIn: m, mOut: m + 1 }); acc = det.S; m += 1; }
      }
      return { G, bits, ops, Q: acc, k };
    }
    // baby-step giant-step: находит k с k·G = Q
    bsgs(Q) {
      const n = this.n, m = Math.ceil(Math.sqrt(n));
      const baby = [], table = new Map();
      let acc = O;
      for (let j = 0; j < m; j++) { baby.push(acc); table.set(acc.isO ? -1 : acc.x * this.p + acc.y, j); acc = this.add(acc, this.G).S; }
      const mG = this.mulPt(this.G, m), negmG = this.neg(mG);
      const giant = []; let Y = Q, found = null;
      for (let i = 0; i <= m; i++) {
        const key = Y.isO ? -1 : Y.x * this.p + Y.y;
        giant.push(Y);
        if (table.has(key)) { found = { i, j: table.get(key), k: mod(i * m + table.get(key), n) }; break; }
        Y = this.add(Y, negmG).S;
      }
      return { m, baby, giant, found, mG };
    }
    // линия через P с наклоном lam (или вертикаль): точки решётки
    linePoints(P, lam, vertical) {
      const p = this.p, out = [];
      if (vertical) { for (let y = 0; y < p; y++) out.push([P.x, y]); return out; }
      const c = mod(P.y - mulmod(lam, P.x, p), p);
      for (let x = 0; x < p; x++) out.push([x, mod(mulmod(lam, x, p) + c, p)]);
      return out;
    }
    // ---- битовая структура скаляра / bit structure of the scalar ----
    // L = число двоичных разрядов ключа: наибольший ключ n − 1
    bitLen() { return Math.max(1, (this.n - 1).toString(2).length); }
    // башня удвоений T_i = 2^i·G, i = 0..L−1 (с протоколом каждого удвоения)
    tower(L) {
      const out = [{ i: 0, pt: this.G, det: null }];
      for (let i = 1; i < L; i++) { const prev = out[i - 1].pt; const det = prev.isO ? null : this.add(prev, prev); out.push({ i, pt: det ? det.S : O, det }); }
      return out;
    }
    // единственная «половина» точки (n нечётно): ((n+1)/2)·P
    half(P) { return P.isO ? O : this.mulPt(P, (this.n + 1) / 2); }
    // план режима «биты»: башня, сумма по единичным битам (от младшего), сдвиг каждого бита, снятие битов
    bitPlan(k) {
      const n = this.n, L = this.bitLen(), G = this.G, bits = [];
      for (let i = 0; i < L; i++) bits.push((k >> i) & 1);
      const tower = this.tower(L);
      const sum = []; let acc = O, m = 0;
      for (let i = 0; i < L; i++) {
        const T = tower[i].pt;
        if (bits[i]) { const det = this.add(acc, T); sum.push({ i, bit: 1, A: acc, T, det, out: det.S, mIn: m, mOut: m + (1 << i) }); acc = det.S; m += 1 << i; }
        else sum.push({ i, bit: 0, A: acc, T, det: null, out: acc, mIn: m, mOut: m });
      }
      const Q = acc;
      const flips = [];
      for (let i = L - 1; i >= 0; i--) {
        const T = tower[i].pt, B = bits[i] ? this.neg(T) : T, det = this.add(Q, B);
        const raw = bits[i] ? k - (1 << i) : k + (1 << i), k2 = mod(raw, n);
        flips.push({ i, bit: bits[i], T, B, det, out: det.S, k2, raw, wrapped: raw !== k2 });
      }
      const peel = [];
      if (n % 2 === 1) {
        let Y = Q;
        for (let i = 0; i < L; i++) {
          const l = Y.isO ? 0 : Y.log, b = l & 1;
          const detSub = b ? this.add(Y, this.neg(G)) : null, Y1 = b ? detSub.S : Y, H = this.half(Y1);
          peel.push({ i, Y, logY: l, bit: b, detSub, Y1, logY1: Y1.isO ? 0 : Y1.log, H, logH: H.isO ? 0 : H.log });
          Y = H;
        }
      }
      return { k, L, bits, tower, sum, Q, flips, peel, halfScalar: (n + 1) / 2, nOdd: n % 2 === 1 };
    }
    // статистика по всем ключам: как часто смена бита i ключа меняет бит j координаты x точки k·G
    bitInfluence() {
      const n = this.n, L = this.bitLen(), B = Math.max(1, (this.p - 1).toString(2).length);
      const cnt = [], tot = [], ham = [];
      for (let i = 0; i < L; i++) { cnt.push(new Array(B).fill(0)); tot.push(0); ham.push(0); }
      for (let k = 1; k < n; k++) {
        const x1 = this.byLog[k].x;
        for (let i = 0; i < L; i++) {
          const k2 = k ^ (1 << i); if (k2 < 1 || k2 >= n) continue;
          const d = x1 ^ this.byLog[k2].x; tot[i]++;
          for (let j = 0; j < B; j++) if ((d >> j) & 1) { cnt[i][j]++; ham[i]++; }
        }
      }
      const prob = cnt.map((row, i) => row.map(c => tot[i] ? c / tot[i] : 0));
      const avgHam = ham.map((h, i) => tot[i] ? h / tot[i] : 0);
      return { L, B, prob, avgHam, pairs: tot };
    }
  }

  // secp256k1 над настоящим полем (BigInt) — только для проверки тождеств
  const SECP = {
    p: (1n << 256n) - (1n << 32n) - 977n,
    n: 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141n,
    Gx: 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798n,
    Gy: 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8n,
    beta: 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EEn,
    lambda: 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72n
  };
  function bmod(a, m) { a %= m; return a < 0n ? a + m : a; }
  function binv(a, m) { let [g, x, , b] = [bmod(a, m), 1n, 0n, m]; let x1 = 0n; let [r0, r1] = [g, b]; let [s0, s1] = [1n, 0n]; while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; } void x; void x1; return bmod(s0, m); }
  function secpAdd(P, Q) {
    const p = SECP.p; if (!P) return Q; if (!Q) return P;
    let lam;
    if (P[0] === Q[0]) { if (bmod(P[1] + Q[1], p) === 0n) return null; lam = bmod(3n * P[0] * P[0] * binv(2n * P[1], p), p); }
    else lam = bmod((Q[1] - P[1]) * binv(Q[0] - P[0], p), p);
    const x3 = bmod(lam * lam - P[0] - Q[0], p);
    return [x3, bmod(lam * (P[0] - x3) - P[1], p)];
  }
  function secpMul(P, k) { let acc = null, base = P, dbl = 0, add = 0; while (k > 0n) { if (k & 1n) { acc = secpAdd(acc, base); add++; } base = secpAdd(base, base); dbl++; k >>= 1n; } return { pt: acc, dbl, add }; }
  function secpCheck() {
    const { p, n, Gx, Gy, beta, lambda } = SECP, G = [Gx, Gy];
    const onCurve = bmod(Gy * Gy - Gx * Gx * Gx - 7n, p) === 0n;
    const b3 = bmod(beta * beta * beta, p) === 1n, l3 = bmod(lambda * lambda * lambda, n) === 1n;
    const t0 = performance.now();
    const lG = secpMul(G, lambda);
    const t1 = performance.now();
    const endo = lG.pt && lG.pt[0] === bmod(beta * Gx, p) && lG.pt[1] === Gy;
    const nG = secpMul(G, n);
    return { onCurve, b3, l3, endo, nGisO: nG.pt === null, ms: t1 - t0, dbl: lG.dbl, add: lG.add, pmod3: Number(p % 3n), nmod3: Number(n % 3n) };
  }

  root.FpMath = { FpCurve, O, mod, inv, isPrime, factor, SECP, secpCheck, secpMul };
})(typeof window !== 'undefined' ? window : globalThis);
