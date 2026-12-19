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
