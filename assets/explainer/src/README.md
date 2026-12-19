# Interactive ECDLP explainer — sources

`../ecdlp-explainer.html` is a single self-contained page built from the files in
this directory. It is embedded by `ecdlp-explainer.html` at the site root and can be
opened directly.

| File | Role |
|---|---|
| `template.html` | Page shell: controls, panels, bilingual (EN/RU) notes |
| `style.css` | Stylesheet |
| `math.js` | Elliptic-curve arithmetic over ℝ (shared helpers; the group parameter θ) |
| `fp_math.js` | Curve over F_p: point enumeration, group law, logarithm table, BSGS, the j = 0 endomorphism, the bit plan (doubling tower, bit flips, halving) and bit-influence statistics; BigInt check of the real secp256k1 constants |
| `app_core.js`, `app_2d.js`, `app_3d.js` | Rendering engine (Canvas 2D, three.js scene, shared state) |
| `app_fp_strings.js` | All UI strings, Russian and English |
| `app_fp.js` | F_p modes: P + Q, k·G, Bits of k (tower, sum, flip, peel), ECDLP (baby-step giant-step), φ: β, λ |
| `app_ui_fp.js` | Controls, timeline, language switch |
| `build.py` | Inlines everything into the page; fetches three.js 0.147.0 from the npm registry and verifies its SHA-256 |

Rebuild after changing any source:

```
python3 assets/explainer/src/build.py
python3 assets/explainer/src/build.py --check   # verify the committed page is current
```

Scope: toy curves y² = x³ + a·x + b over F_p with p ≤ 1200, every point enumerated,
every logarithm tabulated by exhaustion. Nothing here is a cryptanalytic result; see
the research pages for the verified results and their scope.

Third-party code: three.js 0.147.0 (MIT, © 2010–2022 Three.js Authors) is embedded in
the built page with its license banner intact; see `THIRD_PARTY_NOTICES.md`.
