# Explicit 141/100 upper bound for Kuperberg's planar quadrilateral conjecture (Lean 4)

This repository contains a standalone Lean 4.35.0 proof that every planar convex body $K \subset \mathbb{R}^2$ (compact, convex, with nonempty interior) is contained in a circumscribed quadrilateral (a convex polygon with at most four vertices, represented as $\operatorname{convexHull}_{\mathbb{R}}\{v_1, v_2, v_3, v_4\}$) satisfying

$$\operatorname{Area}(Q) \le \frac{141}{100}\,\operatorname{Area}(K) = 1.41\,\operatorname{Area}(K).$$

Lean 4 verifies every theorem without `sorry` outside `Challenge.lean`, without `native_decide`, and using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Kuperberg's conjectured sharp constant $3 / \sqrt{5} \approx 1.34164$ remains open.

## Mathematical context

- **Chakerian and Lange (1971)** ([*Mathematics Magazine* 44(2), 57–69](https://doi.org/10.1080/0025570x.1971.11976102)) proved that every planar convex body is contained in a quadrilateral of area at most $\sqrt{2} \approx 1.41421356$ times its area.
- **W. Kuperberg (1983)** ([*Elemente der Mathematik* 38, 57–61](https://www.e-periodica.ch/digbib/view?pid=edm-001:1983:38::217)) proved strict inequality below $\sqrt{2}$ without an explicit constant and conjectured the sharp constant $3 / \sqrt{5} \approx 1.34164$, attained by affine-regular pentagons.
- **Fodor and Grundbacher (2026)** ([*Discrete Mathematics* 349(7), 115087](https://doi.org/10.1016/j.disc.2026.115087); [`arXiv:2506.05185`](https://arxiv.org/abs/2506.05185)) proved the first explicit global upper bound below $\sqrt{2}$, namely $(1 - 2.6 \times 10^{-7})\sqrt{2} \approx 1.41421319$, and reviewed Ismailescu's midpoint-parallelogram normalization and bounding-box proof of the $\sqrt{2}$ bound.
- **Vígh (October 2026)** ([`arXiv:2610.08168`](https://arxiv.org/abs/2610.08168)) cites Fodor and Grundbacher's bound as the first explicit global improvement below $\sqrt{2}$, introduces a stronger polygonal chord conjecture, and establishes the $\sqrt{2}$ bound for chord quadrilaterals.
- **Schubr (November 2026)** ([`10.5281/zenodo.24575634`](https://doi.org/10.5281/zenodo.24575634), v1 [`10.5281/zenodo.24575635`](https://doi.org/10.5281/zenodo.24575635)) proves strict local maximality and linear stability near affine-regular pentagons and chord-quadrilateral bounds for restricted hexagon classes, leaving the global upper bound unchanged.

The explicit bound $141 / 100 = 1.41$ widens the gap below $\sqrt{2}$ from $\sqrt{2} - (1 - 2.6 \times 10^{-7})\sqrt{2} \approx 3.68 \times 10^{-7}$ to $\sqrt{2} - 1.41 \approx 4.21 \times 10^{-3}$, increasing the gap below $\sqrt{2}$ by a factor exceeding $11{,}400$ ($\approx 11{,}459$).

## Compared master theorem

[`comparator.json`](comparator.json) verifies the single public master theorem in [`Challenge.lean`](Challenge.lean) (stated directly over Mathlib with zero custom definitions) against [`Solution.lean`](Solution.lean):

- **`KuperbergQuadrilateral.kuperberg_quadrilateral_bound`** — Every compact convex body `K ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty interior is contained in `convexHull ℝ {v₁, v₂, v₃, v₄}` of Lebesgue measure at most `ENNReal.ofReal (141 / 100) * volume K`.

Additional supporting and corollary theorems remain proved and exported in [`KuperbergQuadrilateral/MainBound.lean`](KuperbergQuadrilateral/MainBound.lean):

- `KuperbergQuadrilateral.kuperberg_quadrilateral_bound_prod` — Coordinate-space formulation on `ℝ × ℝ` for `IsPlanarConvexBody K`.
- `KuperbergQuadrilateral.fodor_grundbacher_strictly_beaten` — Exact real inequality `(141 / 100 : ℝ) < (1 - 26 / 10 ^ 8) * Real.sqrt 2`.
- `KuperbergQuadrilateral.kuperberg_quadrilateral_beats_fodor_grundbacher` — Existential global improvement: there exists `c < (1 - 26 / 10 ^ 8) * Real.sqrt 2` such that every planar convex body in `EuclideanSpace ℝ (Fin 2)` admits a circumscribed quadrilateral of area at most `ENNReal.ofReal c * volume K`.
- `KuperbergQuadrilateral.kuperbergQuadrilateral141Div100_proved` — Wrapper proving `CircumscribedQuadRatio (141 / 100)`.
- `KuperbergQuadrilateral.kuperbergQuadrilateralBeatsFodorGrundbacher_proved` — Wrapper proving `∃ c : ℝ, c < (1 - 26 / 10 ^ 8) * Real.sqrt 2 ∧ CircumscribedQuadRatio c`.

## Repository layout

| File | Role |
|---|---|
| `Challenge.lean` | Minimal Mathlib-only statement (zero custom definitions) of the single compared theorem `KuperbergQuadrilateral.kuperberg_quadrilateral_bound` |
| `KuperbergQuadrilateral/ChallengeDefs.lean` | Byte-identical module header and namespace scaffold shared with `Challenge.lean` (zero `sorry`) |
| `KuperbergQuadrilateral/PlanarArea.lean` | 2D Lebesgue measure formulas for rectangles, lines, triangles, and arbitrary 4-point hulls (`volume_quad_formula`), plus the measure-preserving equivalence `euc2EquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ` |
| `KuperbergQuadrilateral/MinQuadReduction.lean` | `IsPlanarConvexBody`, compactness existence of a minimum-area circumscribed quadrilateral, edge-midpoint perturbation theorem, affine normalization to $[-1, 1]^2$ with quadrilateral area $8$, and the Cross Lemma |
| `KuperbergQuadrilateral/BoxAndTrapezoids.lean` | Oriented axis-aligned bounding box $[a_1, b_1] \times [a_2, b_2]$, five-piece base area bound, coupled NE/SE excess bound along $Y = y_E$, and four-trapezoid touchpoint inequalities |
| `KuperbergQuadrilateral/AffineCert.lean` | Sound pure-kernel 5-variable fixed-point integer affine arithmetic (`IAF5`, scale $B = 2^{16}$) over a 1,188-leaf branch-and-bound certificate split into 26 `decide +kernel` subtrees |
| `KuperbergQuadrilateral/CornerQuad.lean` | Explicit corner quadrilateral $Q_{\mathrm{SW1}}$, exact area identity, algebraic $y_E$-monotonicity, and contradiction with minimality (`normalized_body_absurd`) |
| `KuperbergQuadrilateral/MainBound.lean` | Proof of the compared master theorem `kuperberg_quadrilateral_bound` on `EuclideanSpace ℝ (Fin 2)`, coordinate-space bound `kuperberg_quadrilateral_bound_prod`, strict comparison with Fodor–Grundbacher, and `CircumscribedQuadRatio` wrappers |
| `Solution.lean` | Entry module re-exporting `KuperbergQuadrilateral` |
| `PROOF.md` | Mathematical proof overview linked to Lean declarations |

## Verification

Build the challenge and solution targets and run Palomar Comparator (Lean `v4.35.0`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For multi-kernel verification (Lean's kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), run:

```bash
lake comparator --paranoid --config comparator.json
```

(If `bubblewrap` user namespaces are unavailable in your environment, pass `--inadvisably-no-sandbox`.)

## License

MIT — see [`LICENSE`](LICENSE) (Copyright (c) 2026 Toru Tanaka).
