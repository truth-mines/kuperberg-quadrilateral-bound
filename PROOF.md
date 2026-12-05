# Proof Overview: Explicit `141 / 100` Upper Bound for Kuperberg's Quadrilateral Conjecture

This document summarizes the mathematical proof formalized in `KuperbergQuadrilateral/*.lean` and maps each step to its Lean declarations.

## 1. Planar area formulas and Euclidean bridge (`PlanarArea.lean`)

We work in coordinate space $\mathbb{R} \times \mathbb{R}$ equipped with product Lebesgue measure (`volume`) and bridge back to `EuclideanSpace ℝ (Fin 2)` at the end.

- **Exact area primitives.** Rectangles have measure $(b_1 - a_1)(b_2 - a_2)$ (`volume_rect`), affine lines have measure zero (`volume_line_eq_zero`), sets separated by a line have additive measure (`volume_union_of_sep`), and invertible affine maps $q \mapsto p_0 + x u + y v$ scale `volume` by $|\det_2(u, v)|$ (`volume_image_affine`).
- **Triangles and arbitrary 4-point convex hulls.** For any $p_1, p_2, p_3 \in \mathbb{R} \times \mathbb{R}$, `volume (convexHull ℝ {p₁, p₂, p₃}) = ENNReal.ofReal (triArea p₁ p₂ p₃)` (`volume_triangle`). For *every* quadruple $(v_1, v_2, v_3, v_4)$ regardless of ordering or degeneracy, Radon's theorem in $\mathbb{R}^2$ (proved via Cramer's rule in `sign_cases_four`) yields the continuous universal area formula (`volume_quad_formula`):
  $$\operatorname{Area}(\operatorname{convexHull}\{v_1, v_2, v_3, v_4\}) = \frac{1}{2}\bigl(\operatorname{triArea}(v_1, v_2, v_3) + \operatorname{triArea}(v_1, v_2, v_4) + \operatorname{triArea}(v_1, v_3, v_4) + \operatorname{triArea}(v_2, v_3, v_4)\bigr).$$
- **Euclidean equivalence.** The coordinate equivalence `euc2EquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ` is measure-preserving (`measurePreserving_euc2EquivProd`, `volume_image_euc2EquivProd`).

## 2. Minimum-area quadrilateral, edge midpoints, and normalization (`MinQuadReduction.lean`)

Given a planar convex body $K \subset \mathbb{R} \times \mathbb{R}$ (compact, convex, nonempty interior):

1. **Existence of a minimizer (`exists_min_circumscribed_quad`).** Compactness and continuity of `quadArea` yield a circumscribed quadrilateral $Q = \operatorname{convexHull}\{v_1, v_2, v_3, v_4\} \supseteq K$ of minimum area.
2. **Degenerate triangle case (`vertex_mem_of_min_tri`).** If $Q$ collapses to a triangle, cutting off a corner not belonging to $K$ (`cut_corner_of_min_tri`) would strictly reduce the area; hence all three vertices lie in $K$, so $K = Q$ and $\operatorname{Area}(Q) = \operatorname{Area}(K) \le \frac{141}{100}\operatorname{Area}(K)$.
3. **Edge-midpoint property (`midpoint_mem_of_min_proper_quad`).** If $Q$ is a proper convex quadrilateral, tilting any side around a boundary touchpoint strictly away from its midpoint reduces area (`tilt_area_diff`, `midpoint_perturbation_absurd`). Thus all four edge midpoints of $Q$ belong to $K$.
4. **Affine normalization and Cross Lemma (`normalized_reduction_of_proper_ccw`, `normalized_reduction_or_triangle`).** Following the midpoint-parallelogram normalization (cf. Ismailescu's proof in Fodor–Grundbacher §2), an affine map sends the Varignon parallelogram of the four edge midpoints to $[-1, 1]^2 \subseteq K'$. Because $Q'$ has sides passing through the four midpoint vertices and area $2 \cdot \operatorname{Area}([-1, 1]^2) = 8$, the rescaled body $K'$ satisfies:
   - $[-1, 1]^2 \subseteq K'$;
   - every quadrilateral containing $K'$ has area at least $8$;
   - **Cross Lemma:** every $p = (p_1, p_2) \in K'$ satisfies $|p_1| \le 1$ or $|p_2| \le 1$ (otherwise the supporting half-planes of $Q'$ are violated).

To prove $\operatorname{Area}(Q) \le \frac{141}{100}\operatorname{Area}(K)$, we assume for contradiction that $\operatorname{Area}(K') < \frac{800}{141}$ (`NormalizedBody`).

## 3. Bounding box, coupled excess, and four-trapezoid bounds (`BoxAndTrapezoids.lean`)

- **Oriented bounding box (`exists_boxData`, `exists_oriented_box`).** Let $[a_1, b_1] \times [a_2, b_2]$ be the tight axis-aligned bounding box of $K'$, with extreme touchpoints $E = (b_1, y_E)$, $N = (x_N, b_2)$, $W = (a_1, y_W)$, $S = (x_S, a_2) \in K'$. By the Cross Lemma, $y_E, x_N, y_W, x_S \in [-1, 1]$. Using axis reflections (`reflectX`, `reflectY`), we orient the box so $m_x := \frac{a_1 + b_1}{2} \ge 0$ and $m_y := \frac{a_2 + b_2}{2} \ge 0$. Let $x := b_1 - a_1$, $y := b_2 - a_2$, $s := \frac{x + y}{2}$, and $d := \frac{x - y}{2}$.
- **Five-piece base area bound (`volume_base5Set`, `box_basic_bounds`).** Combining $[-1, 1]^2$ with the four triangular caps to $E, N, W, S$ yields five interior-disjoint pieces inside $K'$ of total area $x + y = 2s$. Hence $2s \le \operatorname{Area}(K') < \frac{800}{141}$, so $s < \frac{400}{141}$, while the circumscribed bounding box has area $xy = s^2 - d^2 \ge 8$.
- **Coupled NE/SE excess bound (`ne_excess_piece`, `coupled_ne_se_excess`).** Define the NE supporting line $(b_2 - 1) X + (1 - x_N) Y \le b_2 - x_N + d_1$ and SE supporting line $(1 + y_E) X - (b_1 - 1) Y \le b_1 + y_E + d_2$, with minimal non-negative excesses $d_1, d_2 \ge 0$ needed to contain $K'$. Separating the NE and SE excess triangles along the horizontal line $Y = y_E$ gives two disjoint area contributions beyond `base5Set`, forcing
  $$d_1 + d_2 \le D_0 := 4\Bigl(\frac{400}{141} - s\Bigr).$$
- **Four-trapezoid touchpoint inequalities (`four_trapezoid_touchpoint_bounds`).** Constructing four auxiliary circumscribed trapezoids (`East-NE1`, `East-SE2`, `North-NE2`, `North-NW2`) and enforcing area $\ge 8$ proves $|y_E| < 1$, $|x_N| < 1$, and the linear displacement bounds
  $$\Bigl((b_1 - 1) - \frac{xy - 8}{y}\Bigr)\,|y_E - m_y| \le D_0 + \frac{xy - 8}{2}, \qquad \Bigl((b_2 - 1) - \frac{xy - 8}{x}\Bigr)\,|x_N - m_x| \le D_0 + \frac{xy - 8}{2}.$$

## 4. Corner quadrilateral $Q_{\mathrm{SW1}}$ and exact $y_E$-monotonicity (`CornerQuad.lean`)

By swapping coordinates (`swapXY`) if needed, we assume $t := x_N - m_x \le y_E - m_y$. Consider the corner quadrilateral $Q_{\mathrm{SW1}}$ cut out by $X \ge a_1$, $Y \ge a_2$, the NE supporting line, and the SE supporting line (`corner_quad_area_and_contain`). Setting $A_1 := b_2 - 1$, $B_1 := 1 - x_N$, $A_2' := 1 + y_E$, $B_2 := b_1 - 1$, $P_1 := (b_2 - 1)(1 - a_1) + (1 - x_N)(1 - a_2) + d_1$, and $P_2' := (1 + y_E)(1 - a_1) + (b_1 - 1)(1 + a_2) + d_2$, its exact area is

$$\operatorname{Area}(Q_{\mathrm{SW1}}) = \frac{B_2 A_2' P_1^2 + 2 A_2' B_1 P_1 P_2' - A_1 B_1 (P_2')^2}{2 A_2' B_1 (A_1 B_2 + A_2' B_1)}.$$

Using the exact rational identity (`corner_area_identity`, `My_nonneg`, `area_yE_monotone`)

$$\operatorname{Area}(u) = \frac{P_1^2}{2 A_1 B_1} - \frac{(K_1 u + K_2)^2}{2 A_1 u (A_1 B_2 + B_1 u)},$$

the area is monotonically non-increasing in $u = A_2' = 1 + y_E$ over the geometric range, eliminating the sixth variable $y_E$ by reducing to $A_2 := 1 + m_y + t \le A_2'$. Showing $\operatorname{Area}(A_2) < 8$ reduces to positivity of the denominator factors $A_1, B_1, A_2, B_2$ and the cleared-denominator polynomial `QuadPolyPos`:

$$G = 16 A_2 B_1 (A_1 B_2 + A_2 B_1) - \bigl(B_2 A_2 P_1^2 + 2 A_2 B_1 P_1 P_2 - A_1 B_1 P_2^2\bigr) > 0.$$

## 5. Pure-kernel affine arithmetic certificate (`AffineCert.lean`)

The five remaining continuous parameters $(s, d, m_x, m_y, t)$ satisfy `GeomFeasible` inside an initial box `rootBox` (`rootBox_contains`), while $(d_1, d_2)$ range over the simplex $d_1, d_2 \ge 0$, $d_1 + d_2 \le D_0$.

- `IAF5` implements sound 5-variable fixed-point integer affine arithmetic at scale $B = 2^{16} = 65536$ (`IAF5.contains_add`, `IAF5.contains_sub`, `IAF5.contains_mul`, `IAF5.contains_div2`).
- At each box, `tightenBox` contracts variable intervals using the quadratic bound $s^2 - d^2 \ge 8$ and the two linear touchpoint inequalities (`tightenBox_sound`).
- At each leaf, `certLeaf` bounds the coefficients of $G$ as a quadratic form in $(d_1, d_2)$ across the simplex $d_1 + d_2 \le D_0$ and verifies strict positivity of $A_1, B_1, A_2, B_2, G$ (`certLeaf_sound`).
- A 1,188-leaf branch-and-bound partition is split into 26 subtree theorems checked directly by Lean's kernel via `decide +kernel` (zero `native_decide`) and assembled into `kuperberg_poly_pos`.

## 6. Assembly and comparison (`CornerQuad.lean`, `MainBound.lean`)

`corner_quad_absurd_oriented` and `normalized_body_absurd` combine the corner quadrilateral with `kuperberg_poly_pos` to contradict minimality of area $8$. Hence $\operatorname{Area}(K') \ge \frac{800}{141}$, yielding `kuperberg_quadrilateral_bound_prod` on $\mathbb{R} \times \mathbb{R}$, transported via `euc2EquivProd` to the single Palomar Comparator-checked theorem `kuperberg_quadrilateral_bound` on `EuclideanSpace ℝ (Fin 2)`. Finally, `fodor_grundbacher_strictly_beaten` squares both sides to verify $(141 / 100)^2 < (1 - 26 / 10^8)^2 \cdot 2$, proving the supporting theorems `kuperberg_quadrilateral_beats_fodor_grundbacher` and the two `CircumscribedQuadRatio` wrappers in `MainBound.lean`.
