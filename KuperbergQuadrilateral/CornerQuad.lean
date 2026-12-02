module

public import KuperbergQuadrilateral.BoxAndTrapezoids
public import KuperbergQuadrilateral.AffineCert

/-!
# Corner Quadrilateral `Q_SW1`, `yE`-Monotonicity, and Contradiction

Given a normalized planar convex body `K ⊆ ℝ × ℝ` with oriented axis-aligned bounding box `B`
(`0 ≤ mx`, `0 ≤ my`) and coordinate ordering `t := xN - mx ≤ yE - my`, this module:

1. Constructs the explicit corner quadrilateral `Q_SW1` bounded by `X ≥ a₁`, `Y ≥ a₂`,
   the NE supporting line `(b₂ - 1) X + (1 - xN) Y ≤ b₂ - xN + d₁`, and
   the SE supporting line `(1 + yE) X - (b₁ - 1) Y ≤ b₁ + yE + d₂`,
   proves `K ⊆ Q_SW1`, and computes its exact area `Area(A₂')` as a rational function of
   `A₂' := 1 + yE`.
2. Proves exact algebraic `yE`-monotonicity `Area(A₂') ≤ Area(A₂)` for `A₂ := 1 + my + t ≤ A₂'`,
   using the exact ring identity
   `Area(u) = P₁² / (2 A₁ B₁) - (K₁ u + K₂)² / (2 A₁ u (A₁ B₂ + B₁ u))`.
3. Invokes `AffineCert.kuperberg_poly_pos` to deduce `Area(A₂) < 8`, contradicting `N.hmin` and
   yielding `normalized_body_absurd : False`.
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

/-! ## Explicit Corner Quadrilateral Construction and Area Formula -/

/-- Construct the CCW corner quadrilateral `Q_SW1` cut out by `X ≥ a₁`, `Y ≥ a₂`,
`A₁ X + B₁ Y ≤ A₁ a₁ + B₁ a₂ + P₁`, and `A₂' X - B₂ Y ≤ A₂' a₁ - B₂ a₂ + P₂'`,
prove `K ⊆ convexHull {v₁, v₂, v₃, v₄}`, and return its exact area. -/
lemma corner_quad_area_and_contain {K : Set (ℝ × ℝ)}
    {a₁ a₂ A₁ B₁ A₂' B₂ P₁ P₂' : ℝ}
    (hA1 : 0 < A₁) (hB1 : 0 < B₁) (hA2' : 0 < A₂') (hB2 : 0 < B₂)
    (hP1 : 0 < P₁) (hP2' : 0 < P₂') (hU2 : 0 < A₂' * P₁ - A₁ * P₂')
    (ha1 : ∀ p ∈ K, a₁ ≤ p.1) (ha2 : ∀ p ∈ K, a₂ ≤ p.2)
    (hNE : ∀ p ∈ K, A₁ * (p.1 - a₁) + B₁ * (p.2 - a₂) ≤ P₁)
    (hSE : ∀ p ∈ K, A₂' * (p.1 - a₁) - B₂ * (p.2 - a₂) ≤ P₂') :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      quadArea v₁ v₂ v₃ v₄ =
        (B₂ * A₂' * P₁ ^ 2 + 2 * A₂' * B₁ * P₁ * P₂' - A₁ * B₁ * P₂' ^ 2) /
          (2 * A₂' * B₁ * (A₁ * B₂ + A₂' * B₁)) := by
  set Δ : ℝ := A₁ * B₂ + A₂' * B₁
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hU1 : 0 < B₂ * P₁ + B₁ * P₂' := by positivity
  set dx₂ : ℝ := P₂' / A₂'
  set dx₃ : ℝ := (B₂ * P₁ + B₁ * P₂') / Δ
  set dy₃ : ℝ := (A₂' * P₁ - A₁ * P₂') / Δ
  set dy₄ : ℝ := P₁ / B₁
  have hdx2 : 0 < dx₂ := div_pos hP2' hA2'
  have hdx3 : 0 < dx₃ := div_pos hU1 hΔ
  have hdy3 : 0 < dy₃ := div_pos hU2 hΔ
  have hdy4 : 0 < dy₄ := div_pos hP1 hB1
  set v₁ : ℝ × ℝ := (a₁, a₂)
  set v₂ : ℝ × ℝ := (a₁ + dx₂, a₂)
  set v₃ : ℝ × ℝ := (a₁ + dx₃, a₂ + dy₃)
  set v₄ : ℝ × ℝ := (a₁, a₂ + dy₄)
  have hdx32 : dx₃ - dx₂ = B₂ * dy₃ / A₂' := by
    apply mul_right_cancel₀ hA2'.ne'
    apply mul_right_cancel₀ hΔ.ne'
    have h1 : dx₃ * A₂' * Δ = (B₂ * P₁ + B₁ * P₂') * A₂' := by
      dsimp only [dx₃]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ.ne']
    have h2 : dx₂ * A₂' * Δ = P₂' * Δ := by
      dsimp only [dx₂]; rw [div_mul_cancel₀ _ hA2'.ne']
    have h3 : B₂ * dy₃ / A₂' * A₂' * Δ = B₂ * (A₂' * P₁ - A₁ * P₂') := by
      dsimp only [dy₃]; rw [div_mul_cancel₀ _ hA2'.ne', mul_assoc, div_mul_cancel₀ _ hΔ.ne']
    rw [sub_mul, sub_mul, h1, h2, h3]; dsimp only [Δ]; ring
  have hdy43 : dy₄ - dy₃ = A₁ * dx₃ / B₁ := by
    apply mul_right_cancel₀ hB1.ne'
    apply mul_right_cancel₀ hΔ.ne'
    have h1 : dy₄ * B₁ * Δ = P₁ * Δ := by dsimp only [dy₄]; rw [div_mul_cancel₀ _ hB1.ne']
    have h2 : dy₃ * B₁ * Δ = (A₂' * P₁ - A₁ * P₂') * B₁ := by
      dsimp only [dy₃]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ.ne']
    have h3 : A₁ * dx₃ / B₁ * B₁ * Δ = A₁ * (B₂ * P₁ + B₁ * P₂') := by
      dsimp only [dx₃]; rw [div_mul_cancel₀ _ hB1.ne', mul_assoc, div_mul_cancel₀ _ hΔ.ne']
    rw [sub_mul, sub_mul, h1, h2, h3]; dsimp only [Δ]; ring
  have hlin1 : A₁ * dx₃ + B₁ * dy₃ = P₁ := by
    apply mul_right_cancel₀ hΔ.ne'
    dsimp only [dx₃, dy₃]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hΔ.ne', mul_assoc, div_mul_cancel₀ _ hΔ.ne']
    dsimp only [Δ]; ring
  -- Verify all four CCW corner determinants
  have hd1 : det2 (v₂ - v₁) (v₃ - v₁) = dx₂ * dy₃ := by
    dsimp only [v₁, v₂, v₃]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have hd2 : det2 (v₃ - v₂) (v₄ - v₂) = (dx₃ - dx₂) * dy₄ + dx₂ * dy₃ := by
    dsimp only [v₂, v₃, v₄]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have hd3 : det2 (v₄ - v₃) (v₁ - v₃) = dx₃ * dy₄ := by
    dsimp only [v₁, v₃, v₄]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have hd4 : det2 (v₁ - v₄) (v₂ - v₄) = dx₂ * dy₄ := by
    dsimp only [v₁, v₂, v₄]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have hccw : IsProperCCWQuad v₁ v₂ v₃ v₄ := by
    refine ⟨by rw [hd1]; positivity, ?_, by rw [hd3]; positivity, by rw [hd4]; positivity⟩
    rw [hd2, hdx32]; positivity
  refine ⟨v₁, v₂, v₃, v₄, ?_, ?_⟩
  · intro p hp
    apply mem_convexHull_of_ccw_halfplanes hccw
    · -- Bottom edge Y ≥ a₂
      have : det2 (v₂ - v₁) (p - v₁) = dx₂ * (p.2 - a₂) := by
        dsimp only [v₁, v₂]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact mul_nonneg hdx2.le (by linarith [ha2 p hp])
    · -- SE edge: A₂' (p.1 - a₁) - B₂ (p.2 - a₂) ≤ P₂'
      have hSEp := hSE p hp
      have hEq : det2 (v₃ - v₂) (p - v₂) =
          (dy₃ / A₂') * (P₂' - (A₂' * (p.1 - a₁) - B₂ * (p.2 - a₂))) := by
        have hraw : det2 (v₃ - v₂) (p - v₂) = (dx₃ - dx₂) * (p.2 - a₂) - dy₃ * (p.1 - a₁ - dx₂) := by
          dsimp only [v₂, v₃]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [hraw, hdx32]
        apply mul_right_cancel₀ hA2'.ne'
        have h1 : B₂ * dy₃ / A₂' * (p.2 - a₂) * A₂' = B₂ * dy₃ * (p.2 - a₂) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hA2'.ne']
        have h2 : dy₃ * (p.1 - a₁ - dx₂) * A₂' = dy₃ * (A₂' * (p.1 - a₁) - P₂') := by
          have : dx₂ * A₂' = P₂' := by dsimp only [dx₂]; exact div_mul_cancel₀ _ hA2'.ne'
          calc dy₃ * (p.1 - a₁ - dx₂) * A₂' = dy₃ * ((p.1 - a₁) * A₂' - dx₂ * A₂') := by ring
            _ = dy₃ * (A₂' * (p.1 - a₁) - P₂') := by rw [this]; ring
        have h3 : dy₃ / A₂' * (P₂' - (A₂' * (p.1 - a₁) - B₂ * (p.2 - a₂))) * A₂' =
            dy₃ * (P₂' - (A₂' * (p.1 - a₁) - B₂ * (p.2 - a₂))) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hA2'.ne']
        rw [sub_mul, h1, h2, h3]; ring
      rw [hEq]; exact mul_nonneg (div_nonneg hdy3.le hA2'.le) (by linarith)
    · -- NE edge: A₁ (p.1 - a₁) + B₁ (p.2 - a₂) ≤ P₁
      have hNEp := hNE p hp
      have hEq : det2 (v₄ - v₃) (p - v₃) =
          (dx₃ / B₁) * (P₁ - (A₁ * (p.1 - a₁) + B₁ * (p.2 - a₂))) := by
        have hraw : det2 (v₄ - v₃) (p - v₃) =
            (-dx₃) * (p.2 - a₂ - dy₃) - (dy₄ - dy₃) * (p.1 - a₁ - dx₃) := by
          dsimp only [v₃, v₄]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [hraw, hdy43]
        apply mul_right_cancel₀ hB1.ne'
        have h1 : A₁ * dx₃ / B₁ * (p.1 - a₁ - dx₃) * B₁ = A₁ * dx₃ * (p.1 - a₁ - dx₃) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hB1.ne']
        have h2 : dx₃ / B₁ * (P₁ - (A₁ * (p.1 - a₁) + B₁ * (p.2 - a₂))) * B₁ =
            dx₃ * (P₁ - (A₁ * (p.1 - a₁) + B₁ * (p.2 - a₂))) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hB1.ne']
        rw [sub_mul, h1, h2, ← hlin1]; ring
      rw [hEq]; exact mul_nonneg (div_nonneg hdx3.le hB1.le) (by linarith)
    · -- Left edge X ≥ a₁
      have : det2 (v₁ - v₄) (p - v₄) = dy₄ * (p.1 - a₁) := by
        dsimp only [v₁, v₄]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact mul_nonneg hdy4.le (by linarith [ha1 p hp])
  · -- Exact area from quadArea_of_ccw
    rw [quadArea_of_ccw hccw, hd1]
    have hd134 : det2 (v₃ - v₁) (v₄ - v₁) = dx₃ * dy₄ := by
      dsimp only [v₁, v₃, v₄]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [hd134]
    have hden_ne : 2 * A₂' * B₁ * Δ ≠ 0 := by positivity
    apply mul_right_cancel₀ hden_ne
    rw [div_mul_cancel₀ _ hden_ne]
    have hL1 : dx₂ * dy₃ * (A₂' * Δ) = P₂' * (A₂' * P₁ - A₁ * P₂') := by
      dsimp only [dx₂, dy₃]
      rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hA2'.ne' hΔ.ne')]
    have hL2 : dx₃ * dy₄ * (B₁ * Δ) = (B₂ * P₁ + B₁ * P₂') * P₁ := by
      dsimp only [dx₃, dy₄]
      rw [div_mul_div_comm, mul_comm Δ B₁, div_mul_cancel₀ _ (mul_ne_zero hB1.ne' hΔ.ne')]
    calc (dx₂ * dy₃ + dx₃ * dy₄) / 2 * (2 * A₂' * B₁ * Δ)
        = (dx₂ * dy₃ * (A₂' * Δ)) * B₁ + (dx₃ * dy₄ * (B₁ * Δ)) * A₂' := by ring
      _ = P₂' * (A₂' * P₁ - A₁ * P₂') * B₁ + (B₂ * P₁ + B₁ * P₂') * P₁ * A₂' := by rw [hL1, hL2]
      _ = B₂ * A₂' * P₁ ^ 2 + 2 * A₂' * B₁ * P₁ * P₂' - A₁ * B₁ * P₂' ^ 2 := by ring

/-! ## Exact Algebraic `yE`-Monotonicity -/

/-- Exact ring identity expressing the area of `Q_SW1(u)` as
`P₁² / (2 A₁ B₁) - (K₁ u + K₂)² / (2 A₁ u (A₁ B₂ + B₁ u))`. -/
lemma corner_area_identity {a₁ a₂ A₁ B₁ B₂ d₁ d₂ u : ℝ}
    (hA1 : 0 < A₁) (hB1 : 0 < B₁) (hB2 : 0 < B₂) (hu : 0 < u) :
    let P₁ := A₁ * (1 - a₁) + B₁ * (1 - a₂) + d₁
    let P₂ := u * (1 - a₁) + B₂ * (1 + a₂) + d₂
    let K₁ := B₁ * (1 - a₂) + d₁
    let K₂ := A₁ * (B₂ * (-1 - a₂) - d₂)
    (B₂ * u * P₁ ^ 2 + 2 * u * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2) /
        (2 * u * B₁ * (A₁ * B₂ + u * B₁)) =
      P₁ ^ 2 / (2 * A₁ * B₁) - (K₁ * u + K₂) ^ 2 / (2 * A₁ * u * (A₁ * B₂ + B₁ * u)) := by
  intro P₁ P₂ K₁ K₂
  have hden : 2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u) ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have hL : (B₂ * u * P₁ ^ 2 + 2 * u * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2) /
      (2 * u * B₁ * (A₁ * B₂ + u * B₁)) * (2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u)) =
      A₁ * (B₂ * u * P₁ ^ 2 + 2 * u * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2) := by
    have hfac : 2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u) =
        (2 * u * B₁ * (A₁ * B₂ + u * B₁)) * A₁ := by ring
    rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (by positivity : 2 * u * B₁ * (A₁ * B₂ + u * B₁) ≠ 0)]
    ring
  have hR1 : P₁ ^ 2 / (2 * A₁ * B₁) * (2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u)) =
      P₁ ^ 2 * u * (A₁ * B₂ + B₁ * u) := by
    have hfac : 2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u) =
        (2 * A₁ * B₁) * (u * (A₁ * B₂ + B₁ * u)) := by ring
    rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (by positivity : 2 * A₁ * B₁ ≠ 0)]
    ring
  have hR2 : (K₁ * u + K₂) ^ 2 / (2 * A₁ * u * (A₁ * B₂ + B₁ * u)) *
      (2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u)) =
      (K₁ * u + K₂) ^ 2 * B₁ := by
    have hfac : 2 * A₁ * u * B₁ * (A₁ * B₂ + B₁ * u) =
        (2 * A₁ * u * (A₁ * B₂ + B₁ * u)) * B₁ := by ring
    rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (by positivity : 2 * A₁ * u * (A₁ * B₂ + B₁ * u) ≠ 0)]
  rw [hL, sub_mul, hR1, hR2]
  have hKeq : K₁ * u + K₂ = u * P₁ - A₁ * P₂ := by dsimp only [P₁, P₂, K₁, K₂]; ring
  rw [hKeq]; ring

/-- Positivity of the monotonicity numerator `M_y`. -/
lemma My_nonneg {A₁ B₁ A₂ A₂' B₂ u K₁ d₂ : ℝ}
    (hA1_lo : (3 / 10 : ℝ) < A₁) (hA1_hi : A₁ < 107 / 100)
    (hB2_lo : (3 / 10 : ℝ) < B₂) (hB2_hi : B₂ < 107 / 100)
    (hB1_lo : (32 / 100 : ℝ) ≤ B₁) (hB1_hi : B₁ ≤ 12 / 10)
    (hA2_lo : (85 / 100 : ℝ) ≤ A₂) (hA2_le : A₂ ≤ A₂')
    (hu_nn : 0 ≤ u) (hu_hi : u < 54 / 100) (hA1u_hi : A₁ * u < 29 / 100)
    (hK1_ge : B₁ * (2 + u) ≤ K₁) (hd2 : 0 ≤ d₂) (hd2_hi : d₂ < 4 / 100) :
    let r := B₂ * u - d₂
    0 ≤ K₁ ^ 2 * B₂ * A₂ * A₂' - 2 * K₁ * r * B₁ * A₂ * A₂' -
      A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) := by
  intro r
  have hA1 : 0 < A₁ := by linarith only [hA1_lo]
  have hB1 : 0 < B₁ := by linarith only [hB1_lo]
  have hB2 : 0 < B₂ := by linarith only [hB2_lo]
  have hA2 : 0 < A₂ := by linarith only [hA2_lo]
  have hA2' : 0 < A₂' := by linarith only [hA2_lo, hA2_le]
  have hK1_nn : 0 ≤ K₁ := by
    have : 0 ≤ B₁ * (2 + u) := by positivity
    linarith only [hK1_ge, this]
  by_cases hr : 0 ≤ r
  · have hr_le : r ≤ B₂ * u := by dsimp only [r]; linarith only [hd2]
    have hK1_quad : (37 / 10 : ℝ) * B₁ ^ 2 ≤ K₁ ^ 2 - 2 * K₁ * u * B₁ := by
      have hu2 : 0 ≤ 2 - u := by linarith only [hu_hi]
      have h1 : B₁ * (2 - u) ≤ K₁ - 2 * u * B₁ := by nlinarith only [hK1_ge]
      have h2 : B₁ * (2 + u) * (B₁ * (2 - u)) ≤ K₁ * (K₁ - 2 * u * B₁) :=
        mul_le_mul hK1_ge h1 (by positivity) hK1_nn
      have h3 : B₁ * (2 + u) * (B₁ * (2 - u)) = B₁ ^ 2 * (4 - u ^ 2) := by ring
      have h4 : (37 / 10 : ℝ) ≤ 4 - u ^ 2 := by nlinarith only [hu_nn, hu_hi]
      have h5 : (37 / 10 : ℝ) * B₁ ^ 2 ≤ B₁ ^ 2 * (4 - u ^ 2) := by
        nlinarith only [h4, sq_nonneg B₁]
      have h6 : K₁ * (K₁ - 2 * u * B₁) = K₁ ^ 2 - 2 * K₁ * u * B₁ := by ring
      linarith only [h2, h3, h5, h6]
    have hstep1 :
        B₂ * ((K₁ ^ 2 - 2 * K₁ * u * B₁) * A₂ * A₂' -
          A₁ * B₂ * u ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂'))) ≤
        K₁ ^ 2 * B₂ * A₂ * A₂' - 2 * K₁ * r * B₁ * A₂ * A₂' -
          A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) := by
      have hterm2 : 2 * K₁ * r * B₁ * A₂ * A₂' ≤ 2 * K₁ * (B₂ * u) * B₁ * A₂ * A₂' := by
        have hc : 0 ≤ 2 * K₁ * B₁ * A₂ * A₂' := by positivity
        nlinarith only [hr_le, hc]
      have hr2 : r ^ 2 ≤ (B₂ * u) ^ 2 := by nlinarith only [hr, hr_le]
      have hterm3 : A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) ≤
          A₁ * (B₂ * u) ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) := by
        have hc : 0 ≤ A₁ * (A₁ * B₂ + B₁ * (A₂ + A₂')) := by positivity
        nlinarith only [hr2, hc]
      linarith only [hterm2, hterm3]
    suffices hinner : 0 ≤ (K₁ ^ 2 - 2 * K₁ * u * B₁) * A₂ * A₂' -
        A₁ * B₂ * u ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) by
      exact le_trans (mul_nonneg hB2.le hinner) hstep1
    have hLHS : (3145 / 1000 : ℝ) * B₁ ^ 2 * A₂' ≤ (K₁ ^ 2 - 2 * K₁ * u * B₁) * A₂ * A₂' := by
      have h1 : (37 / 10 : ℝ) * B₁ ^ 2 * A₂ ≤ (K₁ ^ 2 - 2 * K₁ * u * B₁) * A₂ :=
        mul_le_mul_of_nonneg_right hK1_quad hA2.le
      have h2 : (3145 / 1000 : ℝ) * B₁ ^ 2 ≤ (37 / 10 : ℝ) * B₁ ^ 2 * A₂ := by
        nlinarith only [hA2_lo, sq_nonneg B₁]
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hA2'.le
    have hRHS1 : (A₁ * u) ^ 2 * B₂ ^ 2 ≤ (12 / 100 : ℝ) * A₂' := by
      have hA1u_nn : 0 ≤ A₁ * u := by positivity
      have h1 : (A₁ * u) ^ 2 ≤ (29 / 100 : ℝ) ^ 2 := by nlinarith only [hA1u_nn, hA1u_hi]
      have h2 : B₂ ^ 2 ≤ (107 / 100 : ℝ) ^ 2 := by nlinarith only [hB2, hB2_hi]
      have h3 : (A₁ * u) ^ 2 * B₂ ^ 2 ≤ (29 / 100 : ℝ) ^ 2 * (107 / 100 : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg B₂) (by positivity)
      linarith only [h3, hA2_lo, hA2_le]
    have hRHS2 : (A₁ * u) * B₂ * u * B₁ * (A₂ + A₂') ≤ (34 / 100 : ℝ) * B₁ * A₂' := by
      have hA1u_nn : 0 ≤ A₁ * u := by positivity
      have h1 : (A₁ * u) * B₂ ≤ (29 / 100 : ℝ) * (107 / 100 : ℝ) :=
        mul_le_mul hA1u_hi.le hB2_hi.le hB2.le (by positivity)
      have h2 : (A₁ * u) * B₂ * u ≤ (29 / 100 : ℝ) * (107 / 100 : ℝ) * (54 / 100 : ℝ) :=
        mul_le_mul h1 hu_hi.le hu_nn (by positivity)
      have h2' : (A₁ * u) * B₂ * u ≤ 17 / 100 := by linarith only [h2]
      have h4 : B₁ * (A₂ + A₂') ≤ B₁ * (2 * A₂') := by nlinarith only [hB1, hA2_le]
      have h3 : (A₁ * u) * B₂ * u * (B₁ * (A₂ + A₂')) ≤ (17 / 100 : ℝ) * (B₁ * (2 * A₂')) :=
        mul_le_mul h2' h4 (by positivity) (by positivity)
      linarith only [h3]
    have hsplit : A₁ * B₂ * u ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) =
        (A₁ * u) ^ 2 * B₂ ^ 2 + (A₁ * u) * B₂ * u * B₁ * (A₂ + A₂') := by ring
    have hquad_pos : (12 / 100 : ℝ) + (34 / 100 : ℝ) * B₁ ≤ (3145 / 1000 : ℝ) * B₁ ^ 2 := by
      nlinarith only [hB1_lo, sq_nonneg (B₁ - 32 / 100)]
    have htot : ((12 / 100 : ℝ) + (34 / 100 : ℝ) * B₁) * A₂' ≤ (3145 / 1000 : ℝ) * B₁ ^ 2 * A₂' :=
      mul_le_mul_of_nonneg_right hquad_pos hA2'.le
    linarith only [hLHS, hRHS1, hRHS2, hsplit, htot]
  · push Not at hr
    have hmid_nn : 0 ≤ -2 * K₁ * r * B₁ * A₂ * A₂' := by
      have hnr : 0 ≤ -r := by linarith only [hr]
      have hpos : 0 ≤ 2 * K₁ * (-r) * B₁ * A₂ * A₂' := by positivity
      linarith only [hpos]
    have hr_lb : -(4 / 100 : ℝ) ≤ r := by
      have hBu : 0 ≤ B₂ * u := by positivity
      dsimp only [r]; linarith only [hBu, hd2_hi]
    have hr2_ub : r ^ 2 ≤ (4 / 100 : ℝ) ^ 2 := by nlinarith only [hr, hr_lb]
    have hK1_lb : (64 / 100 : ℝ) ≤ K₁ := by nlinarith only [hK1_ge, hB1_lo, hu_nn]
    have hLHS : (10 / 100 : ℝ) * A₂' ≤ K₁ ^ 2 * B₂ * A₂ * A₂' := by
      have h1 : (64 / 100 : ℝ) ^ 2 ≤ K₁ ^ 2 := by nlinarith only [hK1_lb]
      have h2 : (64 / 100 : ℝ) ^ 2 * (3 / 10 : ℝ) ≤ K₁ ^ 2 * B₂ :=
        mul_le_mul h1 hB2_lo.le (by positivity) (by positivity)
      have h3 : (64 / 100 : ℝ) ^ 2 * (3 / 10 : ℝ) * (85 / 100 : ℝ) ≤ K₁ ^ 2 * B₂ * A₂ :=
        mul_le_mul h2 hA2_lo (by positivity) (by positivity)
      have h4 : (10 / 100 : ℝ) ≤ K₁ ^ 2 * B₂ * A₂ := by linarith only [h3]
      exact mul_le_mul_of_nonneg_right h4 hA2'.le
    have hRHS : A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) ≤ (1 / 100 : ℝ) * A₂' := by
      have hAB : A₁ * B₂ ≤ (107 / 100 : ℝ) * (107 / 100 : ℝ) :=
        mul_le_mul hA1_hi.le hB2_hi.le hB2.le (by positivity)
      have hAB' : A₁ * B₂ ≤ (14 / 10 : ℝ) * A₂' := by linarith only [hAB, hA2_lo, hA2_le]
      have hB1A : B₁ * (A₂ + A₂') ≤ (24 / 10 : ℝ) * A₂' := by
        nlinarith only [hB1, hB1_hi, hA2_le, hA2']
      have hsum : A₁ * B₂ + B₁ * (A₂ + A₂') ≤ (4 : ℝ) * A₂' := by linarith only [hAB', hB1A, hA2']
      have hAr2 : A₁ * r ^ 2 ≤ (107 / 100 : ℝ) * (4 / 100 : ℝ) ^ 2 :=
        mul_le_mul hA1_hi.le hr2_ub (sq_nonneg r) (by positivity)
      have hmul : A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂')) ≤
          (107 / 100 : ℝ) * (4 / 100 : ℝ) ^ 2 * (4 * A₂') :=
        mul_le_mul hAr2 hsum (by positivity) (by positivity)
      linarith only [hmul, hA2']
    linarith only [hmid_nn, hLHS, hRHS, hA2']

/-- Exact `yE`-monotonicity: increasing `A₂ = 1 + my + t` to `A₂' = 1 + yE` can only DECREASE
the area of `Q_SW1` throughout the feasible domain at `C = 141 / 100`. -/
lemma area_yE_monotone {a₁ a₂ A₁ B₁ A₂ A₂' B₂ d₁ d₂ : ℝ}
    (hA1_lo : (3 / 10 : ℝ) < A₁) (hA1_hi : A₁ < 107 / 100)
    (hB2_lo : (3 / 10 : ℝ) < B₂) (hB2_hi : B₂ < 107 / 100)
    (hB1_lo : (32 / 100 : ℝ) ≤ B₁) (hB1_hi : B₁ ≤ 12 / 10)
    (hA2_lo : (85 / 100 : ℝ) ≤ A₂) (hA2_le : A₂ ≤ A₂')
    (hu_nn : 0 ≤ -1 - a₂) (hu_hi : -1 - a₂ < 54 / 100)
    (hA1u_hi : A₁ * (-1 - a₂) < 29 / 100)
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd2_hi : d₂ < 4 / 100) :
    let P₁ := A₁ * (1 - a₁) + B₁ * (1 - a₂) + d₁
    let P₂ := A₂ * (1 - a₁) + B₂ * (1 + a₂) + d₂
    let P₂' := A₂' * (1 - a₁) + B₂ * (1 + a₂) + d₂
    (B₂ * A₂' * P₁ ^ 2 + 2 * A₂' * B₁ * P₁ * P₂' - A₁ * B₁ * P₂' ^ 2) /
        (2 * A₂' * B₁ * (A₁ * B₂ + A₂' * B₁)) ≤
      (B₂ * A₂ * P₁ ^ 2 + 2 * A₂ * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2) /
        (2 * A₂ * B₁ * (A₁ * B₂ + A₂ * B₁)) := by
  intro P₁ P₂ P₂'
  have hA1 : 0 < A₁ := by linarith only [hA1_lo]
  have hB1 : 0 < B₁ := by linarith only [hB1_lo]
  have hB2 : 0 < B₂ := by linarith only [hB2_lo]
  have hA2 : 0 < A₂ := by linarith only [hA2_lo]
  have hA2' : 0 < A₂' := by linarith only [hA2_lo, hA2_le]
  rw [corner_area_identity hA1 hB1 hB2 hA2', corner_area_identity hA1 hB1 hB2 hA2]
  set u := -1 - a₂
  set K₁ := B₁ * (1 - a₂) + d₁
  set K₂ := A₁ * (B₂ * u - d₂)
  suffices hfrac : (K₁ * A₂ + K₂) ^ 2 / (2 * A₁ * A₂ * (A₁ * B₂ + B₁ * A₂)) ≤
      (K₁ * A₂' + K₂) ^ 2 / (2 * A₁ * A₂' * (A₁ * B₂ + B₁ * A₂')) by
    linarith only [hfrac]
  have hdA : 0 < 2 * A₁ * A₂ * (A₁ * B₂ + B₁ * A₂) := by positivity
  have hdA' : 0 < 2 * A₁ * A₂' * (A₁ * B₂ + B₁ * A₂') := by positivity
  rw [div_le_div_iff₀ hdA hdA']
  set r := B₂ * u - d₂
  have hK2r : K₂ = A₁ * r := rfl
  have hfactor :
      (K₁ * A₂' + K₂) ^ 2 * (2 * A₁ * A₂ * (A₁ * B₂ + B₁ * A₂)) -
        (K₁ * A₂ + K₂) ^ 2 * (2 * A₁ * A₂' * (A₁ * B₂ + B₁ * A₂')) =
      2 * A₁ ^ 2 * (A₂' - A₂) *
        (K₁ ^ 2 * B₂ * A₂ * A₂' - 2 * K₁ * r * B₁ * A₂ * A₂' -
          A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂'))) := by
    rw [hK2r]; ring
  have hK1_ge : B₁ * (2 + u) ≤ K₁ := by dsimp only [K₁, u]; linarith only [hd1]
  have hMy := My_nonneg hA1_lo hA1_hi hB2_lo hB2_hi hB1_lo hB1_hi hA2_lo hA2_le
    hu_nn hu_hi hA1u_hi hK1_ge hd2 hd2_hi
  have hprod : 0 ≤ 2 * A₁ ^ 2 * (A₂' - A₂) *
      (K₁ ^ 2 * B₂ * A₂ * A₂' - 2 * K₁ * r * B₁ * A₂ * A₂' -
        A₁ * r ^ 2 * (A₁ * B₂ + B₁ * (A₂ + A₂'))) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith only [hA2_le])) hMy
  linarith only [hfactor, hprod]

/-! ## Master Contradiction for Any Normalized Body -/

/-- Oriented normalized body with `xN - mx ≤ yE - my` contradicts `N.hmin` via `Q_SW1` and
`AffineCert.kuperberg_poly_pos`. -/
lemma corner_quad_absurd_oriented {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hmx : 0 ≤ B.a₁ + B.b₁) (hmy : 0 ≤ B.a₂ + B.b₂)
    (ht_le : B.xN - (B.a₁ + B.b₁) / 2 ≤ B.yE - (B.a₂ + B.b₂) / 2) : False := by
  rcases box_basic_bounds N B hmx hmy with ⟨hxy, hsum, hb1, hb2⟩
  rcases four_trapezoid_touchpoint_bounds N B hmx hmy with ⟨hyE_abs, hxN_abs, hE_trap, hN_trap⟩
  set x := B.b₁ - B.a₁
  set y := B.b₂ - B.a₂
  set s := (x + y) / 2
  set d := (x - y) / 2
  set mx := (B.a₁ + B.b₁) / 2
  set my := (B.a₂ + B.b₂) / 2
  set t := B.xN - mx
  set D₀ := 2 * (800 / 141 - (x + y))
  have hx_eq : s + d = x := by dsimp only [s, d]; ring
  have hy_eq : s - d = y := by dsimp only [s, d]; ring
  have hs2d2 : s ^ 2 - d ^ 2 = x * y := by dsimp only [s, d]; ring
  have hb1_eq : mx + (s + d) / 2 = B.b₁ := by dsimp only [mx, s, d, x, y]; ring
  have ha1_eq : mx - (s + d) / 2 = B.a₁ := by dsimp only [mx, s, d, x, y]; ring
  have hb2_eq : my + (s - d) / 2 = B.b₂ := by dsimp only [my, s, d, x, y]; ring
  have ha2_eq : my - (s - d) / 2 = B.a₂ := by dsimp only [my, s, d, x, y]; ring
  have hx_pos : 0 < x := by dsimp only [x]; linarith [B.ha1_le, B.hb1_ge]
  have hy_pos : 0 < y := by dsimp only [y]; linarith [B.ha2_le, B.hb2_ge]
  have hmx0 : 0 ≤ mx := by dsimp only [mx]; linarith
  have hmy0 : 0 ≤ my := by dsimp only [my]; linarith
  -- Elementary box dimension bounds from xy ≥ 8 and x + y ≤ 800 / 141
  have hS_lb : (5656 / 1000 : ℝ) < x + y := by
    have hsq : (5656 / 1000 : ℝ) ^ 2 < (x + y) ^ 2 := by
      have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
      have h2 : (5656 / 1000 : ℝ) ^ 2 < 32 := by norm_num
      linarith only [h1, h2, hxy]
    nlinarith only [hsq, hx_pos, hy_pos]
  have hdiff_abs : |x - y| < 45 / 100 := by
    have hsq : (x - y) ^ 2 < (45 / 100 : ℝ) ^ 2 := by
      have h1 : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
      have h2 : (x + y) ^ 2 ≤ (800 / 141 : ℝ) ^ 2 := by nlinarith only [hsum, hx_pos, hy_pos]
      have h3 : (800 / 141 : ℝ) ^ 2 - 32 < (45 / 100 : ℝ) ^ 2 := by norm_num
      linarith only [h1, h2, h3, hxy]
    rw [abs_lt]; constructor <;> nlinarith only [hsq]
  rw [abs_lt] at hdiff_abs
  have hx_lt : x < 307 / 100 := by linarith only [hsum, hdiff_abs.2]
  have hy_lt : y < 307 / 100 := by linarith only [hsum, hdiff_abs.1]
  have hx_gt : (26 / 10 : ℝ) < x := by linarith only [hS_lb, hdiff_abs.1]
  have hy_gt : (26 / 10 : ℝ) < y := by linarith only [hS_lb, hdiff_abs.2]
  have hxy8_ub : x * y - 8 < 5 / 100 := by
    have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
    have h2 : (x + y) ^ 2 ≤ (800 / 141 : ℝ) ^ 2 := by nlinarith only [hsum, hx_pos, hy_pos]
    have h3 : (800 / 141 : ℝ) ^ 2 / 4 - 8 < 5 / 100 := by norm_num
    linarith only [h1, h2, h3]
  have hD0_ub : D₀ < 4 / 100 := by dsimp only [D₀]; linarith only [hS_lb]
  have hrhs_ub : D₀ + (x * y - 8) / 2 < 35 / 1000 := by
    have h4xy : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
    have h1 : D₀ + (x * y - 8) / 2 ≤ 2 * (800 / 141 - (x + y)) + ((x + y) ^ 2 / 4 - 8) / 2 := by
      dsimp only [D₀]; linarith only [h4xy]
    have hmono : (2 * (800 / 141 - (x + y)) + ((x + y) ^ 2 / 4 - 8) / 2) -
        (2 * (800 / 141 - (5656 / 1000 : ℝ)) + ((5656 / 1000 : ℝ) ^ 2 / 4 - 8) / 2) =
        -((x + y) - 5656 / 1000) * (16 - ((x + y) + 5656 / 1000)) / 8 := by ring
    have h2 : 2 * (800 / 141 - (5656 / 1000 : ℝ)) + ((5656 / 1000 : ℝ) ^ 2 / 4 - 8) / 2 < 35 / 1000 := by
      norm_num
    have hprod_nn : 0 ≤ ((x + y) - 5656 / 1000) * (16 - ((x + y) + 5656 / 1000)) :=
      mul_nonneg (by linarith only [hS_lb]) (by linarith only [hsum])
    linarith only [h1, hmono, h2, hprod_nn]
  have hdenE_ge : (25 / 100 : ℝ) ≤ (B.b₁ - 1) - (x * y - 8) / y := by
    have hdiv : (x * y - 8) / y ≤ 2 / 100 := by
      rw [div_le_iff₀ hy_pos]; linarith only [hxy8_ub, hy_gt]
    linarith only [hb1, hdiv]
  have hdenN_ge : (25 / 100 : ℝ) ≤ (B.b₂ - 1) - (x * y - 8) / x := by
    have hdiv : (x * y - 8) / x ≤ 2 / 100 := by
      rw [div_le_iff₀ hx_pos]; linarith only [hxy8_ub, hx_gt]
    linarith only [hb2, hdiv]
  have ht_abs : |t| ≤ 14 / 100 := by
    have h1 : (25 / 100 : ℝ) * |t| ≤ ((B.b₂ - 1) - (x * y - 8) / x) * |t| :=
      mul_le_mul_of_nonneg_right hdenN_ge (abs_nonneg t)
    have h2 : ((B.b₂ - 1) - (x * y - 8) / x) * |t| ≤ D₀ + (x * y - 8) / 2 := hN_trap
    linarith only [h1, h2, hrhs_ub]
  rw [abs_le] at ht_abs
  -- Check GeomFeasible s d mx my t
  have hF : AffineCert.GeomFeasible s d mx my t := by
    refine ⟨by dsimp only [s]; linarith, by rw [hs2d2]; exact hxy, by dsimp only [s]; linarith,
      hmx0, by dsimp only [mx, s, d, x]; linarith [B.ha1_le],
      hmy0, by dsimp only [my, s, d, y]; linarith [B.ha2_le], ?_, ?_⟩
    · -- North trapezoid bound
      have h1 : (s - d) / 2 + my - 1 = B.b₂ - 1 := by linarith [hb2_eq]
      have h2 : 4 * (400 / 141 - s) = D₀ := by dsimp only [D₀, s]; ring
      rw [h1, hs2d2, hx_eq, h2]
      exact hN_trap
    · -- East upper bound on t ≤ yE - my ≤ |yE - my|
      have h1 : (s + d) / 2 + mx - 1 = B.b₁ - 1 := by linarith [hb1_eq]
      have h2 : 4 * (400 / 141 - s) = D₀ := by dsimp only [D₀, s]; ring
      rw [h1, hs2d2, hy_eq, h2]
      have htle_abs : t ≤ |B.yE - my| := ht_le.trans (le_abs_self _)
      exact (mul_le_mul_of_nonneg_left htle_abs (by linarith [hdenE_ge])).trans hE_trap
  -- Get coupled NE + SE excesses (d₁, d₂)
  rcases coupled_ne_se_excess N B (by linarith) (by linarith) with
    ⟨d₁, d₂, hd1, hd2, hd12, hNE2, _, hSE2⟩
  have hd12' : d₁ + d₂ ≤ 4 * (400 / 141 - s) := by
    have : 4 * (400 / 141 - s) = 2 * (800 / 141 - (x + y)) := by dsimp only [s]; ring
    linarith
  -- Invoke pure-kernel certificate AffineCert.kuperberg_poly_pos.
  have hCert := AffineCert.kuperberg_poly_pos hF hd1 hd2 hd12'
  -- Unpack QuadPolyPos into our parameters
  set A₁ := B.b₂ - 1
  set B₁ := 1 - B.xN
  set A₂ := 1 + my + t
  set A₂' := 1 + B.yE
  set B₂ := B.b₁ - 1
  set P₁ := A₁ * (1 - B.a₁) + B₁ * (1 - B.a₂) + d₁
  set P₂ := A₂ * (1 - B.a₁) + B₂ * (1 + B.a₂) + d₂
  set P₂' := A₂' * (1 - B.a₁) + B₂ * (1 + B.a₂) + d₂
  have hB1_eq : 1 - mx - t = B₁ := by dsimp only [B₁, t]; ring
  have hG_pos : 0 < 16 * A₂ * B₁ * (A₁ * B₂ + A₂ * B₁) -
      (B₂ * A₂ * P₁ ^ 2 + 2 * A₂ * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2) := by
    have hG := hCert.2.2.2.2
    simpa only [ha1_eq, hb1_eq, ha2_eq, hb2_eq, hB1_eq] using hG
  -- Elementary scalar inequalities for corner_quad_area_and_contain & area_yE_monotone
  have hA1_lo : (3 / 10 : ℝ) < A₁ := by dsimp only [A₁]; linarith only [hb2]
  have hA1_hi : A₁ < 107 / 100 := by dsimp only [A₁, y] at hy_lt ⊢; linarith only [hy_lt, B.ha2_le]
  have hB2_lo : (3 / 10 : ℝ) < B₂ := by dsimp only [B₂]; linarith only [hb1]
  have hB2_hi : B₂ < 107 / 100 := by dsimp only [B₂, x] at hx_lt ⊢; linarith only [hx_lt, B.ha1_le]
  have hmx_hi : mx < 54 / 100 := by dsimp only [mx, x] at hx_lt ⊢; linarith only [hx_lt, B.ha1_le]
  have hB1_lo : (32 / 100 : ℝ) ≤ B₁ := by dsimp only [B₁, t] at ht_abs ⊢; linarith only [hmx_hi, ht_abs.2]
  have hB1_hi : B₁ ≤ 12 / 10 := by dsimp only [B₁, t] at ht_abs ⊢; linarith only [hmx0, ht_abs.1]
  have hA2_lo : (85 / 100 : ℝ) ≤ A₂ := by dsimp only [A₂]; linarith only [hmy0, ht_abs.1]
  have hA2_le : A₂ ≤ A₂' := by dsimp only [A₂, A₂', t]; linarith only [ht_le]
  have hu_nn : 0 ≤ -1 - B.a₂ := by linarith only [B.ha2_le]
  have hu_hi : -1 - B.a₂ < 54 / 100 := by dsimp only [my, y] at hmy0 hy_lt ⊢; linarith only [hmy0, hy_lt]
  have hA1u_hi : A₁ * (-1 - B.a₂) < 29 / 100 := by
    have hsum_u : A₁ + (-1 - B.a₂) = y - 2 := by dsimp only [A₁, y]; ring
    have hamgm : 4 * (A₁ * (-1 - B.a₂)) ≤ (A₁ + (-1 - B.a₂)) ^ 2 := by
      nlinarith only [sq_nonneg (A₁ - (-1 - B.a₂))]
    rw [hsum_u] at hamgm
    have hy2_nn : 0 ≤ y - 2 := by linarith only [hy_gt]
    have hy2_ub : (y - 2) ^ 2 < (107 / 100 : ℝ) ^ 2 := by nlinarith only [hy2_nn, hy_lt]
    linarith only [hamgm, hy2_ub]
  have hd2_hi : d₂ < 4 / 100 := by dsimp only [D₀] at hD0_ub; linarith only [hd1, hd12, hD0_ub]
  have hA1_pos : 0 < A₁ := by linarith only [hA1_lo]
  have hB1_pos : 0 < B₁ := by linarith only [hB1_lo]
  have hA2_pos : 0 < A₂ := by linarith only [hA2_lo]
  have hA2'_pos : 0 < A₂' := by linarith only [hA2_lo, hA2_le]
  have hB2_pos : 0 < B₂ := by linarith only [hB2_lo]
  have hP1_pos : 0 < P₁ := by
    dsimp only [P₁]; nlinarith only [hA1_pos, hB1_pos, hd1, B.ha1_le, B.ha2_le]
  have hP2'_pos : 0 < P₂' := by
    dsimp only [P₂']
    have h1 : A₂' * (1 - B.a₁) ≥ (85 / 100 : ℝ) * 2 := by
      nlinarith only [hA2_lo, hA2_le, B.ha1_le]
    have h2 : B₂ * (-1 - B.a₂) ≤ (107 / 100 : ℝ) * (54 / 100 : ℝ) :=
      mul_le_mul hB2_hi.le hu_hi.le hu_nn (by norm_num)
    linarith only [h1, h2, hd2]
  have hU2'_pos : 0 < A₂' * P₁ - A₁ * P₂' := by
    have hId : A₂' * P₁ - A₁ * P₂' = (B₁ * (1 - B.a₂) + d₁) * A₂' + A₁ * (B₂ * (-1 - B.a₂) - d₂) := by
      dsimp only [P₁, P₂']; ring
    rw [hId]
    have h1 : (64 / 100 : ℝ) * (85 / 100 : ℝ) ≤ (B₁ * (1 - B.a₂) + d₁) * A₂' := by
      have hK : (64 / 100 : ℝ) ≤ B₁ * (1 - B.a₂) + d₁ := by
        nlinarith only [hB1_lo, hd1, B.ha2_le]
      nlinarith only [hK, hA2_lo, hA2_le]
    have h2 : -(107 / 100 : ℝ) * (4 / 100 : ℝ) ≤ A₁ * (B₂ * (-1 - B.a₂) - d₂) := by
      have hBu : 0 ≤ B₂ * (-1 - B.a₂) := mul_nonneg hB2_pos.le hu_nn
      have hAd : A₁ * d₂ ≤ (107 / 100 : ℝ) * (4 / 100 : ℝ) :=
        mul_le_mul hA1_hi.le hd2_hi.le hd2 (by norm_num)
      nlinarith only [hA1_pos, hBu, hAd]
    linarith only [h1, h2]
  -- Construct corner quadrilateral Q_SW1 containing K.
  rcases corner_quad_area_and_contain hA1_pos hB1_pos hA2'_pos hB2_pos hP1_pos hP2'_pos hU2'_pos
      (fun p hp => (B.hsub hp).1.1) (fun p hp => (B.hsub hp).2.1)
      (fun p hp => by
        have h := hNE2 p hp
        dsimp only [A₁, B₁, P₁]; linarith only [h])
      (fun p hp => by
        have h := hSE2 p hp
        dsimp only [A₂', B₂, P₂']; linarith only [h]) with
    ⟨v₁, v₂, v₃, v₄, hK_sub, hArea_eq⟩
  -- Monotonicity Area(A₂') ≤ Area(A₂)
  have hMono := area_yE_monotone (a₁ := B.a₁) (a₂ := B.a₂) hA1_lo hA1_hi hB2_lo hB2_hi
    hB1_lo hB1_hi hA2_lo hA2_le hu_nn hu_hi hA1u_hi hd1 hd2 hd2_hi
  -- Certificate Area(A₂) < 8
  have hArea_lt8 :
      (B₂ * A₂ * P₁ ^ 2 + 2 * A₂ * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2) /
          (2 * A₂ * B₁ * (A₁ * B₂ + A₂ * B₁)) < 8 := by
    have hden_pos : 0 < 2 * A₂ * B₁ * (A₁ * B₂ + A₂ * B₁) :=
      mul_pos (mul_pos (mul_pos two_pos hA2_pos) hB1_pos)
        (add_pos (mul_pos hA1_pos hB2_pos) (mul_pos hA2_pos hB1_pos))
    rw [div_lt_iff₀ hden_pos]
    linarith only [hG_pos]
  have hmin := N.hmin v₁ v₂ v₃ v₄ hK_sub
  linarith only [hmin, hArea_eq, hMono, hArea_lt8]

/-- **Main Normalized Contradiction**: No normalized planar convex body `K ⊆ ℝ × ℝ` with
`volume K < 800 / 141` and minimal circumscribed quadrilateral area `≥ 8` can exist. -/
theorem normalized_body_absurd {K : Set (ℝ × ℝ)} (N : NormalizedBody K) : False := by
  rcases exists_oriented_box N with ⟨K₁, N₁, B₁, hmx, hmy⟩
  by_cases hord : B₁.xN - (B₁.a₁ + B₁.b₁) / 2 ≤ B₁.yE - (B₁.a₂ + B₁.b₂) / 2
  · exact corner_quad_absurd_oriented N₁ B₁ hmx hmy hord
  · -- Swap X and Y: preserves orientation 0 ≤ mx, 0 ≤ my and reverses xN - mx vs yE - my!
    let BS : BoxData (swapXYAff.apply '' K₁) :=
      ⟨B₁.a₂, B₁.b₂, B₁.a₁, B₁.b₁, B₁.xN, B₁.yE, B₁.xS, B₁.yW,
        by rintro _ ⟨p, hp, rfl⟩; have hp' := B₁.hsub hp; rw [swapXYAff_apply]; exact ⟨hp'.2, hp'.1⟩,
        ⟨(B₁.xN, B₁.b₂), B₁.hwN, by rw [swapXYAff_apply]⟩,
        ⟨(B₁.b₁, B₁.yE), B₁.hwE, by rw [swapXYAff_apply]⟩,
        ⟨(B₁.xS, B₁.a₂), B₁.hwS, by rw [swapXYAff_apply]⟩,
        ⟨(B₁.a₁, B₁.yW), B₁.hwW, by rw [swapXYAff_apply]⟩,
        B₁.ha2_le, B₁.hb2_ge, B₁.ha1_le, B₁.hb1_ge, B₁.hxN, B₁.hyE, B₁.hxS, B₁.hyW⟩
    exact corner_quad_absurd_oriented N₁.swapXY BS hmy hmx (by dsimp only [BS]; linarith)

end KuperbergQuadrilateral
