module

public import KuperbergQuadrilateral.CornerQuad
public import KuperbergQuadrilateral.ChallengeDefs

/-!
# Kuperberg's Quadrilateral Conjecture: Explicit Upper Bound `141 / 100`

This module combines the affine normalization reduction (`MinQuadReduction.lean`) with the
normalized contradiction (`CornerQuad.lean`) to prove that every planar convex body
`K ⊆ EuclideanSpace ℝ (Fin 2)` admits a circumscribed quadrilateral `Q = convexHull ℝ {v₁, v₂, v₃, v₄}`
satisfying
`volume Q ≤ ENNReal.ofReal (141 / 100) * volume K`.

This improves the prior best explicit global upper bound
`(1 - 2.6 × 10⁻⁷) √2 ≈ 1.41421319` of Fodor and Grundbacher (*Discrete Mathematics* 349(7), 115087,
2026; `arXiv:2506.05185`) by more than 11,400 times in distance below `√2`.
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

open MeasureTheory

/-- **Main Bound on `ℝ × ℝ`**: Every planar convex body `K ⊆ ℝ × ℝ` is contained in a
quadrilateral of area at most `141 / 100` times `volume K`. -/
theorem kuperberg_quadrilateral_bound_prod {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) ≤
        ENNReal.ofReal (141 / 100) * volume K := by
  rcases normalized_reduction_or_triangle hK with
    ⟨v₁, v₂, v₃, v₄, hsub, hvol⟩ |
    ⟨K', scale, hscale, hK', hvolK', hbox, hcross, hmin, ⟨v₁, v₂, v₃, v₄, hsub, hvolQ⟩⟩
  · refine ⟨v₁, v₂, v₃, v₄, hsub, hvol.trans ?_⟩
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (141 / 100) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc volume K = 1 * volume K := (one_mul _).symm
      _ ≤ ENNReal.ofReal (141 / 100) * volume K := mul_le_mul_of_nonneg_right h1 zero_le
  · -- By `normalized_body_absurd`, `volume K' ≥ ENNReal.ofReal (800 / 141)`.
    have hvol_ge : ENNReal.ofReal (800 / 141) ≤ volume K' := by
      by_contra hnot
      push Not at hnot
      exact normalized_body_absurd ⟨hK', hbox, hcross, hmin, hnot⟩
    refine ⟨v₁, v₂, v₃, v₄, hsub, ?_⟩
    rw [hvolQ]
    have hcoeff_nn : 0 ≤ (141 : ℝ) / (100 * scale) := by positivity
    have h8_eq : (8 : ℝ) / scale = (141 / (100 * scale)) * (800 / 141) := by
      apply mul_right_cancel₀ hscale.ne'
      have h100 : (100 * scale : ℝ) ≠ 0 := by positivity
      calc (8 : ℝ) / scale * scale = 8 := div_mul_cancel₀ _ hscale.ne'
        _ = (141 / (100 * scale) * (100 * scale)) * (8 / 141) := by
          rw [div_mul_cancel₀ _ h100]; ring
        _ = (141 / (100 * scale)) * (800 / 141) * scale := by ring
    have hratio_eq : (141 / (100 * scale)) * scale = (141 : ℝ) / 100 := by
      have h100 : (100 * scale : ℝ) ≠ 0 := by positivity
      apply mul_right_cancel₀ (by norm_num : (100 : ℝ) ≠ 0)
      calc (141 / (100 * scale)) * scale * 100 = 141 / (100 * scale) * (100 * scale) := by ring
        _ = 141 := div_mul_cancel₀ _ h100
        _ = (141 : ℝ) / 100 * 100 := by ring
    calc ENNReal.ofReal (8 / scale)
        = ENNReal.ofReal ((141 / (100 * scale)) * (800 / 141)) := by rw [h8_eq]
      _ = ENNReal.ofReal (141 / (100 * scale)) * ENNReal.ofReal (800 / 141) :=
        ENNReal.ofReal_mul hcoeff_nn
      _ ≤ ENNReal.ofReal (141 / (100 * scale)) * volume K' :=
        mul_le_mul_of_nonneg_left hvol_ge zero_le
      _ = ENNReal.ofReal (141 / (100 * scale)) * (ENNReal.ofReal scale * volume K) := by
        rw [hvolK']
      _ = (ENNReal.ofReal (141 / (100 * scale)) * ENNReal.ofReal scale) * volume K := by
        rw [mul_assoc]
      _ = ENNReal.ofReal ((141 / (100 * scale)) * scale) * volume K := by
        rw [← ENNReal.ofReal_mul hcoeff_nn]
      _ = ENNReal.ofReal (141 / 100) * volume K := by rw [hratio_eq]

/-- **Main Bound on `EuclideanSpace ℝ (Fin 2)`**: Every planar convex body
(compact convex set with nonempty interior) `K ⊆ EuclideanSpace ℝ (Fin 2)` is contained in a
circumscribed quadrilateral `convexHull ℝ {v₁, v₂, v₃, v₄}` of area at most
`(141 / 100) * volume K`. -/
theorem kuperberg_quadrilateral_bound (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (141 / 100) * volume K := by
  let e := euc2EquivProd
  have hK' : IsPlanarConvexBody (e '' K) := by
    refine ⟨hconv.linear_image e.toLinearMap, hcomp.image e.continuous, ?_⟩
    have hInt : e.toHomeomorph '' interior K = interior (e.toHomeomorph '' K) :=
      e.toHomeomorph.image_interior K
    change (interior (e.toHomeomorph '' K)).Nonempty
    rw [← hInt]
    exact hint.image e.toHomeomorph
  rcases kuperberg_quadrilateral_bound_prod hK' with ⟨u₁, u₂, u₃, u₄, hsub, hvol⟩
  let v₁ := e.symm u₁
  let v₂ := e.symm u₂
  let v₃ := e.symm u₃
  let v₄ := e.symm u₄
  have himg_hull : e '' convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) := by
    have h1 : e '' convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ (e '' ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      e.toLinearMap.image_convexHull _
    rw [h1]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl (e.apply_symm_apply u₁)
      · exact Or.inr (Or.inl (e.apply_symm_apply u₂))
      · exact Or.inr (Or.inr (Or.inl (e.apply_symm_apply u₃)))
      · exact Or.inr (Or.inr (Or.inr (e.apply_symm_apply u₄)))
    · rintro (hz | hz | hz | hz)
      · exact ⟨v₁, Or.inl rfl, by rw [hz]; exact e.apply_symm_apply u₁⟩
      · exact ⟨v₂, Or.inr (Or.inl rfl), by rw [hz]; exact e.apply_symm_apply u₂⟩
      · exact ⟨v₃, Or.inr (Or.inr (Or.inl rfl)), by rw [hz]; exact e.apply_symm_apply u₃⟩
      · exact ⟨v₄, Or.inr (Or.inr (Or.inr rfl)), by rw [hz]; exact e.apply_symm_apply u₄⟩
  refine ⟨v₁, v₂, v₃, v₄, ?_, ?_⟩
  · intro x hx
    have hx' : e x ∈ e '' convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [himg_hull]
      exact hsub ⟨x, hx, rfl⟩
    rcases hx' with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  · rw [← volume_image_euc2EquivProd, himg_hull]
    calc volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)))
        ≤ ENNReal.ofReal (141 / 100) * volume (e '' K) := hvol
      _ = ENNReal.ofReal (141 / 100) * volume K := by rw [volume_image_euc2EquivProd]

/-- Strict numerical separation from Fodor and Grundbacher's 2026 record `(1 - 2.6 × 10⁻⁷) √2`:
`141 / 100 = 1.41 < (1 - 26 / 10^8) * √2 ≈ 1.41421319`. -/
theorem fodor_grundbacher_strictly_beaten :
    (141 / 100 : ℝ) < (1 - 26 / 10 ^ 8) * Real.sqrt 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ (1 - 26 / 10 ^ 8 : ℝ) * Real.sqrt 2 :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
  have hsq : (141 / 100 : ℝ) ^ 2 < ((1 - 26 / 10 ^ 8 : ℝ) * Real.sqrt 2) ^ 2 := by
    have : ((1 - 26 / 10 ^ 8 : ℝ) * Real.sqrt 2) ^ 2 = (1 - 26 / 10 ^ 8 : ℝ) ^ 2 * 2 := by
      rw [mul_pow, hsq2]
    rw [this]; norm_num
  nlinarith

/-- Existential strict improvement over Fodor and Grundbacher's 2026 explicit upper bound
`(1 - 2.6 × 10⁻⁷) √2`. -/
theorem kuperberg_quadrilateral_beats_fodor_grundbacher :
    ∃ c : ℝ, c < (1 - 26 / 10 ^ 8) * Real.sqrt 2 ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
        Convex ℝ K → IsCompact K → (interior K).Nonempty →
        ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
          K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
            ENNReal.ofReal c * volume K :=
  ⟨141 / 100, fodor_grundbacher_strictly_beaten, kuperberg_quadrilateral_bound⟩

/-- Every planar convex body `K ⊆ EuclideanSpace ℝ (Fin 2)` admits a circumscribed quadrilateral
(convex hull of at most four points) of area at most `c · volume K`. -/
def CircumscribedQuadRatio (c : ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal c * volume K

/-- Explicit `141 / 100` upper bound statement for Kuperberg's planar quadrilateral problem. -/
def KuperbergQuadrilateral141Div100 : Prop :=
  CircumscribedQuadRatio (141 / 100)

/-- Existential strict improvement over Fodor and Grundbacher's (2026) `(1 - 2.6 × 10⁻⁷) √2`
explicit upper bound. -/
def KuperbergQuadrilateralBeatsFodorGrundbacher : Prop :=
  ∃ c : ℝ, c < (1 - 26 / 10 ^ 8) * Real.sqrt 2 ∧ CircumscribedQuadRatio c

/-- Proof of `KuperbergQuadrilateral141Div100` from `kuperberg_quadrilateral_bound`. -/
theorem kuperbergQuadrilateral141Div100_proved : KuperbergQuadrilateral141Div100 :=
  kuperberg_quadrilateral_bound

/-- Proof of `KuperbergQuadrilateralBeatsFodorGrundbacher` witnessed by `c = 141 / 100`. -/
theorem kuperbergQuadrilateralBeatsFodorGrundbacher_proved :
    KuperbergQuadrilateralBeatsFodorGrundbacher :=
  kuperberg_quadrilateral_beats_fodor_grundbacher

end KuperbergQuadrilateral
