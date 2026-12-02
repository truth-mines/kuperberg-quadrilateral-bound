module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kuperberg's Quadrilateral Conjecture: Explicit `141 / 100` Upper Bound

Chakerian and Lange (1971) proved that every planar convex body is contained in a quadrilateral
(a convex polygon with at most four vertices) of area at most `√2` times its area. W. Kuperberg
(1983) proved strict inequality below `√2` without an explicit constant and conjectured the sharp
constant `3 / √5 ≈ 1.34164`, attained by affine-regular pentagons. Fodor and Grundbacher
(*Discrete Mathematics* 349(7), 115087, 2026; `arXiv:2506.05185`) proved the first explicit global
bound below `√2`, namely `(1 - 2.6 × 10⁻⁷) √2 ≈ 1.41421319`.

This challenge states six theorems establishing the explicit global upper bound `141 / 100 = 1.41`
and its strict separation from Fodor and Grundbacher's constant:

1. `KuperbergQuadrilateral.kuperberg_quadrilateral_bound`
2. `KuperbergQuadrilateral.kuperberg_quadrilateral_bound_prod`
3. `KuperbergQuadrilateral.fodor_grundbacher_strictly_beaten`
4. `KuperbergQuadrilateral.kuperberg_quadrilateral_beats_fodor_grundbacher`
5. `KuperbergQuadrilateral.kuperbergQuadrilateral141Div100_proved`
6. `KuperbergQuadrilateral.kuperbergQuadrilateralBeatsFodorGrundbacher_proved`
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

open MeasureTheory

/-- A planar convex body in `ℝ × ℝ`: convex, compact, with nonempty interior. -/
def IsPlanarConvexBody (K : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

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

section HeadlineTheorems

/-- **Main Bound on `ℝ × ℝ`**: Every planar convex body `K ⊆ ℝ × ℝ` is contained in a
quadrilateral (convex hull of at most four points) of area at most `141 / 100` times `volume K`. -/
theorem kuperberg_quadrilateral_bound_prod {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) ≤
        ENNReal.ofReal (141 / 100) * volume K := by
  sorry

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
  sorry

/-- Strict numerical separation from Fodor and Grundbacher's 2026 record `(1 - 2.6 × 10⁻⁷) √2`:
`141 / 100 = 1.41 < (1 - 26 / 10^8) * √2 ≈ 1.41421319`. -/
theorem fodor_grundbacher_strictly_beaten :
    (141 / 100 : ℝ) < (1 - 26 / 10 ^ 8) * Real.sqrt 2 := by
  sorry

/-- Existential strict improvement over Fodor and Grundbacher's 2026 explicit upper bound
`(1 - 2.6 × 10⁻⁷) √2`. -/
theorem kuperberg_quadrilateral_beats_fodor_grundbacher :
    ∃ c : ℝ, c < (1 - 26 / 10 ^ 8) * Real.sqrt 2 ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
        Convex ℝ K → IsCompact K → (interior K).Nonempty →
        ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
          K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
            ENNReal.ofReal c * volume K := by
  sorry

/-- Proof of `KuperbergQuadrilateral141Div100` from `kuperberg_quadrilateral_bound`. -/
theorem kuperbergQuadrilateral141Div100_proved : KuperbergQuadrilateral141Div100 := by
  sorry

/-- Proof of `KuperbergQuadrilateralBeatsFodorGrundbacher` witnessed by `c = 141 / 100`. -/
theorem kuperbergQuadrilateralBeatsFodorGrundbacher_proved :
    KuperbergQuadrilateralBeatsFodorGrundbacher := by
  sorry

end HeadlineTheorems

end KuperbergQuadrilateral
