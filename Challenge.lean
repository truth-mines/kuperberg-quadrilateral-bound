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

This challenge states the single Palomar Comparator-checked theorem
`KuperbergQuadrilateral.kuperberg_quadrilateral_bound` directly over Mathlib with zero custom
definitions: every planar convex body `K ⊆ EuclideanSpace ℝ (Fin 2)` admits a circumscribed
quadrilateral of area at most `(141 / 100) * volume K = 1.41 * volume K`, widening the gap below
`√2` by a factor exceeding 11,400.
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

open MeasureTheory

/-- **Kuperberg's Planar Quadrilateral Bound (`141 / 100`)**: Every planar convex body
(compact convex set with nonempty interior) `K ⊆ EuclideanSpace ℝ (Fin 2)` is contained in a
circumscribed quadrilateral `convexHull ℝ {v₁, v₂, v₃, v₄}` of Lebesgue area at most
`(141 / 100) * volume K`. -/
theorem kuperberg_quadrilateral_bound (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (141 / 100) * volume K := by
  sorry

end KuperbergQuadrilateral
