module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Shared Core Definitions for Kuperberg's Quadrilateral Bound

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean` and
`MainBound.lean`: `IsPlanarConvexBody`, `CircumscribedQuadRatio`,
`KuperbergQuadrilateral141Div100`, and `KuperbergQuadrilateralBeatsFodorGrundbacher`.
Kept with minimal imports and byte-identical declarations matching `Challenge.lean`.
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

end KuperbergQuadrilateral
