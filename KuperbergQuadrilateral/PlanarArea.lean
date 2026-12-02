module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Area Formulas for Convex Polygons in `ℝ × ℝ` and `ℝ²`

This module develops elementary 2D Lebesgue measure formulas on `ℝ × ℝ` and bridges them to
`EuclideanSpace ℝ (Fin 2)` via a measure-preserving continuous linear equivalence.

Key results:
* `volume_rect`: exact area of an axis-aligned rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`.
* `volume_line_eq_zero` and `volume_union_of_sep`: lines have measure zero, so sets
  separated by a line have additive Lebesgue measure.
* `volume_image_affine`: affine maps `q ↦ p₀ + x • u + y • v` scale `volume` by `|det2 u v|`.
* `volume_triangle`: `volume (convexHull ℝ {p₁, p₂, p₃}) = ENNReal.ofReal (triArea p₁ p₂ p₃)`.
* `volume_quad_formula`: for *every* four points `v₁, v₂, v₃, v₄ : ℝ × ℝ` (regardless of
  ordering or degeneracy),
  `volume (convexHull ℝ {v₁, v₂, v₃, v₄}) = ENNReal.ofReal (quadArea v₁ v₂ v₃ v₄)`,
  proved in one shot from Cramer's-rule Radon dependence in `ℝ²`.
* `euc2EquivProd` and `measurePreserving_euc2EquivProd`: measure-preserving linear equivalence
  between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`.
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

open MeasureTheory Set Finset
open scoped Pointwise

/-- Two-dimensional determinant (signed area of the parallelogram spanned by `u` and `v`). -/
def det2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Area of the triangle with vertices `p₁, p₂, p₃` in `ℝ × ℝ`. -/
noncomputable def triArea (p₁ p₂ p₃ : ℝ × ℝ) : ℝ :=
  |det2 (p₂ - p₁) (p₃ - p₁)| / 2

/-- Universal continuous area formula for the convex hull of any four points in `ℝ × ℝ`:
half the sum of the areas of the four sub-triangles. -/
noncomputable def quadArea (v₁ v₂ v₃ v₄ : ℝ × ℝ) : ℝ :=
  (triArea v₁ v₂ v₃ + triArea v₁ v₂ v₄ + triArea v₁ v₃ v₄ + triArea v₂ v₃ v₄) / 2

lemma triArea_nonneg (p₁ p₂ p₃ : ℝ × ℝ) : 0 ≤ triArea p₁ p₂ p₃ := by
  unfold triArea; positivity

lemma quadArea_nonneg (v₁ v₂ v₃ v₄ : ℝ × ℝ) : 0 ≤ quadArea v₁ v₂ v₃ v₄ := by
  unfold quadArea
  have h1 := triArea_nonneg v₁ v₂ v₃
  have h2 := triArea_nonneg v₁ v₂ v₄
  have h3 := triArea_nonneg v₁ v₃ v₄
  have h4 := triArea_nonneg v₂ v₃ v₄
  linarith

lemma triArea_comm_23 (p₁ p₂ p₃ : ℝ × ℝ) : triArea p₁ p₃ p₂ = triArea p₁ p₂ p₃ := by
  unfold triArea det2
  have : (p₃.1 - p₁.1) * (p₂.2 - p₁.2) - (p₃.2 - p₁.2) * (p₂.1 - p₁.1) =
      -((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1)) := by ring
  simp only [Prod.fst_sub, Prod.snd_sub, this, abs_neg]

lemma triArea_comm_12 (p₁ p₂ p₃ : ℝ × ℝ) : triArea p₂ p₁ p₃ = triArea p₁ p₂ p₃ := by
  unfold triArea det2
  have : (p₁.1 - p₂.1) * (p₃.2 - p₂.2) - (p₁.2 - p₂.2) * (p₃.1 - p₂.1) =
      -((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1)) := by ring
  simp only [Prod.fst_sub, Prod.snd_sub, this, abs_neg]

lemma continuous_quadArea :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      quadArea q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold quadArea triArea det2
  fun_prop

/-! ## Rectangles and Measure-Zero Lines -/

/-- Exact Lebesgue measure of a closed axis-aligned rectangle in `ℝ × ℝ`. -/
theorem volume_rect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) :
    volume (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) = ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]

/-- Every line `{(x, y) | a * x + b * y = c}` with `(a, b) ≠ (0, 0)` has planar Lebesgue measure
zero. -/
theorem volume_line_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rcases hab with ha | hb
  · rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
    have hzero : ∀ y : ℝ, volume {x : ℝ | a * x + b * y = c} = 0 := by
      intro y
      have hset : {x : ℝ | a * x + b * y = c} = {(c - b * y) / a} := by
        ext x
        simp only [Set.mem_ofPred, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [ha]; linarith
        · intro h; rw [h]; field_simp [ha]; ring
      rw [hset, Real.volume_singleton]
    have hEq : (fun y : ℝ => volume {x : ℝ | a * x + b * y = c}) = fun _ => 0 := funext hzero
    change ∫⁻ y : ℝ, volume {x : ℝ | a * x + b * y = c} ∂volume = 0
    rw [hEq]; simp
  · rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
    have hzero : ∀ x : ℝ, volume {y : ℝ | a * x + b * y = c} = 0 := by
      intro x
      have hset : {y : ℝ | a * x + b * y = c} = {(c - a * x) / b} := by
        ext y
        simp only [Set.mem_ofPred, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [hb]; linarith
        · intro h; rw [h]; field_simp [hb]; ring
      rw [hset, Real.volume_singleton]
    have hEq : (fun x : ℝ => volume {y : ℝ | a * x + b * y = c}) = fun _ => 0 := funext hzero
    change ∫⁻ x : ℝ, volume {y : ℝ | a * x + b * y = c} ∂volume = 0
    rw [hEq]; simp

/-- Two sets separated by a line (with the second measurable) have additive planar measure. -/
theorem volume_union_of_sep {A B : Set (ℝ × ℝ)} {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hB : MeasurableSet B)
    (hAle : ∀ p ∈ A, a * p.1 + b * p.2 ≤ c)
    (hBge : ∀ p ∈ B, c ≤ a * p.1 + b * p.2) :
    volume (A ∪ B) = volume A + volume B := by
  have hinter : volume (A ∩ B) = 0 := by
    apply measure_mono_null _ (volume_line_eq_zero hab (c := c))
    intro p ⟨hpA, hpB⟩
    exact le_antisymm (hAle p hpA) (hBge p hpB)
  have h := measure_union_add_inter A hB (μ := volume)
  rw [hinter, add_zero] at h
  exact h

/-- Two sets whose intersection has measure zero have additive volume. -/
theorem volume_union_of_inter_null {A B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (hnull : volume (A ∩ B) = 0) :
    volume (A ∪ B) = volume A + volume B := by
  have h := measure_union_add_inter A hB (μ := volume)
  rw [hnull, add_zero] at h
  exact h

/-! ## Standard Unit Right Triangle and Affine Scaling -/

/-- The standard unit right triangle `{(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}` in `ℝ × ℝ`. -/
def stdTri : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma measurableSet_stdTri : MeasurableSet stdTri := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
    (isClosed_le continuous_const continuous_fst).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
    (isClosed_le continuous_const continuous_snd).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hEq : stdTri = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}) := by
    ext p; rfl
  rw [hEq]
  exact h1.inter (h2.inter h3)

lemma convex_stdTri : Convex ℝ stdTri := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ a * p.1 + b * q.1; nlinarith
  · change 0 ≤ a * p.2 + b * q.2; nlinarith
  · change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ 1; nlinarith

lemma stdTri_eq_convexHull :
    stdTri = convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · intro p ⟨hx, hy, hxy⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))
    by_cases hsum : p.1 + p.2 = 0
    · have hp : p = (0, 0) := Prod.ext (by linarith) (by linarith)
      rw [hp]; exact h00
    · have hpos : 0 < p.1 + p.2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      have hseg : (p.1 / (p.1 + p.2)) • ((1 : ℝ), (0 : ℝ)) +
          (p.2 / (p.1 + p.2)) • ((0 : ℝ), (1 : ℝ)) ∈
          convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
        apply hconv h10 h01 (div_nonneg hx hpos.le) (div_nonneg hy hpos.le)
        rw [← add_div, div_self hpos.ne']
      have hcomb := hconv h00 hseg (by linarith : 0 ≤ 1 - (p.1 + p.2)) hpos.le (by ring)
      convert hcomb using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
        field_simp [hpos.ne']
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add]
        field_simp [hpos.ne']
  · apply convexHull_min _ convex_stdTri
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> simp [stdTri]

/-- The standard unit right triangle has Lebesgue measure `1 / 2`. -/
theorem volume_stdTri : volume stdTri = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_stdTri]
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' stdTri) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' stdTri = Set.Icc 0 (1 - x) := by
        ext y
        simp only [Set.mem_preimage, stdTri, Set.mem_ofPred, Set.mem_Icc]
        constructor
        · rintro ⟨_, hy, hxy⟩; exact ⟨hy, by linarith⟩
        · rintro ⟨hy, hyx⟩; exact ⟨hx.1, hy, by linarith⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' stdTri = ∅ := by
        ext y
        simp only [Set.mem_preimage, stdTri, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - x := fun x hx => by linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  congr 1
  have hsub : ∫ x in (0 : ℝ)..1, (1 - x) = (∫ _x in (0 : ℝ)..1, (1 : ℝ)) - ∫ x in (0 : ℝ)..1, x :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
  rw [hsub, intervalIntegral.integral_const, integral_id]
  norm_num

/-- Linear map on `ℝ × ℝ` sending `(1, 0) ↦ u` and `(0, 1) ↦ v`. -/
def mkLin2 (u v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1 * u.1 + q.2 * v.1, q.1 * u.2 + q.2 * v.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

lemma mkLin2_apply (u v q : ℝ × ℝ) :
    mkLin2 u v q = (q.1 * u.1 + q.2 * v.1, q.1 * u.2 + q.2 * v.2) := rfl

lemma det_mkLin2 (u v : ℝ × ℝ) : LinearMap.det (mkLin2 u v) = det2 u v := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by ext i; fin_cases i <;> simp
        map_add' := fun p q => by ext i; fin_cases i <;> simp
        map_smul' := fun c p => by ext i; fin_cases i <;> simp }
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    apply b.equivFun.injective; ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = (0, 1) := by
    apply b.equivFun.injective; ext i; fin_cases i <;> simp [b]
  have h00 : (LinearMap.toMatrix b b) (mkLin2 u v) 0 0 = u.1 := by
    rw [LinearMap.toMatrix_apply, hb0]; simp [b, mkLin2]
  have h10 : (LinearMap.toMatrix b b) (mkLin2 u v) 1 0 = u.2 := by
    rw [LinearMap.toMatrix_apply, hb0]; simp [b, mkLin2]
  have h01 : (LinearMap.toMatrix b b) (mkLin2 u v) 0 1 = v.1 := by
    rw [LinearMap.toMatrix_apply, hb1]; simp [b, mkLin2]
  have h11 : (LinearMap.toMatrix b b) (mkLin2 u v) 1 1 = v.2 := by
    rw [LinearMap.toMatrix_apply, hb1]; simp [b, mkLin2]
  rw [h00, h10, h01, h11]
  unfold det2; ring

/-- Linear map volume scaling in `ℝ × ℝ`, handling both invertible and singular maps. -/
theorem volume_image_mkLin2 (u v : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    volume (mkLin2 u v '' S) = ENNReal.ofReal |det2 u v| * volume S := by
  by_cases hdet : det2 u v = 0
  · rw [hdet, abs_zero, ENNReal.ofReal_zero, zero_mul]
    by_cases hu : u = (0, 0)
    · by_cases hv : v = (0, 0)
      · apply measure_mono_null _ (volume_line_eq_zero (a := 1) (b := 0) (c := 0) (Or.inl one_ne_zero))
        rintro _ ⟨q, _, rfl⟩
        simp [mkLin2, hu, hv]
      · have hne : v.2 ≠ 0 ∨ -v.1 ≠ 0 := by
          by_contra h
          push Not at h
          exact hv (Prod.ext (neg_eq_zero.mp h.2) h.1)
        apply measure_mono_null _ (volume_line_eq_zero (a := v.2) (b := -v.1) (c := 0) hne)
        rintro _ ⟨q, _, rfl⟩
        change v.2 * (q.1 * u.1 + q.2 * v.1) + -v.1 * (q.1 * u.2 + q.2 * v.2) = 0
        rw [hu]; simp; ring
    · have hne : u.2 ≠ 0 ∨ -u.1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hu (Prod.ext (neg_eq_zero.mp h.2) h.1)
      apply measure_mono_null _ (volume_line_eq_zero (a := u.2) (b := -u.1) (c := 0) hne)
      rintro _ ⟨q, _, rfl⟩
      change u.2 * (q.1 * u.1 + q.2 * v.1) + -u.1 * (q.1 * u.2 + q.2 * v.2) = 0
      unfold det2 at hdet
      linear_combination -q.2 * hdet
  · rw [Measure.volume_eq_prod ℝ ℝ,
      Measure.addHaar_image_linearMap ((volume : Measure ℝ).prod (volume : Measure ℝ))
        (mkLin2 u v) S,
      det_mkLin2]

/-- Affine map volume scaling in `ℝ × ℝ`. -/
theorem volume_image_affine (p₀ u v : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    volume ((fun q => p₀ + mkLin2 u v q) '' S) = ENNReal.ofReal |det2 u v| * volume S := by
  have himg : (fun q => p₀ + mkLin2 u v q) '' S = (fun q => -p₀ + q) ⁻¹' (mkLin2 u v '' S) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, by abel⟩
    · rintro ⟨q, hq, hEq⟩
      exact ⟨q, hq, by calc p₀ + mkLin2 u v q = p₀ + (-p₀ + z) := by rw [hEq]
        _ = z := by abel⟩
  rw [himg, Measure.volume_eq_prod ℝ ℝ,
    measure_preimage_add ((volume : Measure ℝ).prod (volume : Measure ℝ)) (-p₀) (mkLin2 u v '' S),
    ← Measure.volume_eq_prod ℝ ℝ, volume_image_mkLin2 u v S]

/-! ## Exact Triangle and Universal Quadrilateral Area Formulas -/

/-- The convex hull of three points in `ℝ × ℝ` is the affine image of `stdTri`. -/
lemma convexHull_triple_eq_image (p₁ p₂ p₃ : ℝ × ℝ) :
    convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) =
      (fun q => p₁ + mkLin2 (p₂ - p₁) (p₃ - p₁) q) '' stdTri := by
  let f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (mkLin2 (p₂ - p₁) (p₃ - p₁)).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) p₁
  have hf : ∀ q, f q = p₁ + mkLin2 (p₂ - p₁) (p₃ - p₁) q := fun q => by
    simp [f, add_comm]
  have himg : f '' ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) = {p₁, p₂, p₃} := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; rw [hf]; ext <;> simp [mkLin2]
      · right; left; rw [hf]; ext <;> simp [mkLin2]
      · right; right; rw [hf]; ext <;> simp [mkLin2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, 0), Or.inl rfl, by rw [hf]; ext <;> simp [mkLin2]⟩
      · exact ⟨(1, 0), Or.inr (Or.inl rfl), by rw [hf]; ext <;> simp [mkLin2]⟩
      · exact ⟨(0, 1), Or.inr (Or.inr rfl), by rw [hf]; ext <;> simp [mkLin2]⟩
  rw [stdTri_eq_convexHull, ← himg, ← AffineMap.image_convexHull]
  simp_rw [hf]

/-- Every triangle (convex hull of 3 points in `ℝ × ℝ`) is compact and measurable. -/
lemma isCompact_convexHull_triple (p₁ p₂ p₃ : ℝ × ℝ) :
    IsCompact (convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ))) := by
  rw [convexHull_triple_eq_image]
  have hcomp : IsCompact stdTri := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
    · have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
        isClosed_le (continuous_fst.add continuous_snd) continuous_const
      have hEq : stdTri = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}) := by
        ext p; rfl
      rw [hEq]; exact h1.inter (h2.inter h3)
    · intro p ⟨hp1, hp2, hp3⟩
      exact ⟨⟨hp1, by linarith⟩, ⟨hp2, by linarith⟩⟩
  exact hcomp.image (by unfold mkLin2; fun_prop)

lemma measurableSet_convexHull_triple (p₁ p₂ p₃ : ℝ × ℝ) :
    MeasurableSet (convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ))) :=
  (isCompact_convexHull_triple p₁ p₂ p₃).isClosed.measurableSet

/-- Exact Lebesgue measure of any triangle in `ℝ × ℝ`. -/
theorem volume_triangle (p₁ p₂ p₃ : ℝ × ℝ) :
    volume (convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (triArea p₁ p₂ p₃) := by
  rw [convexHull_triple_eq_image, volume_image_affine p₁ (p₂ - p₁) (p₃ - p₁) stdTri,
    volume_stdTri, ← ENNReal.ofReal_mul (abs_nonneg _)]
  unfold triArea
  ring_nf

/-- Explicit membership in the convex hull of three points as a 3-weight convex combination. -/
lemma mem_convexHull_triple_of_weights {p₁ p₂ p₃ z : ℝ × ℝ} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hz : z = w₁ • p₁ + w₂ • p₂ + w₃ • p₃) :
    z ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
  rw [convexHull_triple_eq_image]
  refine ⟨(w₂, w₃), ⟨hw₂, hw₃, by linarith⟩, ?_⟩
  rw [hz]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mkLin2_apply, Prod.fst_sub]
    linear_combination -p₁.1 * hsum
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mkLin2_apply, Prod.snd_sub]
    linear_combination -p₁.2 * hsum

/-- Explicit membership characterization for the convex hull of four points in `ℝ × ℝ`. -/
lemma mem_convexHull_quad_iff (v₁ v₂ v₃ v₄ z : ℝ × ℝ) :
    z ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ↔
      ∃ w₁ w₂ w₃ w₄ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ ∧
        w₁ + w₂ + w₃ + w₄ = 1 ∧
        z = w₁ • v₁ + w₂ • v₂ + w₃ • v₃ + w₄ • v₄ := by
  constructor
  · intro hz
    have hsub : convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ⊆
        {p | ∃ w₁ w₂ w₃ w₄ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ ∧
          w₁ + w₂ + w₃ + w₄ = 1 ∧ p = w₁ • v₁ + w₂ • v₂ + w₃ • v₃ + w₄ • v₄} := by
      apply convexHull_min
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro p ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, has, rfl⟩
               q ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hbs, rfl⟩
               t s ht hs hts
        refine ⟨t * a₁ + s * b₁, t * a₂ + s * b₂, t * a₃ + s * b₃, t * a₄ + s * b₄,
          by positivity, by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> simp <;> ring
    exact hsub hz
  · rintro ⟨w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hsum, rfl⟩
    have hconv := convex_convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))
    have h1 : v₁ ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h2 : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h3 : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h4 : v₄ ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : w₁ + w₂ = 0
    · have hw10 : w₁ = 0 := by linarith
      have hw20 : w₂ = 0 := by linarith
      have h34 : w₃ + w₄ = 1 := by linarith
      simpa [hw10, hw20] using hconv h3 h4 hw₃ hw₄ h34
    · have h12pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have p12 : (w₁ / (w₁ + w₂)) • v₁ + (w₂ / (w₁ + w₂)) • v₂ ∈
          convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := by
        apply hconv h1 h2 (div_nonneg hw₁ h12pos.le) (div_nonneg hw₂ h12pos.le)
        rw [← add_div, div_self h12pos.ne']
      by_cases h34 : w₃ + w₄ = 0
      · have hw30 : w₃ = 0 := by linarith
        have hw40 : w₄ = 0 := by linarith
        have h12one : w₁ + w₂ = 1 := by linarith
        simpa [hw30, hw40, h12one] using p12
      · have h34pos : 0 < w₃ + w₄ := lt_of_le_of_ne (by linarith) (Ne.symm h34)
        have p34 : (w₃ / (w₃ + w₄)) • v₃ + (w₄ / (w₃ + w₄)) • v₄ ∈
            convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := by
          apply hconv h3 h4 (div_nonneg hw₃ h34pos.le) (div_nonneg hw₄ h34pos.le)
          rw [← add_div, div_self h34pos.ne']
        have hcomb := hconv p12 p34 h12pos.le h34pos.le (by linarith)
        convert hcomb using 1
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [h12pos.ne', h34pos.ne']; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [h12pos.ne', h34pos.ne']; ring

lemma quadArea_perm_12 (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    quadArea v₂ v₁ v₃ v₄ = quadArea v₁ v₂ v₃ v₄ := by
  unfold quadArea
  rw [triArea_comm_12 v₂ v₁ v₃, triArea_comm_12 v₂ v₁ v₄]
  ring

lemma quadArea_perm_23 (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    quadArea v₁ v₃ v₂ v₄ = quadArea v₁ v₂ v₃ v₄ := by
  unfold quadArea
  rw [triArea_comm_23 v₁ v₃ v₂, triArea_comm_12 v₃ v₂ v₄]
  ring

lemma quadArea_perm_34 (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    quadArea v₁ v₂ v₄ v₃ = quadArea v₁ v₂ v₃ v₄ := by
  unfold quadArea
  rw [triArea_comm_23 v₁ v₄ v₃, triArea_comm_23 v₂ v₄ v₃]
  ring

/-- Helper: when `v₄` lies in `convexHull ℝ {v₁, v₂, v₃}`, the quad volume equals `quadArea`. -/
lemma volume_quad_of_mem_triple {v₁ v₂ v₃ v₄ : ℝ × ℝ}
    (h4 : v₄ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ))) :
    volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (quadArea v₁ v₂ v₃ v₄) := by
  have heq : convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) =
      convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact h4
    · apply convexHull_mono
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> simp
  rw [heq, volume_triangle]
  rw [convexHull_triple_eq_image] at h4
  rcases h4 with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hv4⟩
  set w₁ : ℝ := 1 - w₂ - w₃
  have hw₁ : 0 ≤ w₁ := by linarith
  have hv4_1 : v₄.1 = w₁ * v₁.1 + w₂ * v₂.1 + w₃ * v₃.1 := by
    have := congr_arg Prod.fst hv4
    simp only [Prod.fst_add, mkLin2_apply, Prod.fst_sub] at this
    dsimp [w₁]; linarith
  have hv4_2 : v₄.2 = w₁ * v₁.2 + w₂ * v₂.2 + w₃ * v₃.2 := by
    have := congr_arg Prod.snd hv4
    simp only [Prod.snd_add, mkLin2_apply, Prod.snd_sub] at this
    dsimp [w₁]; linarith
  set D : ℝ := det2 (v₂ - v₁) (v₃ - v₁)
  have hd124 : det2 (v₂ - v₁) (v₄ - v₁) = w₃ * D := by
    unfold D det2; simp only [Prod.fst_sub, Prod.snd_sub, hv4_1, hv4_2]; dsimp [w₁]; ring
  have hd134 : det2 (v₃ - v₁) (v₄ - v₁) = -w₂ * D := by
    unfold D det2; simp only [Prod.fst_sub, Prod.snd_sub, hv4_1, hv4_2]; dsimp [w₁]; ring
  have hd234 : det2 (v₃ - v₂) (v₄ - v₂) = w₁ * D := by
    unfold D det2; simp only [Prod.fst_sub, Prod.snd_sub, hv4_1, hv4_2]; dsimp [w₁]; ring
  congr 1
  unfold quadArea triArea
  rw [hd124, hd134, hd234, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hw₃, abs_of_nonneg hw₂, abs_of_nonneg hw₁]
  dsimp [D, w₁]; ring

/-- Helper: when the Cramer coefficients satisfy `c₁, c₃ > 0` and `c₂, c₄ < 0`, the diagonal
`v₁ v₃` splits `convexHull {v₁, v₂, v₃, v₄}` into two line-separated triangles whose areas sum
to `quadArea`. -/
lemma volume_quad_of_crossing {v₁ v₂ v₃ v₄ : ℝ × ℝ}
    (hc1 : 0 < -(det2 (v₃ - v₂) (v₄ - v₂)))
    (hc2 : det2 (v₃ - v₁) (v₄ - v₁) < 0)
    (hc3 : 0 < det2 (v₄ - v₁) (v₂ - v₁))
    (hc4 : det2 (v₂ - v₁) (v₃ - v₁) < 0) :
    volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (quadArea v₁ v₂ v₃ v₄) := by
  set c₁ := -(det2 (v₃ - v₂) (v₄ - v₂))
  set c₂ := det2 (v₃ - v₁) (v₄ - v₁)
  set c₃ := det2 (v₄ - v₁) (v₂ - v₁)
  set c₄ := det2 (v₂ - v₁) (v₃ - v₁)
  have hcsum : c₁ + c₂ + c₃ + c₄ = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcx : c₁ * v₁.1 + c₂ * v₂.1 + c₃ * v₃.1 + c₄ * v₄.1 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcy : c₁ * v₁.2 + c₂ * v₂.2 + c₃ * v₃.2 + c₄ * v₄.2 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hunion : convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) =
      convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({v₁, v₃, v₄} : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · intro z hz
      rw [mem_convexHull_quad_iff] at hz
      rcases hz with ⟨w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hws, rfl⟩
      have h2pos : 0 < -c₂ := by linarith
      have h4pos : 0 < -c₄ := by linarith
      by_cases hle : w₂ / (-c₂) ≤ w₄ / (-c₄)
      · right
        set lam := w₂ / (-c₂)
        have hlam : 0 ≤ lam := div_nonneg hw₂ h2pos.le
        have hlam_c2 : lam * c₂ = -w₂ := by
          have hc2ne : c₂ ≠ 0 := ne_of_lt hc2
          dsimp [lam]; field_simp [hc2ne]
        have hw4' : 0 ≤ w₄ + lam * c₄ := by
          have : lam * (-c₄) ≤ w₄ := by
            have h1 := mul_le_mul_of_nonneg_right hle h4pos.le
            rwa [div_mul_cancel₀ _ h4pos.ne'] at h1
          linarith
        apply mem_convexHull_triple_of_weights (w₁ := w₁ + lam * c₁) (w₂ := w₃ + lam * c₃)
          (w₃ := w₄ + lam * c₄) (by nlinarith) (by nlinarith) hw4' (by nlinarith)
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -lam * hcx + v₂.1 * hlam_c2
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -lam * hcy + v₂.2 * hlam_c2
      · left
        push Not at hle
        set lam := w₄ / (-c₄)
        have hlam : 0 ≤ lam := div_nonneg hw₄ h4pos.le
        have hlam_c4 : lam * c₄ = -w₄ := by
          have hc4ne : c₄ ≠ 0 := ne_of_lt hc4
          dsimp [lam]; field_simp [hc4ne]
        have hw2' : 0 ≤ w₂ + lam * c₂ := by
          have : lam * (-c₂) ≤ w₂ := by
            have h1 := mul_le_mul_of_nonneg_right hle.le h2pos.le
            rwa [div_mul_cancel₀ _ h2pos.ne'] at h1
          linarith
        apply mem_convexHull_triple_of_weights (w₁ := w₁ + lam * c₁) (w₂ := w₂ + lam * c₂)
          (w₃ := w₃ + lam * c₃) (by nlinarith) hw2' (by nlinarith) (by nlinarith)
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -lam * hcx + v₄.1 * hlam_c4
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -lam * hcy + v₄.2 * hlam_c4
    · apply Set.union_subset
      · apply convexHull_mono; intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        rcases hq with rfl | rfl | rfl <;> simp
      · apply convexHull_mono; intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        rcases hq with rfl | rfl | rfl <;> simp
  set a : ℝ := v₃.2 - v₁.2
  set b : ℝ := -(v₃.1 - v₁.1)
  set c : ℝ := a * v₁.1 + b * v₁.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : c₄ = 0 := by
      dsimp [c₄, det2]
      have h1 : v₃.2 - v₁.2 = 0 := h.1
      have h2 : v₃.1 - v₁.1 = 0 := by linarith [h.2]
      simp only [h1, h2]
      ring
    linarith
  have hsepL : ∀ p ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)), a * p.1 + b * p.2 ≤ c := by
    have hconv : Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ c} := by
      intro p hp q hq s t hs ht hst
      have hp' : a * p.1 + b * p.2 ≤ c := hp
      have hq' : a * q.1 + b * q.2 ≤ c := hq
      change a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) ≤ c
      have h1 : s * (a * p.1 + b * p.2) ≤ s * c := mul_le_mul_of_nonneg_left hp' hs
      have h2 : t * (a * q.1 + b * q.2) ≤ t * c := mul_le_mul_of_nonneg_left hq' ht
      have h3 : a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) =
          s * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) := by ring
      have h4 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      linarith
    apply convexHull_min _ hconv
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq
    · rw [hq]; change a * v₁.1 + b * v₁.2 ≤ c; exact le_rfl
    · rw [hq]; change a * v₂.1 + b * v₂.2 ≤ c
      have : a * v₂.1 + b * v₂.2 - c = c₄ := by dsimp [a, b, c, c₄, det2]; simp; ring
      linarith
    · rw [hq]; change a * v₃.1 + b * v₃.2 ≤ c
      have : a * v₃.1 + b * v₃.2 - c = 0 := by dsimp [a, b, c]; ring
      linarith
  have hsepR : ∀ p ∈ convexHull ℝ ({v₁, v₃, v₄} : Set (ℝ × ℝ)), c ≤ a * p.1 + b * p.2 := by
    have hconv : Convex ℝ {p : ℝ × ℝ | c ≤ a * p.1 + b * p.2} := by
      intro p hp q hq s t hs ht hst
      have hp' : c ≤ a * p.1 + b * p.2 := hp
      have hq' : c ≤ a * q.1 + b * q.2 := hq
      change c ≤ a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2)
      have h1 : s * c ≤ s * (a * p.1 + b * p.2) := mul_le_mul_of_nonneg_left hp' hs
      have h2 : t * c ≤ t * (a * q.1 + b * q.2) := mul_le_mul_of_nonneg_left hq' ht
      have h3 : a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) =
          s * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) := by ring
      have h4 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      linarith
    apply convexHull_min _ hconv
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq
    · rw [hq]; change c ≤ a * v₁.1 + b * v₁.2; exact le_rfl
    · rw [hq]; change c ≤ a * v₃.1 + b * v₃.2
      have : a * v₃.1 + b * v₃.2 - c = 0 := by dsimp [a, b, c]; ring
      linarith
    · rw [hq]; change c ≤ a * v₄.1 + b * v₄.2
      have : a * v₄.1 + b * v₄.2 - c = -c₂ := by dsimp [a, b, c, c₂, det2]; simp; ring
      linarith
  rw [hunion, volume_union_of_sep hab (measurableSet_convexHull_triple v₁ v₃ v₄) hsepL hsepR,
    volume_triangle, volume_triangle, ← ENNReal.ofReal_add (triArea_nonneg _ _ _) (triArea_nonneg _ _ _)]
  congr 1
  unfold quadArea triArea
  have ha1 : |det2 (v₃ - v₂) (v₄ - v₂)| = c₁ := by
    have : det2 (v₃ - v₂) (v₄ - v₂) = -c₁ := by dsimp [c₁]; ring
    rw [this, abs_neg, abs_of_pos hc1]
  have ha2 : |det2 (v₃ - v₁) (v₄ - v₁)| = -c₂ := abs_of_neg hc2
  have ha3 : |det2 (v₂ - v₁) (v₄ - v₁)| = c₃ := by
    have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
    rw [this, abs_neg, abs_of_pos hc3]
  have ha4 : |det2 (v₂ - v₁) (v₃ - v₁)| = -c₄ := abs_of_neg hc4
  rw [ha1, ha2, ha3, ha4]
  linarith

/-- Helper: pure real-number sign trichotomy for four reals summing to zero. -/
lemma sign_cases_four {c₁ c₂ c₃ c₄ : ℝ} (hsum : c₁ + c₂ + c₃ + c₄ = 0) :
    (c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0) ∨
    ((0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₄ < 0) ∨ (c₁ ≤ 0 ∧ c₂ ≤ 0 ∧ c₃ ≤ 0 ∧ 0 < c₄)) ∨
    ((0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₄ ∧ c₃ < 0) ∨ (c₁ ≤ 0 ∧ c₂ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₃)) ∨
    ((0 ≤ c₁ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ c₂ < 0) ∨ (c₁ ≤ 0 ∧ c₃ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₂)) ∨
    ((0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ c₁ < 0) ∨ (c₂ ≤ 0 ∧ c₃ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₁)) ∨
    (0 < c₁ ∧ c₂ < 0 ∧ 0 < c₃ ∧ c₄ < 0) ∨
    (c₁ < 0 ∧ 0 < c₂ ∧ c₃ < 0 ∧ 0 < c₄) ∨
    (0 < c₁ ∧ 0 < c₂ ∧ c₃ < 0 ∧ c₄ < 0) ∨
    (c₁ < 0 ∧ c₂ < 0 ∧ 0 < c₃ ∧ 0 < c₄) ∨
    (0 < c₁ ∧ c₂ < 0 ∧ c₃ < 0 ∧ 0 < c₄) ∨
    (c₁ < 0 ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₄ < 0) := by
  by_cases h1p : 0 < c₁
  · by_cases h2p : 0 < c₂
    · by_cases h3p : 0 < c₃
      · right; left; left; exact ⟨h1p.le, h2p.le, h3p.le, by linarith⟩
      · by_cases h4p : 0 < c₄
        · right; right; left; left; exact ⟨h1p.le, h2p.le, h4p.le, by linarith⟩
        · by_cases h3z : c₃ = 0
          · right; left; left; exact ⟨h1p.le, h2p.le, by linarith, by linarith⟩
          · by_cases h4z : c₄ = 0
            · right; right; left; left; exact ⟨h1p.le, h2p.le, by linarith, by linarith⟩
            · right; right; right; right; right; right; right; left
              exact ⟨h1p, h2p, lt_of_le_of_ne (not_lt.mp h3p) h3z, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩
    · by_cases h2z : c₂ = 0
      · by_cases h3p : 0 < c₃
        · right; left; left; exact ⟨h1p.le, by linarith, h3p.le, by linarith⟩
        · by_cases h4p : 0 < c₄
          · right; right; left; left; exact ⟨h1p.le, by linarith, h4p.le, by linarith⟩
          · right; right; right; right; left; right; exact ⟨by linarith, not_lt.mp h3p, not_lt.mp h4p, h1p⟩
      · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
        by_cases h3p : 0 < c₃
        · by_cases h4p : 0 < c₄
          · right; right; right; left; left; exact ⟨h1p.le, h3p.le, h4p.le, h2n⟩
          · by_cases h4z : c₄ = 0
            · right; right; right; left; left; exact ⟨h1p.le, h3p.le, by linarith, h2n⟩
            · right; right; right; right; right; left
              exact ⟨h1p, h2n, h3p, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩
        · by_cases h3z : c₃ = 0
          · by_cases h4p : 0 < c₄
            · right; right; right; left; left; exact ⟨h1p.le, by linarith, h4p.le, h2n⟩
            · right; right; right; right; left; right; exact ⟨h2n.le, by linarith, not_lt.mp h4p, h1p⟩
          · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
            by_cases h4p : 0 < c₄
            · right; right; right; right; right; right; right; right; right; left
              exact ⟨h1p, h2n, h3n, h4p⟩
            · right; right; right; right; left; right; exact ⟨h2n.le, h3n.le, not_lt.mp h4p, h1p⟩
  · by_cases h1z : c₁ = 0
    · by_cases h2p : 0 < c₂
      · by_cases h3p : 0 < c₃
        · right; left; left; exact ⟨by linarith, h2p.le, h3p.le, by linarith⟩
        · by_cases h4p : 0 < c₄
          · right; right; left; left; exact ⟨by linarith, h2p.le, h4p.le, by linarith⟩
          · right; right; right; left; right; exact ⟨by linarith, not_lt.mp h3p, not_lt.mp h4p, h2p⟩
      · by_cases h2z : c₂ = 0
        · by_cases h3p : 0 < c₃
          · right; left; left; exact ⟨by linarith, by linarith, h3p.le, by linarith⟩
          · by_cases h3z : c₃ = 0
            · left; exact ⟨h1z, h2z, h3z, by linarith⟩
            · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
              right; left; right; exact ⟨by linarith, by linarith, h3n.le, by linarith⟩
        · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
          by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · right; right; right; left; left; exact ⟨by linarith, h3p.le, h4p.le, h2n⟩
            · right; right; left; right; exact ⟨by linarith, h2n.le, not_lt.mp h4p, h3p⟩
          · right; left; right; exact ⟨by linarith, h2n.le, not_lt.mp h3p, by linarith⟩
    · have h1n : c₁ < 0 := lt_of_le_of_ne (not_lt.mp h1p) h1z
      by_cases h2p : 0 < c₂
      · by_cases h3p : 0 < c₃
        · by_cases h4p : 0 < c₄
          · right; right; right; right; left; left; exact ⟨h2p.le, h3p.le, h4p.le, h1n⟩
          · by_cases h4z : c₄ = 0
            · right; right; right; right; left; left; exact ⟨h2p.le, h3p.le, by linarith, h1n⟩
            · right; right; right; right; right; right; right; right; right; right
              exact ⟨h1n, h2p, h3p, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩
        · by_cases h3z : c₃ = 0
          · by_cases h4p : 0 < c₄
            · right; right; right; right; left; left; exact ⟨h2p.le, by linarith, h4p.le, h1n⟩
            · right; right; right; left; right; exact ⟨h1n.le, by linarith, not_lt.mp h4p, h2p⟩
          · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
            by_cases h4p : 0 < c₄
            · right; right; right; right; right; right; left
              exact ⟨h1n, h2p, h3n, h4p⟩
            · right; right; right; left; right; exact ⟨h1n.le, h3n.le, not_lt.mp h4p, h2p⟩
      · by_cases h2z : c₂ = 0
        · by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · right; right; right; right; left; left; exact ⟨by linarith, h3p.le, h4p.le, h1n⟩
            · right; right; left; right; exact ⟨h1n.le, by linarith, not_lt.mp h4p, h3p⟩
          · right; left; right; exact ⟨h1n.le, by linarith, not_lt.mp h3p, by linarith⟩
        · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
          by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · right; right; right; right; right; right; right; right; left
              exact ⟨h1n, h2n, h3p, h4p⟩
            · right; right; left; right; exact ⟨h1n.le, h2n.le, not_lt.mp h4p, h3p⟩
          · right; left; right; exact ⟨h1n.le, h2n.le, not_lt.mp h3p, by linarith⟩

/-- Universal exact Lebesgue measure of the convex hull of any four points in `ℝ × ℝ`. -/
theorem volume_quad_formula (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (quadArea v₁ v₂ v₃ v₄) := by
  set c₁ := -(det2 (v₃ - v₂) (v₄ - v₂))
  set c₂ := det2 (v₃ - v₁) (v₄ - v₁)
  set c₃ := det2 (v₄ - v₁) (v₂ - v₁)
  set c₄ := det2 (v₂ - v₁) (v₃ - v₁)
  have hcsum : c₁ + c₂ + c₃ + c₄ = 0 := by dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcx : c₁ * v₁.1 + c₂ * v₂.1 + c₃ * v₃.1 + c₄ * v₄.1 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcy : c₁ * v₁.2 + c₂ * v₂.2 + c₃ * v₃.2 + c₄ * v₄.2 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hmem_of_dom : ∀ {a₁ a₂ a₃ a₄ : ℝ} {p₁ p₂ p₃ p₄ : ℝ × ℝ},
      a₁ + a₂ + a₃ + a₄ = 0 →
      a₁ * p₁.1 + a₂ * p₂.1 + a₃ * p₃.1 + a₄ * p₄.1 = 0 →
      a₁ * p₁.2 + a₂ * p₂.2 + a₃ * p₃.2 + a₄ * p₄.2 = 0 →
      ((0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₄ < 0) ∨ (a₁ ≤ 0 ∧ a₂ ≤ 0 ∧ a₃ ≤ 0 ∧ 0 < a₄)) →
      p₄ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
    intro a₁ a₂ a₃ a₄ p₁ p₂ p₃ p₄ hs hx hy hsign
    rcases hsign with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hd : 0 < -a₄ := by linarith
      have ha4ne : a₄ ≠ 0 := ne_of_lt h4
      apply mem_convexHull_triple_of_weights (w₁ := a₁ / (-a₄)) (w₂ := a₂ / (-a₄)) (w₃ := a₃ / (-a₄))
        (div_nonneg h1 hd.le) (div_nonneg h2 hd.le) (div_nonneg h3 hd.le)
        (by field_simp [ha4ne]; linarith)
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [ha4ne]; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [ha4ne]; linarith
    · apply mem_convexHull_triple_of_weights (w₁ := (-a₁) / a₄) (w₂ := (-a₂) / a₄) (w₃ := (-a₃) / a₄)
        (div_nonneg (by linarith) h4.le) (div_nonneg (by linarith) h4.le)
        (div_nonneg (by linarith) h4.le) (by field_simp [h4.ne']; linarith)
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [h4.ne']; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [h4.ne']; linarith
  rcases sign_cases_four hcsum with
    ⟨h1, h2, h3, h4⟩ | hd4 | hd3 | hd2 | hd1 |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- All four determinants vanish (collinear)
    have hd1 : det2 (v₃ - v₂) (v₄ - v₂) = 0 := by dsimp [c₁] at h1; linarith
    have hd2 : det2 (v₃ - v₁) (v₄ - v₁) = 0 := h2
    have hd3 : det2 (v₂ - v₁) (v₄ - v₁) = 0 := by
      have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith
    have hd4 : det2 (v₂ - v₁) (v₃ - v₁) = 0 := h4
    have hq0 : quadArea v₁ v₂ v₃ v₄ = 0 := by
      unfold quadArea triArea
      rw [hd4, hd3, hd2, hd1]; simp
    rw [hq0, ENNReal.ofReal_zero]
    by_cases hv12 : v₂ = v₁
    · have hsub : convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) =
          convexHull ℝ ({v₁, v₃, v₄} : Set (ℝ × ℝ)) := by
        rw [hv12]; congr 1; ext q; simp
      rw [hsub, volume_triangle]; unfold triArea; rw [hd2]; simp
    · set a := -(v₂.2 - v₁.2)
      set b := v₂.1 - v₁.1
      set c := a * v₁.1 + b * v₁.2
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h
        apply hv12; ext <;> linarith [h.1, h.2]
      apply measure_mono_null _ (volume_line_eq_zero hab (c := c))
      have hconv : Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 = c} := by
        intro p hp q hq s t _ _ hst
        have hp' : a * p.1 + b * p.2 = c := hp
        have hq' : a * q.1 + b * q.2 = c := hq
        change a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) = c
        linear_combination s * hp' + t * hq' + c * hst
      apply convexHull_min _ hconv
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq | hq
      · rw [hq]; rfl
      · rw [hq]; change a * v₂.1 + b * v₂.2 = c; dsimp [a, b, c]; ring
      · rw [hq]; change a * v₃.1 + b * v₃.2 = c
        have : a * v₃.1 + b * v₃.2 - c = c₄ := by dsimp [a, b, c, c₄, det2]; simp; ring
        linarith
      · rw [hq]; change a * v₄.1 + b * v₄.2 = c
        have : a * v₄.1 + b * v₄.2 - c = -c₃ := by dsimp [a, b, c, c₃, det2]; simp; ring
        linarith
  · exact volume_quad_of_mem_triple (hmem_of_dom hcsum hcx hcy hd4)
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₂, v₄, v₃} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm, ← quadArea_perm_34]
    exact volume_quad_of_mem_triple (hmem_of_dom (by linarith) (by linarith) (by linarith) hd3)
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₃, v₄, v₂} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₃ v₄ v₂ := by
      rw [← quadArea_perm_23, ← quadArea_perm_34]
    rw [hq]
    exact volume_quad_of_mem_triple (hmem_of_dom (by linarith) (by linarith) (by linarith) hd2)
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₂, v₃, v₄, v₁} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₂ v₃ v₄ v₁ := by
      rw [← quadArea_perm_12, ← quadArea_perm_23, ← quadArea_perm_34]
    rw [hq]
    exact volume_quad_of_mem_triple (hmem_of_dom (by linarith) (by linarith) (by linarith) hd1)
  · exact volume_quad_of_crossing h1 h2 h3 h4
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₄, v₃, v₂} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₄ v₃ v₂ := by
      rw [← quadArea_perm_23, ← quadArea_perm_34, ← quadArea_perm_23]
    rw [hq]
    apply volume_quad_of_crossing
    · have : -(det2 (v₃ - v₄) (v₂ - v₄)) = -c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; simp; ring
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₄, v₂, v₃} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₄ v₂ v₃ := by
      rw [← quadArea_perm_34, ← quadArea_perm_23]
    rw [hq]
    apply volume_quad_of_crossing
    · have : -(det2 (v₂ - v₄) (v₃ - v₄)) = c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₃ - v₁) = c₄ := rfl
      linarith
    · have : det2 (v₃ - v₁) (v₄ - v₁) = c₂ := rfl
      linarith
    · have : det2 (v₄ - v₁) (v₂ - v₁) = c₃ := rfl
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₃, v₂, v₄} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm, ← quadArea_perm_23]
    apply volume_quad_of_crossing
    · have : -(det2 (v₂ - v₃) (v₄ - v₃)) = -c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; simp; ring
      linarith
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; simp; ring
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₃, v₄, v₂} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm]
    have hq : quadArea v₁ v₂ v₃ v₄ = quadArea v₁ v₃ v₄ v₂ := by
      rw [← quadArea_perm_23, ← quadArea_perm_34]
    rw [hq]
    apply volume_quad_of_crossing
    · have : -(det2 (v₄ - v₃) (v₂ - v₃)) = c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₂ - v₁) = c₃ := rfl
      linarith
    · have : det2 (v₂ - v₁) (v₃ - v₁) = c₄ := rfl
      linarith
    · have : det2 (v₃ - v₁) (v₄ - v₁) = c₂ := rfl
      linarith
  · have hperm : ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {v₁, v₂, v₄, v₃} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hperm, ← quadArea_perm_34]
    apply volume_quad_of_crossing
    · have : -(det2 (v₄ - v₂) (v₃ - v₂)) = -c₁ := by dsimp [c₁, det2]; simp; ring
      linarith
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; simp; ring
      linarith
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; simp; ring
      linarith
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
      linarith

/-! ## Measure-Preserving Equivalence with `EuclideanSpace ℝ (Fin 2)` -/

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ`. -/
noncomputable def euc2EquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun f => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun c f => by ext <;> simp
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd }

lemma measurePreserving_euc2EquivProd :
    MeasurePreserving euc2EquivProd volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

/-- `euc2EquivProd` preserves Lebesgue measure of arbitrary sets `S ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_image_euc2EquivProd (S : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (euc2EquivProd '' S) = volume S := by
  have hmp := measurePreserving_euc2EquivProd
  let me : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    euc2EquivProd.toHomeomorph.toMeasurableEquiv
  have hmp' : MeasurePreserving me volume volume := hmp
  have hpre : me ⁻¹' (euc2EquivProd '' S) = S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := euc2EquivProd.injective hxy
      rwa [← this]
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [← hmp'.measure_preimage_emb me.measurableEmbedding, hpre]

end KuperbergQuadrilateral
