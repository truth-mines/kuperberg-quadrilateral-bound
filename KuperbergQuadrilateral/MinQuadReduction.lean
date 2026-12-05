module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Basic
public import KuperbergQuadrilateral.PlanarArea
public import KuperbergQuadrilateral.ChallengeDefs

/-!
# Minimum-Area Circumscribed Quadrilateral Reduction, Edge-Midpoint Theorem, and Cross Lemma

For any planar convex body `K ⊆ ℝ × ℝ` (compact, convex, with nonempty interior), this module
proves the complete reduction to the normalized Kuperberg configuration:

Either `K` admits a circumscribed quadrilateral of area at most `volume K`
(`∃ v₁ v₂ v₃ v₄, K ⊆ conv{v₁, v₂, v₃, v₄} ∧ volume (conv{v₁, v₂, v₃, v₄}) ≤ volume K`, which holds
when a minimum-area circumscribed quadrilateral degenerates to a triangle equal to `K` up to a null
set), or there exists an invertible affine image `K'` of `K` and a positive scaling factor
`scale > 0` such that:
1. `volume K' = ENNReal.ofReal scale * volume K`,
2. `[-1, 1] × [-1, 1] ⊆ K'`,
3. **Cross Lemma**: `∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1`,
4. **Minimality**: every circumscribed quadrilateral `conv{u₁, u₂, u₃, u₄} ⊇ K'` has
   `quadArea u₁ u₂ u₃ u₄ ≥ 8`, and there exists one of exact area `8` (hence `K` admits a
   circumscribed quadrilateral of area `8 / scale`).
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

open MeasureTheory Set
open scoped Pointwise

/-- A planar convex body in `ℝ × ℝ`: convex, compact, with nonempty interior. -/
def IsPlanarConvexBody (K : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Invertible affine map `q ↦ p₀ + mkLin2 u v q` with `det2 u v ≠ 0`. -/
structure Aff2 where
  p₀ : ℝ × ℝ
  u : ℝ × ℝ
  v : ℝ × ℝ
  hdet : det2 u v ≠ 0

def Aff2.apply (T : Aff2) (q : ℝ × ℝ) : ℝ × ℝ :=
  T.p₀ + mkLin2 T.u T.v q

/-- Explicit inverse of an invertible planar affine map `Aff2`. -/
noncomputable def Aff2.inv (T : Aff2) : Aff2 where
  u := (T.v.2 / det2 T.u T.v, -T.u.2 / det2 T.u T.v)
  v := (-T.v.1 / det2 T.u T.v, T.u.1 / det2 T.u T.v)
  p₀ := -(mkLin2 (T.v.2 / det2 T.u T.v, -T.u.2 / det2 T.u T.v)
                 (-T.v.1 / det2 T.u T.v, T.u.1 / det2 T.u T.v) T.p₀)
  hdet := by
    have hd : det2 T.u T.v ≠ 0 := T.hdet
    have hEq : det2 (T.v.2 / det2 T.u T.v, -T.u.2 / det2 T.u T.v)
        (-T.v.1 / det2 T.u T.v, T.u.1 / det2 T.u T.v) = (det2 T.u T.v)⁻¹ := by
      unfold det2 at hd ⊢
      field_simp [hd]
    rw [hEq]
    exact inv_ne_zero hd

lemma Aff2.inv_apply_apply (T : Aff2) (q : ℝ × ℝ) : T.inv.apply (T.apply q) = q := by
  have hd : det2 T.u T.v ≠ 0 := T.hdet
  have hD : det2 T.u T.v = T.u.1 * T.v.2 - T.u.2 * T.v.1 := rfl
  unfold Aff2.apply Aff2.inv mkLin2
  ext <;>
    (simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
     apply mul_right_cancel₀ hd
     simp only [add_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hd]
     rw [hD]; ring)

lemma Aff2.apply_inv_apply (T : Aff2) (q : ℝ × ℝ) : T.apply (T.inv.apply q) = q := by
  have hd : det2 T.u T.v ≠ 0 := T.hdet
  have hr : (det2 T.u T.v)⁻¹ * (T.u.1 * T.v.2 - T.u.2 * T.v.1) = 1 := inv_mul_cancel₀ hd
  unfold Aff2.apply Aff2.inv mkLin2
  ext
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      div_eq_mul_inv]
    linear_combination (q.1 - T.p₀.1) * hr
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      div_eq_mul_inv]
    linear_combination (q.2 - T.p₀.2) * hr

lemma Aff2.continuous (T : Aff2) : Continuous T.apply := by
  unfold Aff2.apply mkLin2; fun_prop

noncomputable def Aff2.toHomeomorph (T : Aff2) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := T.apply
  invFun := T.inv.apply
  left_inv := T.inv_apply_apply
  right_inv := T.apply_inv_apply
  continuous_toFun := T.continuous
  continuous_invFun := T.inv.continuous

def Aff2.toAffineMap (T : Aff2) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (mkLin2 T.u T.v).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) T.p₀

lemma Aff2.toAffineMap_apply (T : Aff2) (q : ℝ × ℝ) : T.toAffineMap q = T.apply q := by
  simp [Aff2.toAffineMap, Aff2.apply, add_comm]

lemma Aff2.image_convexHull (T : Aff2) (S : Set (ℝ × ℝ)) :
    T.apply '' convexHull ℝ S = convexHull ℝ (T.apply '' S) := by
  have h := AffineMap.image_convexHull T.toAffineMap S
  simpa [Aff2.toAffineMap_apply] using h

lemma Aff2.volume_image (T : Aff2) (S : Set (ℝ × ℝ)) :
    volume (T.apply '' S) = ENNReal.ofReal |det2 T.u T.v| * volume S :=
  volume_image_affine T.p₀ T.u T.v S

lemma Aff2.quadArea_map (T : Aff2) (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    quadArea (T.apply v₁) (T.apply v₂) (T.apply v₃) (T.apply v₄) =
      |det2 T.u T.v| * quadArea v₁ v₂ v₃ v₄ := by
  have htri : ∀ a b c : ℝ × ℝ,
      triArea (T.apply a) (T.apply b) (T.apply c) = |det2 T.u T.v| * triArea a b c := by
    intro a b c
    unfold triArea Aff2.apply mkLin2 det2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    have hEq :
        ((T.p₀.1 + (b.1 * T.u.1 + b.2 * T.v.1)) - (T.p₀.1 + (a.1 * T.u.1 + a.2 * T.v.1))) *
        ((T.p₀.2 + (c.1 * T.u.2 + c.2 * T.v.2)) - (T.p₀.2 + (a.1 * T.u.2 + a.2 * T.v.2))) -
        ((T.p₀.2 + (b.1 * T.u.2 + b.2 * T.v.2)) - (T.p₀.2 + (a.1 * T.u.2 + a.2 * T.v.2))) *
        ((T.p₀.1 + (c.1 * T.u.1 + c.2 * T.v.1)) - (T.p₀.1 + (a.1 * T.u.1 + a.2 * T.v.1))) =
        (T.u.1 * T.v.2 - T.u.2 * T.v.1) *
        ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    rw [hEq, abs_mul]
    ring
  unfold quadArea
  rw [htri, htri, htri, htri]
  ring

lemma Aff2.body_image (T : Aff2) {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    IsPlanarConvexBody (T.apply '' K) := by
  refine ⟨?_, hK.2.1.image T.continuous, ?_⟩
  · have := hK.1.affine_image T.toAffineMap
    simpa [Aff2.toAffineMap_apply] using this
  · rcases hK.2.2 with ⟨x, hx⟩
    refine ⟨T.apply x, ?_⟩
    have hopen : IsOpen (T.apply '' interior K) :=
      T.toHomeomorph.isOpenMap _ isOpen_interior
    have hsub : T.apply '' interior K ⊆ T.apply '' K :=
      Set.image_mono interior_subset
    exact interior_maximal hsub hopen ⟨x, hx, rfl⟩

/-! ## Inner and Outer Box Bounds and Positive Finite Measure -/

lemma exists_inner_outer_box {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ (p₀ : ℝ × ℝ) (r R : ℝ), 0 < r ∧ 0 < R ∧
      (Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)) ⊆ K ∧
      K ⊆ (Set.Icc (p₀.1 - R) (p₀.1 + R) ×ˢ Set.Icc (p₀.2 - R) (p₀.2 + R)) := by
  rcases hK.2.2 with ⟨p₀, hp₀⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp₀
  rcases hp₀ with ⟨ε, hε, hball⟩
  set r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  have hinner : (Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)) ⊆ K := by
    intro q ⟨hq1, hq2⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist q.1 p₀.1 < ε := by
      have hr_eq : r = ε / 2 := rfl
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq1.1, hq1.2, hr_eq]
    have h2 : dist q.2 p₀.2 < ε := by
      have hr_eq : r = ε / 2 := rfl
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq2.1, hq2.2, hr_eq]
    exact max_lt h1 h2
  rcases hK.2.1.isBounded.subset_closedBall p₀ with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have houter : K ⊆ (Set.Icc (p₀.1 - R) (p₀.1 + R) ×ˢ Set.Icc (p₀.2 - R) (p₀.2 + R)) := by
    intro q hq
    have hd : dist q p₀ ≤ R₀ := by simpa [Metric.mem_closedBall] using hR₀ hq
    rw [Prod.dist_eq, max_le_iff] at hd
    have hRle : R₀ ≤ R := le_max_left _ _
    have h1 : |q.1 - p₀.1| ≤ R := (Real.dist_eq q.1 p₀.1 ▸ hd.1).trans hRle
    have h2 : |q.2 - p₀.2| ≤ R := (Real.dist_eq q.2 p₀.2 ▸ hd.2).trans hRle
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨p₀, r, R, hr, hR, hinner, houter⟩

lemma volume_body_pos {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) : 0 < volume K := by
  rcases exists_inner_outer_box hK with ⟨p₀, r, _, hr, _, hinner, _⟩
  have hvol : ENNReal.ofReal ((2 * r) * (2 * r)) ≤ volume K := by
    calc ENNReal.ofReal ((2 * r) * (2 * r))
        = ENNReal.ofReal (((p₀.1 + r) - (p₀.1 - r)) * ((p₀.2 + r) - (p₀.2 - r))) := by ring_nf
      _ = volume (Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)) :=
          (volume_rect (by linarith)).symm
      _ ≤ volume K := measure_mono hinner
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hvol

/-- A closed axis-aligned rectangle equals the convex hull of its four corners. -/
lemma rect_eq_convexHull_corners {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) =
      convexHull ℝ ({(a₁, a₂), (b₁, a₂), (b₁, b₂), (a₁, b₂)} : Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · intro p ⟨hp1, hp2⟩
    rw [mem_convexHull_quad_iff]
    set s : ℝ := if b₁ = a₁ then 0 else (p.1 - a₁) / (b₁ - a₁)
    set t : ℝ := if b₂ = a₂ then 0 else (p.2 - a₂) / (b₂ - a₂)
    have hs0 : 0 ≤ s := by
      dsimp [s]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hp1.1]) (by linarith [hp1.1, hp1.2])
    have hs1 : s ≤ 1 := by
      dsimp [s]; split_ifs with h
      · norm_num
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne h₁ (Ne.symm h)))]; linarith [hp1.2]
    have ht0 : 0 ≤ t := by
      dsimp [t]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hp2.1]) (by linarith [hp2.1, hp2.2])
    have ht1 : t ≤ 1 := by
      dsimp [t]; split_ifs with h
      · norm_num
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne h₂ (Ne.symm h)))]; linarith [hp2.2]
    have hpx : (1 - s) * a₁ + s * b₁ = p.1 := by
      dsimp [s]; split_ifs with h
      · linarith [hp1.1, hp1.2]
      · have hne : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
    have hpy : (1 - t) * a₂ + t * b₂ = p.2 := by
      dsimp [t]; split_ifs with h
      · linarith [hp2.1, hp2.2]
      · have hne : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
    refine ⟨(1 - s) * (1 - t), s * (1 - t), s * t, (1 - s) * t,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  · apply convexHull_min
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)

/-! ## Existence of a Minimum-Area Circumscribed Quadrilateral -/

abbrev Quad4 := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

def quadSet (q : Quad4) : Set (ℝ × ℝ) :=
  convexHull ℝ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set (ℝ × ℝ))

noncomputable def quadArea4 (q : Quad4) : ℝ :=
  quadArea q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The set of 4-tuples whose convex hull contains a fixed point `x` is closed. -/
lemma isClosed_mem_quadSet (x : ℝ × ℝ) : IsClosed {q : Quad4 | x ∈ quadSet q} := by
  rw [← isSeqClosed_iff_isClosed]
  intro qn q hqn hlim
  have hex : ∀ n, ∃ w : ℝ × ℝ × ℝ × ℝ,
      0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2.1 ∧ 0 ≤ w.2.2.2 ∧
      w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 1 ∧
      x = w.1 • (qn n).1 + w.2.1 • (qn n).2.1 + w.2.2.1 • (qn n).2.2.1 + w.2.2.2 • (qn n).2.2.2 := by
    intro n
    rcases (mem_convexHull_quad_iff _ _ _ _ x).mp (hqn n) with
      ⟨w₁, w₂, w₃, w₄, h1, h2, h3, h4, hs, hx⟩
    exact ⟨(w₁, w₂, w₃, w₄), h1, h2, h3, h4, hs, hx⟩
  choose wn hw1 hw2 hw3 hw4 hws hwx using hex
  let S : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
  have hScomp : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hwnS : ∀ n, wn n ∈ S := fun n =>
    ⟨⟨hw1 n, by linarith [hw2 n, hw3 n, hw4 n, hws n]⟩,
     ⟨hw2 n, by linarith [hw1 n, hw3 n, hw4 n, hws n]⟩,
     ⟨hw3 n, by linarith [hw1 n, hw2 n, hw4 n, hws n]⟩,
     ⟨hw4 n, by linarith [hw1 n, hw2 n, hw3 n, hws n]⟩⟩
  rcases hScomp.tendsto_subseq hwnS with ⟨w, hwS, φ, hφmono, hwlim⟩
  have hqlim : Filter.Tendsto (qn ∘ φ) Filter.atTop (nhds q) := hlim.comp hφmono.tendsto_atTop
  have hw1_t : Filter.Tendsto (fun n => (wn (φ n)).1) Filter.atTop (nhds w.1) :=
    (continuous_fst.tendsto w).comp hwlim
  have hw2_t : Filter.Tendsto (fun n => (wn (φ n)).2.1) Filter.atTop (nhds w.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w).comp hwlim
  have hw3_t : Filter.Tendsto (fun n => (wn (φ n)).2.2.1) Filter.atTop (nhds w.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto w).comp hwlim
  have hw4_t : Filter.Tendsto (fun n => (wn (φ n)).2.2.2) Filter.atTop (nhds w.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto w).comp hwlim
  have hq1_t : Filter.Tendsto (fun n => (qn (φ n)).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hqlim
  have hq2_t : Filter.Tendsto (fun n => (qn (φ n)).2.1) Filter.atTop (nhds q.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto q).comp hqlim
  have hq3_t : Filter.Tendsto (fun n => (qn (φ n)).2.2.1) Filter.atTop (nhds q.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto q).comp hqlim
  have hq4_t : Filter.Tendsto (fun n => (qn (φ n)).2.2.2) Filter.atTop (nhds q.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto q).comp hqlim
  have hsum_lim : w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 1 := by
    have h1 := ((hw1_t.add hw2_t).add hw3_t).add hw4_t
    have h2 : Filter.Tendsto (fun n => (wn (φ n)).1 + (wn (φ n)).2.1 + (wn (φ n)).2.2.1 +
        (wn (φ n)).2.2.2) Filter.atTop (nhds (1 : ℝ)) := by
      simp_rw [hws]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hx_lim : x = w.1 • q.1 + w.2.1 • q.2.1 + w.2.2.1 • q.2.2.1 + w.2.2.2 • q.2.2.2 := by
    have h1 := (((hw1_t.smul hq1_t).add (hw2_t.smul hq2_t)).add (hw3_t.smul hq3_t)).add
      (hw4_t.smul hq4_t)
    have h2 : Filter.Tendsto (fun n => (wn (φ n)).1 • (qn (φ n)).1 +
        (wn (φ n)).2.1 • (qn (φ n)).2.1 + (wn (φ n)).2.2.1 • (qn (φ n)).2.2.1 +
        (wn (φ n)).2.2.2 • (qn (φ n)).2.2.2) Filter.atTop (nhds x) := by
      have : ∀ n, (wn (φ n)).1 • (qn (φ n)).1 + (wn (φ n)).2.1 • (qn (φ n)).2.1 +
          (wn (φ n)).2.2.1 • (qn (φ n)).2.2.1 + (wn (φ n)).2.2.2 • (qn (φ n)).2.2.2 = x :=
        fun n => (hwx (φ n)).symm
      simp_rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1
  exact (mem_convexHull_quad_iff _ _ _ _ x).mpr
    ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, hwS.1.1, hwS.2.1.1, hwS.2.2.1.1, hwS.2.2.2.1, hsum_lim, hx_lim⟩

/-- Every planar convex body admits a minimum-area circumscribed quadrilateral. -/
theorem exists_min_circumscribed_quad {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea v₁ v₂ v₃ v₄ ≤ quadArea u₁ u₂ u₃ u₄ := by
  rcases exists_inner_outer_box hK with ⟨p₀, r, R, hr, hR, hinner, houter⟩
  let qBox : Quad4 :=
    ((p₀.1 - R, p₀.2 - R), (p₀.1 + R, p₀.2 - R), (p₀.1 + R, p₀.2 + R), (p₀.1 - R, p₀.2 + R))
  have hqBox_sub : K ⊆ quadSet qBox := by
    rw [quadSet, ← rect_eq_convexHull_corners (by linarith) (by linarith)]
    exact houter
  have hqBox_area : quadArea4 qBox = 4 * R ^ 2 := by
    have hvol : volume (quadSet qBox) = ENNReal.ofReal (4 * R ^ 2) := by
      rw [quadSet, ← rect_eq_convexHull_corners (by linarith) (by linarith),
        volume_rect (by linarith)]
      congr 1; ring
    rw [quadSet, volume_quad_formula] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _) (by positivity)).mp hvol
  set M : ℝ := max R (4 * R ^ 2 / r)
  have hMR : R ≤ M := le_max_left _ _
  have hMarea : 4 * R ^ 2 / r ≤ M := le_max_right _ _
  let boxM : Set (ℝ × ℝ) := Set.Icc (p₀.1 - M) (p₀.1 + M) ×ˢ Set.Icc (p₀.2 - M) (p₀.2 + M)
  let boxM4 : Set Quad4 := boxM ×ˢ (boxM ×ˢ (boxM ×ˢ boxM))
  have hboxM_comp : IsCompact boxM := isCompact_Icc.prod isCompact_Icc
  have hboxM4_comp : IsCompact boxM4 :=
    hboxM_comp.prod (hboxM_comp.prod (hboxM_comp.prod hboxM_comp))
  let F : Set Quad4 := {q : Quad4 | K ⊆ quadSet q}
  have hF_closed : IsClosed F := by
    have hEq : F = ⋂ x ∈ K, {q : Quad4 | x ∈ quadSet q} := by
      ext q; simp [F, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => isClosed_mem_quadSet x
  have hFM_comp : IsCompact (boxM4 ∩ F) := hboxM4_comp.inter_right hF_closed
  have hqBox_mem : qBox ∈ boxM4 ∩ F := by
    refine ⟨?_, hqBox_sub⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  rcases hFM_comp.exists_isMinOn ⟨qBox, hqBox_mem⟩ continuous_quadArea.continuousOn with
    ⟨qMin, hqMin_mem, hqMin_le⟩
  refine ⟨qMin.1, qMin.2.1, qMin.2.2.1, qMin.2.2.2, hqMin_mem.2, ?_⟩
  intro u₁ u₂ u₃ u₄ hu
  let qu : Quad4 := (u₁, u₂, u₃, u₄)
  by_cases hle : quadArea4 qu ≤ 4 * R ^ 2
  · -- Prove every vertex of qu lies in boxM via axis-aligned segments through p₀
    have hv_in_box : ∀ v : ℝ × ℝ, v ∈ quadSet qu → v ∈ boxM := by
      intro v hv
      have hconv := convex_convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))
      have hsub_tri : ∀ a b : ℝ × ℝ, a ∈ K → b ∈ K →
          triArea a b v ≤ quadArea4 qu := by
        intro a b ha hb
        have htri_sub : convexHull ℝ ({a, b, v} : Set (ℝ × ℝ)) ⊆ quadSet qu := by
          apply convexHull_min _ hconv
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hu ha
          · exact hu hb
          · exact hv
        have hvm : volume (convexHull ℝ ({a, b, v} : Set (ℝ × ℝ))) ≤ volume (quadSet qu) :=
          measure_mono htri_sub
        rw [volume_triangle, quadSet, volume_quad_formula] at hvm
        exact (ENNReal.ofReal_le_ofReal_iff (quadArea_nonneg _ _ _ _)).mp hvm
      have hpS : (p₀.1, p₀.2 - r) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpN : (p₀.1, p₀.2 + r) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpW : (p₀.1 - r, p₀.2) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpE : (p₀.1 + r, p₀.2) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hx_tri := hsub_tri (p₀.1, p₀.2 - r) (p₀.1, p₀.2 + r) hpS hpN
      have hy_tri := hsub_tri (p₀.1 - r, p₀.2) (p₀.1 + r, p₀.2) hpW hpE
      have hx_eq : triArea (p₀.1, p₀.2 - r) (p₀.1, p₀.2 + r) v = r * |v.1 - p₀.1| := by
        unfold triArea det2
        have : ((p₀.1 - p₀.1) * (v.2 - (p₀.2 - r)) - ((p₀.2 + r) - (p₀.2 - r)) * (v.1 - p₀.1)) =
            -(2 * r * (v.1 - p₀.1)) := by ring
        simp only [Prod.fst_sub, Prod.snd_sub, this, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        ring
      have hy_eq : triArea (p₀.1 - r, p₀.2) (p₀.1 + r, p₀.2) v = r * |v.2 - p₀.2| := by
        unfold triArea det2
        have : (((p₀.1 + r) - (p₀.1 - r)) * (v.2 - p₀.2) - (p₀.2 - p₀.2) * (v.1 - (p₀.1 - r))) =
            2 * r * (v.2 - p₀.2) := by ring
        simp only [Prod.fst_sub, Prod.snd_sub, this, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        ring
      have hxM : |v.1 - p₀.1| ≤ M := by
        have h1 : |v.1 - p₀.1| ≤ 4 * R ^ 2 / r := by
          rw [le_div_iff₀ hr]; linarith [hx_tri, hx_eq, hle]
        exact h1.trans hMarea
      have hyM : |v.2 - p₀.2| ≤ M := by
        have h1 : |v.2 - p₀.2| ≤ 4 * R ^ 2 / r := by
          rw [le_div_iff₀ hr]; linarith [hy_tri, hy_eq, hle]
        exact h1.trans hMarea
      rw [abs_le] at hxM hyM
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hqu_mem : qu ∈ boxM4 ∩ F := by
      refine ⟨⟨hv_in_box u₁ (subset_convexHull ℝ _ (by simp [qu])),
               hv_in_box u₂ (subset_convexHull ℝ _ (by simp [qu])),
               hv_in_box u₃ (subset_convexHull ℝ _ (by simp [qu])),
               hv_in_box u₄ (subset_convexHull ℝ _ (by simp [qu]))⟩, hu⟩
    have hmin_step : quadArea4 qMin ≤ quadArea4 qu := hqMin_le hqu_mem
    simpa [qu, quadArea4] using hmin_step
  · push Not at hle
    have h1 : quadArea4 qMin ≤ quadArea4 qBox := hqMin_le hqBox_mem
    dsimp only [quadArea4, qu] at h1 hle hqBox_area
    linarith

/-! ## Triangle Dichotomy, Edge-Midpoint Theorem, Varignon Normalization, and Cross Lemma -/

/-- Cutting off a corner of a minimal circumscribed triangle produces a strictly smaller 4-gon. -/
lemma cut_corner_of_min_tri {K : Set (ℝ × ℝ)}
    {v₁ v₂ v₃ : ℝ × ℝ} {f : StrongDual ℝ (ℝ × ℝ)} {c : ℝ}
    (hsub : K ⊆ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)))
    (hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      triArea v₁ v₂ v₃ ≤ quadArea u₁ u₂ u₃ u₄)
    (htri_pos : 0 < triArea v₁ v₂ v₃)
    (hfK : ∀ x ∈ K, f x < c) (hfv1 : c < f v₁) (hf2 : f v₂ < c) (hf3 : f v₃ < c) : False := by
  -- Both f v₂ < c and f v₃ < c: cut off corner v₁ to obtain a strictly smaller 4-gon!
  set lam : ℝ := (f v₁ - c) / (f v₁ - f v₂)
  set mu : ℝ := (f v₁ - c) / (f v₁ - f v₃)
  have hf12 : 0 < f v₁ - f v₂ := by linarith
  have hf13 : 0 < f v₁ - f v₃ := by linarith
  have hlam_pos : 0 < lam := div_pos (by linarith) hf12
  have hlam_lt : lam < 1 := (div_lt_one hf12).mpr (by linarith)
  have hmu_pos : 0 < mu := div_pos (by linarith) hf13
  have hmu_lt : mu < 1 := (div_lt_one hf13).mpr (by linarith)
  set u₂ : ℝ × ℝ := (1 - lam) • v₁ + lam • v₂
  set u₃ : ℝ × ℝ := (1 - mu) • v₁ + mu • v₃
  have hsub_q : K ⊆ convexHull ℝ ({u₂, v₂, v₃, u₃} : Set (ℝ × ℝ)) := by
    intro x hx
    have hx' := hsub hx
    rw [convexHull_triple_eq_image] at hx'
    rcases hx' with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hxeq⟩
    set w₁ : ℝ := 1 - w₂ - w₃
    have hw₁ : 0 ≤ w₁ := by linarith
    have hxcomb : x = w₁ • v₁ + w₂ • v₂ + w₃ • v₃ := by
      rw [← hxeq]; ext <;> simp [mkLin2, w₁] <;> ring
    have hfx : w₁ * f v₁ + w₂ * f v₂ + w₃ * f v₃ < c := by
      have hfx' := hfK x hx
      rw [hxcomb, map_add, map_add, map_smul, map_smul, map_smul] at hfx'
      simpa [smul_eq_mul] using hfx'
    have h1l : 0 < 1 - lam := by linarith
    have h1m : 0 < 1 - mu := by linarith
    have hc2 : 0 < c - f v₂ := by linarith
    have hc3 : 0 < c - f v₃ := by linarith
    have hSpos : 0 < w₂ * (c - f v₂) + w₃ * (c - f v₃) := by
      have : w₁ * (f v₁ - c) < w₂ * (c - f v₂) + w₃ * (c - f v₃) := by
        nlinarith [hfx]
      nlinarith [hw₁, hfv1]
    set S := w₂ * (c - f v₂) + w₃ * (c - f v₃)
    set a : ℝ := w₁ * (w₂ * (c - f v₂)) / S
    set b : ℝ := w₁ * (w₃ * (c - f v₃)) / S
    have hab : a + b = w₁ := by
      dsimp [a, b]
      field_simp [hSpos.ne']
      dsimp [S]
    have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg hw₁ (mul_nonneg hw₂ hc2.le)) hSpos.le
    have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg hw₁ (mul_nonneg hw₃ hc3.le)) hSpos.le
    have h1l_eq : 1 - lam = (c - f v₂) / (f v₁ - f v₂) := by
      dsimp [lam]; field_simp [hf12.ne']; ring
    have h1m_eq : 1 - mu = (c - f v₃) / (f v₁ - f v₃) := by
      dsimp [mu]; field_simp [hf13.ne']; ring
    have hlam_ratio : lam / (1 - lam) = (f v₁ - c) / (c - f v₂) := by
      rw [h1l_eq]; dsimp [lam]; field_simp [hf12.ne', hc2.ne']
    have hmu_ratio : mu / (1 - mu) = (f v₁ - c) / (c - f v₃) := by
      rw [h1m_eq]; dsimp [mu]; field_simp [hf13.ne', hc3.ne']
    have hwa : a * (lam / (1 - lam)) ≤ w₂ := by
      rw [hlam_ratio]
      have h1 : a * ((f v₁ - c) / (c - f v₂)) = w₂ * (w₁ * (f v₁ - c) / S) := by
        dsimp [a]; field_simp [hSpos.ne', hc2.ne']
      rw [h1]
      have hfrac : w₁ * (f v₁ - c) / S ≤ 1 := by
        rw [div_le_one hSpos]; dsimp [S]; nlinarith [hfx]
      nlinarith
    have hwb : b * (mu / (1 - mu)) ≤ w₃ := by
      rw [hmu_ratio]
      have h1 : b * ((f v₁ - c) / (c - f v₃)) = w₃ * (w₁ * (f v₁ - c) / S) := by
        dsimp [b]; field_simp [hSpos.ne', hc3.ne']
      rw [h1]
      have hfrac : w₁ * (f v₁ - c) / S ≤ 1 := by
        rw [div_le_one hSpos]; dsimp [S]; nlinarith [hfx]
      nlinarith
    rw [mem_convexHull_quad_iff]
    refine ⟨a / (1 - lam), w₂ - a * (lam / (1 - lam)), w₃ - b * (mu / (1 - mu)), b / (1 - mu),
      div_nonneg ha_nn h1l.le, by linarith, by linarith, div_nonneg hb_nn h1m.le, ?_, ?_⟩
    · have : a / (1 - lam) - a * (lam / (1 - lam)) = a := by field_simp [h1l.ne']
      have : b / (1 - mu) - b * (mu / (1 - mu)) = b := by field_simp [h1m.ne']
      linarith
    · rw [hxcomb]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, u₂, u₃]
        have h1 : a / (1 - lam) * ((1 - lam) * v₁.1 + lam * v₂.1) - a * (lam / (1 - lam)) * v₂.1 =
            a * v₁.1 := by field_simp [h1l.ne']; ring
        have h2 : b / (1 - mu) * ((1 - mu) * v₁.1 + mu * v₃.1) - b * (mu / (1 - mu)) * v₃.1 =
            b * v₁.1 := by field_simp [h1m.ne']; ring
        have h3 : (a + b) * v₁.1 = w₁ * v₁.1 := by rw [hab]
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, u₂, u₃]
        have h1 : a / (1 - lam) * ((1 - lam) * v₁.2 + lam * v₂.2) - a * (lam / (1 - lam)) * v₂.2 =
            a * v₁.2 := by field_simp [h1l.ne']; ring
        have h2 : b / (1 - mu) * ((1 - mu) * v₁.2 + mu * v₃.2) - b * (mu / (1 - mu)) * v₃.2 =
            b * v₁.2 := by field_simp [h1m.ne']; ring
        have h3 : (a + b) * v₁.2 = w₁ * v₁.2 := by rw [hab]
        linarith
  -- Compute quadArea u₂ v₂ v₃ u₃ = (1 - lam * mu) * triArea v₁ v₂ v₃ < triArea v₁ v₂ v₃
  have hq_area : quadArea u₂ v₂ v₃ u₃ = (1 - lam * mu) * triArea v₁ v₂ v₃ := by
    set D := det2 (v₂ - v₁) (v₃ - v₁)
    have hd1 : det2 (v₂ - u₂) (v₃ - u₂) = (1 - lam) * D := by
      unfold D det2
      simp only [u₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd2 : det2 (v₂ - u₂) (u₃ - u₂) = (1 - lam) * mu * D := by
      unfold D det2
      simp only [u₂, u₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd3 : det2 (v₃ - u₂) (u₃ - u₂) = (1 - mu) * lam * D := by
      unfold D det2
      simp only [u₂, u₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd4 : det2 (v₃ - v₂) (u₃ - v₂) = (1 - mu) * D := by
      unfold D det2
      simp only [u₃, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h1l_pos : 0 < 1 - lam := by linarith [hlam_lt]
    have h1m_pos : 0 < 1 - mu := by linarith [hmu_lt]
    unfold quadArea triArea
    rw [hd1, hd2, hd3, hd4]
    simp only [abs_mul, abs_of_pos h1l_pos, abs_of_pos h1m_pos,
      abs_of_pos hlam_pos, abs_of_pos hmu_pos]
    dsimp [D]; ring
  have hlt : quadArea u₂ v₂ v₃ u₃ < triArea v₁ v₂ v₃ := by
    rw [hq_area]
    have hpos : 0 < lam * mu := mul_pos hlam_pos hmu_pos
    exact mul_lt_of_lt_one_left htri_pos (by linarith only [hpos])
  exact not_le_of_gt hlt (hmin u₂ v₂ v₃ u₃ hsub_q)


lemma vertex_mem_of_min_tri {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K)
    {v₁ v₂ v₃ : ℝ × ℝ}
    (hsub : K ⊆ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)))
    (hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      triArea v₁ v₂ v₃ ≤ quadArea u₁ u₂ u₃ u₄) :
    v₁ ∈ K := by
  by_contra hv1
  have htri_pos : 0 < triArea v₁ v₂ v₃ := by
    have hvol : 0 < volume (convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ))) :=
      lt_of_lt_of_le (volume_body_pos hK) (measure_mono hsub)
    rw [volume_triangle] at hvol
    exact ENNReal.ofReal_pos.mp hvol
  -- Separate v₁ from the compact convex set K
  rcases geometric_hahn_banach_closed_point hK.1 hK.2.1.isClosed hv1 with ⟨f, c, hfK, hfv1⟩
  have hne : K.Nonempty := hK.2.2.mono interior_subset
  rcases hne with ⟨x₀, hx₀⟩
  -- At least one of v₂, v₃ must satisfy f < c
  have hnotboth : ¬(c ≤ f v₂ ∧ c ≤ f v₃) := by
    rintro ⟨hf2, hf3⟩
    have hx₀' := hsub hx₀
    rw [convexHull_triple_eq_image] at hx₀'
    rcases hx₀' with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hx₀eq⟩
    have hlin : f x₀ = (1 - w₂ - w₃) * f v₁ + w₂ * f v₂ + w₃ * f v₃ := by
      have hxcomb : x₀ = (1 - w₂ - w₃) • v₁ + w₂ • v₂ + w₃ • v₃ := by
        rw [← hx₀eq]; ext <;> simp [mkLin2] <;> ring
      rw [hxcomb, map_add, map_add, map_smul, map_smul, map_smul]
      simp [smul_eq_mul]
    have hge : c ≤ f x₀ := by nlinarith [hfv1, hf2, hf3]
    linarith [hfK x₀ hx₀]
  -- Helper: cut off two vertices (f v₁ > c, f v₂ ≥ c, f v₃ < c) -> smaller triangle!
  have hcut_two : ∀ {a b d : ℝ × ℝ},
      K ⊆ convexHull ℝ ({a, b, d} : Set (ℝ × ℝ)) →
      triArea a b d = triArea v₁ v₂ v₃ →
      c < f a → c ≤ f b → f d < c → False := by
    intro a b d hsub' harea' hfa hfb hfd
    set lam1 : ℝ := (f a - c) / (f a - f d)
    set lam2 : ℝ := (f b - c) / (f b - f d)
    have hfad : 0 < f a - f d := by linarith
    have hfbd : 0 < f b - f d := by linarith
    have hlam1_pos : 0 < lam1 := div_pos (by linarith) hfad
    have hlam1_lt : lam1 < 1 := (div_lt_one hfad).mpr (by linarith)
    have hlam2_nn : 0 ≤ lam2 := div_nonneg (by linarith) hfbd.le
    have hlam2_lt : lam2 < 1 := (div_lt_one hfbd).mpr (by linarith)
    set u₁ : ℝ × ℝ := (1 - lam1) • a + lam1 • d
    set u₂ : ℝ × ℝ := (1 - lam2) • b + lam2 • d
    have hsub_u : K ⊆ convexHull ℝ ({u₁, u₂, d, d} : Set (ℝ × ℝ)) := by
      intro x hx
      have hx' := hsub' hx
      rw [convexHull_triple_eq_image] at hx'
      rcases hx' with ⟨⟨w₂, w₃⟩, ⟨hw₂, hw₃, h23⟩, hxeq⟩
      set w₁ : ℝ := 1 - w₂ - w₃
      have hw₁ : 0 ≤ w₁ := by linarith
      have hxcomb : x = w₁ • a + w₂ • b + w₃ • d := by
        rw [← hxeq]; ext <;> simp [mkLin2, w₁] <;> ring
      have hfx : w₁ * f a + w₂ * f b + w₃ * f d < c := by
        have hfx' := hfK x hx
        rw [hxcomb, map_add, map_add, map_smul, map_smul, map_smul] at hfx'
        simpa [smul_eq_mul] using hfx'
      have h1l1 : 0 < 1 - lam1 := by linarith
      have h1l2 : 0 < 1 - lam2 := by linarith
      set α₁ : ℝ := w₁ / (1 - lam1)
      set α₂ : ℝ := w₂ / (1 - lam2)
      set α₃ : ℝ := 1 - α₁ - α₂
      have hα₁ : 0 ≤ α₁ := div_nonneg hw₁ h1l1.le
      have hα₂ : 0 ≤ α₂ := div_nonneg hw₂ h1l2.le
      have h1l1_eq : 1 - lam1 = (c - f d) / (f a - f d) := by
        dsimp [lam1]; field_simp [hfad.ne']; ring
      have h1l2_eq : 1 - lam2 = (c - f d) / (f b - f d) := by
        dsimp [lam2]; field_simp [hfbd.ne']; ring
      have hα₃ : 0 ≤ α₃ := by
        have hcfd : 0 < c - f d := by linarith
        have hEq : α₃ = (c - (w₁ * f a + w₂ * f b + w₃ * f d)) / (c - f d) := by
          dsimp [α₃, α₁, α₂]
          rw [h1l1_eq, h1l2_eq]
          field_simp [hcfd.ne', hfad.ne', hfbd.ne']
          dsimp [w₁]; ring
        rw [hEq]
        exact div_nonneg (by linarith) hcfd.le
      rw [mem_convexHull_quad_iff]
      refine ⟨α₁, α₂, α₃, 0, hα₁, hα₂, hα₃, le_rfl, by dsimp [α₃]; ring, ?_⟩
      have hcomb_eq : x = α₁ • u₁ + α₂ • u₂ + α₃ • d := by
        rw [hxcomb]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, u₁, u₂]
          dsimp [α₃, α₁, α₂]; field_simp [h1l1.ne', h1l2.ne']; dsimp [w₁]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, u₁, u₂]
          dsimp [α₃, α₁, α₂]; field_simp [h1l1.ne', h1l2.ne']; dsimp [w₁]; ring
      simpa using hcomb_eq
    have hq_area : quadArea u₁ u₂ d d = (1 - lam1) * (1 - lam2) * triArea a b d := by
      have hvol : volume (convexHull ℝ ({u₁, u₂, d, d} : Set (ℝ × ℝ))) =
          volume (convexHull ℝ ({u₁, u₂, d} : Set (ℝ × ℝ))) := by
        congr 1; ext z; simp
      rw [volume_quad_formula, volume_triangle] at hvol
      have hqa : quadArea u₁ u₂ d d = triArea u₁ u₂ d :=
        (ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _) (triArea_nonneg _ _ _)).mp hvol
      rw [hqa]
      unfold triArea det2
      have hdet_eq : ((u₂.1 - u₁.1) * (d.2 - u₁.2) - (u₂.2 - u₁.2) * (d.1 - u₁.1)) =
          (1 - lam1) * (1 - lam2) * ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) := by
        simp only [u₁, u₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      simp only [Prod.fst_sub, Prod.snd_sub, hdet_eq, abs_mul,
        abs_of_pos (by linarith : 0 < 1 - lam1), abs_of_pos (by linarith : 0 < 1 - lam2)]
      ring
    have hlt : quadArea u₁ u₂ d d < triArea v₁ v₂ v₃ := by
      rw [hq_area, harea']
      have hprod_lt : (1 - lam1) * (1 - lam2) < 1 := by nlinarith
      nlinarith
    linarith [hmin u₁ u₂ d d hsub_u]
  by_cases hf2 : c ≤ f v₂
  · have hf3 : f v₃ < c := by by_contra h; exact hnotboth ⟨hf2, not_lt.mp h⟩
    exact hcut_two hsub rfl hfv1 hf2 hf3
  · push Not at hf2
    by_cases hf3 : c ≤ f v₃
    · have hperm : convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)) =
          convexHull ℝ ({v₁, v₃, v₂} : Set (ℝ × ℝ)) := by
        congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hcut_two (hperm ▸ hsub) (triArea_comm_23 v₁ v₂ v₃) hfv1 hf3 hf2
    · push Not at hf3
      exact cut_corner_of_min_tri hsub hmin htri_pos hfK hfv1 hf2 hf3

/-- A proper CCW convex quadrilateral has all four oriented corner determinants positive. -/
def IsProperCCWQuad (v₁ v₂ v₃ v₄ : ℝ × ℝ) : Prop :=
  0 < det2 (v₂ - v₁) (v₃ - v₁) ∧
  0 < det2 (v₃ - v₂) (v₄ - v₂) ∧
  0 < det2 (v₄ - v₃) (v₁ - v₃) ∧
  0 < det2 (v₁ - v₄) (v₂ - v₄)

/-- Any point of `ℝ × ℝ` satisfying the four CCW inward edge inequalities of a proper CCW
quadrilateral lies in its convex hull. -/
lemma mem_convexHull_of_ccw_halfplanes {v₁ v₂ v₃ v₄ z : ℝ × ℝ}
    (hccw : IsProperCCWQuad v₁ v₂ v₃ v₄)
    (h12 : 0 ≤ det2 (v₂ - v₁) (z - v₁))
    (h23 : 0 ≤ det2 (v₃ - v₂) (z - v₂))
    (h34 : 0 ≤ det2 (v₄ - v₃) (z - v₃))
    (h41 : 0 ≤ det2 (v₁ - v₄) (z - v₄)) :
    z ∈ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) := by
  -- Split along diagonal v₁ v₃
  by_cases hdiag : 0 ≤ det2 (v₃ - v₁) (z - v₁)
  · -- z lies in triangle (v₁, v₃, v₄) (which is CCW since det2(v₃ - v₁, v₄ - v₁) = det2(v₄-v₃, v₁-v₃) > 0)
    have hD : 0 < det2 (v₃ - v₁) (v₄ - v₁) := by
      have : det2 (v₃ - v₁) (v₄ - v₁) = det2 (v₄ - v₃) (v₁ - v₃) := by unfold det2; simp; ring
      linarith [hccw.2.2.1]
    set D := det2 (v₃ - v₁) (v₄ - v₁)
    set w₃ := det2 (z - v₁) (v₄ - v₁) / D
    set w₄ := det2 (v₃ - v₁) (z - v₁) / D
    set w₁ := 1 - w₃ - w₄
    have hw₃ : 0 ≤ w₃ := by
      apply div_nonneg _ hD.le
      have : det2 (z - v₁) (v₄ - v₁) = det2 (v₁ - v₄) (z - v₄) := by unfold det2; simp; ring
      linarith
    have hw₄ : 0 ≤ w₄ := div_nonneg hdiag hD.le
    have hw₁ : 0 ≤ w₁ := by
      have : w₁ = det2 (v₄ - v₃) (z - v₃) / D := by
        apply mul_right_cancel₀ hD.ne'
        dsimp only [w₁, w₃, w₄]
        rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne',
          div_mul_cancel₀ _ hD.ne']
        dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact div_nonneg h34 hD.le
    rw [mem_convexHull_quad_iff]
    refine ⟨w₁, 0, w₃, w₄, hw₁, le_rfl, hw₃, hw₄, by dsimp [w₁]; ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₃, w₄]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₃, w₄]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  · -- z lies in triangle (v₁, v₂, v₃)
    push Not at hdiag
    have hD : 0 < det2 (v₂ - v₁) (v₃ - v₁) := hccw.1
    set D := det2 (v₂ - v₁) (v₃ - v₁)
    set w₂ := det2 (z - v₁) (v₃ - v₁) / D
    set w₃ := det2 (v₂ - v₁) (z - v₁) / D
    set w₁ := 1 - w₂ - w₃
    have hw₂ : 0 ≤ w₂ := by
      apply div_nonneg _ hD.le
      have : det2 (z - v₁) (v₃ - v₁) = -det2 (v₃ - v₁) (z - v₁) := by unfold det2; ring
      linarith
    have hw₃ : 0 ≤ w₃ := div_nonneg h12 hD.le
    have hw₁ : 0 ≤ w₁ := by
      have : w₁ = det2 (v₃ - v₂) (z - v₂) / D := by
        apply mul_right_cancel₀ hD.ne'
        dsimp only [w₁, w₂, w₃]
        rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne',
          div_mul_cancel₀ _ hD.ne']
        dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact div_nonneg h23 hD.le
    rw [mem_convexHull_quad_iff]
    refine ⟨w₁, w₂, w₃, 0, hw₁, hw₂, hw₃, le_rfl, by dsimp [w₁]; ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₂, w₃]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_mul, add_zero]
      apply mul_right_cancel₀ hD.ne'
      dsimp only [w₁, w₂, w₃]
      simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD.ne']
      dsimp only [D]; unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- Exact area of a proper CCW quadrilateral: sum of its two diagonal triangles. -/
lemma quadArea_of_ccw {v₁ v₂ v₃ v₄ : ℝ × ℝ} (hccw : IsProperCCWQuad v₁ v₂ v₃ v₄) :
    quadArea v₁ v₂ v₃ v₄ = (det2 (v₂ - v₁) (v₃ - v₁) + det2 (v₃ - v₁) (v₄ - v₁)) / 2 := by
  have hd123 : 0 < det2 (v₂ - v₁) (v₃ - v₁) := hccw.1
  have hd234 : 0 < det2 (v₃ - v₂) (v₄ - v₂) := hccw.2.1
  have hd134 : 0 < det2 (v₃ - v₁) (v₄ - v₁) := by
    have : det2 (v₃ - v₁) (v₄ - v₁) = det2 (v₄ - v₃) (v₁ - v₃) := by unfold det2; simp; ring
    linarith [hccw.2.2.1]
  have hd124 : 0 < det2 (v₂ - v₁) (v₄ - v₁) := by
    have : det2 (v₂ - v₁) (v₄ - v₁) = det2 (v₁ - v₄) (v₂ - v₄) := by unfold det2; simp; ring
    linarith [hccw.2.2.2]
  have hsum : det2 (v₂ - v₁) (v₃ - v₁) + det2 (v₃ - v₁) (v₄ - v₁) =
      det2 (v₂ - v₁) (v₄ - v₁) + det2 (v₃ - v₂) (v₄ - v₂) := by
    unfold det2; simp; ring
  unfold quadArea triArea
  rw [abs_of_pos hd123, abs_of_pos hd124, abs_of_pos hd134, abs_of_pos hd234]
  linarith

/-- Algebraic area difference when tilting the base `[(0,0), (2,0)]` along `Y = δ (X - p)`. -/
lemma tilt_area_diff {a b p δ y₁ y₂ : ℝ} {q₃ q₄ : ℝ × ℝ}
    (h1da_ne : 1 - δ * a ≠ 0) (h1db_ne : 1 - δ * b ≠ 0)
    (hy1_eq : (1 - δ * a) * y₁ = -(δ * p)) (hy2_eq : (1 - δ * b) * y₂ = δ * (2 - p))
    (hq3x : q₃.1 = 2 + b * q₃.2) (hq4x : q₄.1 = a * q₄.2)
    (hccw_u : IsProperCCWQuad (a * y₁, y₁) (2 + b * y₂, y₂) q₃ q₄)
    (hccw'' : IsProperCCWQuad (0, 0) (2, 0) q₃ q₄) :
    quadArea (a * y₁, y₁) (2 + b * y₂, y₂) q₃ q₄ - quadArea (0, 0) (2, 0) q₃ q₄ =
      (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) := by
  have hne : 2 * ((1 - δ * a) * (1 - δ * b)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (mul_ne_zero h1da_ne h1db_ne)
  apply mul_right_cancel₀ hne
  rw [quadArea_of_ccw hccw_u, quadArea_of_ccw hccw'']
  have hL : ((det2 ((2 + b * y₂, y₂) - (a * y₁, y₁)) (q₃ - (a * y₁, y₁)) +
        det2 (q₃ - (a * y₁, y₁)) (q₄ - (a * y₁, y₁))) / 2 -
      (det2 ((2, 0) - (0, 0)) (q₃ - (0, 0)) + det2 (q₃ - (0, 0)) (q₄ - (0, 0))) / 2) *
      (2 * ((1 - δ * a) * (1 - δ * b))) =
      ((-2 * y₁ - 2 * y₂ + (a - b) * y₁ * y₂)) * ((1 - δ * a) * (1 - δ * b)) := by
    unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
    rw [hq3x, hq4x]; ring
  have hR : (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) *
      (2 * ((1 - δ * a) * (1 - δ * b))) =
      δ * (p ^ 2 * (1 - δ * b) - (2 - p) ^ 2 * (1 - δ * a)) := by
    have h1 : p ^ 2 / (1 - δ * a) * ((1 - δ * a) * (1 - δ * b)) = p ^ 2 * (1 - δ * b) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1da_ne]
    have h2 : (2 - p) ^ 2 / (1 - δ * b) * ((1 - δ * a) * (1 - δ * b)) = (2 - p) ^ 2 * (1 - δ * a) := by
      rw [mul_comm (1 - δ * a), ← mul_assoc, div_mul_cancel₀ _ h1db_ne]
    calc (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) *
          (2 * ((1 - δ * a) * (1 - δ * b)))
        = δ * ((p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) *
            ((1 - δ * a) * (1 - δ * b))) := by ring
      _ = δ * (p ^ 2 * (1 - δ * b) - (2 - p) ^ 2 * (1 - δ * a)) := by rw [sub_mul, h1, h2]
  rw [hL, hR]
  linear_combination (-2 * (1 - δ * b)) * hy1_eq + (-2 * (1 - δ * a)) * hy2_eq +
    (a - b) * (y₂ * (1 - δ * b) * hy1_eq + (-(δ * p)) * hy2_eq)

/-- Core perturbation lemma: if `K'' ⊆ conv{(0,0),(2,0),q₃,q₄}` is minimal and `K'' ∩ {Y=0}`
lies strictly to the left of `(1, 0)`, tilting the base yields a strictly smaller 4-gon. -/
lemma midpoint_perturbation_absurd {K'' : Set (ℝ × ℝ)} {q₃ q₄ : ℝ × ℝ}
    (hK'' : IsPlanarConvexBody K'')
    (hccw'' : IsProperCCWQuad (0, 0) (2, 0) q₃ q₄)
    (hsub'' : K'' ⊆ convexHull ℝ ({(0, 0), (2, 0), q₃, q₄} : Set (ℝ × ℝ)))
    (hmin'' : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K'' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea (0, 0) (2, 0) q₃ q₄ ≤ quadArea u₁ u₂ u₃ u₄)
    (hleft : ∀ z ∈ K'', z.2 = 0 → z.1 < 1) : False := by
  have hq3y : 0 < q₃.2 := by
    have := hccw''.1; unfold det2 at this; simp at this; linarith
  have hq4y : 0 < q₄.2 := by
    have := hccw''.2.2.2; unfold det2 at this; simp at this; linarith
  -- Every point of K'' has Y ≥ 0 and satisfies the three remaining edge half-plane inequalities
  have hK''_y : ∀ z ∈ K'', 0 ≤ z.2 := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, _, rfl⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hK''_e23 : ∀ z ∈ K'', 0 ≤ det2 (q₃ - (2, 0)) (z - (2, 0)) := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h1 : 0 < det2 (q₃ - (2, 0)) ((0, 0) - (2, 0)) := by
      have : det2 (q₃ - (2, 0)) ((0, 0) - (2, 0)) = det2 ((2, 0) - (0, 0)) (q₃ - (0, 0)) := by
        unfold det2; simp; ring
      linarith [hccw''.1]
    have h4 : 0 < det2 (q₃ - (2, 0)) (q₄ - (2, 0)) := hccw''.2.1
    have hlin' : det2 (q₃ - (2, 0)) ((c1 • (0, 0) + c2 • (2, 0) + c3 • q₃ + c4 • q₄) - (2, 0)) =
        c1 * (2 * q₃.2) + c4 * det2 (q₃ - (2, 0)) (q₄ - (2, 0)) := by
      unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -(2 * q₃.2) * hcs
    rw [hlin']; nlinarith
  have hK''_e34 : ∀ z ∈ K'', 0 ≤ det2 (q₄ - q₃) (z - q₃) := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h1 : 0 < det2 (q₄ - q₃) ((0, 0) - q₃) := hccw''.2.2.1
    have h2 : 0 < det2 (q₄ - q₃) ((2, 0) - q₃) := by
      have : det2 (q₄ - q₃) ((2, 0) - q₃) = det2 (q₃ - (2, 0)) (q₄ - (2, 0)) := by
        unfold det2; simp; ring
      linarith [hccw''.2.1]
    have hlin : det2 (q₄ - q₃) ((c1 • (0, 0) + c2 • (2, 0) + c3 • q₃ + c4 • q₄) - q₃) =
        c1 * det2 (q₄ - q₃) ((0, 0) - q₃) + c2 * det2 (q₄ - q₃) ((2, 0) - q₃) := by
      unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -(q₄.2 * q₃.1 - q₄.1 * q₃.2) * hcs
    rw [hlin]; nlinarith
  have hK''_e41 : ∀ z ∈ K'', 0 ≤ det2 ((0, 0) - q₄) (z - q₄) := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h2 : 0 < det2 ((0, 0) - q₄) ((2, 0) - q₄) := hccw''.2.2.2
    have h3 : 0 < det2 ((0, 0) - q₄) (q₃ - q₄) := by
      have : det2 ((0, 0) - q₄) (q₃ - q₄) = det2 (q₄ - q₃) ((0, 0) - q₃) := by
        unfold det2; simp; ring
      linarith [hccw''.2.2.1]
    have hlin : det2 ((0, 0) - q₄) ((c1 • (0, 0) + c2 • (2, 0) + c3 • q₃ + c4 • q₄) - q₄) =
        c2 * det2 ((0, 0) - q₄) ((2, 0) - q₄) + c3 * det2 ((0, 0) - q₄) (q₃ - q₄) := by
      unfold det2; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin]; nlinarith
  -- Find p ∈ (0, 1) strictly to the right of K'' ∩ {Y = 0}
  have hex_p : ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ z ∈ K'', z.2 = 0 → z.1 < p := by
    let S₀ : Set (ℝ × ℝ) := K'' ∩ {z : ℝ × ℝ | z.2 = 0}
    by_cases hS : S₀.Nonempty
    · have hScomp : IsCompact S₀ :=
        hK''.2.1.inter_right (isClosed_eq continuous_snd continuous_const)
      rcases hScomp.exists_isMaxOn hS continuous_fst.continuousOn with ⟨zmax, hzmax, hmax⟩
      have hzm_lt : zmax.1 < 1 := hleft zmax hzmax.1 hzmax.2
      refine ⟨max (1 / 2) ((zmax.1 + 1) / 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), ?_⟩
      intro z hz hy
      have hle : z.1 ≤ zmax.1 := hmax ⟨hz, hy⟩
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro z hz hy; exfalso; exact hS ⟨z, hz, hy⟩
  rcases hex_p with ⟨p, hp0, hp1, hp_sep⟩
  -- Find η > 0 such that ∀ z ∈ K'', p ≤ z.1 → η ≤ z.2
  have hex_eta : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K'', p ≤ z.1 → η ≤ z.2 := by
    let C := K'' ∩ {z : ℝ × ℝ | p ≤ z.1}
    by_cases hC : C.Nonempty
    · have hCcomp : IsCompact C :=
        hK''.2.1.inter_right (isClosed_le continuous_const continuous_fst)
      rcases hCcomp.exists_isMinOn hC continuous_snd.continuousOn with ⟨zmin, hzmin, hmin_y⟩
      have hpos : 0 < zmin.2 := by
        rcases (hK''_y zmin hzmin.1).eq_or_lt with h0 | hlt
        · have hpz : p ≤ zmin.1 := hzmin.2
          exfalso; linarith [hp_sep zmin hzmin.1 h0.symm, hpz]
        · exact hlt
      exact ⟨zmin.2, hpos, fun z hz hpx => hmin_y ⟨hz, hpx⟩⟩
    · exact ⟨1, one_pos, fun z hz hpx => (hC ⟨z, hz, hpx⟩).elim⟩
  rcases hex_eta with ⟨η, hη, hη_lb⟩
  -- Find upper bound Mx on X over K''
  set Mx : ℝ := max 2 (max q₃.1 q₄.1)
  have hK''_x : ∀ z ∈ K'', z.1 ≤ Mx := by
    intro z hz
    have hz' := hsub'' hz
    rw [mem_convexHull_quad_iff] at hz'
    rcases hz' with ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, hcs, rfl⟩
    have h0 : (0 : ℝ) ≤ Mx := le_trans (by norm_num) (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ Mx := le_max_left _ _
    have h3 : q₃.1 ≤ Mx := le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : q₄.1 ≤ Mx := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
  -- Edge slopes: v₄ v₁ has equation X = a * Y; v₂ v₃ has equation X = 2 + b * Y
  obtain ⟨a, ha_eq⟩ : ∃ a : ℝ, a * q₄.2 = q₄.1 := ⟨q₄.1 / q₄.2, div_mul_cancel₀ _ hq4y.ne'⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : ℝ, b * q₃.2 = q₃.1 - 2 := ⟨(q₃.1 - 2) / q₃.2, div_mul_cancel₀ _ hq3y.ne'⟩
  have hgap_pos : 0 < (2 - p) ^ 2 - p ^ 2 := by nlinarith
  set Mslope : ℝ := |a| + |b| + 1
  have hMslope_pos : 0 < Mslope := by positivity
  -- Choose δ > 0 small enough for all four conditions simultaneously (kept opaque for fast algebra)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      δ * (Mx - p + 1) ≤ η ∧
      1 / 2 ≤ 1 - δ * a ∧
      1 / 2 ≤ 1 - δ * b ∧
      δ * (2 - p) / (1 - δ * b) < q₃.2 ∧
      p ^ 2 / (1 - δ * a) < (2 - p) ^ 2 / (1 - δ * b) := by
    let δ : ℝ := min (min (η / (Mx - p + 1)) (1 / (2 * Mslope)))
                     (min (q₃.2 / (2 * (2 - p) + 1))
                          (((2 - p) ^ 2 - p ^ 2) / (4 * Mslope * ((2 - p) ^ 2 + p ^ 2))))
    have hMx_pos : 0 < Mx - p + 1 := by
      have : (2 : ℝ) ≤ Mx := le_max_left _ _; linarith
    have hδ_pos : 0 < δ := by
      apply lt_min
      · apply lt_min (div_pos hη hMx_pos) (div_pos one_pos (by positivity))
      · apply lt_min (div_pos hq3y (by linarith)) (div_pos hgap_pos (by positivity))
    have hδ_eta : δ * (Mx - p + 1) ≤ η :=
      (le_div_iff₀ hMx_pos).mp (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_slope : δ * Mslope ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * Mslope) := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Mslope)).mp h1
      linarith
    have h1da_pos : 1 / 2 ≤ 1 - δ * a := by
      have : δ * |a| ≤ δ * Mslope := mul_le_mul_of_nonneg_left (by dsimp [Mslope]; linarith [abs_nonneg b]) hδ_pos.le
      have ha_le : δ * a ≤ δ * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hδ_pos.le
      linarith
    have h1db_pos : 1 / 2 ≤ 1 - δ * b := by
      have : δ * |b| ≤ δ * Mslope := mul_le_mul_of_nonneg_left (by dsimp [Mslope]; linarith [abs_nonneg a]) hδ_pos.le
      have hb_le : δ * b ≤ δ * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hδ_pos.le
      linarith
    have hδ_q3 : δ * (2 - p) / (1 - δ * b) < q₃.2 := by
      have h1 : δ ≤ q₃.2 / (2 * (2 - p) + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ * (2 * (2 - p) + 1) ≤ q₃.2 := (le_div_iff₀ (by linarith)).mp h1
      rw [div_lt_iff₀ (by linarith : 0 < 1 - δ * b)]
      nlinarith
    have hδ_area : p ^ 2 / (1 - δ * a) < (2 - p) ^ 2 / (1 - δ * b) := by
      have h1 : δ ≤ ((2 - p) ^ 2 - p ^ 2) / (4 * Mslope * ((2 - p) ^ 2 + p ^ 2)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : δ * (4 * Mslope * ((2 - p) ^ 2 + p ^ 2)) ≤ (2 - p) ^ 2 - p ^ 2 :=
        (le_div_iff₀ (by positivity)).mp h1
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have ha_le : a ≤ Mslope := (le_abs_self a).trans (by dsimp [Mslope]; linarith [abs_nonneg b])
      have hb_le : -b ≤ Mslope := by
        have := neg_le_abs b; dsimp [Mslope]; linarith [abs_nonneg a]
      have hbound : δ * (a * (2 - p) ^ 2 - b * p ^ 2) ≤ δ * Mslope * ((2 - p) ^ 2 + p ^ 2) := by
        have : a * (2 - p) ^ 2 - b * p ^ 2 ≤ Mslope * ((2 - p) ^ 2 + p ^ 2) := by
          nlinarith [sq_nonneg (2 - p), sq_nonneg p]
        nlinarith
      nlinarith
    exact ⟨δ, hδ_pos, hδ_eta, h1da_pos, h1db_pos, hδ_q3, hδ_area⟩
  rcases hex_δ with ⟨δ, hδ_pos, hδ_eta, h1da_pos, h1db_pos, hδ_q3, hδ_area⟩
  have h1da_ne : 1 - δ * a ≠ 0 := by linarith
  have h1db_ne : 1 - δ * b ≠ 0 := by linarith
  -- Define the perturbed vertices u₁, u₂ on the extended lines v₄ v₁ and v₂ v₃ (opaque via obtain!)
  obtain ⟨y₁, hy1_def⟩ : ∃ y₁ : ℝ, y₁ = -(δ * p) / (1 - δ * a) := ⟨_, rfl⟩
  obtain ⟨y₂, hy2_def⟩ : ∃ y₂ : ℝ, y₂ = δ * (2 - p) / (1 - δ * b) := ⟨_, rfl⟩
  have hy1_eq : (1 - δ * a) * y₁ = -(δ * p) := by rw [hy1_def, mul_div_cancel₀ _ h1da_ne]
  have hy2_eq : (1 - δ * b) * y₂ = δ * (2 - p) := by rw [hy2_def, mul_div_cancel₀ _ h1db_ne]
  let u₁ : ℝ × ℝ := (a * y₁, y₁)
  let u₂ : ℝ × ℝ := (2 + b * y₂, y₂)
  have hy1_neg : y₁ < 0 := by rw [hy1_def]; exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  have hy2_pos : 0 < y₂ := by rw [hy2_def]; exact div_pos (by nlinarith) (by linarith)
  have hy2_lt : y₂ < q₃.2 := by rw [hy2_def]; exact hδ_q3
  -- Note u₁ and u₂ both lie on the tilted line Y = δ * (X - p)
  have hu1_line : y₁ = δ * (u₁.1 - p) := by
    change y₁ = δ * (a * y₁ - p); linarith [hy1_eq]
  have hu2_line : y₂ = δ * (u₂.1 - p) := by
    change y₂ = δ * (2 + b * y₂ - p); linarith [hy2_eq]
  have hu21_x : 0 < u₂.1 - u₁.1 := by
    have h1 : 0 < (2 - p) / (1 - δ * b) := div_pos (by linarith) (by linarith)
    have h2 : 0 < p / (1 - δ * a) := div_pos hp0 (by linarith)
    have hEq : (u₂.1 - u₁.1) * ((1 - δ * a) * (1 - δ * b)) =
        ((2 - p) / (1 - δ * b) + p / (1 - δ * a)) * ((1 - δ * a) * (1 - δ * b)) := by
      have hmul1 : (2 - p) / (1 - δ * b) * ((1 - δ * a) * (1 - δ * b)) = (2 - p) * (1 - δ * a) := by
        rw [mul_comm (1 - δ * a), ← mul_assoc, div_mul_cancel₀ _ h1db_ne]
      have hmul2 : p / (1 - δ * a) * ((1 - δ * a) * (1 - δ * b)) = p * (1 - δ * b) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1da_ne]
      rw [add_mul, hmul1, hmul2]
      change (2 + b * y₂ - a * y₁) * ((1 - δ * a) * (1 - δ * b)) = _
      linear_combination b * (1 - δ * a) * hy2_eq - a * (1 - δ * b) * hy1_eq
    have hne : (1 - δ * a) * (1 - δ * b) ≠ 0 := mul_ne_zero h1da_ne h1db_ne
    have hEq' : u₂.1 - u₁.1 = (2 - p) / (1 - δ * b) + p / (1 - δ * a) := mul_right_cancel₀ hne hEq
    rw [hEq']
    exact add_pos h1 h2
  -- Prove K'' satisfies the tilted half-plane Y ≥ δ * (X - p)
  have hK''_tilt : ∀ z ∈ K'', δ * (z.1 - p) ≤ z.2 := by
    intro z hz
    by_cases hpx : p ≤ z.1
    · have h1 : η ≤ z.2 := hη_lb z hz hpx
      have h2 : z.1 - p ≤ Mx - p + 1 := by linarith only [hK''_x z hz]
      exact (mul_le_mul_of_nonneg_left h2 hδ_pos.le).trans (hδ_eta.trans h1)
    · push Not at hpx
      have : δ * (z.1 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (by linarith)
      linarith [hK''_y z hz]
  have hq3x : q₃.1 = 2 + b * q₃.2 := by linarith [hb_eq]
  have hq4x : q₄.1 = a * q₄.2 := ha_eq.symm
  -- Show (u₁, u₂, q₃, q₄) is a proper CCW quad!
  have hccw_u : IsProperCCWQuad u₁ u₂ q₃ q₄ := by
    have hdet_e12 : ∀ z : ℝ × ℝ, det2 (u₂ - u₁) (z - u₁) =
        (u₂.1 - u₁.1) * (z.2 - δ * (z.1 - p)) := by
      intro z
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      have hu1y : u₁.2 = y₁ := rfl
      have hu2y : u₂.2 = y₂ := rfl
      rw [hu1y, hu2y, hu1_line, hu2_line]; ring
    have hdet_e23 : ∀ z : ℝ × ℝ, det2 (q₃ - u₂) (z - u₂) =
        ((q₃.2 - y₂) / q₃.2) * det2 (q₃ - (2, 0)) (z - (2, 0)) := by
      intro z
      apply mul_right_cancel₀ hq3y.ne'
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [mul_right_comm, div_mul_cancel₀ _ hq3y.ne', hq3x]
      change ((2 + b * q₃.2 - (2 + b * y₂)) * (z.2 - y₂) - (q₃.2 - y₂) * (z.1 - (2 + b * y₂))) * q₃.2 = _
      ring
    have hdet_e41 : ∀ z : ℝ × ℝ, det2 (u₁ - q₄) (z - q₄) =
        ((q₄.2 - y₁) / q₄.2) * det2 ((0, 0) - q₄) (z - q₄) := by
      intro z
      apply mul_right_cancel₀ hq4y.ne'
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [mul_right_comm, div_mul_cancel₀ _ hq4y.ne', hq4x]
      change ((a * y₁ - a * q₄.2) * (z.2 - q₄.2) - (y₁ - q₄.2) * (z.1 - a * q₄.2)) * q₄.2 = _
      ring
    have hq3_above : 0 < q₃.2 - δ * (q₃.1 - p) := by
      have : q₃.2 - δ * (q₃.1 - p) = (1 - δ * b) * (q₃.2 - y₂) := by
        rw [hq3x]; linear_combination hy2_eq
      rw [this]; exact mul_pos (by linarith) (by linarith)
    have hdet34_u1 : det2 (q₄ - q₃) (u₁ - q₃) = (1 - y₁ / q₄.2) * det2 (q₄ - q₃) ((0, 0) - q₃) := by
      apply mul_right_cancel₀ hq4y.ne'
      have h1y : (1 - y₁ / q₄.2) * q₄.2 = q₄.2 - y₁ := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hq4y.ne']
      rw [mul_right_comm, h1y]
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [hq4x]
      change ((a * q₄.2 - q₃.1) * (y₁ - q₃.2) - (q₄.2 - q₃.2) * (a * y₁ - q₃.1)) * q₄.2 = _
      ring
    have hdet41_u2 : det2 ((0, 0) - q₄) (u₂ - q₄) =
        (1 - y₂ / q₃.2) * det2 ((0, 0) - q₄) ((2, 0) - q₄) +
        (y₂ / q₃.2) * det2 ((0, 0) - q₄) (q₃ - q₄) := by
      apply mul_right_cancel₀ hq3y.ne'
      have h1y : (1 - y₂ / q₃.2) * q₃.2 = q₃.2 - y₂ := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hq3y.ne']
      rw [add_mul, mul_right_comm, mul_right_comm (y₂ / q₃.2), h1y, div_mul_cancel₀ _ hq3y.ne']
      unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [hq3x]
      change ((0 - q₄.1) * (y₂ - q₄.2) - (0 - q₄.2) * (2 + b * y₂ - q₄.1)) * q₃.2 = _
      ring
    have h41_q3 : 0 < det2 ((0, 0) - q₄) (q₃ - q₄) := by
      have : det2 ((0, 0) - q₄) (q₃ - q₄) = det2 (q₄ - q₃) ((0, 0) - q₃) := by
        unfold det2; simp; ring
      linarith [hccw''.2.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdet_e12]; exact mul_pos hu21_x hq3_above
    · rw [hdet_e23]; exact mul_pos (div_pos (by linarith) hq3y) hccw''.2.1
    · rw [hdet34_u1]; exact mul_pos (by have : y₁ / q₄.2 < 0 := div_neg_of_neg_of_pos hy1_neg hq4y; linarith) hccw''.2.2.1
    · rw [hdet_e41, hdet41_u2]
      have hf : 0 < (q₄.2 - y₁) / q₄.2 := div_pos (by linarith) hq4y
      have hs : 0 < (1 - y₂ / q₃.2) * det2 ((0, 0) - q₄) ((2, 0) - q₄) +
          (y₂ / q₃.2) * det2 ((0, 0) - q₄) (q₃ - q₄) := by
        have h1 : 0 < 1 - y₂ / q₃.2 := by
          have : y₂ / q₃.2 < 1 := (div_lt_one hq3y).mpr hy2_lt; linarith
        have h2 : 0 < y₂ / q₃.2 := div_pos hy2_pos hq3y
        nlinarith [hccw''.2.2.2]
      exact mul_pos hf hs
  -- Show K'' ⊆ convexHull {u₁, u₂, q₃, q₄}
  have hsub_u : K'' ⊆ convexHull ℝ ({u₁, u₂, q₃, q₄} : Set (ℝ × ℝ)) := by
    intro z hz
    apply mem_convexHull_of_ccw_halfplanes hccw_u
    · have : det2 (u₂ - u₁) (z - u₁) = (u₂.1 - u₁.1) * (z.2 - δ * (z.1 - p)) := by
        unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
        have hu1y : u₁.2 = y₁ := rfl
        have hu2y : u₂.2 = y₂ := rfl
        rw [hu1y, hu2y, hu1_line, hu2_line]; ring
      rw [this]; exact mul_nonneg hu21_x.le (by linarith [hK''_tilt z hz])
    · have : det2 (q₃ - u₂) (z - u₂) = ((q₃.2 - y₂) / q₃.2) * det2 (q₃ - (2, 0)) (z - (2, 0)) := by
        apply mul_right_cancel₀ hq3y.ne'
        unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
        rw [mul_right_comm, div_mul_cancel₀ _ hq3y.ne', hq3x]
        change ((2 + b * q₃.2 - (2 + b * y₂)) * (z.2 - y₂) - (q₃.2 - y₂) * (z.1 - (2 + b * y₂))) * q₃.2 = _
        ring
      rw [this]; exact mul_nonneg (div_nonneg (by linarith) hq3y.le) (hK''_e23 z hz)
    · exact hK''_e34 z hz
    · have : det2 (u₁ - q₄) (z - q₄) = ((q₄.2 - y₁) / q₄.2) * det2 ((0, 0) - q₄) (z - q₄) := by
        apply mul_right_cancel₀ hq4y.ne'
        unfold det2; simp only [Prod.fst_sub, Prod.snd_sub]
        rw [mul_right_comm, div_mul_cancel₀ _ hq4y.ne', hq4x]
        change ((a * y₁ - a * q₄.2) * (z.2 - q₄.2) - (y₁ - q₄.2) * (z.1 - a * q₄.2)) * q₄.2 = _
        ring
      rw [this]; exact mul_nonneg (div_nonneg (by linarith) hq4y.le) (hK''_e41 z hz)
  -- Compute exact area difference: quadArea u₁ u₂ q₃ q₄ - quadArea (0,0) (2,0) q₃ q₄
  -- = (δ / 2) * (p^2 / (1 - δ a) - (2 - p)^2 / (1 - δ b)) < 0!
  have harea_diff : quadArea u₁ u₂ q₃ q₄ - quadArea (0, 0) (2, 0) q₃ q₄ =
      (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) :=
    tilt_area_diff h1da_ne h1db_ne hy1_eq hy2_eq hq3x hq4x hccw_u hccw''
  have hlt : quadArea u₁ u₂ q₃ q₄ < quadArea (0, 0) (2, 0) q₃ q₄ := by
    have hneg : (δ / 2) * (p ^ 2 / (1 - δ * a) - (2 - p) ^ 2 / (1 - δ * b)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hδ_area)
    linarith only [harea_diff, hneg]
  exact not_le_of_gt hlt (hmin'' u₁ u₂ q₃ q₄ hsub_u)

/-- Edge-midpoint theorem (Fejes Tóth / Fodor–Grundbacher Prop. 2.1): in a minimum-area proper
CCW circumscribed quadrilateral `conv{v₁, v₂, v₃, v₄}` of a planar convex body `K`, the midpoint
of edge `v₁ v₂` belongs to `K`. -/
theorem midpoint_mem_of_min_proper_quad {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K)
    {v₁ v₂ v₃ v₄ : ℝ × ℝ} (hccw : IsProperCCWQuad v₁ v₂ v₃ v₄)
    (hsub : K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)))
    (hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea v₁ v₂ v₃ v₄ ≤ quadArea u₁ u₂ u₃ u₄) :
    ((1 / 2 : ℝ) • (v₁ + v₂)) ∈ K := by
  -- Step 1: Normalize via invertible orientation-preserving affine map sending v₁ ↦ (0, 0), v₂ ↦ (2, 0).
  have hv12_ne : v₂ ≠ v₁ := by
    intro h; have := hccw.1; rw [h, sub_self] at this; unfold det2 at this; simp at this
  set e₁ : ℝ × ℝ := ((v₂.1 - v₁.1) / 2, (v₂.2 - v₁.2) / 2)
  set e₂ : ℝ × ℝ := (-(v₂.2 - v₁.2), v₂.1 - v₁.1)
  have hdet_pos : 0 < det2 e₁ e₂ := by
    unfold det2; dsimp [e₁, e₂]
    have hsq : 0 < (v₂.1 - v₁.1) ^ 2 + (v₂.2 - v₁.2) ^ 2 := by
      by_contra h
      push Not at h
      have h1 : v₂.1 - v₁.1 = 0 := by nlinarith [sq_nonneg (v₂.1 - v₁.1), sq_nonneg (v₂.2 - v₁.2)]
      have h2 : v₂.2 - v₁.2 = 0 := by nlinarith [sq_nonneg (v₂.1 - v₁.1), sq_nonneg (v₂.2 - v₁.2)]
      exact hv12_ne (Prod.ext (by linarith) (by linarith))
    linarith
  let T₀ : Aff2 := ⟨v₁, e₁, e₂, hdet_pos.ne'⟩
  let T : Aff2 := T₀.inv
  -- Check images of v₁, v₂, v₃, v₄ under T
  have hTv1 : T.apply v₁ = (0, 0) := by
    change T₀.inv.apply v₁ = (0, 0)
    have : T₀.apply (0, 0) = v₁ := by unfold Aff2.apply mkLin2; dsimp [T₀]; ext <;> simp
    rw [← this, T₀.inv_apply_apply]
  have hTv2 : T.apply v₂ = (2, 0) := by
    change T₀.inv.apply v₂ = (2, 0)
    have : T₀.apply (2, 0) = v₂ := by
      unfold Aff2.apply mkLin2; dsimp [T₀, e₁]; ext <;> simp <;> ring
    rw [← this, T₀.inv_apply_apply]
  -- Helper: orientation-preserving Aff2 scales det2 by det2 T.u T.v > 0
  have hTdet_pos : 0 < det2 T.u T.v := by
    have : det2 T.u T.v = (det2 T₀.u T₀.v)⁻¹ := by
      have hd : det2 T₀.u T₀.v ≠ 0 := T₀.hdet
      unfold det2 at hd
      dsimp [T, Aff2.inv, det2]
      field_simp [hd]
    rw [this]; exact inv_pos.mpr hdet_pos
  have hT_det2 : ∀ a b c : ℝ × ℝ,
      det2 (T.apply b - T.apply a) (T.apply c - T.apply a) =
        det2 T.u T.v * det2 (b - a) (c - a) := by
    intro a b c
    unfold Aff2.apply mkLin2 det2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  set K' : Set (ℝ × ℝ) := T.apply '' K
  set w₃ : ℝ × ℝ := T.apply v₃
  set w₄ : ℝ × ℝ := T.apply v₄
  have hK' : IsPlanarConvexBody K' := T.body_image hK
  have hsub' : K' ⊆ convexHull ℝ ({(0, 0), (2, 0), w₃, w₄} : Set (ℝ × ℝ)) := by
    have h1 := Set.image_mono (f := T.apply) hsub
    rw [T.image_convexHull] at h1
    have himg : T.apply '' ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {(0, 0), (2, 0), w₃, w₄} := by
      ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl hTv1
        · exact Or.inr (Or.inl hTv2)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨v₁, Or.inl rfl, hTv1⟩
        · exact ⟨v₂, Or.inr (Or.inl rfl), hTv2⟩
        · exact ⟨v₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨v₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    rwa [himg] at h1
  have hccw' : IsProperCCWQuad (0, 0) (2, 0) w₃ w₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hTv1, ← hTv2, hT_det2]; exact mul_pos hTdet_pos hccw.1
    · rw [← hTv2, hT_det2]; exact mul_pos hTdet_pos hccw.2.1
    · rw [← hTv1, hT_det2]; exact mul_pos hTdet_pos hccw.2.2.1
    · rw [← hTv1, ← hTv2, hT_det2]; exact mul_pos hTdet_pos hccw.2.2.2
  have hmin' : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea (0, 0) (2, 0) w₃ w₄ ≤ quadArea u₁ u₂ u₃ u₄ := by
    intro u₁ u₂ u₃ u₄ hu
    have hK_sub : K ⊆ convexHull ℝ ({T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} : Set (ℝ × ℝ)) := by
      intro x hx
      have hx' := hu ⟨x, hx, rfl⟩
      have h2 : T₀.apply (T.apply x) ∈ T₀.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
        ⟨T.apply x, hx', rfl⟩
      rw [T₀.apply_inv_apply, T₀.image_convexHull] at h2
      have himg : T₀.apply '' ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) =
          {T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨u₁, Or.inl rfl, rfl⟩
          · exact ⟨u₂, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      rwa [himg] at h2
    have hle := hmin _ _ _ _ hK_sub
    have hmap1 : quadArea (0, 0) (2, 0) w₃ w₄ = |det2 T.u T.v| * quadArea v₁ v₂ v₃ v₄ := by
      rw [← hTv1, ← hTv2]; exact T.quadArea_map v₁ v₂ v₃ v₄
    have hmap2 : quadArea u₁ u₂ u₃ u₄ =
        |det2 T.u T.v| * quadArea (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄) := by
      have hq := T.quadArea_map (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄)
      have hinv : ∀ p, T.apply (T₀.apply p) = p := T₀.inv_apply_apply
      rw [hinv, hinv, hinv, hinv] at hq
      exact hq
    rw [hmap1, hmap2]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  -- Now prove (1, 0) ∈ K'; applying T₀ gives (1/2) • (v₁ + v₂) ∈ K.
  suffices hmid' : ((1 : ℝ), (0 : ℝ)) ∈ K' by
    rcases hmid' with ⟨x, hxK, hTx⟩
    have hEq : x = (1 / 2 : ℝ) • (v₁ + v₂) := by
      have h1 : x = T₀.apply (1, 0) := by rw [← hTx, T₀.apply_inv_apply]
      rw [h1]
      unfold Aff2.apply mkLin2; dsimp [T₀, e₁]; ext <;> simp <;> ring
    rwa [← hEq]
  by_contra hnotmid
  -- Since (1, 0) ∉ K' and K' is convex, K' ∩ {Y = 0} lies strictly on one side of X = 1
  have hside : (∀ z ∈ K', z.2 = 0 → z.1 < 1) ∨ (∀ z ∈ K', z.2 = 0 → 1 < z.1) := by
    by_contra h
    push Not at h
    rcases h with ⟨⟨zR, hzR, hzRy, hzRx⟩, ⟨zL, hzL, hzLy, hzLx⟩⟩
    have hL_lt : zL.1 < 1 := lt_of_le_of_ne hzLx (fun heq => hnotmid (by
      have : zL = (1, 0) := Prod.ext heq hzLy; rwa [← this]))
    have hR_gt : 1 < zR.1 := lt_of_le_of_ne hzRx (fun heq => hnotmid (by
      have : zR = (1, 0) := Prod.ext heq.symm hzRy; rwa [← this]))
    have hdiff : 0 < zR.1 - zL.1 := by linarith
    have hcomb := hK'.1 hzL hzR (div_nonneg (by linarith : 0 ≤ zR.1 - 1) hdiff.le)
      (div_nonneg (by linarith : 0 ≤ 1 - zL.1) hdiff.le)
      (by field_simp [hdiff.ne']; ring)
    have hEq : ((zR.1 - 1) / (zR.1 - zL.1)) • zL + ((1 - zL.1) / (zR.1 - zL.1)) • zR = (1, 0) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hdiff.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hzLy, hzRy]; ring
    rw [hEq] at hcomb
    exact hnotmid hcomb
  rcases hside with hL | hR
  · exact midpoint_perturbation_absurd hK' hccw' hsub' hmin' hL
  · -- Reflect X ↦ 2 - X via Aff2 sending (x, y) ↦ (2 - x, y), reversing vertex order to ((0,0),(2,0),R(w₄),R(w₃))
    let Refl : Aff2 := ⟨(2, 0), (-1, 0), (0, 1), by unfold det2; norm_num⟩
    have hRefl_apply : ∀ z : ℝ × ℝ, Refl.apply z = (2 - z.1, z.2) := fun z => by
      unfold Aff2.apply mkLin2; dsimp [Refl]
      ext
      · simp; ring
      · simp
    have hRefl_invol : ∀ z : ℝ × ℝ, Refl.apply (Refl.apply z) = z := fun z => by
      rw [hRefl_apply, hRefl_apply]; ext <;> simp
    have hRefl_det : |det2 Refl.u Refl.v| = 1 := by
      dsimp [Refl, det2]; norm_num
    have hRefl_ccw : IsProperCCWQuad (0, 0) (2, 0) (Refl.apply w₄) (Refl.apply w₃) := by
      have hdet_r : ∀ a b c : ℝ × ℝ,
          det2 (Refl.apply b - Refl.apply a) (Refl.apply c - Refl.apply a) =
            -det2 (b - a) (c - a) := fun a b c => by
        rw [hRefl_apply, hRefl_apply, hRefl_apply]; unfold det2; simp; ring
      have h0 : Refl.apply (2, 0) = (0, 0) := by rw [hRefl_apply]; norm_num
      have h2 : Refl.apply (0, 0) = (2, 0) := by rw [hRefl_apply]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hdet_r (2, 0) (0, 0) w₄
        rw [h0, h2] at h; rw [h]
        have : -det2 ((0, 0) - (2, 0)) (w₄ - (2, 0)) =
            det2 ((0, 0) - w₄) ((2, 0) - w₄) := by unfold det2; simp; ring
        linarith [hccw'.2.2.2]
      · have h := hdet_r (0, 0) w₄ w₃
        rw [h2] at h; rw [h]
        have : -det2 (w₄ - (0, 0)) (w₃ - (0, 0)) =
            det2 (w₄ - w₃) ((0, 0) - w₃) := by unfold det2; simp; ring
        linarith [hccw'.2.2.1]
      · have h := hdet_r w₄ w₃ (2, 0)
        rw [h0] at h; rw [h]
        have : -det2 (w₃ - w₄) ((2, 0) - w₄) =
            det2 (w₃ - (2, 0)) (w₄ - (2, 0)) := by unfold det2; simp; ring
        linarith [hccw'.2.1]
      · have h := hdet_r w₃ (2, 0) (0, 0)
        rw [h0, h2] at h; rw [h]
        have : -det2 ((2, 0) - w₃) ((0, 0) - w₃) =
            det2 ((2, 0) - (0, 0)) (w₃ - (0, 0)) := by unfold det2; simp; ring
        linarith [hccw'.1]
    have hRefl_sub : Refl.apply '' K' ⊆ convexHull ℝ ({(0, 0), (2, 0), Refl.apply w₄, Refl.apply w₃} : Set (ℝ × ℝ)) := by
      have h1 := Set.image_mono (f := Refl.apply) hsub'
      rw [Refl.image_convexHull] at h1
      have himg : Refl.apply '' ({(0, 0), (2, 0), w₃, w₄} : Set (ℝ × ℝ)) =
          {(0, 0), (2, 0), Refl.apply w₄, Refl.apply w₃} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
          · right; left; rw [hRefl_apply]; norm_num
          · left; rw [hRefl_apply]; norm_num
          · right; right; right; rfl
          · right; right; left; rfl
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨(2, 0), Or.inr (Or.inl rfl), by rw [hRefl_apply]; norm_num⟩
          · exact ⟨(0, 0), Or.inl rfl, by rw [hRefl_apply]; norm_num⟩
          · exact ⟨w₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
          · exact ⟨w₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      rwa [himg] at h1
    have hRefl_min : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
        Refl.apply '' K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea (0, 0) (2, 0) (Refl.apply w₄) (Refl.apply w₃) ≤ quadArea u₁ u₂ u₃ u₄ := by
      intro u₁ u₂ u₃ u₄ hu
      have hK'_sub : K' ⊆ convexHull ℝ ({Refl.apply u₁, Refl.apply u₂, Refl.apply u₃, Refl.apply u₄} : Set (ℝ × ℝ)) := by
        intro x hx
        have h1 : Refl.apply (Refl.apply x) ∈ Refl.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
          ⟨Refl.apply x, hu ⟨x, hx, rfl⟩, rfl⟩
        rw [hRefl_invol, Refl.image_convexHull] at h1
        have himg : Refl.apply '' ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) =
            {Refl.apply u₁, Refl.apply u₂, Refl.apply u₃, Refl.apply u₄} := by
          ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨u₁, Or.inl rfl, rfl⟩
            · exact ⟨u₂, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
            · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        rwa [himg] at h1
      have hle := hmin' _ _ _ _ hK'_sub
      have hq1 : quadArea (0, 0) (2, 0) (Refl.apply w₄) (Refl.apply w₃) = quadArea (0, 0) (2, 0) w₃ w₄ := by
        have h0 : Refl.apply (2, 0) = (0, 0) := by rw [hRefl_apply]; norm_num
        have h2 : Refl.apply (0, 0) = (2, 0) := by rw [hRefl_apply]; norm_num
        have h := Refl.quadArea_map (2, 0) (0, 0) w₄ w₃
        rw [h0, h2, hRefl_det, one_mul] at h
        rw [h, quadArea_perm_12, quadArea_perm_34]
      have hq2 : quadArea (Refl.apply u₁) (Refl.apply u₂) (Refl.apply u₃) (Refl.apply u₄) =
          quadArea u₁ u₂ u₃ u₄ := by
        rw [Refl.quadArea_map, hRefl_det, one_mul]
      linarith
    have hRefl_left : ∀ z ∈ Refl.apply '' K', z.2 = 0 → z.1 < 1 := by
      rintro z ⟨x, hx, rfl⟩ hy
      rw [hRefl_apply] at hy ⊢
      linarith [hR x hx hy]
    exact midpoint_perturbation_absurd (Refl.body_image hK') hRefl_ccw hRefl_sub hRefl_min hRefl_left

/-- Varignon parallelogram normalization and Cross Lemma for a proper CCW minimal 4-gon. -/
lemma normalized_reduction_of_proper_ccw {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K)
    {a b c d : ℝ × ℝ}
    (hccw : IsProperCCWQuad a b c d)
    (hsub_p : K ⊆ convexHull ℝ ({a, b, c, d} : Set (ℝ × ℝ)))
    (hmin_p : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
      quadArea a b c d ≤ quadArea u₁ u₂ u₃ u₄) :
    ∃ (K' : Set (ℝ × ℝ)) (scale : ℝ),
      0 < scale ∧
      IsPlanarConvexBody K' ∧
      volume K' = ENNReal.ofReal scale * volume K ∧
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' ∧
      (∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1) ∧
      (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        8 ≤ quadArea u₁ u₂ u₃ u₄) ∧
      (∃ w₁ w₂ w₃ w₄ : ℝ × ℝ,
        K ⊆ convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ))) = ENNReal.ofReal (8 / scale)) := by
  -- All four edge midpoints belong to K by cyclic application of midpoint_mem_of_min_proper_quad
  have hm1 : ((1 / 2 : ℝ) • (a + b)) ∈ K := midpoint_mem_of_min_proper_quad hK hccw hsub_p hmin_p
  have hm2 : ((1 / 2 : ℝ) • (b + c)) ∈ K := by
    have hccw2 : IsProperCCWQuad b c d a := ⟨hccw.2.1, hccw.2.2.1, hccw.2.2.2, hccw.1⟩
    have hsub2 : K ⊆ convexHull ℝ ({b, c, d, a} : Set (ℝ × ℝ)) := by
      convert hsub_p using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmin2 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea b c d a ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
      have : quadArea b c d a = quadArea a b c d := by
        rw [quadArea_perm_34, quadArea_perm_23, quadArea_perm_12]
      rw [this]; exact hmin_p u₁ u₂ u₃ u₄ hu
    exact midpoint_mem_of_min_proper_quad hK hccw2 hsub2 hmin2
  have hm3 : ((1 / 2 : ℝ) • (c + d)) ∈ K := by
    have hccw3 : IsProperCCWQuad c d a b := ⟨hccw.2.2.1, hccw.2.2.2, hccw.1, hccw.2.1⟩
    have hsub3 : K ⊆ convexHull ℝ ({c, d, a, b} : Set (ℝ × ℝ)) := by
      convert hsub_p using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmin3 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea c d a b ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
      have : quadArea c d a b = quadArea a b c d := by
        rw [quadArea_perm_34, quadArea_perm_23, quadArea_perm_12,
            quadArea_perm_34, quadArea_perm_23, quadArea_perm_12]
      rw [this]; exact hmin_p u₁ u₂ u₃ u₄ hu
    exact midpoint_mem_of_min_proper_quad hK hccw3 hsub3 hmin3
  have hm4 : ((1 / 2 : ℝ) • (d + a)) ∈ K := by
    have hccw4 : IsProperCCWQuad d a b c := ⟨hccw.2.2.2, hccw.1, hccw.2.1, hccw.2.2.1⟩
    have hsub4 : K ⊆ convexHull ℝ ({d, a, b, c} : Set (ℝ × ℝ)) := by
      convert hsub_p using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hmin4 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea d a b c ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
      have : quadArea d a b c = quadArea a b c d := by
        rw [quadArea_perm_12, quadArea_perm_23, quadArea_perm_34]
      rw [this]; exact hmin_p u₁ u₂ u₃ u₄ hu
    exact midpoint_mem_of_min_proper_quad hK hccw4 hsub4 hmin4
  -- Varignon affine map T₀ sending (0, 0) ↦ center of midpoints, (1, -1) ↦ m₁, (1, 1) ↦ m₂, (-1, 1) ↦ m₃, (-1, -1) ↦ m₄!
  -- Explicitly: m₂ - m₃ = (b - d)/2 = 2•u_vec, m₂ - m₁ = (c - a)/2 = 2•v_vec!
  set center : ℝ × ℝ := ((1 / 4 : ℝ) • (a + b + c + d))
  set uVec : ℝ × ℝ := ((1 / 4 : ℝ) • (b - d))
  set vVec : ℝ × ℝ := ((1 / 4 : ℝ) • (c - a))
  have hQarea : quadArea a b c d = (det2 (b - d) (c - a)) / 2 := by
    rw [quadArea_of_ccw hccw]
    have : det2 (b - a) (c - a) + det2 (c - a) (d - a) = det2 (b - d) (c - a) := by
      unfold det2; simp; ring
    linarith
  have hdet_uv : det2 uVec vVec = quadArea a b c d / 8 := by
    rw [hQarea]; unfold det2; dsimp [uVec, vVec]; simp; ring
  have hQpos : 0 < quadArea a b c d := by
    rw [quadArea_of_ccw hccw]
    have hd134 : 0 < det2 (c - a) (d - a) := by
      have : det2 (c - a) (d - a) = det2 (d - c) (a - c) := by unfold det2; simp; ring
      linarith [hccw.2.2.1]
    linarith [hccw.1]
  have hdet_pos : 0 < det2 uVec vVec := by rw [hdet_uv]; positivity
  let T₀ : Aff2 := ⟨center, uVec, vVec, hdet_pos.ne'⟩
  let T : Aff2 := T₀.inv
  have hT0_m1 : T₀.apply (1, -1) = (1 / 2 : ℝ) • (a + b) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hT0_m2 : T₀.apply (1, 1) = (1 / 2 : ℝ) • (b + c) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hT0_m3 : T₀.apply (-1, 1) = (1 / 2 : ℝ) • (c + d) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hT0_m4 : T₀.apply (-1, -1) = (1 / 2 : ℝ) • (d + a) := by
    unfold Aff2.apply mkLin2; dsimp [T₀, center, uVec, vVec]; ext <;> simp <;> ring
  have hscale_eq : det2 T.u T.v = 8 / quadArea a b c d := by
    have hinv : det2 T.u T.v = (det2 T₀.u T₀.v)⁻¹ := by
      have hd : det2 T₀.u T₀.v ≠ 0 := T₀.hdet
      unfold det2 at hd
      dsimp [T, Aff2.inv, det2]
      field_simp [hd]
    rw [hinv]; change (det2 uVec vVec)⁻¹ = 8 / quadArea a b c d
    rw [hdet_uv]; field_simp [hQpos.ne']
  set scale : ℝ := 8 / quadArea a b c d
  have hscale_pos : 0 < scale := div_pos (by norm_num) hQpos
  set K' : Set (ℝ × ℝ) := T.apply '' K
  have hK' : IsPlanarConvexBody K' := T.body_image hK
  have hvolK' : volume K' = ENNReal.ofReal scale * volume K := by
    rw [T.volume_image, hscale_eq, abs_of_pos hscale_pos]
  have hbox_sub : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' := by
    rw [rect_eq_convexHull_corners (by norm_num) (by norm_num)]
    apply convexHull_min _ hK'.1
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨_, hm4, by rw [← hT0_m4]; exact T₀.inv_apply_apply _⟩
    · exact ⟨_, hm1, by rw [← hT0_m1]; exact T₀.inv_apply_apply _⟩
    · exact ⟨_, hm2, by rw [← hT0_m2]; exact T₀.inv_apply_apply _⟩
    · exact ⟨_, hm3, by rw [← hT0_m3]; exact T₀.inv_apply_apply _⟩
  -- Vertices of Q' = T(Q): let a' = T(a) = (s, t - 2), b' = T(b) = (2 - s, -t),
  -- c' = T(c) = (s, t + 2), d' = T(d) = (-2 - s, -t)!
  set a' := T.apply a; set b' := T.apply b; set c' := T.apply c; set d' := T.apply d
  have hT0_mid : ∀ p q : ℝ × ℝ, T₀.apply ((1 / 2 : ℝ) • (p + q)) = (1 / 2 : ℝ) • (T₀.apply p + T₀.apply q) := by
    intro p q
    unfold Aff2.apply mkLin2
    ext <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hmid_ab : a' + b' = (2, -2) := by
    have h1 : T₀.apply ((1 / 2 : ℝ) • (a' + b')) = (1 / 2 : ℝ) • (a + b) := by
      rw [hT0_mid, T₀.apply_inv_apply, T₀.apply_inv_apply]
    have h2 : (1 / 2 : ℝ) • (a' + b') = (1, -1) := by
      have := congr_arg T.apply (h1.trans hT0_m1.symm)
      simpa [T, T₀.inv_apply_apply] using this
    ext
    · have := congr_arg Prod.fst h2; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this ⊢; linarith
    · have := congr_arg Prod.snd h2; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this ⊢; linarith
  have hmid_bc : b' + c' = (2, 2) := by
    have h1 : T₀.apply ((1 / 2 : ℝ) • (b' + c')) = (1 / 2 : ℝ) • (b + c) := by
      rw [hT0_mid, T₀.apply_inv_apply, T₀.apply_inv_apply]
    have h2 : (1 / 2 : ℝ) • (b' + c') = (1, 1) := by
      have := congr_arg T.apply (h1.trans hT0_m2.symm)
      simpa [T, T₀.inv_apply_apply] using this
    ext
    · have := congr_arg Prod.fst h2; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this ⊢; linarith
    · have := congr_arg Prod.snd h2; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this ⊢; linarith
  have hmid_cd : c' + d' = (-2, 2) := by
    have h1 : T₀.apply ((1 / 2 : ℝ) • (c' + d')) = (1 / 2 : ℝ) • (c + d) := by
      rw [hT0_mid, T₀.apply_inv_apply, T₀.apply_inv_apply]
    have h2 : (1 / 2 : ℝ) • (c' + d') = (-1, 1) := by
      have := congr_arg T.apply (h1.trans hT0_m3.symm)
      simpa [T, T₀.inv_apply_apply] using this
    ext
    · have := congr_arg Prod.fst h2; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this ⊢; linarith
    · have := congr_arg Prod.snd h2; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this ⊢; linarith
  -- Express a', b', c', d' in terms of s = a'.1 and t = -b'.2!
  set s : ℝ := a'.1
  set t : ℝ := -b'.2
  have ha'_eq : a' = (s, t - 2) := by
    have hx : a'.1 = s := rfl
    have hy : a'.2 + b'.2 = -2 := congr_arg Prod.snd hmid_ab
    exact Prod.ext hx (by dsimp [t]; linarith)
  have hb'_eq : b' = (2 - s, -t) := by
    have hx : a'.1 + b'.1 = 2 := congr_arg Prod.fst hmid_ab
    exact Prod.ext (by dsimp [s]; linarith) (by dsimp [t]; ring)
  have hc'_eq : c' = (s, t + 2) := by
    have hx : b'.1 + c'.1 = 2 := congr_arg Prod.fst hmid_bc
    have hy : b'.2 + c'.2 = 2 := congr_arg Prod.snd hmid_bc
    have hbx : b'.1 = 2 - s := by rw [hb'_eq]
    exact Prod.ext (by linarith) (by dsimp [t]; linarith)
  have hd'_eq : d' = (-2 - s, -t) := by
    have hx : c'.1 + d'.1 = -2 := congr_arg Prod.fst hmid_cd
    have hy : c'.2 + d'.2 = 2 := congr_arg Prod.snd hmid_cd
    have hcx : c'.1 = s := by rw [hc'_eq]
    have hcy : c'.2 = t + 2 := by rw [hc'_eq]
    exact Prod.ext (by linarith) (by linarith)
  -- Orientation preservation gives s, t ∈ (-1, 1)!
  have hT_det2 : ∀ p q r : ℝ × ℝ,
      det2 (T.apply q - T.apply p) (T.apply r - T.apply p) =
        scale * det2 (q - p) (r - p) := by
    intro p q r
    rw [← hscale_eq]; unfold Aff2.apply mkLin2 det2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hs_lt : s < 1 := by
    have h1 : 0 < det2 (b' - a') (c' - a') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.1
    rw [ha'_eq, hb'_eq, hc'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  have ht_gt : -1 < t := by
    have h1 : 0 < det2 (c' - b') (d' - b') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.2.1
    rw [hb'_eq, hc'_eq, hd'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  have hs_gt : -1 < s := by
    have h1 : 0 < det2 (d' - c') (a' - c') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.2.2.1
    rw [ha'_eq, hc'_eq, hd'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  have ht_lt : t < 1 := by
    have h1 : 0 < det2 (a' - d') (b' - d') := by rw [hT_det2]; exact mul_pos hscale_pos hccw.2.2.2
    rw [ha'_eq, hb'_eq, hd'_eq] at h1; unfold det2 at h1; simp at h1; linarith
  -- Cross Lemma: every point of K' lies inside conv{a', b', c', d'} ⊆ {|x| ≤ 1} ∪ {|y| ≤ 1}.
  have hcross : ∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1 := by
    intro p hp
    have hpQ : p ∈ convexHull ℝ ({a', b', c', d'} : Set (ℝ × ℝ)) := by
      rcases hp with ⟨x, hx, rfl⟩
      have h1 : T.apply x ∈ T.apply '' convexHull ℝ ({a, b, c, d} : Set (ℝ × ℝ)) :=
        ⟨x, hsub_p hx, rfl⟩
      rw [T.image_convexHull] at h1
      have himg : T.apply '' ({a, b, c, d} : Set (ℝ × ℝ)) = {a', b', c', d'} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      rwa [himg] at h1
    rw [mem_convexHull_quad_iff] at hpQ
    rcases hpQ with ⟨w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hws, rfl⟩
    rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    set X : ℝ := w₁ * s + w₂ * (2 - s) + w₃ * s + w₄ * (-2 - s)
    set Y : ℝ := w₁ * (t - 2) + w₂ * (-t) + w₃ * (t + 2) + w₄ * (-t)
    have hNE : (1 + t) * (X - 1) + (1 - s) * (Y - 1) ≤ 0 := by
      have hId : (1 + t) * (X - 1) + (1 - s) * (Y - 1) =
          -(4 * (1 - s) * w₁ + 4 * (1 + t) * w₄) := by
        dsimp [X, Y]; linear_combination (2 + t - s) * hws
      rw [hId]; nlinarith
    have hNW : -(1 + t) * (X + 1) + (1 + s) * (Y - 1) ≤ 0 := by
      have hId : -(1 + t) * (X + 1) + (1 + s) * (Y - 1) =
          -(4 * (1 + s) * w₁ + 4 * (1 + t) * w₂) := by
        dsimp [X, Y]; linear_combination (2 + t + s) * hws
      rw [hId]; nlinarith
    have hSW : -(1 - t) * (X + 1) - (1 + s) * (Y + 1) ≤ 0 := by
      have hId : -(1 - t) * (X + 1) - (1 + s) * (Y + 1) =
          -(4 * (1 - t) * w₂ + 4 * (1 + s) * w₃) := by
        dsimp [X, Y]; linear_combination (2 - t + s) * hws
      rw [hId]; nlinarith
    have hSE : (1 - t) * (X - 1) - (1 - s) * (Y + 1) ≤ 0 := by
      have hId : (1 - t) * (X - 1) - (1 - s) * (Y + 1) =
          -(4 * (1 - s) * w₃ + 4 * (1 - t) * w₄) := by
        dsimp [X, Y]; linear_combination (2 - t - s) * hws
      rw [hId]; nlinarith
    by_contra h
    push Not at h
    rcases h with ⟨hX, hY⟩
    rw [lt_abs] at hX hY
    rcases hX with hXp | hXn <;> rcases hY with hYp | hYn <;> nlinarith
  -- Minimality of 8 for K'
  have hmin_K' : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
      K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) → 8 ≤ quadArea u₁ u₂ u₃ u₄ := by
    intro u₁ u₂ u₃ u₄ hu
    have hK_sub : K ⊆ convexHull ℝ ({T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} : Set (ℝ × ℝ)) := by
      intro x hx
      have h1 : T₀.apply (T.apply x) ∈ T₀.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
        ⟨T.apply x, hu ⟨x, hx, rfl⟩, rfl⟩
      rw [T₀.apply_inv_apply, T₀.image_convexHull] at h1
      have himg : T₀.apply '' ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) =
          {T₀.apply u₁, T₀.apply u₂, T₀.apply u₃, T₀.apply u₄} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨u₁, Or.inl rfl, rfl⟩
          · exact ⟨u₂, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      rwa [himg] at h1
    have hle := hmin_p _ _ _ _ hK_sub
    have hmap : quadArea u₁ u₂ u₃ u₄ =
        scale * quadArea (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄) := by
      have hq := T.quadArea_map (T₀.apply u₁) (T₀.apply u₂) (T₀.apply u₃) (T₀.apply u₄)
      have hinv : ∀ p, T.apply (T₀.apply p) = p := T₀.inv_apply_apply
      rw [hinv, hinv, hinv, hinv, hscale_eq, abs_of_pos hscale_pos] at hq
      exact hq
    rw [hmap]
    have h8 : scale * quadArea a b c d = 8 := by dsimp [scale]; field_simp [hQpos.ne']
    nlinarith
  have hvolQ : volume (convexHull ℝ ({a, b, c, d} : Set (ℝ × ℝ))) = ENNReal.ofReal (8 / scale) := by
    rw [volume_quad_formula]
    congr 1; dsimp [scale]; field_simp [hQpos.ne']
  exact ⟨K', scale, hscale_pos, hK', hvolK', hbox_sub, hcross, hmin_K',
    ⟨a, b, c, d, hsub_p, hvolQ⟩⟩

/-- **Master Reduction Theorem**: Every planar convex body `K ⊆ ℝ × ℝ` either admits a
circumscribed quadrilateral of area at most `volume K` (occurring when a minimum-area circumscribed
quadrilateral degenerates to a triangle), or admits an invertible affine image `K'` with
`[-1, 1]² ⊆ K'`, satisfying the Cross Lemma `∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1`, such that every
circumscribed quadrilateral of `K'` has area at least `8` and `K` admits a circumscribed
quadrilateral of area `8 / scale` (where `volume K' = ENNReal.ofReal scale * volume K`). -/
theorem normalized_reduction_or_triangle {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    (∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) ≤ volume K) ∨
    (∃ (K' : Set (ℝ × ℝ)) (scale : ℝ),
      0 < scale ∧
      IsPlanarConvexBody K' ∧
      volume K' = ENNReal.ofReal scale * volume K ∧
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' ∧
      (∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1) ∧
      (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        8 ≤ quadArea u₁ u₂ u₃ u₄) ∧
      (∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
        K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) = ENNReal.ofReal (8 / scale))) := by
  rcases exists_min_circumscribed_quad hK with ⟨v₁, v₂, v₃, v₄, hsub, hmin⟩
  -- Helper: if K ⊆ conv{a, b, c} and triArea a b c ≤ quadArea for all circumscribed quads, then Left!
  have htri_case : ∀ {a b c : ℝ × ℝ},
      K ⊆ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) →
      (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        triArea a b c ≤ quadArea u₁ u₂ u₃ u₄) →
      ∃ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))) ≤ volume K := by
    intro a b c hsub_t hmin_t
    have ha : a ∈ K := vertex_mem_of_min_tri hK hsub_t hmin_t
    have hb : b ∈ K := by
      have h1 : K ⊆ convexHull ℝ ({b, a, c} : Set (ℝ × ℝ)) := by
        convert hsub_t using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h2 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
          triArea b a c ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
        rw [triArea_comm_12]; exact hmin_t u₁ u₂ u₃ u₄ hu
      exact vertex_mem_of_min_tri hK h1 h2
    have hc : c ∈ K := by
      have h1 : K ⊆ convexHull ℝ ({c, a, b} : Set (ℝ × ℝ)) := by
        convert hsub_t using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h2 : ∀ u₁ u₂ u₃ u₄, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
          triArea c a b ≤ quadArea u₁ u₂ u₃ u₄ := fun u₁ u₂ u₃ u₄ hu => by
        rw [triArea_comm_12, triArea_comm_23]; exact hmin_t u₁ u₂ u₃ u₄ hu
      exact vertex_mem_of_min_tri hK h1 h2
    have hrev : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ⊆ K := by
      apply convexHull_min _ hK.1
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    refine ⟨a, b, c, c, ?_, ?_⟩
    · have : ({a, b, c, c} : Set (ℝ × ℝ)) = {a, b, c} := by ext z; simp
      rwa [this]
    · have : ({a, b, c, c} : Set (ℝ × ℝ)) = {a, b, c} := by ext z; simp
      rw [this]; exact measure_mono hrev
  -- Apply Cramer's-rule classification to (v₁, v₂, v₃, v₄)!
  set c₁ := -(det2 (v₃ - v₂) (v₄ - v₂))
  set c₂ := det2 (v₃ - v₁) (v₄ - v₁)
  set c₃ := det2 (v₄ - v₁) (v₂ - v₁)
  set c₄ := det2 (v₂ - v₁) (v₃ - v₁)
  have hcsum : c₁ + c₂ + c₃ + c₄ = 0 := by dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcx : c₁ * v₁.1 + c₂ * v₂.1 + c₃ * v₃.1 + c₄ * v₄.1 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hcy : c₁ * v₁.2 + c₂ * v₂.2 + c₃ * v₃.2 + c₄ * v₄.2 = 0 := by
    dsimp [c₁, c₂, c₃, c₄, det2]; simp; ring
  have hQpos : 0 < quadArea v₁ v₂ v₃ v₄ := by
    have hvol : 0 < volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ))) :=
      lt_of_lt_of_le (volume_body_pos hK) (measure_mono hsub)
    rw [volume_quad_formula] at hvol
    exact ENNReal.ofReal_pos.mp hvol
  -- Helper: if one vertex lies in the convex hull of the other three, we get the Left (triangle) case!
  have hdom_tri : ∀ {a₁ a₂ a₃ a₄ : ℝ} {p₁ p₂ p₃ p₄ : ℝ × ℝ},
      ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {p₁, p₂, p₃, p₄} →
      quadArea v₁ v₂ v₃ v₄ = quadArea p₁ p₂ p₃ p₄ →
      a₁ + a₂ + a₃ + a₄ = 0 →
      a₁ * p₁.1 + a₂ * p₂.1 + a₃ * p₃.1 + a₄ * p₄.1 = 0 →
      a₁ * p₁.2 + a₂ * p₂.2 + a₃ * p₃.2 + a₄ * p₄.2 = 0 →
      ((0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₄ < 0) ∨ (a₁ ≤ 0 ∧ a₂ ≤ 0 ∧ a₃ ≤ 0 ∧ 0 < a₄)) →
      ∃ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) ∧
        volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))) ≤ volume K := by
    intro a₁ a₂ a₃ a₄ p₁ p₂ p₃ p₄ hset hqa hs hx hy hsign
    have hp4 : p₄ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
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
    have heq : convexHull ℝ ({p₁, p₂, p₃, p₄} : Set (ℝ × ℝ)) =
        convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := by
      apply Set.Subset.antisymm
      · apply convexHull_min _ (convex_convexHull ℝ _)
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hp4
      · apply convexHull_mono; intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp
    have harea_eq : triArea p₁ p₂ p₃ = quadArea p₁ p₂ p₃ p₄ := by
      have hv := congr_arg volume heq
      rw [volume_quad_formula, volume_triangle] at hv
      exact ((ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _) (triArea_nonneg _ _ _)).mp hv).symm
    apply htri_case (a := p₁) (b := p₂) (c := p₃)
    · rw [← heq, ← hset]; exact hsub
    · intro u₁ u₂ u₃ u₄ hu; rw [harea_eq, ← hqa]; exact hmin u₁ u₂ u₃ u₄ hu
  -- Helper: from strict crossing signs (c₁, c₃ < 0 and c₂, c₄ > 0, i.e., CCW order p₁ p₂ p₃ p₄), we get Right!
  have hcross_right : ∀ {p₁ p₂ p₃ p₄ : ℝ × ℝ},
      ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) = {p₁, p₂, p₃, p₄} →
      quadArea v₁ v₂ v₃ v₄ = quadArea p₁ p₂ p₃ p₄ →
      IsProperCCWQuad p₁ p₂ p₃ p₄ →
      (∃ u₁ u₂ u₃ u₄ : ℝ × ℝ,
          K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) ∧
          volume (convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))) ≤ volume K) ∨
      (∃ (K' : Set (ℝ × ℝ)) (scale : ℝ),
          0 < scale ∧
          IsPlanarConvexBody K' ∧
          volume K' = ENNReal.ofReal scale * volume K ∧
          (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K' ∧
          (∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1) ∧
          (∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
            K' ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
              8 ≤ quadArea u₁ u₂ u₃ u₄) ∧
          (∃ w₁ w₂ w₃ w₄ : ℝ × ℝ,
            K ⊆ convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ)) ∧
            volume (convexHull ℝ ({w₁, w₂, w₃, w₄} : Set (ℝ × ℝ))) =
              ENNReal.ofReal (8 / scale))) := by
    intro p₁ p₂ p₃ p₄ hset hqa hccw
    right
    apply normalized_reduction_of_proper_ccw hK hccw
    · rw [← hset]; exact hsub
    · intro u₁ u₂ u₃ u₄ hu; rw [← hqa]; exact hmin u₁ u₂ u₃ u₄ hu
  -- Case split using Cramer signs
  by_cases hall0 : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0
  · exfalso
    have hq0 : quadArea v₁ v₂ v₃ v₄ = 0 := by
      unfold quadArea triArea
      have hd1 : det2 (v₃ - v₂) (v₄ - v₂) = 0 := by dsimp [c₁] at hall0; linarith [hall0.1]
      have hd2 : det2 (v₃ - v₁) (v₄ - v₁) = 0 := hall0.2.1
      have hd3 : det2 (v₂ - v₁) (v₄ - v₁) = 0 := by
        have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; simp; ring
        linarith [hall0.2.2.1]
      have hd4 : det2 (v₂ - v₁) (v₃ - v₁) = 0 := hall0.2.2.2
      rw [hd4, hd3, hd2, hd1]; simp
    linarith
  by_cases hd4 : (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₄ < 0) ∨ (c₁ ≤ 0 ∧ c₂ ≤ 0 ∧ c₃ ≤ 0 ∧ 0 < c₄)
  · left; exact hdom_tri (a₁ := c₁) (a₂ := c₂) (a₃ := c₃) (a₄ := c₄)
      (p₁ := v₁) (p₂ := v₂) (p₃ := v₃) (p₄ := v₄) rfl rfl hcsum hcx hcy hd4
  by_cases hd3 : (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₄ ∧ c₃ < 0) ∨ (c₁ ≤ 0 ∧ c₂ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₃)
  · left
    exact hdom_tri (a₁ := c₁) (a₂ := c₂) (a₃ := c₄) (a₄ := c₃)
      (p₁ := v₁) (p₂ := v₂) (p₃ := v₄) (p₄ := v₃)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (quadArea_perm_34 v₁ v₂ v₃ v₄).symm (by linarith only [hcsum]) (by linarith only [hcx])
      (by linarith only [hcy]) hd3
  by_cases hd2 : (0 ≤ c₁ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ c₂ < 0) ∨ (c₁ ≤ 0 ∧ c₃ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₂)
  · left
    exact hdom_tri (a₁ := c₁) (a₂ := c₃) (a₃ := c₄) (a₄ := c₂)
      (p₁ := v₁) (p₂ := v₃) (p₃ := v₄) (p₄ := v₂)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_23, ← quadArea_perm_34]) (by linarith only [hcsum])
      (by linarith only [hcx]) (by linarith only [hcy]) hd2
  by_cases hd1 : (0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ c₁ < 0) ∨ (c₂ ≤ 0 ∧ c₃ ≤ 0 ∧ c₄ ≤ 0 ∧ 0 < c₁)
  · left
    exact hdom_tri (a₁ := c₂) (a₂ := c₃) (a₃ := c₄) (a₄ := c₁)
      (p₁ := v₂) (p₂ := v₃) (p₃ := v₄) (p₄ := v₁)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_12, ← quadArea_perm_23, ← quadArea_perm_34])
      (by linarith only [hcsum]) (by linarith only [hcx]) (by linarith only [hcy]) hd1
  -- Remaining 6 strict crossing sign patterns -> each permutes directly into IsProperCCWQuad!
  have h6 : (0 < c₁ ∧ c₂ < 0 ∧ 0 < c₃ ∧ c₄ < 0) ∨
      (c₁ < 0 ∧ 0 < c₂ ∧ c₃ < 0 ∧ 0 < c₄) ∨
      (0 < c₁ ∧ 0 < c₂ ∧ c₃ < 0 ∧ c₄ < 0) ∨
      (c₁ < 0 ∧ c₂ < 0 ∧ 0 < c₃ ∧ 0 < c₄) ∨
      (0 < c₁ ∧ c₂ < 0 ∧ c₃ < 0 ∧ 0 < c₄) ∨
      (c₁ < 0 ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₄ < 0) := by
    by_contra h
    have hnot : ¬(c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0) := hall0
    -- Use explicit trichotomy via by_cases on signs (zero combinatorial blowup)
    by_cases h1p : 0 < c₁
    · by_cases h2p : 0 < c₂
      · by_cases h3p : 0 < c₃
        · exact hd4 (Or.inl ⟨h1p.le, h2p.le, h3p.le, by linarith⟩)
        · by_cases h4p : 0 < c₄
          · exact hd3 (Or.inl ⟨h1p.le, h2p.le, h4p.le, by linarith⟩)
          · by_cases h3z : c₃ = 0
            · exact hd4 (Or.inl ⟨h1p.le, h2p.le, by linarith, by linarith⟩)
            · by_cases h4z : c₄ = 0
              · exact hd3 (Or.inl ⟨h1p.le, h2p.le, by linarith, by linarith⟩)
              · exact h (Or.inr (Or.inr (Or.inl ⟨h1p, h2p, lt_of_le_of_ne (not_lt.mp h3p) h3z, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩)))
      · by_cases h2z : c₂ = 0
        · by_cases h3p : 0 < c₃
          · exact hd4 (Or.inl ⟨h1p.le, by linarith, h3p.le, by linarith⟩)
          · by_cases h4p : 0 < c₄
            · exact hd3 (Or.inl ⟨h1p.le, by linarith, h4p.le, by linarith⟩)
            · exact hd1 (Or.inr ⟨by linarith, not_lt.mp h3p, not_lt.mp h4p, h1p⟩)
        · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
          by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · exact hd2 (Or.inl ⟨h1p.le, h3p.le, h4p.le, h2n⟩)
            · by_cases h4z : c₄ = 0
              · exact hd2 (Or.inl ⟨h1p.le, h3p.le, by linarith, h2n⟩)
              · exact h (Or.inl ⟨h1p, h2n, h3p, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩)
          · by_cases h3z : c₃ = 0
            · by_cases h4p : 0 < c₄
              · exact hd2 (Or.inl ⟨h1p.le, by linarith, h4p.le, h2n⟩)
              · exact hd1 (Or.inr ⟨h2n.le, by linarith, not_lt.mp h4p, h1p⟩)
            · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
              by_cases h4p : 0 < c₄
              · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1p, h2n, h3n, h4p⟩)))))
              · exact hd1 (Or.inr ⟨h2n.le, h3n.le, not_lt.mp h4p, h1p⟩)
    · by_cases h1z : c₁ = 0
      · by_cases h2p : 0 < c₂
        · by_cases h3p : 0 < c₃
          · exact hd4 (Or.inl ⟨by linarith, h2p.le, h3p.le, by linarith⟩)
          · by_cases h4p : 0 < c₄
            · exact hd3 (Or.inl ⟨by linarith, h2p.le, h4p.le, by linarith⟩)
            · exact hd2 (Or.inr ⟨by linarith, not_lt.mp h3p, not_lt.mp h4p, h2p⟩)
        · by_cases h2z : c₂ = 0
          · by_cases h3p : 0 < c₃
            · exact hd4 (Or.inl ⟨by linarith, by linarith, h3p.le, by linarith⟩)
            · by_cases h3z : c₃ = 0
              · exact hnot ⟨h1z, h2z, h3z, by linarith⟩
              · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
                exact hd4 (Or.inr ⟨by linarith, by linarith, h3n.le, by linarith⟩)
          · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
            by_cases h3p : 0 < c₃
            · by_cases h4p : 0 < c₄
              · exact hd2 (Or.inl ⟨by linarith, h3p.le, h4p.le, h2n⟩)
              · exact hd3 (Or.inr ⟨by linarith, h2n.le, not_lt.mp h4p, h3p⟩)
            · exact hd4 (Or.inr ⟨by linarith, h2n.le, not_lt.mp h3p, by linarith⟩)
      · have h1n : c₁ < 0 := lt_of_le_of_ne (not_lt.mp h1p) h1z
        by_cases h2p : 0 < c₂
        · by_cases h3p : 0 < c₃
          · by_cases h4p : 0 < c₄
            · exact hd1 (Or.inl ⟨h2p.le, h3p.le, h4p.le, h1n⟩)
            · by_cases h4z : c₄ = 0
              · exact hd1 (Or.inl ⟨h2p.le, h3p.le, by linarith, h1n⟩)
              · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1n, h2p, h3p, lt_of_le_of_ne (not_lt.mp h4p) h4z⟩)))))
          · by_cases h3z : c₃ = 0
            · by_cases h4p : 0 < c₄
              · exact hd1 (Or.inl ⟨h2p.le, by linarith, h4p.le, h1n⟩)
              · exact hd2 (Or.inr ⟨h1n.le, by linarith, not_lt.mp h4p, h2p⟩)
            · have h3n : c₃ < 0 := lt_of_le_of_ne (not_lt.mp h3p) h3z
              by_cases h4p : 0 < c₄
              · exact h (Or.inr (Or.inl ⟨h1n, h2p, h3n, h4p⟩))
              · exact hd2 (Or.inr ⟨h1n.le, h3n.le, not_lt.mp h4p, h2p⟩)
        · by_cases h2z : c₂ = 0
          · by_cases h3p : 0 < c₃
            · by_cases h4p : 0 < c₄
              · exact hd1 (Or.inl ⟨by linarith, h3p.le, h4p.le, h1n⟩)
              · exact hd3 (Or.inr ⟨h1n.le, by linarith, not_lt.mp h4p, h3p⟩)
            · exact hd4 (Or.inr ⟨h1n.le, by linarith, not_lt.mp h3p, by linarith⟩)
          · have h2n : c₂ < 0 := lt_of_le_of_ne (not_lt.mp h2p) h2z
            by_cases h3p : 0 < c₃
            · by_cases h4p : 0 < c₄
              · exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1n, h2n, h3p, h4p⟩))))
              · exact hd3 (Or.inr ⟨h1n.le, h2n.le, not_lt.mp h4p, h3p⟩)
            · exact hd4 (Or.inr ⟨h1n.le, h2n.le, not_lt.mp h3p, by linarith⟩)
  -- Each of the 6 crossing patterns corresponds to one CCW cyclic ordering!
  -- Note: IsProperCCWQuad p₁ p₂ p₃ p₄ ⇔ det2(p₂-p₁,p₃-p₁)>0 ∧ det2(p₃-p₂,p₄-p₂)>0 ∧ det2(p₄-p₃,p₁-p₃)>0 ∧ det2(p₁-p₄,p₂-p₄)>0
  -- For (v₁,v₂,v₃,v₄), these four are (c₄, -c₁, c₂, -c₃)! So c₁<0, c₂>0, c₃<0, c₄>0 is CCW (v₁,v₂,v₃,v₄)!
  rcases h6 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- (+, -, +, -) -> reverse to (v₁, v₄, v₃, v₂)
    apply hcross_right (p₁ := v₁) (p₂ := v₄) (p₃ := v₃) (p₄ := v₂)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_23, ← quadArea_perm_34, ← quadArea_perm_23])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₄ - v₁) (v₃ - v₁) = -c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
    · have : det2 (v₃ - v₄) (v₂ - v₄) = c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₂ - v₃) (v₁ - v₃) = -c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
    · have : det2 (v₁ - v₂) (v₄ - v₂) = c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
  · -- (-, +, -, +) -> already CCW (v₁, v₂, v₃, v₄)!
    apply hcross_right (p₁ := v₁) (p₂ := v₂) (p₃ := v₃) (p₄ := v₄) rfl rfl
    refine ⟨h4, ?_, ?_, ?_⟩
    · have : det2 (v₃ - v₂) (v₄ - v₂) = -c₁ := by dsimp [c₁]; ring
      linarith only [this, h1]
    · have : det2 (v₄ - v₃) (v₁ - v₃) = c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
    · have : det2 (v₁ - v₄) (v₂ - v₄) = -c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
  · -- (+, +, -, -) -> CCW is (v₁, v₃, v₂, v₄)!
    apply hcross_right (p₁ := v₁) (p₂ := v₃) (p₃ := v₂) (p₄ := v₄)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (quadArea_perm_23 v₁ v₂ v₃ v₄).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₃ - v₁) (v₂ - v₁) = -c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
    · have : det2 (v₂ - v₃) (v₄ - v₃) = c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₄ - v₂) (v₁ - v₂) = -c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
    · have : det2 (v₁ - v₄) (v₃ - v₄) = c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
  · -- (-, -, +, +) -> CCW is (v₁, v₄, v₂, v₃)!
    apply hcross_right (p₁ := v₁) (p₂ := v₄) (p₃ := v₂) (p₄ := v₃)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_34, ← quadArea_perm_23])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₄ - v₁) (v₂ - v₁) = c₃ := rfl
      linarith only [this, h3]
    · have : det2 (v₂ - v₄) (v₃ - v₄) = -c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₃ - v₂) (v₁ - v₂) = c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
    · have : det2 (v₁ - v₃) (v₄ - v₃) = -c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
  · -- (+, -, -, +) -> CCW is (v₁, v₂, v₄, v₃)!
    apply hcross_right (p₁ := v₁) (p₂ := v₂) (p₃ := v₄) (p₄ := v₃)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (quadArea_perm_34 v₁ v₂ v₃ v₄).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₂ - v₁) (v₄ - v₁) = -c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
    · have : det2 (v₄ - v₂) (v₃ - v₂) = c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₃ - v₄) (v₁ - v₄) = -c₂ := by dsimp [c₂, det2]; ring
      linarith only [this, h2]
    · have : det2 (v₁ - v₃) (v₂ - v₃) = c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]
  · -- (-, +, +, -) -> CCW is (v₁, v₃, v₄, v₂)!
    apply hcross_right (p₁ := v₁) (p₂ := v₃) (p₃ := v₄) (p₄ := v₂)
      (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
      (by rw [← quadArea_perm_23, ← quadArea_perm_34])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : det2 (v₃ - v₁) (v₄ - v₁) = c₂ := rfl
      linarith only [this, h2]
    · have : det2 (v₄ - v₃) (v₂ - v₃) = -c₁ := by dsimp [c₁, det2]; ring
      linarith only [this, h1]
    · have : det2 (v₂ - v₄) (v₁ - v₄) = c₃ := by dsimp [c₃, det2]; ring
      linarith only [this, h3]
    · have : det2 (v₁ - v₂) (v₃ - v₂) = -c₄ := by dsimp [c₄, det2]; ring
      linarith only [this, h4]

end KuperbergQuadrilateral
