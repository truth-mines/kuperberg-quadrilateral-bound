module

public import KuperbergQuadrilateral.PlanarArea
public import KuperbergQuadrilateral.MinQuadReduction

/-!
# Axis-Aligned Bounding Box, Excess Triangles, and Four-Trapezoid Touchpoint Bounds

Starting from a normalized planar convex body `K ⊆ ℝ × ℝ` (produced by
`MinQuadReduction.normalized_reduction_or_triangle`) with `[-1, 1]² ⊆ K`, the Cross Lemma
`∀ p ∈ K, |p.1| ≤ 1 ∨ |p.2| ≤ 1`, minimum circumscribed quadrilateral area at least `8`, and
contradiction hypothesis `volume K < ENNReal.ofReal (800 / 141)`, this file establishes:

* `NormalizedBody`: bundled normalized body with symmetry operations (`reflectX`, `reflectY`, `swapXY`).
* `BoxData` and `exists_oriented_box`: oriented axis-aligned bounding box `[a₁, b₁] × [a₂, b₂]`
  with touchpoints `(b₁, yE), (xN, b₂), (a₁, yW), (xS, a₂) ∈ K` satisfying
  `yE, xN, yW, xS ∈ [-1, 1]` and (after orienting) `a₁ + b₁ ≥ 0`, `a₂ + b₂ ≥ 0`.
* `volume_base5Set`: 5 interior-disjoint pieces inside `K` yield `x + y = 2s < 800 / 141`.
* `ne_excess_piece` and `coupled_ne_se_excess`: unified zero-casework excess-triangle bounds
  (eliminating `e_NE > 0` / `e_SE > 0` case splits via an exact algebraic identity and horizontal
  separation along `Y = yE`).
* `four_trapezoid_touchpoint_bounds`: all four trapezoids (`East-NE1`, `East-SE2`, `North-NE2`,
  `North-NW2`) give `|yE| < 1`, `|xN| < 1`, and the linear touchpoint inequalities
  `((b₁ - 1) - (xy - 8) / y) * |yE - my| ≤ D₀ + (xy - 8) / 2` and
  `((b₂ - 1) - (xy - 8) / x) * |xN - mx| ≤ D₀ + (xy - 8) / 2`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace KuperbergQuadrilateral

/-! ## Normalized Body and Axis Symmetries -/

/-- A normalized planar convex body under the contradiction hypothesis `volume K < 800 / 141`. -/
structure NormalizedBody (K : Set (ℝ × ℝ)) : Prop where
  hK : IsPlanarConvexBody K
  hbox : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ⊆ K
  hcross : ∀ p ∈ K, |p.1| ≤ 1 ∨ |p.2| ≤ 1
  hmin : ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ,
    K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) → 8 ≤ quadArea u₁ u₂ u₃ u₄
  hvol_lt : volume K < ENNReal.ofReal (800 / 141)

lemma NormalizedBody.mapIso {K : Set (ℝ × ℝ)} (N : NormalizedBody K)
    (T : Aff2) (hdet : |det2 T.u T.v| = 1)
    (hinvol : ∀ p, T.apply (T.apply p) = p)
    (hbox_pres : ∀ p ∈ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1), T.apply p ∈ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    (hcross_pres : ∀ p : ℝ × ℝ, (|p.1| ≤ 1 ∨ |p.2| ≤ 1) →
      (|(T.apply p).1| ≤ 1 ∨ |(T.apply p).2| ≤ 1)) :
    NormalizedBody (T.apply '' K) where
  hK := T.body_image N.hK
  hbox := by
    intro q hq
    exact ⟨T.apply q, N.hbox (hbox_pres q hq), hinvol q⟩
  hcross := by
    rintro _ ⟨p, hp, rfl⟩
    exact hcross_pres p (N.hcross p hp)
  hmin := by
    intro u₁ u₂ u₃ u₄ hu
    have hK_sub : K ⊆ convexHull ℝ ({T.apply u₁, T.apply u₂, T.apply u₃, T.apply u₄} : Set (ℝ × ℝ)) := by
      intro x hx
      have h1 : T.apply (T.apply x) ∈ T.apply '' convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) :=
        ⟨T.apply x, hu ⟨x, hx, rfl⟩, rfl⟩
      rw [hinvol, T.image_convexHull] at h1
      have himg : T.apply '' ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) =
          {T.apply u₁, T.apply u₂, T.apply u₃, T.apply u₄} := by
        ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩ <;> simp,
          by rintro (rfl | rfl | rfl | rfl)
             · exact ⟨u₁, Or.inl rfl, rfl⟩
             · exact ⟨u₂, Or.inr (Or.inl rfl), rfl⟩
             · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
             · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩⟩
      rwa [himg] at h1
    have hle := N.hmin _ _ _ _ hK_sub
    have hmap : quadArea (T.apply u₁) (T.apply u₂) (T.apply u₃) (T.apply u₄) =
        quadArea u₁ u₂ u₃ u₄ := by
      rw [T.quadArea_map, hdet, one_mul]
    linarith
  hvol_lt := by
    rw [T.volume_image, hdet, ENNReal.ofReal_one, one_mul]
    exact N.hvol_lt

def reflXAff : Aff2 := ⟨(0, 0), (-1, 0), (0, 1), by unfold det2; norm_num⟩
def reflYAff : Aff2 := ⟨(0, 0), (1, 0), (0, -1), by unfold det2; norm_num⟩
def swapXYAff : Aff2 := ⟨(0, 0), (0, 1), (1, 0), by unfold det2; norm_num⟩

lemma reflXAff_apply (p : ℝ × ℝ) : reflXAff.apply p = (-p.1, p.2) := by
  unfold Aff2.apply reflXAff mkLin2; ext <;> simp

lemma reflYAff_apply (p : ℝ × ℝ) : reflYAff.apply p = (p.1, -p.2) := by
  unfold Aff2.apply reflYAff mkLin2; ext <;> simp

lemma swapXYAff_apply (p : ℝ × ℝ) : swapXYAff.apply p = (p.2, p.1) := by
  unfold Aff2.apply swapXYAff mkLin2; ext <;> simp

lemma NormalizedBody.reflectX {K : Set (ℝ × ℝ)} (N : NormalizedBody K) :
    NormalizedBody (reflXAff.apply '' K) :=
  N.mapIso reflXAff (by unfold reflXAff det2; norm_num)
    (fun p => by simp [reflXAff_apply])
    (fun p hp => by rw [reflXAff_apply]; exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
    (fun p hp => by rw [reflXAff_apply]; simpa [abs_neg] using hp)

lemma NormalizedBody.reflectY {K : Set (ℝ × ℝ)} (N : NormalizedBody K) :
    NormalizedBody (reflYAff.apply '' K) :=
  N.mapIso reflYAff (by unfold reflYAff det2; norm_num)
    (fun p => by simp [reflYAff_apply])
    (fun p hp => by rw [reflYAff_apply]; exact ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)
    (fun p hp => by rw [reflYAff_apply]; simpa [abs_neg] using hp)

lemma NormalizedBody.swapXY {K : Set (ℝ × ℝ)} (N : NormalizedBody K) :
    NormalizedBody (swapXYAff.apply '' K) :=
  N.mapIso swapXYAff (by unfold swapXYAff det2; norm_num)
    (fun p => by simp [swapXYAff_apply])
    (fun p hp => by rw [swapXYAff_apply]; exact ⟨hp.2, hp.1⟩)
    (fun p hp => by rw [swapXYAff_apply]; exact hp.symm)

/-! ## Measure Additivity for Line-Separated Pieces -/

/-- Two sets separated by a non-degenerate affine line `a * X + b * Y = c` have null intersection. -/
lemma volume_inter_eq_zero_of_sep {A B : Set (ℝ × ℝ)} {a b c : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hA : ∀ p ∈ A, a * p.1 + b * p.2 ≤ c)
    (hB : ∀ p ∈ B, c ≤ a * p.1 + b * p.2) :
    volume (A ∩ B) = 0 := by
  apply measure_mono_null _ (volume_line_eq_zero (c := c) hab)
  intro p ⟨hpA, hpB⟩
  exact le_antisymm (hA p hpA) (hB p hpB)

/-- Convex half-plane invariance for `convexHull ℝ {v₁, v₂, v₃}`. -/
lemma halfplane_le_of_triple {v₁ v₂ v₃ : ℝ × ℝ} {a b c : ℝ}
    (h1 : a * v₁.1 + b * v₁.2 ≤ c) (h2 : a * v₂.1 + b * v₂.2 ≤ c) (h3 : a * v₃.1 + b * v₃.2 ≤ c) :
    ∀ p ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)), a * p.1 + b * p.2 ≤ c := by
  have hconv : Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ c} := by
    intro p hp q hq s t hs ht hst
    have hp' : a * p.1 + b * p.2 ≤ c := hp
    have hq' : a * q.1 + b * q.2 ≤ c := hq
    change a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) ≤ c
    have h1' := mul_le_mul_of_nonneg_left hp' hs
    have h2' := mul_le_mul_of_nonneg_left hq' ht
    have h3' : a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) =
        s * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) := by ring
    have h4' : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    linarith
  apply convexHull_min _ hconv
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with hq | hq | hq <;> rw [hq] <;> assumption

lemma halfplane_ge_of_triple {v₁ v₂ v₃ : ℝ × ℝ} {a b c : ℝ}
    (h1 : c ≤ a * v₁.1 + b * v₁.2) (h2 : c ≤ a * v₂.1 + b * v₂.2) (h3 : c ≤ a * v₃.1 + b * v₃.2) :
    ∀ p ∈ convexHull ℝ ({v₁, v₂, v₃} : Set (ℝ × ℝ)), c ≤ a * p.1 + b * p.2 := by
  intro p hp
  have := halfplane_le_of_triple (a := -a) (b := -b) (c := -c)
    (by linarith) (by linarith) (by linarith) p hp
  linarith

lemma measurableSet_rect (a₁ b₁ a₂ b₂ : ℝ) :
    MeasurableSet (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
  measurableSet_Icc.prod measurableSet_Icc

/-! ## Axis-Aligned Bounding Box and Base 5-Piece Decomposition -/

/-- Axis-aligned bounding box of a normalized body `K` with touchpoints in `[-1, 1]`. -/
structure BoxData (K : Set (ℝ × ℝ)) where
  a₁ : ℝ
  b₁ : ℝ
  a₂ : ℝ
  b₂ : ℝ
  yE : ℝ
  xN : ℝ
  yW : ℝ
  xS : ℝ
  hsub : K ⊆ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  hwE : (b₁, yE) ∈ K
  hwN : (xN, b₂) ∈ K
  hwW : (a₁, yW) ∈ K
  hwS : (xS, a₂) ∈ K
  ha1_le : a₁ ≤ -1
  hb1_ge : 1 ≤ b₁
  ha2_le : a₂ ≤ -1
  hb2_ge : 1 ≤ b₂
  hyE : |yE| ≤ 1
  hxN : |xN| ≤ 1
  hyW : |yW| ≤ 1
  hxS : |xS| ≤ 1

/-- Every normalized body admits an axis-aligned bounding box with all four touchpoints in `[-1, 1]`. -/
lemma exists_boxData {K : Set (ℝ × ℝ)} (N : NormalizedBody K) : Nonempty (BoxData K) := by
  have hne : K.Nonempty := ⟨(0, 0), N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  rcases N.hK.2.1.exists_isMinOn hne continuous_fst.continuousOn with ⟨pW, hpW, hminX⟩
  rcases N.hK.2.1.exists_isMaxOn hne continuous_fst.continuousOn with ⟨pE, hpE, hmaxX⟩
  rcases N.hK.2.1.exists_isMinOn hne continuous_snd.continuousOn with ⟨pS, hpS, hminY⟩
  rcases N.hK.2.1.exists_isMaxOn hne continuous_snd.continuousOn with ⟨pN, hpN, hmaxY⟩
  set a₁ := pW.1; set b₁ := pE.1; set a₂ := pS.2; set b₂ := pN.2
  have hsub : K ⊆ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun q hq =>
    ⟨⟨hminX hq, hmaxX hq⟩, ⟨hminY hq, hmaxY hq⟩⟩
  have hmem11 : ((1 : ℝ), (1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hmemm1 : ((-1 : ℝ), (-1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have ha1_le : a₁ ≤ -1 := (hsub hmemm1).1.1
  have hb1_ge : 1 ≤ b₁ := (hsub hmem11).1.2
  have ha2_le : a₂ ≤ -1 := (hsub hmemm1).2.1
  have hb2_ge : 1 ≤ b₂ := (hsub hmem11).2.2
  have hexE : ∃ yE, (b₁, yE) ∈ K ∧ |yE| ≤ 1 := by
    by_cases h1 : b₁ = 1
    · exact ⟨0, h1.symm ▸ N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
    · have hgt : 1 < b₁ := lt_of_le_of_ne hb1_ge (Ne.symm h1)
      have hc := N.hcross pE hpE
      have hnot : ¬|pE.1| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      exact ⟨pE.2, by simpa [b₁] using hpE, hc.resolve_left hnot⟩
  have hexW : ∃ yW, (a₁, yW) ∈ K ∧ |yW| ≤ 1 := by
    by_cases h1 : a₁ = -1
    · exact ⟨0, h1.symm ▸ N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
    · have hlt : a₁ < -1 := lt_of_le_of_ne ha1_le h1
      have hc := N.hcross pW hpW
      have hnot : ¬|pW.1| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
      exact ⟨pW.2, by simpa [a₁] using hpW, hc.resolve_left hnot⟩
  have hexN : ∃ xN, (xN, b₂) ∈ K ∧ |xN| ≤ 1 := by
    by_cases h1 : b₂ = 1
    · exact ⟨0, h1.symm ▸ N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
    · have hgt : 1 < b₂ := lt_of_le_of_ne hb2_ge (Ne.symm h1)
      have hc := N.hcross pN hpN
      have hnot : ¬|pN.2| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      exact ⟨pN.1, by simpa [b₂] using hpN, hc.resolve_right hnot⟩
  have hexS : ∃ xS, (xS, a₂) ∈ K ∧ |xS| ≤ 1 := by
    by_cases h1 : a₂ = -1
    · exact ⟨0, h1.symm ▸ N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
    · have hlt : a₂ < -1 := lt_of_le_of_ne ha2_le h1
      have hc := N.hcross pS hpS
      have hnot : ¬|pS.2| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
      exact ⟨pS.1, by simpa [a₂] using hpS, hc.resolve_right hnot⟩
  rcases hexE with ⟨yE, hwE, hyE⟩
  rcases hexW with ⟨yW, hwW, hyW⟩
  rcases hexN with ⟨xN, hwN, hxN⟩
  rcases hexS with ⟨xS, hwS, hxS⟩
  exact ⟨⟨a₁, b₁, a₂, b₂, yE, xN, yW, xS, hsub, hwE, hwN, hwW, hwS,
    ha1_le, hb1_ge, ha2_le, hb2_ge, hyE, hxN, hyW, hxS⟩⟩

/-- Reflect `X` and `Y` if needed so `0 ≤ a₁ + b₁` (`0 ≤ mx`) and `0 ≤ a₂ + b₂` (`0 ≤ my`). -/
lemma exists_oriented_box {K : Set (ℝ × ℝ)} (N : NormalizedBody K) :
    ∃ (K' : Set (ℝ × ℝ)) (_ : NormalizedBody K') (B : BoxData K'),
      0 ≤ B.a₁ + B.b₁ ∧ 0 ≤ B.a₂ + B.b₂ := by
  -- First orient X
  have hexX : ∃ (K₁ : Set (ℝ × ℝ)) (N₁ : NormalizedBody K₁) (B₁ : BoxData K₁), 0 ≤ B₁.a₁ + B₁.b₁ := by
    rcases exists_boxData N with ⟨B⟩
    by_cases hx : 0 ≤ B.a₁ + B.b₁
    · exact ⟨K, N, B, hx⟩
    · let BX : BoxData (reflXAff.apply '' K) :=
        ⟨-B.b₁, -B.a₁, B.a₂, B.b₂, B.yW, -B.xN, B.yE, -B.xS,
          by rintro _ ⟨p, hp, rfl⟩; have hp' := B.hsub hp; rw [reflXAff_apply]
             exact ⟨⟨by linarith [hp'.1.2], by linarith [hp'.1.1]⟩, hp'.2⟩,
          ⟨(B.a₁, B.yW), B.hwW, by rw [reflXAff_apply]⟩,
          ⟨(B.xN, B.b₂), B.hwN, by rw [reflXAff_apply]⟩,
          ⟨(B.b₁, B.yE), B.hwE, by rw [reflXAff_apply]⟩,
          ⟨(B.xS, B.a₂), B.hwS, by rw [reflXAff_apply]⟩,
          by linarith [B.hb1_ge], by linarith [B.ha1_le], B.ha2_le, B.hb2_ge,
          B.hyW, by simpa using B.hxN, B.hyE, by simpa using B.hxS⟩
      exact ⟨reflXAff.apply '' K, N.reflectX, BX, by dsimp [BX]; linarith⟩
  rcases hexX with ⟨K₁, N₁, B₁, hmx⟩
  -- Next orient Y (preserving X orientation)
  by_cases hy : 0 ≤ B₁.a₂ + B₁.b₂
  · exact ⟨K₁, N₁, B₁, hmx, hy⟩
  · let BY : BoxData (reflYAff.apply '' K₁) :=
      ⟨B₁.a₁, B₁.b₁, -B₁.b₂, -B₁.a₂, -B₁.yE, B₁.xS, -B₁.yW, B₁.xN,
        by rintro _ ⟨p, hp, rfl⟩; have hp' := B₁.hsub hp; rw [reflYAff_apply]
           exact ⟨hp'.1, ⟨by linarith [hp'.2.2], by linarith [hp'.2.1]⟩⟩,
        ⟨(B₁.b₁, B₁.yE), B₁.hwE, by rw [reflYAff_apply]⟩,
        ⟨(B₁.xS, B₁.a₂), B₁.hwS, by rw [reflYAff_apply]⟩,
        ⟨(B₁.a₁, B₁.yW), B₁.hwW, by rw [reflYAff_apply]⟩,
        ⟨(B₁.xN, B₁.b₂), B₁.hwN, by rw [reflYAff_apply]⟩,
        B₁.ha1_le, B₁.hb1_ge, by linarith [B₁.hb2_ge], by linarith [B₁.ha2_le],
        by simpa using B₁.hyE, B₁.hxS, by simpa using B₁.hyW, B₁.hxN⟩
    exact ⟨reflYAff.apply '' K₁, N₁.reflectY, BY, hmx, by dsimp [BY]; linarith⟩

/-- The 5 interior-disjoint base pieces inside `K`: center square `[-1, 1]²` plus the four
cardinal touchpoint triangles `T_E, T_W, T_N, T_S`. -/
def base5Set {K : Set (ℝ × ℝ)} (B : BoxData K) : Set (ℝ × ℝ) :=
  (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∪
  convexHull ℝ ({(1, -1), (1, 1), (B.b₁, B.yE)} : Set (ℝ × ℝ)) ∪
  convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, B.yW)} : Set (ℝ × ℝ)) ∪
  convexHull ℝ ({(-1, 1), (1, 1), (B.xN, B.b₂)} : Set (ℝ × ℝ)) ∪
  convexHull ℝ ({(-1, -1), (1, -1), (B.xS, B.a₂)} : Set (ℝ × ℝ))

lemma base5Set_subset {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K) :
    base5Set B ⊆ K := by
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have h1m : ((1 : ℝ), (-1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hm1 : ((-1 : ℝ), (1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hmm : ((-1 : ℝ), (-1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have htri : ∀ {u v w : ℝ × ℝ}, u ∈ K → v ∈ K → w ∈ K →
      convexHull ℝ ({u, v, w} : Set (ℝ × ℝ)) ⊆ K := fun hu hv hw =>
    convexHull_min (by intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
                       rcases hq with rfl | rfl | rfl <;> assumption) N.hK.1
  unfold base5Set
  refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset N.hbox
    (htri h1m h11 B.hwE)) (htri hmm hm1 B.hwW)) (htri hm1 h11 B.hwN)) (htri hmm h1m B.hwS)

lemma volume_base5Set {K : Set (ℝ × ℝ)} (B : BoxData K) :
    volume (base5Set B) = ENNReal.ofReal ((B.b₁ - B.a₁) + (B.b₂ - B.a₂)) := by
  set P : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  set TE := convexHull ℝ ({(1, -1), (1, 1), (B.b₁, B.yE)} : Set (ℝ × ℝ))
  set TW := convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, B.yW)} : Set (ℝ × ℝ))
  set TN := convexHull ℝ ({(-1, 1), (1, 1), (B.xN, B.b₂)} : Set (ℝ × ℝ))
  set TS := convexHull ℝ ({(-1, -1), (1, -1), (B.xS, B.a₂)} : Set (ℝ × ℝ))
  have hyE := abs_le.mp B.hyE
  have hyW := abs_le.mp B.hyW
  have hxN := abs_le.mp B.hxN
  have hxS := abs_le.mp B.hxS
  -- Step 1: P (X ≤ 1) ∪ TE (X ≥ 1)
  have hv1 : volume (P ∪ TE) = volume P + volume TE := by
    apply volume_union_of_sep (a := 1) (b := 0) (c := 1) (Or.inl one_ne_zero)
      (measurableSet_convexHull_triple _ _ _)
    · intro p hp; simp [hp.1.2]
    · intro p hp
      exact halfplane_ge_of_triple (a := 1) (b := 0) (c := 1)
        (by norm_num) (by norm_num) (by dsimp; linarith [B.hb1_ge]) p hp
  -- Step 2: (P ∪ TE) (X ≥ -1) ∪ TW (X ≤ -1)
  have hv2 : volume ((P ∪ TE) ∪ TW) = volume (P ∪ TE) + volume TW := by
    rw [Set.union_comm]
    have := volume_union_of_sep (A := TW) (B := P ∪ TE) (a := 1) (b := 0) (c := -1) (Or.inl one_ne_zero)
      ((measurableSet_rect (-1) 1 (-1) 1).union (measurableSet_convexHull_triple _ _ _))
      (fun p hp => halfplane_le_of_triple (a := 1) (b := 0) (c := -1)
        (by norm_num) (by norm_num) (by dsimp; linarith [B.ha1_le]) p hp)
      (fun p hp => by
        rcases hp with hp | hp
        · simp [hp.1.1]
        · exact halfplane_ge_of_triple (a := 1) (b := 0) (c := -1)
            (by norm_num) (by norm_num) (by dsimp; linarith [B.hb1_ge]) p hp)
    rw [this, add_comm]
  -- Step 3: ((P ∪ TE) ∪ TW) (Y ≤ 1) ∪ TN (Y ≥ 1)
  have hH_le1 : ∀ p ∈ ((P ∪ TE) ∪ TW), 0 * p.1 + 1 * p.2 ≤ 1 := by
    intro p hp
    rcases hp with (hp | hp) | hp
    · simp [hp.2.2]
    · exact halfplane_le_of_triple (a := 0) (b := 1) (c := 1)
        (by norm_num) (by norm_num) (by dsimp; linarith [hyE.2]) p hp
    · exact halfplane_le_of_triple (a := 0) (b := 1) (c := 1)
        (by norm_num) (by norm_num) (by dsimp; linarith [hyW.2]) p hp
  have hv3 : volume (((P ∪ TE) ∪ TW) ∪ TN) = volume ((P ∪ TE) ∪ TW) + volume TN :=
    volume_union_of_sep (a := 0) (b := 1) (c := 1) (Or.inr one_ne_zero)
      (measurableSet_convexHull_triple _ _ _) hH_le1
      (fun p hp => halfplane_ge_of_triple (a := 0) (b := 1) (c := 1)
        (by norm_num) (by norm_num) (by dsimp; linarith [B.hb2_ge]) p hp)
  -- Step 4: (H ∪ TN) (Y ≥ -1) ∪ TS (Y ≤ -1)
  have hHTN_ge : ∀ p ∈ (((P ∪ TE) ∪ TW) ∪ TN), -1 ≤ 0 * p.1 + 1 * p.2 := by
    intro p hp
    rcases hp with ((hp | hp) | hp) | hp
    · simp [hp.2.1]
    · exact halfplane_ge_of_triple (a := 0) (b := 1) (c := -1)
        (by norm_num) (by norm_num) (by dsimp; linarith [hyE.1]) p hp
    · exact halfplane_ge_of_triple (a := 0) (b := 1) (c := -1)
        (by norm_num) (by norm_num) (by dsimp; linarith [hyW.1]) p hp
    · exact halfplane_ge_of_triple (a := 0) (b := 1) (c := -1)
        (by norm_num) (by norm_num) (by dsimp; linarith [B.hb2_ge]) p hp
  have hv4 : volume ((((P ∪ TE) ∪ TW) ∪ TN) ∪ TS) = volume (((P ∪ TE) ∪ TW) ∪ TN) + volume TS := by
    rw [Set.union_comm]
    have := volume_union_of_sep (A := TS) (B := ((P ∪ TE) ∪ TW) ∪ TN)
      (a := 0) (b := 1) (c := -1) (Or.inr one_ne_zero)
      ((((measurableSet_rect (-1) 1 (-1) 1).union (measurableSet_convexHull_triple _ _ _)).union
        (measurableSet_convexHull_triple _ _ _)).union (measurableSet_convexHull_triple _ _ _))
      (fun p hp => halfplane_le_of_triple (a := 0) (b := 1) (c := -1)
        (by norm_num) (by norm_num) (by dsimp; linarith [B.ha2_le]) p hp)
      hHTN_ge
    rw [this, add_comm]
  -- Evaluate each of the 5 areas explicitly.
  have hP : volume P = ENNReal.ofReal 4 := by
    rw [volume_rect (by norm_num)]; norm_num
  have hTE : volume TE = ENNReal.ofReal (B.b₁ - 1) := by
    rw [volume_triangle]; congr 1
    unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
    have : (1 - 1) * (B.yE - -1) - (1 - -1) * (B.b₁ - 1) = -(2 * (B.b₁ - 1)) := by ring
    rw [this, abs_neg, abs_of_nonneg (by linarith [B.hb1_ge])]; ring
  have hTW : volume TW = ENNReal.ofReal (-B.a₁ - 1) := by
    rw [volume_triangle]; congr 1
    unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
    have : (-1 - -1) * (B.yW - -1) - (1 - -1) * (B.a₁ - -1) = 2 * (-B.a₁ - 1) := by ring
    rw [this, abs_of_nonneg (by linarith [B.ha1_le])]; ring
  have hTN : volume TN = ENNReal.ofReal (B.b₂ - 1) := by
    rw [volume_triangle]; congr 1
    unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
    have : (1 - -1) * (B.b₂ - 1) - (1 - 1) * (B.xN - -1) = 2 * (B.b₂ - 1) := by ring
    rw [this, abs_of_nonneg (by linarith [B.hb2_ge])]; ring
  have hTS : volume TS = ENNReal.ofReal (-B.a₂ - 1) := by
    rw [volume_triangle]; congr 1
    unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
    have : (1 - -1) * (B.a₂ - -1) - (-1 - -1) * (B.xS - -1) = -(2 * (-B.a₂ - 1)) := by ring
    rw [this, abs_neg, abs_of_nonneg (by linarith [B.ha2_le])]; ring
  change volume ((((P ∪ TE) ∪ TW) ∪ TN) ∪ TS) = _
  rw [hv4, hv3, hv2, hv1, hP, hTE, hTW, hTN, hTS,
    ← ENNReal.ofReal_add (by norm_num) (by linarith [B.hb1_ge]),
    ← ENNReal.ofReal_add (by linarith [B.hb1_ge]) (by linarith [B.ha1_le]),
    ← ENNReal.ofReal_add (by linarith [B.hb1_ge, B.ha1_le]) (by linarith [B.hb2_ge]),
    ← ENNReal.ofReal_add (by linarith [B.hb1_ge, B.ha1_le, B.hb2_ge]) (by linarith [B.ha2_le])]
  congr 1; ring

/-- Basic bounding-box inequalities: `x * y ≥ 8`, `x + y < 800 / 141`, and `b₁, b₂ > 13 / 10`. -/
lemma box_basic_bounds {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hmx : 0 ≤ B.a₁ + B.b₁) (hmy : 0 ≤ B.a₂ + B.b₂) :
    8 ≤ (B.b₁ - B.a₁) * (B.b₂ - B.a₂) ∧
    (B.b₁ - B.a₁) + (B.b₂ - B.a₂) < 800 / 141 ∧
    (13 / 10 : ℝ) < B.b₁ ∧ (13 / 10 : ℝ) < B.b₂ := by
  have hxy : 8 ≤ (B.b₁ - B.a₁) * (B.b₂ - B.a₂) := by
    have hsub : K ⊆ convexHull ℝ ({(B.a₁, B.a₂), (B.b₁, B.a₂), (B.b₁, B.b₂), (B.a₁, B.b₂)} : Set (ℝ × ℝ)) := by
      rw [← rect_eq_convexHull_corners (by linarith [B.ha1_le, B.hb1_ge]) (by linarith [B.ha2_le, B.hb2_ge])]
      exact B.hsub
    have hmin := N.hmin _ _ _ _ hsub
    have harea : quadArea (B.a₁, B.a₂) (B.b₁, B.a₂) (B.b₁, B.b₂) (B.a₁, B.b₂) =
        (B.b₁ - B.a₁) * (B.b₂ - B.a₂) := by
      have hv : volume (convexHull ℝ ({(B.a₁, B.a₂), (B.b₁, B.a₂), (B.b₁, B.b₂), (B.a₁, B.b₂)} : Set (ℝ × ℝ))) =
          ENNReal.ofReal ((B.b₁ - B.a₁) * (B.b₂ - B.a₂)) := by
        rw [← rect_eq_convexHull_corners (by linarith [B.ha1_le, B.hb1_ge]) (by linarith [B.ha2_le, B.hb2_ge]),
          volume_rect (by linarith [B.ha1_le, B.hb1_ge])]
      rw [volume_quad_formula] at hv
      exact (ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _)
        (mul_nonneg (by linarith [B.ha1_le, B.hb1_ge]) (by linarith [B.ha2_le, B.hb2_ge]))).mp hv
    linarith
  have hsum : (B.b₁ - B.a₁) + (B.b₂ - B.a₂) < 800 / 141 := by
    have hvol : ENNReal.ofReal ((B.b₁ - B.a₁) + (B.b₂ - B.a₂)) < ENNReal.ofReal (800 / 141) := by
      rw [← volume_base5Set B]
      exact lt_of_le_of_lt (measure_mono (base5Set_subset N B)) N.hvol_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hvol
  -- If x ≤ 2.6 then y ≥ 8 / 2.6 > 3.0769, contradicting x + y < 800 / 141 ≈ 5.6738; likewise for y.
  have hx_gt : (26 / 10 : ℝ) < B.b₁ - B.a₁ := by
    by_contra hle; push Not at hle
    have hx_pos : 0 < B.b₁ - B.a₁ := by linarith [B.ha1_le, B.hb1_ge]
    nlinarith
  have hy_gt : (26 / 10 : ℝ) < B.b₂ - B.a₂ := by
    by_contra hle; push Not at hle
    have hy_pos : 0 < B.b₂ - B.a₂ := by linarith [B.ha2_le, B.hb2_ge]
    nlinarith
  exact ⟨hxy, hsum, by linarith, by linarith⟩

/-! ## Unified Zero-Casework NE Excess Piece Construction -/

/-- Exact NE excess region inside `K ∩ {Y ≥ yE}` disjoint (up to null lines) from `base5Set B`,
achieving area at least `Δ / 2` where `Δ` bounds both the `NE1` and `NE2` linear forms at `p ∈ K`.
Works identically whether `2 e_NE = (b₁ - 1)(b₂ - 1) - (1 - yE)(1 - xN)` is positive or nonpositive. -/
lemma ne_excess_piece {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hb1 : 1 < B.b₁) (hb2 : 1 < B.b₂) (p : ℝ × ℝ) (hp : p ∈ K) :
    ∃ (E : Set (ℝ × ℝ)) (Δ : ℝ),
      MeasurableSet E ∧ E ⊆ K ∧
      (∀ q ∈ E, B.yE ≤ q.2) ∧
      volume (base5Set B ∩ E) = 0 ∧
      0 ≤ Δ ∧
      volume E = ENNReal.ofReal (Δ / 2) ∧
      (B.b₂ - 1) * p.1 + (1 - B.xN) * p.2 ≤ B.b₂ - B.xN + Δ ∧
      (1 - B.yE) * p.1 + (B.b₁ - 1) * p.2 ≤ B.b₁ - B.yE + Δ := by
  have hyE := abs_le.mp B.hyE
  have hxN := abs_le.mp B.hxN
  have hyW := abs_le.mp B.hyW
  have hxS := abs_le.mp B.hxS
  have hpbox := B.hsub hp
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ K := N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  set f1 : ℝ × ℝ → ℝ := fun q => (1 - B.yE) * q.1 + (B.b₁ - 1) * q.2 - (B.b₁ - B.yE)
  set f2 : ℝ × ℝ → ℝ := fun q => (B.b₂ - 1) * q.1 + (1 - B.xN) * q.2 - (B.b₂ - B.xN)
  set e2 : ℝ := (B.b₁ - 1) * (B.b₂ - 1) - (1 - B.yE) * (1 - B.xN)
  have hf1_base_noN : ∀ q ∈ ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∪
      convexHull ℝ ({(1, -1), (1, 1), (B.b₁, B.yE)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, B.yW)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(-1, -1), (1, -1), (B.xS, B.a₂)} : Set (ℝ × ℝ))),
      (1 - B.yE) * q.1 + (B.b₁ - 1) * q.2 ≤ B.b₁ - B.yE := by
    intro q hq
    rcases hq with ((hq | hq) | hq) | hq
    · nlinarith [hq.1.2, hq.2.2, hyE.2]
    · exact halfplane_le_of_triple (by nlinarith) (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl) q hq
    · exact halfplane_le_of_triple (by nlinarith [hyE.2]) (by nlinarith [hyE.2])
        (by nlinarith [B.ha1_le, hyE.2, hyW.2]) q hq
    · exact halfplane_le_of_triple (by nlinarith [hyE.2]) (by nlinarith)
        (by nlinarith [B.ha2_le, hyE.2, hxS.2]) q hq
  have hf2_base_noE : ∀ q ∈ ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∪
      convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, B.yW)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(-1, 1), (1, 1), (B.xN, B.b₂)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(-1, -1), (1, -1), (B.xS, B.a₂)} : Set (ℝ × ℝ))),
      (B.b₂ - 1) * q.1 + (1 - B.xN) * q.2 ≤ B.b₂ - B.xN := by
    intro q hq
    rcases hq with ((hq | hq) | hq) | hq
    · nlinarith [hq.1.2, hq.2.2, hxN.2]
    · exact halfplane_le_of_triple (by nlinarith [hxN.2]) (by nlinarith [hxN.2])
        (by nlinarith [B.ha1_le, hxN.2, hyW.2]) q hq
    · exact halfplane_le_of_triple (by nlinarith) (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl) q hq
    · exact halfplane_le_of_triple (by nlinarith [hxN.2]) (by nlinarith [hxN.2])
        (by nlinarith [B.ha2_le, hxN.2, hxS.2]) q hq
  -- Helper: measure of intersection of base5Set with any set E separated from each piece
  have hnull_base5 : ∀ {E : Set (ℝ × ℝ)},
      (∀ q ∈ E, B.b₁ - B.yE ≤ (1 - B.yE) * q.1 + (B.b₁ - 1) * q.2) →
      (∀ q ∈ E, B.b₂ - B.xN ≤ (B.b₂ - 1) * q.1 + (1 - B.xN) * q.2) →
      volume (base5Set B ∩ E) = 0 := by
    intro E hE1 hE2
    set S1 := (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∪
      convexHull ℝ ({(1, -1), (1, 1), (B.b₁, B.yE)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, B.yW)} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({(-1, -1), (1, -1), (B.xS, B.a₂)} : Set (ℝ × ℝ))
    set TN := convexHull ℝ ({(-1, 1), (1, 1), (B.xN, B.b₂)} : Set (ℝ × ℝ))
    have hsub_u : base5Set B ∩ E ⊆ (S1 ∩ E) ∪ (TN ∩ E) := by
      intro q ⟨hqB, hqE⟩
      unfold base5Set at hqB
      rcases hqB with (((h | h) | h) | h) | h
      · exact Or.inl ⟨Or.inl (Or.inl (Or.inl h)), hqE⟩
      · exact Or.inl ⟨Or.inl (Or.inl (Or.inr h)), hqE⟩
      · exact Or.inl ⟨Or.inl (Or.inr h), hqE⟩
      · exact Or.inr ⟨h, hqE⟩
      · exact Or.inl ⟨Or.inr h, hqE⟩
    have h01 : volume (S1 ∩ E) = 0 :=
      volume_inter_eq_zero_of_sep (Or.inr (by linarith : B.b₁ - 1 ≠ 0)) hf1_base_noN hE1
    have h02 : volume (TN ∩ E) = 0 :=
      volume_inter_eq_zero_of_sep (Or.inl (by linarith : B.b₂ - 1 ≠ 0))
        (fun q hq => hf2_base_noE q (Or.inl (Or.inr hq))) hE2
    exact measure_mono_null hsub_u (measure_union_null h01 h02)
  by_cases he : 0 < e2
  · -- Case 1: e2 > 0 (corner triangle C_NE = conv{(1,1), wE, wN} has area e2/2 > 0)
    set CNE := convexHull ℝ ({(1, 1), (B.b₁, B.yE), (B.xN, B.b₂)} : Set (ℝ × ℝ))
    have hCNE_sub : CNE ⊆ K := convexHull_min (by
      intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl; exact h11; exact B.hwE; exact B.hwN) N.hK.1
    have hCNE_y : ∀ q ∈ CNE, B.yE ≤ q.2 :=
      fun q hq => by
        have := halfplane_ge_of_triple (a := 0) (b := 1) (c := B.yE)
          (by dsimp; linarith [hyE.2]) (by dsimp; linarith) (by dsimp; linarith [hyE.2, hb2]) q hq
        linarith
    have hCNE_f1 : ∀ q ∈ CNE, B.b₁ - B.yE ≤ (1 - B.yE) * q.1 + (B.b₁ - 1) * q.2 :=
      halfplane_ge_of_triple (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
        (by dsimp [e2] at he; nlinarith)
    have hCNE_f2 : ∀ q ∈ CNE, B.b₂ - B.xN ≤ (B.b₂ - 1) * q.1 + (1 - B.xN) * q.2 :=
      halfplane_ge_of_triple (by ring_nf; exact le_rfl) (by dsimp [e2] at he; nlinarith)
        (by ring_nf; exact le_rfl)
    have hCNE_vol : volume CNE = ENNReal.ofReal (e2 / 2) := by
      rw [volume_triangle]; congr 1
      unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
      have : (B.b₁ - 1) * (B.b₂ - 1) - (B.yE - 1) * (B.xN - 1) = e2 := by dsimp [e2]; ring
      rw [this, abs_of_pos he]
    -- Chord linear functional Lc(q) = (b₂ - yE)*(q.1 - xN) + (b₁ - xN)*(q.2 - b₂)
    set Lc : ℝ := (B.b₂ - B.yE) * (p.1 - B.xN) + (B.b₁ - B.xN) * (p.2 - B.b₂)
    have hb1xN : 0 < B.b₁ - B.xN := by linarith [hxN.2]
    have hb2yE : 0 < B.b₂ - B.yE := by linarith [hyE.2]
    -- Exact algebraic identities connecting f2(p), f1(p) to e2 and Lc!
    have hid2 : (B.b₁ - B.xN) * (f2 p - e2) = (1 - B.xN) * Lc + e2 * (p.1 - B.b₁) := by
      dsimp [f2, e2, Lc]; ring
    have hid1 : (B.b₂ - B.yE) * (f1 p - e2) = (1 - B.yE) * Lc + e2 * (p.2 - B.b₂) := by
      dsimp [f1, e2, Lc]; ring
    by_cases hLc : 0 < Lc
    · -- Attach chord excess triangle Δ_NE = conv{wE, wN, p} above the chord!
      set DNE := convexHull ℝ ({(B.b₁, B.yE), (B.xN, B.b₂), p} : Set (ℝ × ℝ))
      have hDNE_sub : DNE ⊆ K := convexHull_min (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl; exact B.hwE; exact B.hwN; exact hp) N.hK.1
      have hpy : B.yE ≤ p.2 := by
        have h1 : (B.b₁ - B.xN) * (p.2 - B.yE) = Lc + (B.b₂ - B.yE) * (B.b₁ - p.1) := by
          dsimp [Lc]; ring
        have h2 : 0 ≤ (B.b₂ - B.yE) * (B.b₁ - p.1) := mul_nonneg hb2yE.le (by linarith [hpbox.1.2])
        nlinarith
      have hDNE_y : ∀ q ∈ DNE, B.yE ≤ q.2 :=
        fun q hq => by
          have := halfplane_ge_of_triple (a := 0) (b := 1) (c := B.yE)
            (by dsimp; linarith) (by dsimp; linarith [hyE.2, hb2]) (by linarith [hpy]) q hq
          linarith
      have hDNE_vol : volume DNE = ENNReal.ofReal (Lc / 2) := by
        rw [volume_triangle]; congr 1
        unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
        have : (B.xN - B.b₁) * (p.2 - B.yE) - (B.b₂ - B.yE) * (p.1 - B.b₁) = -Lc := by
          dsimp [Lc]; ring
        rw [this, abs_neg, abs_of_pos hLc]
      -- Chord line (b₂ - yE) X + (b₁ - xN) Y = b₂*b₁ - yE*xN? Check value at wE and wN:
      -- (b₂ - yE) * xN + (b₁ - xN) * b₂ = b₁*b₂ - yE*xN!
      set cChord : ℝ := (B.b₂ - B.yE) * B.xN + (B.b₁ - B.xN) * B.b₂
      have hDNE_chord : ∀ q ∈ DNE, cChord ≤ (B.b₂ - B.yE) * q.1 + (B.b₁ - B.xN) * q.2 :=
        halfplane_ge_of_triple (by dsimp [cChord]; ring_nf; exact le_rfl)
          (by dsimp [cChord]; ring_nf; exact le_rfl) (by dsimp [cChord, Lc] at hLc ⊢; linarith)
      have hCNE_chord : ∀ q ∈ CNE, (B.b₂ - B.yE) * q.1 + (B.b₁ - B.xN) * q.2 ≤ cChord :=
        halfplane_le_of_triple (by dsimp [cChord, e2] at he ⊢; nlinarith)
          (by dsimp [cChord]; ring_nf; exact le_rfl) (by dsimp [cChord]; ring_nf; exact le_rfl)
      have hbase_chord : ∀ q ∈ base5Set B, (B.b₂ - B.yE) * q.1 + (B.b₁ - B.xN) * q.2 ≤ cChord := by
        have h11_c : (B.b₂ - B.yE) * 1 + (B.b₁ - B.xN) * 1 ≤ cChord := by
          dsimp [cChord, e2] at he ⊢; nlinarith
        intro q hq
        unfold base5Set at hq
        rcases hq with (((h | h) | h) | h) | h
        · nlinarith [h.1.2, h.2.2]
        · exact halfplane_le_of_triple (by nlinarith) h11_c (by dsimp [cChord]; ring_nf; exact le_rfl) q h
        · exact halfplane_le_of_triple (by nlinarith) (by nlinarith)
            (by nlinarith [B.ha1_le, hyW.2]) q h
        · exact halfplane_le_of_triple (by nlinarith) h11_c (by dsimp [cChord]; ring_nf; exact le_rfl) q h
        · exact halfplane_le_of_triple (by nlinarith) (by nlinarith)
            (by nlinarith [B.ha2_le, hxS.2]) q h
      have hvol_union : volume (CNE ∪ DNE) = ENNReal.ofReal ((e2 + Lc) / 2) := by
        rw [volume_union_of_sep (Or.inl hb2yE.ne') (measurableSet_convexHull_triple _ _ _)
          hCNE_chord hDNE_chord, hCNE_vol, hDNE_vol, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      have hnull_both : volume (base5Set B ∩ (CNE ∪ DNE)) = 0 := by
        rw [Set.inter_union_distrib_left]
        exact measure_union_null (hnull_base5 hCNE_f1 hCNE_f2)
          (volume_inter_eq_zero_of_sep (Or.inl hb2yE.ne') hbase_chord hDNE_chord)
      have hf2_le : (B.b₂ - 1) * p.1 + (1 - B.xN) * p.2 ≤ B.b₂ - B.xN + (e2 + Lc) := by
        have h1 : (B.b₁ - B.xN) * (f2 p - e2) ≤ (B.b₁ - B.xN) * Lc := by
          rw [hid2]
          have h2 : e2 * (p.1 - B.b₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by linarith [hpbox.1.2])
          nlinarith [hb1]
        have h3 : f2 p - e2 ≤ Lc := le_of_mul_le_mul_left h1 hb1xN
        dsimp [f2] at h3; linarith
      have hf1_le : (1 - B.yE) * p.1 + (B.b₁ - 1) * p.2 ≤ B.b₁ - B.yE + (e2 + Lc) := by
        have h1 : (B.b₂ - B.yE) * (f1 p - e2) ≤ (B.b₂ - B.yE) * Lc := by
          rw [hid1]
          have h2 : e2 * (p.2 - B.b₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by linarith [hpbox.2.2])
          nlinarith [hb2]
        have h3 : f1 p - e2 ≤ Lc := le_of_mul_le_mul_left h1 hb2yE
        dsimp [f1] at h3; linarith
      exact ⟨CNE ∪ DNE, e2 + Lc,
        (measurableSet_convexHull_triple _ _ _).union (measurableSet_convexHull_triple _ _ _),
        Set.union_subset hCNE_sub hDNE_sub,
        fun q hq => hq.elim (hCNE_y q) (hDNE_y q),
        hnull_both, by linarith, hvol_union, hf2_le, hf1_le⟩
    · -- Lc ≤ 0: CNE alone suffices with Δ = e2.
      push Not at hLc
      have hf2_le : (B.b₂ - 1) * p.1 + (1 - B.xN) * p.2 ≤ B.b₂ - B.xN + e2 := by
        have h1 : (B.b₁ - B.xN) * (f2 p - e2) ≤ 0 := by
          rw [hid2]
          have h2 : (1 - B.xN) * Lc ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hxN.2]) hLc
          have h3 : e2 * (p.1 - B.b₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by linarith [hpbox.1.2])
          linarith
        have h4 : f2 p - e2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hb1xN
        dsimp [f2] at h4; linarith
      have hf1_le : (1 - B.yE) * p.1 + (B.b₁ - 1) * p.2 ≤ B.b₁ - B.yE + e2 := by
        have h1 : (B.b₂ - B.yE) * (f1 p - e2) ≤ 0 := by
          rw [hid1]
          have h2 : (1 - B.yE) * Lc ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hyE.2]) hLc
          have h3 : e2 * (p.2 - B.b₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by linarith [hpbox.2.2])
          linarith
        have h4 : f1 p - e2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hb2yE
        dsimp [f1] at h4; linarith
      exact ⟨CNE, e2, measurableSet_convexHull_triple _ _ _, hCNE_sub, hCNE_y,
        hnull_base5 hCNE_f1 hCNE_f2, he.le, hCNE_vol, hf2_le, hf1_le⟩
  · -- Case 2: e2 ≤ 0. Both f1 ≤ 0 and f2 ≤ 0 hold on all of base5Set B.
    push Not at he
    have hf2_base_all : ∀ q ∈ base5Set B, (B.b₂ - 1) * q.1 + (1 - B.xN) * q.2 ≤ B.b₂ - B.xN := by
      intro q hq
      unfold base5Set at hq
      rcases hq with (((h | h) | h) | h) | h
      · exact hf2_base_noE q (Or.inl (Or.inl (Or.inl h)))
      · exact halfplane_le_of_triple (by nlinarith [hxN.2]) (by ring_nf; exact le_rfl)
          (by dsimp [e2] at he; nlinarith) q h
      · exact hf2_base_noE q (Or.inl (Or.inl (Or.inr h)))
      · exact hf2_base_noE q (Or.inl (Or.inr h))
      · exact hf2_base_noE q (Or.inr h)
    have hf1_base_all : ∀ q ∈ base5Set B, (1 - B.yE) * q.1 + (B.b₁ - 1) * q.2 ≤ B.b₁ - B.yE := by
      intro q hq
      unfold base5Set at hq
      rcases hq with (((h | h) | h) | h) | h
      · exact hf1_base_noN q (Or.inl (Or.inl (Or.inl h)))
      · exact hf1_base_noN q (Or.inl (Or.inl (Or.inr h)))
      · exact hf1_base_noN q (Or.inl (Or.inr h))
      · exact halfplane_le_of_triple (by nlinarith [hyE.2]) (by ring_nf; exact le_rfl)
          (by dsimp [e2] at he; nlinarith) q h
      · exact hf1_base_noN q (Or.inr h)
    by_cases h12 : f1 p ≤ f2 p
    · -- max(f1 p, f2 p) = f2 p
      by_cases hf2p : 0 < f2 p
      · set D2 := convexHull ℝ ({(1, 1), (B.xN, B.b₂), p} : Set (ℝ × ℝ))
        have hD2_sub : D2 ⊆ K := convexHull_min (by
          intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl; exact h11; exact B.hwN; exact hp) N.hK.1
        have hpy : B.yE ≤ p.2 := by
          have h1 : f2 p = e2 + (B.b₂ - 1) * (p.1 - B.b₁) + (1 - B.xN) * (p.2 - B.yE) := by
            dsimp [f2, e2]; ring
          have h2 : (B.b₂ - 1) * (p.1 - B.b₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hpbox.1.2])
          have h3 : 0 < (1 - B.xN) * (p.2 - B.yE) := by linarith
          by_contra hlt; push Not at hlt
          have : (1 - B.xN) * (p.2 - B.yE) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hxN.2]) (by linarith)
          linarith
        have hD2_y : ∀ q ∈ D2, B.yE ≤ q.2 :=
          fun q hq => by
            have := halfplane_ge_of_triple (a := 0) (b := 1) (c := B.yE)
              (by dsimp; linarith [hyE.2]) (by dsimp; linarith [hyE.2, hb2]) (by linarith [hpy]) q hq
            linarith
        have hD2_f2 : ∀ q ∈ D2, B.b₂ - B.xN ≤ (B.b₂ - 1) * q.1 + (1 - B.xN) * q.2 :=
          halfplane_ge_of_triple (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
            (by dsimp [f2] at hf2p; linarith)
        have hD2_vol : volume D2 = ENNReal.ofReal (f2 p / 2) := by
          rw [volume_triangle]; congr 1
          unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
          have : (B.xN - 1) * (p.2 - 1) - (B.b₂ - 1) * (p.1 - 1) = -f2 p := by dsimp [f2]; ring
          rw [this, abs_neg, abs_of_pos hf2p]
        exact ⟨D2, f2 p, measurableSet_convexHull_triple _ _ _, hD2_sub, hD2_y,
          volume_inter_eq_zero_of_sep (Or.inl (by linarith : B.b₂ - 1 ≠ 0)) hf2_base_all hD2_f2,
          hf2p.le, hD2_vol, by dsimp [f2]; linarith, by dsimp [f1, f2] at h12 ⊢; linarith⟩
      · push Not at hf2p
        exact ⟨∅, 0, MeasurableSet.empty, Set.empty_subset _, fun _ h => h.elim,
          by simp, le_rfl, by simp, by dsimp [f2] at hf2p; linarith,
          by dsimp [f1, f2] at h12 hf2p ⊢; linarith⟩
    · -- f2 p < f1 p, so max = f1 p
      push Not at h12
      by_cases hf1p : 0 < f1 p
      · set D1 := convexHull ℝ ({(1, 1), (B.b₁, B.yE), p} : Set (ℝ × ℝ))
        have hD1_sub : D1 ⊆ K := convexHull_min (by
          intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl; exact h11; exact B.hwE; exact hp) N.hK.1
        have hpy : B.yE ≤ p.2 := by
          have h1 : f1 p = (1 - B.yE) * (p.1 - B.b₁) + (B.b₁ - 1) * (p.2 - B.yE) := by
            dsimp [f1]; ring
          have h2 : (1 - B.yE) * (p.1 - B.b₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hyE.2]) (by linarith [hpbox.1.2])
          nlinarith
        have hD1_y : ∀ q ∈ D1, B.yE ≤ q.2 :=
          fun q hq => by
            have := halfplane_ge_of_triple (a := 0) (b := 1) (c := B.yE)
              (by dsimp; linarith [hyE.2]) (by dsimp; linarith) (by linarith [hpy]) q hq
            linarith
        have hD1_f1 : ∀ q ∈ D1, B.b₁ - B.yE ≤ (1 - B.yE) * q.1 + (B.b₁ - 1) * q.2 :=
          halfplane_ge_of_triple (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
            (by dsimp [f1] at hf1p; linarith)
        have hD1_vol : volume D1 = ENNReal.ofReal (f1 p / 2) := by
          rw [volume_triangle]; congr 1
          unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
          have : (B.b₁ - 1) * (p.2 - 1) - (B.yE - 1) * (p.1 - 1) = f1 p := by dsimp [f1]; ring
          rw [this, abs_of_pos hf1p]
        exact ⟨D1, f1 p, measurableSet_convexHull_triple _ _ _, hD1_sub, hD1_y,
          volume_inter_eq_zero_of_sep (Or.inr (by linarith : B.b₁ - 1 ≠ 0)) hf1_base_all hD1_f1,
          hf1p.le, hD1_vol, by dsimp [f1, f2] at h12 ⊢; linarith, by dsimp [f1]; linarith⟩
      · push Not at hf1p
        exact ⟨∅, 0, MeasurableSet.empty, Set.empty_subset _, fun _ h => h.elim,
          by simp, le_rfl, by simp, by dsimp [f1, f2] at h12 hf1p ⊢; linarith,
          by dsimp [f1] at hf1p; linarith⟩

/-- Coupled `NE` + `SE` excess bound: since `E_NE ⊆ {Y ≥ yE}` and `E_SE ⊆ {Y ≤ yE}` are
separated by the horizontal line `Y = yE`, their combined excess satisfies `d₁ + d₂ ≤ D₀`
uniformly over all of `K`. Holds for all `B.a₂ ≤ -1` (including the boundary case `B.a₂ = -1`). -/
lemma coupled_ne_se_excess {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hb1 : 1 < B.b₁) (hb2 : 1 < B.b₂) :
    ∃ d₁ d₂ : ℝ, 0 ≤ d₁ ∧ 0 ≤ d₂ ∧
      d₁ + d₂ ≤ 2 * (800 / 141 - ((B.b₁ - B.a₁) + (B.b₂ - B.a₂))) ∧
      (∀ p ∈ K, (B.b₂ - 1) * p.1 + (1 - B.xN) * p.2 ≤ B.b₂ - B.xN + d₁) ∧
      (∀ p ∈ K, (1 - B.yE) * p.1 + (B.b₁ - 1) * p.2 ≤ B.b₁ - B.yE + d₁) ∧
      (∀ q ∈ K, (1 + B.yE) * q.1 - (B.b₁ - 1) * q.2 ≤ B.b₁ + B.yE + d₂) := by
  have hne : K.Nonempty := ⟨(0, 0), N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  let gNE2 : ℝ × ℝ → ℝ := fun p => (B.b₂ - 1) * p.1 + (1 - B.xN) * p.2 - (B.b₂ - B.xN)
  let gNE1 : ℝ × ℝ → ℝ := fun p => (1 - B.yE) * p.1 + (B.b₁ - 1) * p.2 - (B.b₁ - B.yE)
  let gSE2 : ℝ × ℝ → ℝ := fun q => (1 + B.yE) * q.1 - (B.b₁ - 1) * q.2 - (B.b₁ + B.yE)
  have hgNE2_c : Continuous gNE2 := by unfold gNE2; fun_prop
  have hgNE1_c : Continuous gNE1 := by unfold gNE1; fun_prop
  have hgSE2_c : Continuous gSE2 := by unfold gSE2; fun_prop
  rcases N.hK.2.1.exists_isMaxOn hne (hgNE1_c.max hgNE2_c).continuousOn with ⟨pNE, hpNE, hmaxNE⟩
  rcases N.hK.2.1.exists_isMaxOn hne hgSE2_c.continuousOn with ⟨qSE, hqSE, hmaxSE⟩
  rcases ne_excess_piece N B hb1 hb2 pNE hpNE with
    ⟨ENE, d₁, hENE_m, hENE_sub, hENE_y, hENE_null, hd1_nn, hENE_vol, hpNE2, hpNE1⟩
  -- Construct the SE excess piece ESE ⊆ K ∩ {Y ≤ yE} with volume d₂ / 2 and gSE2 qSE ≤ d₂
  have hSE_piece : ∃ (ESE : Set (ℝ × ℝ)) (d₂ : ℝ),
      MeasurableSet ESE ∧ ESE ⊆ K ∧ (∀ q ∈ ESE, q.2 ≤ B.yE) ∧
      volume (base5Set B ∩ ESE) = 0 ∧ 0 ≤ d₂ ∧ volume ESE = ENNReal.ofReal (d₂ / 2) ∧
      gSE2 qSE ≤ d₂ := by
    by_cases ha2 : B.a₂ < -1
    · let BY : BoxData (reflYAff.apply '' K) :=
        ⟨B.a₁, B.b₁, -B.b₂, -B.a₂, -B.yE, B.xS, -B.yW, B.xN,
          by rintro _ ⟨p, hp, rfl⟩; have hp' := B.hsub hp; rw [reflYAff_apply]
             exact ⟨hp'.1, ⟨by linarith [hp'.2.2], by linarith [hp'.2.1]⟩⟩,
          ⟨(B.b₁, B.yE), B.hwE, by rw [reflYAff_apply]⟩,
          ⟨(B.xS, B.a₂), B.hwS, by rw [reflYAff_apply]⟩,
          ⟨(B.a₁, B.yW), B.hwW, by rw [reflYAff_apply]⟩,
          ⟨(B.xN, B.b₂), B.hwN, by rw [reflYAff_apply]⟩,
          B.ha1_le, B.hb1_ge, by linarith [B.hb2_ge], by linarith [B.ha2_le],
          by simpa using B.hyE, B.hxS, by simpa using B.hyW, B.hxN⟩
      rcases ne_excess_piece N.reflectY BY hb1 (by linarith : 1 < -B.a₂)
          (reflYAff.apply qSE) ⟨qSE, hqSE, rfl⟩ with
        ⟨ESE', d₂, hESE'_m, hESE'_sub, hESE'_y, hESE'_null, hd2_nn, hESE'_vol, _, hqSE1'⟩
      set ESE : Set (ℝ × ℝ) := reflYAff.apply '' ESE'
      have hRefl_invol : ∀ z, reflYAff.apply (reflYAff.apply z) = z := fun z => by simp [reflYAff_apply]
      have hRefl_det : |det2 reflYAff.u reflYAff.v| = 1 := by unfold reflYAff det2; norm_num
      have hRefl_cont : Continuous reflYAff.apply := by unfold reflYAff Aff2.apply; fun_prop
      have hESE_eq : ESE = reflYAff.apply ⁻¹' ESE' := by
        ext z; constructor
        · rintro ⟨q, hq, rfl⟩; simpa [hRefl_invol] using hq
        · intro hz; exact ⟨reflYAff.apply z, hz, hRefl_invol z⟩
      have hESE_m : MeasurableSet ESE := hESE_eq ▸ hESE'_m.preimage hRefl_cont.measurable
      have hESE_sub : ESE ⊆ K := by
        rintro _ ⟨q, hq, rfl⟩
        rcases hESE'_sub hq with ⟨x, hx, rfl⟩
        rwa [hRefl_invol]
      have hESE_y : ∀ q ∈ ESE, q.2 ≤ B.yE := by
        rintro _ ⟨q, hq, rfl⟩
        have := hESE'_y q hq
        rw [reflYAff_apply]; dsimp [BY] at this; linarith
      have hESE_vol : volume ESE = ENNReal.ofReal (d₂ / 2) := by
        rw [reflYAff.volume_image, hRefl_det, ENNReal.ofReal_one, one_mul, hESE'_vol]
      have hbase_refl : reflYAff.apply '' base5Set B = base5Set BY := by
        have hR : ∀ a b c : ℝ × ℝ, reflYAff.apply '' convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) =
            convexHull ℝ ({reflYAff.apply a, reflYAff.apply b, reflYAff.apply c} : Set (ℝ × ℝ)) := by
          intro a b c; rw [reflYAff.image_convexHull]; congr 1
          ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨q, rfl | rfl | rfl, rfl⟩ <;> simp,
            by rintro (rfl | rfl | rfl)
               · exact ⟨a, Or.inl rfl, rfl⟩
               · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
               · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩⟩
        have hP_r : reflYAff.apply '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) =
            Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
          ext z; constructor
          · rintro ⟨q, hq, rfl⟩; rw [reflYAff_apply]
            exact ⟨hq.1, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
          · intro hz; refine ⟨reflYAff.apply z, ?_, hRefl_invol z⟩
            rw [reflYAff_apply]; exact ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
        have hswap : ∀ a b c : ℝ × ℝ, convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) =
            convexHull ℝ ({b, a, c} : Set (ℝ × ℝ)) := fun a b c => by
          congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hE_r : reflYAff.apply '' convexHull ℝ ({(1, -1), (1, 1), (B.b₁, B.yE)} : Set (ℝ × ℝ)) =
            convexHull ℝ ({(1, -1), (1, 1), (B.b₁, -B.yE)} : Set (ℝ × ℝ)) := by
          rw [hR]; simp only [reflYAff_apply, neg_neg]; exact hswap _ _ _
        have hW_r : reflYAff.apply '' convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, B.yW)} : Set (ℝ × ℝ)) =
            convexHull ℝ ({(-1, -1), (-1, 1), (B.a₁, -B.yW)} : Set (ℝ × ℝ)) := by
          rw [hR]; simp only [reflYAff_apply, neg_neg]; exact hswap _ _ _
        have hN_r : reflYAff.apply '' convexHull ℝ ({(-1, 1), (1, 1), (B.xN, B.b₂)} : Set (ℝ × ℝ)) =
            convexHull ℝ ({(-1, -1), (1, -1), (B.xN, -B.b₂)} : Set (ℝ × ℝ)) := by
          rw [hR]; simp only [reflYAff_apply]
        have hS_r : reflYAff.apply '' convexHull ℝ ({(-1, -1), (1, -1), (B.xS, B.a₂)} : Set (ℝ × ℝ)) =
            convexHull ℝ ({(-1, 1), (1, 1), (B.xS, -B.a₂)} : Set (ℝ × ℝ)) := by
          rw [hR]; simp only [reflYAff_apply, neg_neg]
        unfold base5Set
        simp only [Set.image_union, hP_r, hE_r, hW_r, hN_r, hS_r]
        dsimp only [BY]
        ext z; simp only [Set.mem_union]; tauto
      have hESE_null : volume (base5Set B ∩ ESE) = 0 := by
        have himg : reflYAff.apply '' (base5Set B ∩ ESE) = base5Set BY ∩ ESE' := by
          ext z; constructor
          · rintro ⟨q, ⟨hqB, ⟨r, hr, rfl⟩⟩, rfl⟩
            rw [hRefl_invol]
            exact ⟨hbase_refl ▸ ⟨reflYAff.apply r, hqB, hRefl_invol r⟩, hr⟩
          · rintro ⟨hzB, hzE⟩
            rw [← hbase_refl] at hzB
            rcases hzB with ⟨q, hqB, hqz⟩
            refine ⟨q, ⟨hqB, ⟨z, hzE, ?_⟩⟩, hqz⟩
            rw [← hqz, hRefl_invol]
        have hv := reflYAff.volume_image (base5Set B ∩ ESE)
        rw [himg, hESE'_null, hRefl_det, ENNReal.ofReal_one, one_mul] at hv
        exact hv.symm
      rw [reflYAff_apply] at hqSE1'; dsimp [BY] at hqSE1'
      exact ⟨ESE, d₂, hESE_m, hESE_sub, hESE_y, hESE_null, hd2_nn, hESE_vol,
        by dsimp [gSE2]; linarith⟩
    · -- Boundary case B.a₂ = -1: triangle DSE = conv{(1, -1), (b₁, yE), qSE}
      have ha2_eq : B.a₂ = -1 := le_antisymm B.ha2_le (not_lt.mp ha2)
      by_cases hfp : 0 < gSE2 qSE
      · have hyE := abs_le.mp B.hyE; have hyW := abs_le.mp B.hyW
        have hxN := abs_le.mp B.hxN; have hxS := abs_le.mp B.hxS
        have h1m : ((1 : ℝ), (-1 : ℝ)) ∈ K :=
          N.hbox ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        set DSE := convexHull ℝ ({(1, -1), (B.b₁, B.yE), qSE} : Set (ℝ × ℝ))
        have hDSE_sub : DSE ⊆ K := convexHull_min (by
          intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl; exact h1m; exact B.hwE; exact hqSE) N.hK.1
        have hqSE_y : qSE.2 ≤ B.yE := by
          have hq1 : qSE.1 ≤ B.b₁ := (B.hsub hqSE).1.2
          dsimp [gSE2] at hfp
          nlinarith [hyE.1]
        have hDSE_y : ∀ q ∈ DSE, q.2 ≤ B.yE := fun q hq => by
          have := halfplane_le_of_triple (a := 0) (b := 1) (c := B.yE)
            (by dsimp; linarith [hyE.1]) (by dsimp; linarith) (by linarith) q hq
          linarith
        have hbase_le : ∀ q ∈ base5Set B, (1 + B.yE) * q.1 + (-(B.b₁ - 1)) * q.2 ≤ B.b₁ + B.yE := by
          intro q hq; unfold base5Set at hq
          rcases hq with (((h | h) | h) | h) | h
          · nlinarith [h.1.2, h.2.1, hyE.1]
          · exact halfplane_le_of_triple (by ring_nf; exact le_rfl) (by nlinarith)
              (by ring_nf; exact le_rfl) q h
          · exact halfplane_le_of_triple (by nlinarith [hyE.1]) (by nlinarith [hyE.1])
              (by nlinarith [B.ha1_le, hyE.1, hyW.1]) q h
          · exact halfplane_le_of_triple (by nlinarith [hyE.1]) (by nlinarith)
              (by nlinarith [B.hb2_ge, hyE.1, hxN.2]) q h
          · exact halfplane_le_of_triple (by nlinarith [hyE.1]) (by ring_nf; exact le_rfl)
              (by rw [ha2_eq]; nlinarith [hyE.1, hxS.2]) q h
        have hDSE_ge : ∀ q ∈ DSE, B.b₁ + B.yE ≤ (1 + B.yE) * q.1 + (-(B.b₁ - 1)) * q.2 :=
          halfplane_ge_of_triple (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
            (by dsimp [gSE2] at hfp; linarith)
        have hDSE_vol : volume DSE = ENNReal.ofReal (gSE2 qSE / 2) := by
          rw [volume_triangle]; congr 1
          unfold triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
          have : (B.b₁ - 1) * (qSE.2 - -1) - (B.yE - -1) * (qSE.1 - 1) = -gSE2 qSE := by
            dsimp [gSE2]; ring
          rw [this, abs_neg, abs_of_pos hfp]
        exact ⟨DSE, gSE2 qSE, measurableSet_convexHull_triple _ _ _, hDSE_sub, hDSE_y,
          volume_inter_eq_zero_of_sep (Or.inr (by linarith : -(B.b₁ - 1) ≠ 0)) hbase_le hDSE_ge,
          hfp.le, hDSE_vol, le_rfl⟩
      · push Not at hfp
        exact ⟨∅, 0, MeasurableSet.empty, Set.empty_subset _, fun _ h => h.elim,
          by simp, le_rfl, by simp, hfp⟩
  rcases hSE_piece with ⟨ESE, d₂, hESE_m, hESE_sub, hESE_y, hESE_null, hd2_nn, hESE_vol, hqSE_le⟩
  -- Horizontal separation of ENE and ESE along Y = yE!
  have hNE_SE_null : volume (ENE ∩ ESE) = 0 := by
    rw [Set.inter_comm]
    exact volume_inter_eq_zero_of_sep (a := 0) (b := 1) (c := B.yE) (Or.inr one_ne_zero)
      (fun q hq => by linarith [hESE_y q hq])
      (fun q hq => by linarith [hENE_y q hq])
  -- Sum volumes: base5Set B ∪ ENE ∪ ESE ⊆ K
  have hvol_total : volume ((base5Set B ∪ ENE) ∪ ESE) =
      ENNReal.ofReal ((B.b₁ - B.a₁) + (B.b₂ - B.a₂) + (d₁ + d₂) / 2) := by
    have hv1 : volume (base5Set B ∪ ENE) = volume (base5Set B) + volume ENE :=
      volume_union_of_inter_null hENE_m hENE_null
    have hv2 : volume ((base5Set B ∪ ENE) ∪ ESE) = volume (base5Set B ∪ ENE) + volume ESE := by
      apply volume_union_of_inter_null hESE_m
      rw [Set.union_inter_distrib_right]
      exact measure_union_null hESE_null hNE_SE_null
    rw [hv2, hv1, volume_base5Set B, hENE_vol, hESE_vol,
      ← ENNReal.ofReal_add (by linarith [B.ha1_le, B.hb1_ge, B.ha2_le, B.hb2_ge]) (by linarith),
      ← ENNReal.ofReal_add (by linarith [B.ha1_le, B.hb1_ge, B.ha2_le, B.hb2_ge]) (by linarith)]
    congr 1; ring
  have hd12_sum : d₁ + d₂ ≤ 2 * (800 / 141 - ((B.b₁ - B.a₁) + (B.b₂ - B.a₂))) := by
    have hlt : ENNReal.ofReal ((B.b₁ - B.a₁) + (B.b₂ - B.a₂) + (d₁ + d₂) / 2) <
        ENNReal.ofReal (800 / 141) := by
      rw [← hvol_total]
      exact lt_of_le_of_lt
        (measure_mono (Set.union_subset (Set.union_subset (base5Set_subset N B) hENE_sub) hESE_sub))
        N.hvol_lt
    have hltR := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt
    linarith
  refine ⟨d₁, d₂, hd1_nn, hd2_nn, hd12_sum, ?_, ?_, ?_⟩
  · intro p hp
    have hm : max (gNE1 p) (gNE2 p) ≤ max (gNE1 pNE) (gNE2 pNE) := hmaxNE hp
    have hm2 : gNE2 p ≤ max (gNE1 pNE) (gNE2 pNE) := (le_max_right _ _).trans hm
    have hbound : max (gNE1 pNE) (gNE2 pNE) ≤ d₁ :=
      max_le (by dsimp [gNE1]; linarith) (by dsimp [gNE2]; linarith)
    dsimp [gNE2] at hm2; linarith
  · intro p hp
    have hm : max (gNE1 p) (gNE2 p) ≤ max (gNE1 pNE) (gNE2 pNE) := hmaxNE hp
    have hm1 : gNE1 p ≤ max (gNE1 pNE) (gNE2 pNE) := (le_max_left _ _).trans hm
    have hbound : max (gNE1 pNE) (gNE2 pNE) ≤ d₁ :=
      max_le (by dsimp [gNE1]; linarith) (by dsimp [gNE2]; linarith)
    dsimp [gNE1] at hm1; linarith
  · intro q hq
    have hm : gSE2 q ≤ gSE2 qSE := hmaxSE hq
    dsimp [gSE2] at hm hqSE_le; linarith

/-! ## Four-Trapezoid Touchpoint Bounds -/

/-- East-NE1 trapezoid bound: given `∀ p ∈ K, (1 - yE) X + (b₁ - 1) Y ≤ b₁ - yE + D₀`,
deduce `yE < 1` and `((b₁ - 1) - (xy - 8) / y) * (my - yE) ≤ D₀ + (xy - 8) / 2`. -/
lemma east_ne1_trapezoid_bound {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hxy : 8 ≤ (B.b₁ - B.a₁) * (B.b₂ - B.a₂))
    (hb1 : (13 / 10 : ℝ) < B.b₁) (hb2 : (13 / 10 : ℝ) < B.b₂)
    (D₀ : ℝ) (hD0_lt : D₀ < 9 / 100)
    (hNE1 : ∀ p ∈ K, (1 - B.yE) * p.1 + (B.b₁ - 1) * p.2 ≤ B.b₁ - B.yE + D₀) :
    B.yE < 1 ∧
    ((B.b₁ - 1) - ((B.b₁ - B.a₁) * (B.b₂ - B.a₂) - 8) / (B.b₂ - B.a₂)) *
      ((B.a₂ + B.b₂) / 2 - B.yE) ≤
      D₀ + ((B.b₁ - B.a₁) * (B.b₂ - B.a₂) - 8) / 2 := by
  have hyE := abs_le.mp B.hyE
  have hyE_lt : B.yE < 1 := by
    rcases hyE.2.eq_or_lt with heq | hlt
    · exfalso
      have hN := hNE1 (B.xN, B.b₂) B.hwN
      rw [heq] at hN
      nlinarith
    · exact hlt
  refine ⟨hyE_lt, ?_⟩
  set x := B.b₁ - B.a₁
  set y := B.b₂ - B.a₂
  set my := (B.a₂ + B.b₂) / 2
  have h1myE : 0 < 1 - B.yE := by linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith [B.ha2_le, B.hb2_ge]
  set xTop : ℝ := (B.b₁ - B.yE + D₀ - (B.b₁ - 1) * B.b₂) / (1 - B.yE)
  set xBot : ℝ := (B.b₁ - B.yE + D₀ - (B.b₁ - 1) * B.a₂) / (1 - B.yE)
  have hxTop_ge : B.a₁ ≤ xTop := by
    rw [le_div_iff₀ h1myE]
    have hN := hNE1 (B.xN, B.b₂) B.hwN
    have hxN_ge : B.a₁ ≤ B.xN := (B.hsub B.hwN).1.1
    nlinarith
  have hxBot_gt : xTop < xBot := by
    dsimp [xTop, xBot]
    rw [div_lt_div_iff_of_pos_right h1myE]
    nlinarith [B.ha2_le, B.hb2_ge]
  have hK_sub : K ⊆ convexHull ℝ ({(B.a₁, B.a₂), (xBot, B.a₂), (xTop, B.b₂), (B.a₁, B.b₂)} : Set (ℝ × ℝ)) := by
    intro q hq
    have hqb := B.hsub hq
    have hqN := hNE1 q hq
    set t : ℝ := (q.2 - B.a₂) / y
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hqb.2.1]) hy_pos.le
    have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr (by dsimp [y]; linarith [hqb.2.2])
    set xMax : ℝ := (1 - t) * xBot + t * xTop
    have hxMax_eq : xMax = (B.b₁ - B.yE + D₀ - (B.b₁ - 1) * q.2) / (1 - B.yE) := by
      apply mul_right_cancel₀ h1myE.ne'
      dsimp [xMax, xBot, xTop, t]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h1myE.ne', mul_assoc, div_mul_cancel₀ _ h1myE.ne',
        div_mul_cancel₀ _ h1myE.ne']
      apply mul_right_cancel₀ hy_pos.ne'
      rw [add_mul, mul_assoc, mul_comm (B.b₁ - B.yE + D₀ - (B.b₁ - 1) * B.a₂) y, ← mul_assoc,
        sub_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne',
        mul_assoc, mul_comm (B.b₁ - B.yE + D₀ - (B.b₁ - 1) * B.b₂) y, ← mul_assoc,
        div_mul_cancel₀ _ hy_pos.ne']
      dsimp [y]; ring
    have hq_le_xMax : q.1 ≤ xMax := by rw [hxMax_eq, le_div_iff₀ h1myE]; linarith
    have ha1_le_xMax : B.a₁ ≤ xMax := by nlinarith
    set u : ℝ := if xMax = B.a₁ then 0 else (q.1 - B.a₁) / (xMax - B.a₁)
    have hu0 : 0 ≤ u := by
      dsimp [u]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hqb.1.1]) (by linarith)
    have hu1 : u ≤ 1 := by
      dsimp [u]; split_ifs with h
      · norm_num
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne ha1_le_xMax (Ne.symm h)))).mpr (by linarith)
    have hqx : (1 - u) * B.a₁ + u * xMax = q.1 := by
      dsimp [u]; split_ifs with h
      · linarith [hqb.1.1]
      · have hne : xMax - B.a₁ ≠ 0 := sub_ne_zero.mpr h
        apply mul_right_cancel₀ hne
        have h1 : (q.1 - B.a₁) / (xMax - B.a₁) * (xMax - B.a₁) = q.1 - B.a₁ :=
          div_mul_cancel₀ _ hne
        calc ((1 - (q.1 - B.a₁) / (xMax - B.a₁)) * B.a₁ + (q.1 - B.a₁) / (xMax - B.a₁) * xMax) *
              (xMax - B.a₁)
            = B.a₁ * (xMax - B.a₁) + ((q.1 - B.a₁) / (xMax - B.a₁) * (xMax - B.a₁)) *
              (xMax - B.a₁) := by ring
          _ = B.a₁ * (xMax - B.a₁) + (q.1 - B.a₁) * (xMax - B.a₁) := by rw [h1]
          _ = q.1 * (xMax - B.a₁) := by ring
    have hqy : (1 - t) * B.a₂ + t * B.b₂ = q.2 := by
      apply mul_right_cancel₀ hy_pos.ne'
      dsimp [t]
      rw [add_mul, mul_assoc, mul_comm B.a₂ y, ← mul_assoc, sub_mul, one_mul,
        div_mul_cancel₀ _ hy_pos.ne', mul_assoc, mul_comm B.b₂ y, ← mul_assoc,
        div_mul_cancel₀ _ hy_pos.ne']
      dsimp [y]; ring
    rw [mem_convexHull_quad_iff]
    refine ⟨(1 - u) * (1 - t), u * (1 - t), u * t, (1 - u) * t,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have : (1 - u) * (1 - t) * B.a₁ + u * (1 - t) * xBot + u * t * xTop + (1 - u) * t * B.a₁ =
          (1 - u) * B.a₁ + u * xMax := by dsimp [xMax]; ring
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hmin := N.hmin _ _ _ _ hK_sub
  have harea : quadArea (B.a₁, B.a₂) (xBot, B.a₂) (xTop, B.b₂) (B.a₁, B.b₂) =
      y * ((xBot + xTop) / 2 - B.a₁) := by
    unfold quadArea triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
    have hd1 : (xBot - B.a₁) * (B.b₂ - B.a₂) - (B.a₂ - B.a₂) * (xTop - B.a₁) = (xBot - B.a₁) * y := by dsimp [y]; ring
    have hd2 : (xBot - B.a₁) * (B.b₂ - B.a₂) - (B.a₂ - B.a₂) * (B.a₁ - B.a₁) = (xBot - B.a₁) * y := by dsimp [y]; ring
    have hd3 : (xTop - B.a₁) * (B.b₂ - B.a₂) - (B.b₂ - B.a₂) * (B.a₁ - B.a₁) = (xTop - B.a₁) * y := by dsimp [y]; ring
    have hd4 : (xTop - xBot) * (B.b₂ - B.a₂) - (B.b₂ - B.a₂) * (B.a₁ - xBot) = (xTop - B.a₁) * y := by dsimp [y]; ring
    rw [hd1, hd2, hd3, hd4,
      abs_of_nonneg (mul_nonneg (by linarith) hy_pos.le),
      abs_of_nonneg (mul_nonneg (by linarith) hy_pos.le)]
    ring
  have h8le : 8 ≤ y * ((xBot + xTop) / 2 - B.a₁) := by linarith
  have hmid : (xBot + xTop) / 2 - B.b₁ = ((B.b₁ - 1) * (B.yE - my) + D₀) / (1 - B.yE) := by
    apply mul_right_cancel₀ h1myE.ne'
    dsimp [xBot, xTop, my]
    rw [sub_mul, div_mul_cancel₀ _ h1myE.ne', div_mul_eq_mul_div, add_mul,
      div_mul_cancel₀ _ h1myE.ne', div_mul_cancel₀ _ h1myE.ne']
    ring
  have hmul : 8 * (1 - B.yE) ≤ x * y * (1 - B.yE) + y * ((B.b₁ - 1) * (B.yE - my) + D₀) := by
    have h1 : 8 * (1 - B.yE) ≤ y * ((xBot + xTop) / 2 - B.a₁) * (1 - B.yE) :=
      mul_le_mul_of_nonneg_right h8le h1myE.le
    have h2 : y * ((xBot + xTop) / 2 - B.a₁) * (1 - B.yE) =
        x * y * (1 - B.yE) + y * (((xBot + xTop) / 2 - B.b₁) * (1 - B.yE)) := by dsimp [x]; ring
    rw [h2, hmid, div_mul_cancel₀ _ h1myE.ne'] at h1
    exact h1
  have h1m_le : 1 - my ≤ y / 2 := by dsimp [my, y]; linarith [B.hb2_ge]
  have hdiv_step : ((B.b₁ - 1) - (x * y - 8) / y) * (my - B.yE) ≤ D₀ + (x * y - 8) / y * (1 - my) := by
    apply le_of_mul_le_mul_left _ hy_pos
    have hL : y * (((B.b₁ - 1) - (x * y - 8) / y) * (my - B.yE)) =
        (y * (B.b₁ - 1) - (x * y - 8)) * (my - B.yE) := by
      have h1 : y * ((x * y - 8) / y) = x * y - 8 := mul_div_cancel₀ _ hy_pos.ne'
      calc y * (((B.b₁ - 1) - (x * y - 8) / y) * (my - B.yE))
          = (y * (B.b₁ - 1) - y * ((x * y - 8) / y)) * (my - B.yE) := by ring
        _ = (y * (B.b₁ - 1) - (x * y - 8)) * (my - B.yE) := by rw [h1]
    have hR : y * (D₀ + (x * y - 8) / y * (1 - my)) = y * D₀ + (x * y - 8) * (1 - my) := by
      have h1 : y * ((x * y - 8) / y) = x * y - 8 := mul_div_cancel₀ _ hy_pos.ne'
      calc y * (D₀ + (x * y - 8) / y * (1 - my))
          = y * D₀ + (y * ((x * y - 8) / y)) * (1 - my) := by ring
        _ = y * D₀ + (x * y - 8) * (1 - my) := by rw [h1]
    rw [hL, hR]; linarith
  have htail : (x * y - 8) / y * (1 - my) ≤ (x * y - 8) / 2 := by
    have hxy8 : 0 ≤ x * y - 8 := by dsimp [x, y]; linarith
    have h1 : (x * y - 8) / y * (1 - my) ≤ (x * y - 8) / y * (y / 2) :=
      mul_le_mul_of_nonneg_left h1m_le (div_nonneg hxy8 hy_pos.le)
    have h2 : (x * y - 8) / y * (y / 2) = (x * y - 8) / 2 := by
      rw [div_mul_div_comm, mul_comm y 2, mul_div_mul_right _ 2 hy_pos.ne']
    linarith
  linarith

/-- East-SE2 trapezoid bound: given `-1 < yE` and `∀ p ∈ K, (1 + yE) X - (b₁ - 1) Y ≤ b₁ + yE + D₀`,
deduce `((b₁ - 1) - (xy - 8) / y) * (yE - my) ≤ D₀ + (xy - 8) / 2`. -/
lemma east_se2_trapezoid_bound {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hxy : 8 ≤ (B.b₁ - B.a₁) * (B.b₂ - B.a₂)) (hb1 : (1 : ℝ) < B.b₁) (hyE_gt : -1 < B.yE)
    (D₀ : ℝ) (hSE2 : ∀ p ∈ K, (1 + B.yE) * p.1 - (B.b₁ - 1) * p.2 ≤ B.b₁ + B.yE + D₀) :
    ((B.b₁ - 1) - ((B.b₁ - B.a₁) * (B.b₂ - B.a₂) - 8) / (B.b₂ - B.a₂)) *
      (B.yE - (B.a₂ + B.b₂) / 2) ≤
      D₀ + ((B.b₁ - B.a₁) * (B.b₂ - B.a₂) - 8) / 2 := by
  set x := B.b₁ - B.a₁
  set y := B.b₂ - B.a₂
  set my := (B.a₂ + B.b₂) / 2
  have h1pyE : 0 < 1 + B.yE := by linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith [B.ha2_le, B.hb2_ge]
  set xBot : ℝ := (B.b₁ + B.yE + D₀ + (B.b₁ - 1) * B.a₂) / (1 + B.yE)
  set xTop : ℝ := (B.b₁ + B.yE + D₀ + (B.b₁ - 1) * B.b₂) / (1 + B.yE)
  have hxBot_ge : B.a₁ ≤ xBot := by
    rw [le_div_iff₀ h1pyE]
    have hS := hSE2 (B.xS, B.a₂) B.hwS
    have hxS_ge : B.a₁ ≤ B.xS := (B.hsub B.hwS).1.1
    nlinarith
  have hxTop_gt : xBot < xTop := by
    dsimp [xBot, xTop]; rw [div_lt_div_iff_of_pos_right h1pyE]; nlinarith [B.ha2_le, B.hb2_ge]
  have hK_sub : K ⊆ convexHull ℝ ({(B.a₁, B.a₂), (xBot, B.a₂), (xTop, B.b₂), (B.a₁, B.b₂)} : Set (ℝ × ℝ)) := by
    intro q hq
    have hqb := B.hsub hq
    have hqS := hSE2 q hq
    set t : ℝ := (q.2 - B.a₂) / y
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hqb.2.1]) hy_pos.le
    have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr (by dsimp [y]; linarith [hqb.2.2])
    set xMax : ℝ := (1 - t) * xBot + t * xTop
    have hxMax_eq : xMax = (B.b₁ + B.yE + D₀ + (B.b₁ - 1) * q.2) / (1 + B.yE) := by
      apply mul_right_cancel₀ h1pyE.ne'
      dsimp [xMax, xBot, xTop, t]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h1pyE.ne', mul_assoc, div_mul_cancel₀ _ h1pyE.ne',
        div_mul_cancel₀ _ h1pyE.ne']
      apply mul_right_cancel₀ hy_pos.ne'
      rw [add_mul, mul_assoc, mul_comm (B.b₁ + B.yE + D₀ + (B.b₁ - 1) * B.a₂) y, ← mul_assoc,
        sub_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne',
        mul_assoc, mul_comm (B.b₁ + B.yE + D₀ + (B.b₁ - 1) * B.b₂) y, ← mul_assoc,
        div_mul_cancel₀ _ hy_pos.ne']
      dsimp [y]; ring
    have hq_le_xMax : q.1 ≤ xMax := by rw [hxMax_eq, le_div_iff₀ h1pyE]; linarith
    have ha1_le_xMax : B.a₁ ≤ xMax := by nlinarith
    set u : ℝ := if xMax = B.a₁ then 0 else (q.1 - B.a₁) / (xMax - B.a₁)
    have hu0 : 0 ≤ u := by
      dsimp [u]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hqb.1.1]) (by linarith)
    have hu1 : u ≤ 1 := by
      dsimp [u]; split_ifs with h
      · norm_num
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne ha1_le_xMax (Ne.symm h)))).mpr (by linarith)
    have hqx : (1 - u) * B.a₁ + u * xMax = q.1 := by
      dsimp [u]; split_ifs with h
      · linarith [hqb.1.1]
      · have hne : xMax - B.a₁ ≠ 0 := sub_ne_zero.mpr h
        apply mul_right_cancel₀ hne
        have h1 : (q.1 - B.a₁) / (xMax - B.a₁) * (xMax - B.a₁) = q.1 - B.a₁ :=
          div_mul_cancel₀ _ hne
        calc ((1 - (q.1 - B.a₁) / (xMax - B.a₁)) * B.a₁ + (q.1 - B.a₁) / (xMax - B.a₁) * xMax) *
              (xMax - B.a₁)
            = B.a₁ * (xMax - B.a₁) + ((q.1 - B.a₁) / (xMax - B.a₁) * (xMax - B.a₁)) *
              (xMax - B.a₁) := by ring
          _ = B.a₁ * (xMax - B.a₁) + (q.1 - B.a₁) * (xMax - B.a₁) := by rw [h1]
          _ = q.1 * (xMax - B.a₁) := by ring
    have hqy : (1 - t) * B.a₂ + t * B.b₂ = q.2 := by
      apply mul_right_cancel₀ hy_pos.ne'
      dsimp [t]
      rw [add_mul, mul_assoc, mul_comm B.a₂ y, ← mul_assoc, sub_mul, one_mul,
        div_mul_cancel₀ _ hy_pos.ne', mul_assoc, mul_comm B.b₂ y, ← mul_assoc,
        div_mul_cancel₀ _ hy_pos.ne']
      dsimp [y]; ring
    rw [mem_convexHull_quad_iff]
    refine ⟨(1 - u) * (1 - t), u * (1 - t), u * t, (1 - u) * t,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have : (1 - u) * (1 - t) * B.a₁ + u * (1 - t) * xBot + u * t * xTop + (1 - u) * t * B.a₁ =
          (1 - u) * B.a₁ + u * xMax := by dsimp [xMax]; ring
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hmin := N.hmin _ _ _ _ hK_sub
  have harea : quadArea (B.a₁, B.a₂) (xBot, B.a₂) (xTop, B.b₂) (B.a₁, B.b₂) =
      y * ((xBot + xTop) / 2 - B.a₁) := by
    unfold quadArea triArea det2; simp only [Prod.fst_sub, Prod.snd_sub]
    have hd1 : (xBot - B.a₁) * (B.b₂ - B.a₂) - (B.a₂ - B.a₂) * (xTop - B.a₁) = (xBot - B.a₁) * y := by dsimp [y]; ring
    have hd2 : (xBot - B.a₁) * (B.b₂ - B.a₂) - (B.a₂ - B.a₂) * (B.a₁ - B.a₁) = (xBot - B.a₁) * y := by dsimp [y]; ring
    have hd3 : (xTop - B.a₁) * (B.b₂ - B.a₂) - (B.b₂ - B.a₂) * (B.a₁ - B.a₁) = (xTop - B.a₁) * y := by dsimp [y]; ring
    have hd4 : (xTop - xBot) * (B.b₂ - B.a₂) - (B.b₂ - B.a₂) * (B.a₁ - xBot) = (xTop - B.a₁) * y := by dsimp [y]; ring
    rw [hd1, hd2, hd3, hd4,
      abs_of_nonneg (mul_nonneg (by linarith) hy_pos.le),
      abs_of_nonneg (mul_nonneg (by linarith) hy_pos.le)]
    ring
  have hmid : (xBot + xTop) / 2 - B.b₁ = ((B.b₁ - 1) * (my - B.yE) + D₀) / (1 + B.yE) := by
    apply mul_right_cancel₀ h1pyE.ne'
    dsimp [xBot, xTop, my]
    rw [sub_mul, div_mul_cancel₀ _ h1pyE.ne', div_mul_eq_mul_div, add_mul,
      div_mul_cancel₀ _ h1pyE.ne', div_mul_cancel₀ _ h1pyE.ne']
    ring
  have hmul : 8 * (1 + B.yE) ≤ x * y * (1 + B.yE) + y * ((B.b₁ - 1) * (my - B.yE) + D₀) := by
    have h1 : 8 * (1 + B.yE) ≤ y * ((xBot + xTop) / 2 - B.a₁) * (1 + B.yE) :=
      mul_le_mul_of_nonneg_right (by linarith) h1pyE.le
    have h2 : y * ((xBot + xTop) / 2 - B.a₁) * (1 + B.yE) =
        x * y * (1 + B.yE) + y * (((xBot + xTop) / 2 - B.b₁) * (1 + B.yE)) := by dsimp [x]; ring
    rw [h2, hmid, div_mul_cancel₀ _ h1pyE.ne'] at h1
    exact h1
  have h1p_le : 1 + my ≤ y / 2 := by dsimp [my, y]; linarith [B.ha2_le]
  have hdiv_step : ((B.b₁ - 1) - (x * y - 8) / y) * (B.yE - my) ≤ D₀ + (x * y - 8) / y * (1 + my) := by
    apply le_of_mul_le_mul_left _ hy_pos
    have hL : y * (((B.b₁ - 1) - (x * y - 8) / y) * (B.yE - my)) =
        (y * (B.b₁ - 1) - (x * y - 8)) * (B.yE - my) := by
      have h1 : y * ((x * y - 8) / y) = x * y - 8 := mul_div_cancel₀ _ hy_pos.ne'
      calc y * (((B.b₁ - 1) - (x * y - 8) / y) * (B.yE - my))
          = (y * (B.b₁ - 1) - y * ((x * y - 8) / y)) * (B.yE - my) := by ring
        _ = (y * (B.b₁ - 1) - (x * y - 8)) * (B.yE - my) := by rw [h1]
    have hR : y * (D₀ + (x * y - 8) / y * (1 + my)) = y * D₀ + (x * y - 8) * (1 + my) := by
      have h1 : y * ((x * y - 8) / y) = x * y - 8 := mul_div_cancel₀ _ hy_pos.ne'
      calc y * (D₀ + (x * y - 8) / y * (1 + my))
          = y * D₀ + (y * ((x * y - 8) / y)) * (1 + my) := by ring
        _ = y * D₀ + (x * y - 8) * (1 + my) := by rw [h1]
    rw [hL, hR]; linarith
  have htail : (x * y - 8) / y * (1 + my) ≤ (x * y - 8) / 2 := by
    have hxy8 : 0 ≤ x * y - 8 := by dsimp [x, y]; linarith
    have h1 : (x * y - 8) / y * (1 + my) ≤ (x * y - 8) / y * (y / 2) :=
      mul_le_mul_of_nonneg_left h1p_le (div_nonneg hxy8 hy_pos.le)
    have h2 : (x * y - 8) / y * (y / 2) = (x * y - 8) / 2 := by
      rw [div_mul_div_comm, mul_comm y 2, mul_div_mul_right _ 2 hy_pos.ne']
    linarith
  linarith

/-- Full two-sided East trapezoid bound for an oriented normalized body: `|yE| < 1` and
`((b₁ - 1) - (xy - 8) / y) * |yE - my| ≤ D₀ + (xy - 8) / 2`. -/
lemma east_full_trapezoid_bound {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hmx : 0 ≤ B.a₁ + B.b₁) (hmy : 0 ≤ B.a₂ + B.b₂) :
    let x := B.b₁ - B.a₁
    let y := B.b₂ - B.a₂
    let my := (B.a₂ + B.b₂) / 2
    let D₀ := 2 * (800 / 141 - (x + y))
    |B.yE| < 1 ∧
    ((B.b₁ - 1) - (x * y - 8) / y) * |B.yE - my| ≤ D₀ + (x * y - 8) / 2 := by
  rcases box_basic_bounds N B hmx hmy with ⟨hxy, hsum, hb1, hb2⟩
  set x := B.b₁ - B.a₁
  set y := B.b₂ - B.a₂
  set my := (B.a₂ + B.b₂) / 2
  set D₀ := 2 * (800 / 141 - (x + y))
  have hsum_pos : 0 < x + y := by dsimp [x, y]; linarith [B.ha1_le, B.hb1_ge, B.ha2_le, B.hb2_ge]
  have hD0_lt : D₀ < 9 / 100 := by
    have hxy_sum : (5656 / 1000 : ℝ) < x + y := by
      have hsq : (5656 / 1000 : ℝ) ^ 2 < (x + y) ^ 2 := by
        have : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
        have : (5656 / 1000 : ℝ) ^ 2 < 32 := by norm_num
        nlinarith
      nlinarith
    dsimp [D₀]; linarith
  have hxy8_ub : x * y - 8 ≤ 1 / 10 := by
    have : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith
  rcases coupled_ne_se_excess N B (by linarith) (by linarith) with
    ⟨d₁, d₂, hd1, hd2, hd12, _, hNE1, hSE2⟩
  have hE1 := east_ne1_trapezoid_bound N B hxy hb1 hb2 D₀ hD0_lt
    (fun p hp => by have := hNE1 p hp; dsimp [D₀, x, y] at *; linarith)
  have hyE_gt : -1 < B.yE := by
    have h1 : (B.b₁ - 1) - (x * y - 8) / y ≥ 1 / 5 := by
      have hy_ge : 2 ≤ y := by dsimp [y]; linarith [B.ha2_le, B.hb2_ge]
      have hdiv_le : (x * y - 8) / y ≤ 1 / 20 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hrhs_le : D₀ + (x * y - 8) / 2 ≤ 15 / 100 := by linarith
    have h2 : (1 / 5 : ℝ) * (my - B.yE) ≤ 15 / 100 := by
      by_cases hsign : 0 ≤ my - B.yE
      · exact le_trans (mul_le_mul_of_nonneg_right h1 hsign) (hE1.2.trans hrhs_le)
      · linarith
    have hmy_nn : 0 ≤ my := by dsimp [my]; linarith
    linarith
  have hE2 := east_se2_trapezoid_bound N B hxy (by linarith) hyE_gt D₀
    (fun p hp => by have := hSE2 p hp; dsimp [D₀, x, y] at *; linarith)
  refine ⟨abs_lt.mpr ⟨hyE_gt, hE1.1⟩, ?_⟩
  rcases le_total 0 (B.yE - my) with h | h
  · rw [abs_of_nonneg h]; exact hE2
  · rw [abs_of_nonpos h]; convert hE1.2 using 2; ring

/-- **Unified 4-Trapezoid Touchpoint Bounds**:
for any oriented normalized body with bounding box `B`, both `|yE| < 1` and `|xN| < 1`,
and the East and North trapezoid touchpoint inequalities hold simultaneously. -/
theorem four_trapezoid_touchpoint_bounds {K : Set (ℝ × ℝ)} (N : NormalizedBody K) (B : BoxData K)
    (hmx : 0 ≤ B.a₁ + B.b₁) (hmy : 0 ≤ B.a₂ + B.b₂) :
    let x := B.b₁ - B.a₁
    let y := B.b₂ - B.a₂
    let mx := (B.a₁ + B.b₁) / 2
    let my := (B.a₂ + B.b₂) / 2
    let D₀ := 2 * (800 / 141 - (x + y))
    |B.yE| < 1 ∧ |B.xN| < 1 ∧
    ((B.b₁ - 1) - (x * y - 8) / y) * |B.yE - my| ≤ D₀ + (x * y - 8) / 2 ∧
    ((B.b₂ - 1) - (x * y - 8) / x) * |B.xN - mx| ≤ D₀ + (x * y - 8) / 2 := by
  have hE := east_full_trapezoid_bound N B hmx hmy
  let BS : BoxData (swapXYAff.apply '' K) :=
    ⟨B.a₂, B.b₂, B.a₁, B.b₁, B.xN, B.yE, B.xS, B.yW,
      by rintro _ ⟨p, hp, rfl⟩; have hp' := B.hsub hp; rw [swapXYAff_apply]; exact ⟨hp'.2, hp'.1⟩,
      ⟨(B.xN, B.b₂), B.hwN, by rw [swapXYAff_apply]⟩,
      ⟨(B.b₁, B.yE), B.hwE, by rw [swapXYAff_apply]⟩,
      ⟨(B.xS, B.a₂), B.hwS, by rw [swapXYAff_apply]⟩,
      ⟨(B.a₁, B.yW), B.hwW, by rw [swapXYAff_apply]⟩,
      B.ha2_le, B.hb2_ge, B.ha1_le, B.hb1_ge, B.hxN, B.hyE, B.hxS, B.hyW⟩
  have hN := east_full_trapezoid_bound N.swapXY BS hmy hmx
  refine ⟨hE.1, hN.1, hE.2, ?_⟩
  dsimp only [BS] at hN
  have hxy_comm : (B.b₂ - B.a₂) * (B.b₁ - B.a₁) = (B.b₁ - B.a₁) * (B.b₂ - B.a₂) := mul_comm _ _
  have hsum_comm : (B.b₂ - B.a₂) + (B.b₁ - B.a₁) = (B.b₁ - B.a₁) + (B.b₂ - B.a₂) := add_comm _ _
  simpa only [hxy_comm, hsum_comm] using hN.2

end KuperbergQuadrilateral
