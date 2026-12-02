module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Certified Fixed-Point Integer Affine Arithmetic for the `141 / 100` Contradiction

This module implements a self-contained, kernel-verified 5-variable integer affine arithmetic
evaluator (`IAF5`, fixed-point scale `B = 65536 = 2^16`) and proves the core algebraic
contradiction at `C = 141 / 100`:

For every `(s, d, mx, my, t, d₁, d₂ : ℝ)` satisfying the geometric constraints of the
normalized Kuperberg box and trapezoids:
* `0 ≤ s`, `s ^ 2 - d ^ 2 ≥ 8`, and `s ≤ 400 / 141`
* `0 ≤ mx ≤ (s + d) / 2 - 1` and `0 ≤ my ≤ (s - d) / 2 - 1`
* `((s - d) / 2 + my - 1 - (s ^ 2 - d ^ 2 - 8) / (s + d)) * |t| ≤ 4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2`
* `((s + d) / 2 + mx - 1 - (s ^ 2 - d ^ 2 - 8) / (s - d)) * t ≤ 4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2`
* `0 ≤ d₁`, `0 ≤ d₂`, and `d₁ + d₂ ≤ 4 * (400 / 141 - s)`

the denominator-cleared corner-quadrilateral margin polynomial
```
  G = 16 * A₂ * B₁ * (A₁ * B₂ + A₂ * B₁)
      - (B₂ * A₂ * P₁ ^ 2 + 2 * A₂ * B₁ * P₁ * P₂ - A₁ * B₁ * P₂ ^ 2)
```
is strictly positive (`G > 0`), and the denominator factors `A₁, B₁, A₂, B₂` are strictly positive.

Verification uses pure Lean kernel `decide +kernel` (no `native_decide`, no external data tables,
standard axioms only).
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral.AffineCert

/-- Computable absolute value on `ℤ` that reduces cleanly in the Lean kernel. -/
def iabs (x : ℤ) : ℤ := if x < 0 then -x else x

/-- Computable minimum and maximum on `ℤ` that reduce cleanly in the Lean kernel. -/
def imin (a b : ℤ) : ℤ := if a ≤ b then a else b
def imax (a b : ℤ) : ℤ := if a ≤ b then b else a

lemma iabs_eq_abs (x : ℤ) : iabs x = |x| := by
  unfold iabs
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (by omega)).symm

lemma imin_eq_min (a b : ℤ) : imin a b = min a b := by
  unfold imin; split_ifs with h <;> [exact (min_eq_left h).symm; exact (min_eq_right (by omega)).symm]

lemma imax_eq_max (a b : ℤ) : imax a b = max a b := by
  unfold imax; split_ifs with h <;> [exact (max_eq_right h).symm; exact (max_eq_left (by omega)).symm]

/-- Fixed-point scale `B = 2^16 = 65536`. -/
def B : ℤ := 65536

lemma B_pos : (0 : ℝ) < (B : ℝ) := by unfold B; norm_num

/-- Ceiling division for any integer `n` and positive `d`. -/
def cdiv (n d : ℤ) : ℤ :=
  Int.ediv (n + d - 1) d

lemma cdiv_nonneg {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : 0 ≤ cdiv n d := by
  unfold cdiv
  exact Int.ediv_nonneg (by omega) (by omega)

lemma le_mul_cdiv {n d : ℤ} (hd : 0 < d) : n ≤ d * cdiv n d := by
  unfold cdiv
  change n ≤ d * ((n + d - 1) / d)
  have hdiv := Int.mul_ediv_add_emod (n + d - 1) d
  have hmod := Int.emod_lt_of_pos (n + d - 1) hd
  linarith

/-- Floor division by 2 for arbitrary integers (exact `Int.ediv`). -/
def fdiv2 (n : ℤ) : ℤ := Int.ediv n 2

lemma fdiv2_mul_le (n : ℤ) : 2 * fdiv2 n ≤ n := by
  unfold fdiv2
  change 2 * (n / 2) ≤ n
  have hdiv := Int.mul_ediv_add_emod n 2
  have hmod := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0)
  linarith

lemma le_fdiv2_add_one (n : ℤ) : n ≤ 2 * fdiv2 n + 1 := by
  unfold fdiv2
  change n ≤ 2 * (n / 2) + 1
  have hdiv := Int.mul_ediv_add_emod n 2
  have hmod := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 2)
  linarith

/-- Ceiling division by 2 for arbitrary integers. -/
def cdiv2 (n : ℤ) : ℤ := fdiv2 (n + 1)

lemma le_two_mul_cdiv2 (n : ℤ) : n ≤ 2 * cdiv2 n := by
  unfold cdiv2
  have := le_fdiv2_add_one (n + 1)
  linarith

/-- 5-variable scaled integer affine form representing
`(c0 + c1*e1 + c2*e2 + c3*e3 + c4*e4 + c5*e5 + η) / B` for `|eᵢ| ≤ 1`, `|η| ≤ err`. -/
structure IAF5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  err : ℤ
  deriving DecidableEq

/-- Semantic validity of an `IAF5` enclosing a real number `v` at noise vector `e`. -/
def IAF5.Contains (a : IAF5) (e1 e2 e3 e4 e5 : ℝ) (v : ℝ) : Prop :=
  0 ≤ a.err ∧
  |v * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
      (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5)| ≤ (a.err : ℝ)

def IAF5.rad (a : IAF5) : ℤ :=
  iabs a.c1 + iabs a.c2 + iabs a.c3 + iabs a.c4 + iabs a.c5 + a.err

def IAF5.lo (a : IAF5) : ℤ := a.c0 - a.rad
def IAF5.hi (a : IAF5) : ℤ := a.c0 + a.rad

def IAF5.const (c : ℤ) (err : ℤ := 0) : IAF5 := ⟨c, 0, 0, 0, 0, 0, err⟩

def IAF5.add (a b : IAF5) : IAF5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5, a.err + b.err⟩

def IAF5.sub (a b : IAF5) : IAF5 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5, a.err + b.err⟩

def IAF5.scale (k : ℤ) (a : IAF5) : IAF5 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4, k * a.c5, iabs k * a.err⟩

def IAF5.div2 (a : IAF5) : IAF5 :=
  let q0 := Int.ediv a.c0 2
  let q1 := Int.ediv a.c1 2
  let q2 := Int.ediv a.c2 2
  let q3 := Int.ediv a.c3 2
  let q4 := Int.ediv a.c4 2
  let q5 := Int.ediv a.c5 2
  let rem := iabs (a.c0 - 2 * q0) + iabs (a.c1 - 2 * q1) + iabs (a.c2 - 2 * q2) +
             iabs (a.c3 - 2 * q3) + iabs (a.c4 - 2 * q4) + iabs (a.c5 - 2 * q5)
  ⟨q0, q1, q2, q3, q4, q5, cdiv (a.err + rem) 2⟩

/-- Rounded quotient by `B = 65536` (soundness holds for any quotient choice). -/
def rdivB (n : ℤ) : ℤ :=
  Int.ediv (n + 32768) B

def IAF5.mul (a b : IAF5) : IAF5 :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + b.c0 * a.c1
  let p2 := a.c0 * b.c2 + b.c0 * a.c2
  let p3 := a.c0 * b.c3 + b.c0 * a.c3
  let p4 := a.c0 * b.c4 + b.c0 * a.c4
  let p5 := a.c0 * b.c5 + b.c0 * a.c5
  let q0 := rdivB p0
  let q1 := rdivB p1
  let q2 := rdivB p2
  let q3 := rdivB p3
  let q4 := rdivB p4
  let q5 := rdivB p5
  let remRound := iabs (p0 - q0 * B) + iabs (p1 - q1 * B) + iabs (p2 - q2 * B) +
                  iabs (p3 - q3 * B) + iabs (p4 - q4 * B) + iabs (p5 - q5 * B)
  let remNL := iabs a.c0 * b.err + iabs b.c0 * a.err + a.rad * b.rad
  ⟨q0, q1, q2, q3, q4, q5, cdiv (remRound + remNL) B⟩

/-! ## Soundness Lemmas for `IAF5` -/

lemma IAF5.rad_eq (a : IAF5) :
    a.rad = |a.c1| + |a.c2| + |a.c3| + |a.c4| + |a.c5| + a.err := by
  unfold IAF5.rad; simp only [iabs_eq_abs]

lemma IAF5.rad_nonneg {a : IAF5} (herr : 0 ≤ a.err) : 0 ≤ a.rad := by
  rw [IAF5.rad_eq]
  have h1 : 0 ≤ |a.c1| := abs_nonneg _
  have h2 : 0 ≤ |a.c2| := abs_nonneg _
  have h3 : 0 ≤ |a.c3| := abs_nonneg _
  have h4 : 0 ≤ |a.c4| := abs_nonneg _
  have h5 : 0 ≤ |a.c5| := abs_nonneg _
  omega

lemma abs_lin_le {c1 c2 c3 c4 c5 : ℤ} {e1 e2 e3 e4 e5 : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1) :
    |(c1 : ℝ) * e1 + (c2 : ℝ) * e2 + (c3 : ℝ) * e3 + (c4 : ℝ) * e4 + (c5 : ℝ) * e5| ≤
      (|c1| : ℝ) + (|c2| : ℝ) + (|c3| : ℝ) + (|c4| : ℝ) + (|c5| : ℝ) := by
  have h1 : |(c1 : ℝ) * e1| ≤ |(c1 : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he1
  have h2 : |(c2 : ℝ) * e2| ≤ |(c2 : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he2
  have h3 : |(c3 : ℝ) * e3| ≤ |(c3 : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he3
  have h4 : |(c4 : ℝ) * e4| ≤ |(c4 : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he4
  have h5 : |(c5 : ℝ) * e5| ≤ |(c5 : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he5
  have ht := abs_add_le ((c1 : ℝ) * e1 + (c2 : ℝ) * e2 + (c3 : ℝ) * e3 + (c4 : ℝ) * e4) ((c5 : ℝ) * e5)
  have ht2 := abs_add_le ((c1 : ℝ) * e1 + (c2 : ℝ) * e2 + (c3 : ℝ) * e3) ((c4 : ℝ) * e4)
  have ht3 := abs_add_le ((c1 : ℝ) * e1 + (c2 : ℝ) * e2) ((c3 : ℝ) * e3)
  have ht4 := abs_add_le ((c1 : ℝ) * e1) ((c2 : ℝ) * e2)
  linarith

lemma IAF5.lo_le_mul_B {a : IAF5} {e1 e2 e3 e4 e5 v : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (ha : a.Contains e1 e2 e3 e4 e5 v) :
    (a.lo : ℝ) ≤ v * (B : ℝ) := by
  have hlin := abs_lin_le (c1 := a.c1) (c2 := a.c2) (c3 := a.c3) (c4 := a.c4) (c5 := a.c5)
    he1 he2 he3 he4 he5
  have hdiff := ha.2
  rw [abs_le] at hlin hdiff
  unfold IAF5.lo
  rw [IAF5.rad_eq]
  push_cast
  linarith

lemma IAF5.mul_B_le_hi {a : IAF5} {e1 e2 e3 e4 e5 v : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (ha : a.Contains e1 e2 e3 e4 e5 v) :
    v * (B : ℝ) ≤ (a.hi : ℝ) := by
  have hlin := abs_lin_le (c1 := a.c1) (c2 := a.c2) (c3 := a.c3) (c4 := a.c4) (c5 := a.c5)
    he1 he2 he3 he4 he5
  have hdiff := ha.2
  rw [abs_le] at hlin hdiff
  unfold IAF5.hi
  rw [IAF5.rad_eq]
  push_cast
  linarith

lemma IAF5.contains_const {c err : ℤ} {e1 e2 e3 e4 e5 v : ℝ}
    (herr : 0 ≤ err) (hv : |v * (B : ℝ) - (c : ℝ)| ≤ (err : ℝ)) :
    (IAF5.const c err).Contains e1 e2 e3 e4 e5 v := by
  refine ⟨herr, ?_⟩
  simpa [IAF5.const] using hv

lemma IAF5.contains_add {a b : IAF5} {e1 e2 e3 e4 e5 u v : ℝ}
    (ha : a.Contains e1 e2 e3 e4 e5 u) (hb : b.Contains e1 e2 e3 e4 e5 v) :
    (a.add b).Contains e1 e2 e3 e4 e5 (u + v) := by
  unfold IAF5.Contains IAF5.add
  refine ⟨by linarith [ha.1, hb.1], ?_⟩
  push_cast
  have hEq : (u + v) * (B : ℝ) -
      (((a.c0 : ℝ) + (b.c0 : ℝ)) + ((a.c1 : ℝ) + (b.c1 : ℝ)) * e1 +
       ((a.c2 : ℝ) + (b.c2 : ℝ)) * e2 + ((a.c3 : ℝ) + (b.c3 : ℝ)) * e3 +
       ((a.c4 : ℝ) + (b.c4 : ℝ)) * e4 + ((a.c5 : ℝ) + (b.c5 : ℝ)) * e5) =
      (u * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
        (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5)) +
      (v * (B : ℝ) - ((b.c0 : ℝ) + (b.c1 : ℝ) * e1 + (b.c2 : ℝ) * e2 +
        (b.c3 : ℝ) * e3 + (b.c4 : ℝ) * e4 + (b.c5 : ℝ) * e5)) := by ring
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add ha.2 hb.2)

lemma IAF5.contains_sub {a b : IAF5} {e1 e2 e3 e4 e5 u v : ℝ}
    (ha : a.Contains e1 e2 e3 e4 e5 u) (hb : b.Contains e1 e2 e3 e4 e5 v) :
    (a.sub b).Contains e1 e2 e3 e4 e5 (u - v) := by
  unfold IAF5.Contains IAF5.sub
  refine ⟨by linarith [ha.1, hb.1], ?_⟩
  push_cast
  have hEq : (u - v) * (B : ℝ) -
      (((a.c0 : ℝ) - (b.c0 : ℝ)) + ((a.c1 : ℝ) - (b.c1 : ℝ)) * e1 +
       ((a.c2 : ℝ) - (b.c2 : ℝ)) * e2 + ((a.c3 : ℝ) - (b.c3 : ℝ)) * e3 +
       ((a.c4 : ℝ) - (b.c4 : ℝ)) * e4 + ((a.c5 : ℝ) - (b.c5 : ℝ)) * e5) =
      (u * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
        (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5)) -
      (v * (B : ℝ) - ((b.c0 : ℝ) + (b.c1 : ℝ) * e1 + (b.c2 : ℝ) * e2 +
        (b.c3 : ℝ) * e3 + (b.c4 : ℝ) * e4 + (b.c5 : ℝ) * e5)) := by ring
  rw [hEq]
  exact (abs_sub _ _).trans (add_le_add ha.2 hb.2)

lemma IAF5.contains_scale (k : ℤ) {a : IAF5} {e1 e2 e3 e4 e5 u : ℝ}
    (ha : a.Contains e1 e2 e3 e4 e5 u) :
    (a.scale k).Contains e1 e2 e3 e4 e5 ((k : ℝ) * u) := by
  unfold IAF5.Contains IAF5.scale
  rw [iabs_eq_abs]
  refine ⟨mul_nonneg (abs_nonneg k) ha.1, ?_⟩
  push_cast
  have hEq : (k : ℝ) * u * (B : ℝ) -
      ((k : ℝ) * (a.c0 : ℝ) + (k : ℝ) * (a.c1 : ℝ) * e1 + (k : ℝ) * (a.c2 : ℝ) * e2 +
       (k : ℝ) * (a.c3 : ℝ) * e3 + (k : ℝ) * (a.c4 : ℝ) * e4 + (k : ℝ) * (a.c5 : ℝ) * e5) =
      (k : ℝ) * (u * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
        (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5)) := by ring
  rw [hEq, abs_mul]
  exact mul_le_mul_of_nonneg_left ha.2 (abs_nonneg _)

lemma IAF5.contains_div2 {a : IAF5} {e1 e2 e3 e4 e5 u : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (ha : a.Contains e1 e2 e3 e4 e5 u) :
    a.div2.Contains e1 e2 e3 e4 e5 (u / 2) := by
  unfold IAF5.Contains IAF5.div2
  set q0 := Int.ediv a.c0 2; set q1 := Int.ediv a.c1 2; set q2 := Int.ediv a.c2 2
  set q3 := Int.ediv a.c3 2; set q4 := Int.ediv a.c4 2; set q5 := Int.ediv a.c5 2
  set rem := iabs (a.c0 - 2 * q0) + iabs (a.c1 - 2 * q1) + iabs (a.c2 - 2 * q2) +
             iabs (a.c3 - 2 * q3) + iabs (a.c4 - 2 * q4) + iabs (a.c5 - 2 * q5)
  have hrem_eq : rem = |a.c0 - 2 * q0| + |a.c1 - 2 * q1| + |a.c2 - 2 * q2| +
      |a.c3 - 2 * q3| + |a.c4 - 2 * q4| + |a.c5 - 2 * q5| := by
    dsimp [rem]; simp only [iabs_eq_abs]
  have hrem : 0 ≤ rem := by
    rw [hrem_eq]
    have := abs_nonneg (a.c0 - 2 * q0); have := abs_nonneg (a.c1 - 2 * q1)
    have := abs_nonneg (a.c2 - 2 * q2); have := abs_nonneg (a.c3 - 2 * q3)
    have := abs_nonneg (a.c4 - 2 * q4); have := abs_nonneg (a.c5 - 2 * q5)
    linarith
  have hnn : 0 ≤ a.err + rem := add_nonneg ha.1 hrem
  refine ⟨cdiv_nonneg hnn (by norm_num), ?_⟩
  have hcdiv : (a.err : ℝ) + (rem : ℝ) ≤ 2 * (cdiv (a.err + rem) 2 : ℝ) := by
    have := le_mul_cdiv (n := a.err + rem) (by norm_num : (0 : ℤ) < 2)
    exact_mod_cast this
  have hlin := abs_lin_le (c1 := a.c1 - 2 * q1) (c2 := a.c2 - 2 * q2)
    (c3 := a.c3 - 2 * q3) (c4 := a.c4 - 2 * q4) (c5 := a.c5 - 2 * q5)
    he1 he2 he3 he4 he5
  have hrem_cast : (rem : ℝ) = |((a.c0 - 2 * q0 : ℤ) : ℝ)| + |((a.c1 - 2 * q1 : ℤ) : ℝ)| +
      |((a.c2 - 2 * q2 : ℤ) : ℝ)| + |((a.c3 - 2 * q3 : ℤ) : ℝ)| + |((a.c4 - 2 * q4 : ℤ) : ℝ)| +
      |((a.c5 - 2 * q5 : ℤ) : ℝ)| := by
    rw [hrem_eq]
    simp only [Int.cast_add, Int.cast_abs]
  have h2 : |2 * (u / 2 * (B : ℝ) - ((q0 : ℝ) + (q1 : ℝ) * e1 + (q2 : ℝ) * e2 +
      (q3 : ℝ) * e3 + (q4 : ℝ) * e4 + (q5 : ℝ) * e5))| ≤ (a.err : ℝ) + (rem : ℝ) := by
    have hEq : 2 * (u / 2 * (B : ℝ) - ((q0 : ℝ) + (q1 : ℝ) * e1 + (q2 : ℝ) * e2 +
        (q3 : ℝ) * e3 + (q4 : ℝ) * e4 + (q5 : ℝ) * e5)) =
        (u * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
          (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5)) +
        ((a.c0 - 2 * q0 : ℤ) : ℝ) +
        (((a.c1 - 2 * q1 : ℤ) : ℝ) * e1 + ((a.c2 - 2 * q2 : ℤ) : ℝ) * e2 +
         ((a.c3 - 2 * q3 : ℤ) : ℝ) * e3 + ((a.c4 - 2 * q4 : ℤ) : ℝ) * e4 +
         ((a.c5 - 2 * q5 : ℤ) : ℝ) * e5) := by push_cast; ring
    rw [hEq]
    have ht1 := abs_add_le
      ((u * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
        (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5)) + ((a.c0 - 2 * q0 : ℤ) : ℝ))
      (((a.c1 - 2 * q1 : ℤ) : ℝ) * e1 + ((a.c2 - 2 * q2 : ℤ) : ℝ) * e2 +
       ((a.c3 - 2 * q3 : ℤ) : ℝ) * e3 + ((a.c4 - 2 * q4 : ℤ) : ℝ) * e4 +
       ((a.c5 - 2 * q5 : ℤ) : ℝ) * e5)
    have ht2 := abs_add_le
      (u * (B : ℝ) - ((a.c0 : ℝ) + (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 +
        (a.c3 : ℝ) * e3 + (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5))
      ((a.c0 - 2 * q0 : ℤ) : ℝ)
    linarith [ha.2, hlin, ht1, ht2, hrem_cast]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith

lemma IAF5.contains_mul {a b : IAF5} {e1 e2 e3 e4 e5 u v : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (ha : a.Contains e1 e2 e3 e4 e5 u) (hb : b.Contains e1 e2 e3 e4 e5 v) :
    (a.mul b).Contains e1 e2 e3 e4 e5 (u * v) := by
  unfold IAF5.Contains IAF5.mul
  set p0 := a.c0 * b.c0
  set p1 := a.c0 * b.c1 + b.c0 * a.c1
  set p2 := a.c0 * b.c2 + b.c0 * a.c2
  set p3 := a.c0 * b.c3 + b.c0 * a.c3
  set p4 := a.c0 * b.c4 + b.c0 * a.c4
  set p5 := a.c0 * b.c5 + b.c0 * a.c5
  set q0 := rdivB p0; set q1 := rdivB p1; set q2 := rdivB p2
  set q3 := rdivB p3; set q4 := rdivB p4; set q5 := rdivB p5
  set remRound := iabs (p0 - q0 * B) + iabs (p1 - q1 * B) + iabs (p2 - q2 * B) +
                  iabs (p3 - q3 * B) + iabs (p4 - q4 * B) + iabs (p5 - q5 * B)
  set remNL := iabs a.c0 * b.err + iabs b.c0 * a.err + a.rad * b.rad
  have hrr_eq : remRound = |p0 - q0 * B| + |p1 - q1 * B| + |p2 - q2 * B| +
      |p3 - q3 * B| + |p4 - q4 * B| + |p5 - q5 * B| := by
    dsimp [remRound]; simp only [iabs_eq_abs]
  have hrnl_eq : remNL = |a.c0| * b.err + |b.c0| * a.err + a.rad * b.rad := by
    dsimp [remNL]; simp only [iabs_eq_abs]
  have hrr : 0 ≤ remRound := by
    rw [hrr_eq]
    have := abs_nonneg (p0 - q0 * B); have := abs_nonneg (p1 - q1 * B)
    have := abs_nonneg (p2 - q2 * B); have := abs_nonneg (p3 - q3 * B)
    have := abs_nonneg (p4 - q4 * B); have := abs_nonneg (p5 - q5 * B)
    linarith
  have hrnl : 0 ≤ remNL := by
    rw [hrnl_eq]
    have := mul_nonneg (abs_nonneg a.c0) hb.1
    have := mul_nonneg (abs_nonneg b.c0) ha.1
    have := mul_nonneg (IAF5.rad_nonneg ha.1) (IAF5.rad_nonneg hb.1)
    linarith
  have hnn : 0 ≤ remRound + remNL := add_nonneg hrr hrnl
  have hBint : (0 : ℤ) < B := by unfold B; norm_num
  refine ⟨cdiv_nonneg hnn hBint, ?_⟩
  have hcdiv : (remRound : ℝ) + (remNL : ℝ) ≤ (B : ℝ) * (cdiv (remRound + remNL) B : ℝ) := by
    have := le_mul_cdiv (n := remRound + remNL) hBint
    exact_mod_cast this
  set LA : ℝ := (a.c1 : ℝ) * e1 + (a.c2 : ℝ) * e2 + (a.c3 : ℝ) * e3 +
                (a.c4 : ℝ) * e4 + (a.c5 : ℝ) * e5
  set LB : ℝ := (b.c1 : ℝ) * e1 + (b.c2 : ℝ) * e2 + (b.c3 : ℝ) * e3 +
                (b.c4 : ℝ) * e4 + (b.c5 : ℝ) * e5
  set ηA : ℝ := u * (B : ℝ) - ((a.c0 : ℝ) + LA)
  set ηB : ℝ := v * (B : ℝ) - ((b.c0 : ℝ) + LB)
  have hηA : |ηA| ≤ (a.err : ℝ) := by simpa [ηA, LA, add_assoc] using ha.2
  have hηB : |ηB| ≤ (b.err : ℝ) := by simpa [ηB, LB, add_assoc] using hb.2
  have hLA : |LA| ≤ (|a.c1| : ℝ) + (|a.c2| : ℝ) + (|a.c3| : ℝ) + (|a.c4| : ℝ) + (|a.c5| : ℝ) :=
    abs_lin_le he1 he2 he3 he4 he5
  have hLB : |LB| ≤ (|b.c1| : ℝ) + (|b.c2| : ℝ) + (|b.c3| : ℝ) + (|b.c4| : ℝ) + (|b.c5| : ℝ) :=
    abs_lin_le he1 he2 he3 he4 he5
  have hda : |LA + ηA| ≤ (a.rad : ℝ) := by
    have ht := abs_add_le LA ηA
    rw [IAF5.rad_eq]; push_cast; linarith
  have hdb : |LB + ηB| ≤ (b.rad : ℝ) := by
    have ht := abs_add_le LB ηB
    rw [IAF5.rad_eq]; push_cast; linarith
  have hNL_bound : |(a.c0 : ℝ) * ηB + (b.c0 : ℝ) * ηA + (LA + ηA) * (LB + ηB)| ≤ (remNL : ℝ) := by
    have ht1 := abs_add_le ((a.c0 : ℝ) * ηB + (b.c0 : ℝ) * ηA) ((LA + ηA) * (LB + ηB))
    have ht2 := abs_add_le ((a.c0 : ℝ) * ηB) ((b.c0 : ℝ) * ηA)
    have hm1 : |(a.c0 : ℝ) * ηB| ≤ |(a.c0 : ℝ)| * (b.err : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hηB (abs_nonneg _)
    have hm2 : |(b.c0 : ℝ) * ηA| ≤ |(b.c0 : ℝ)| * (a.err : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hηA (abs_nonneg _)
    have hm3 : |(LA + ηA) * (LB + ηB)| ≤ (a.rad : ℝ) * (b.rad : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul hda hdb (abs_nonneg _) (by exact_mod_cast IAF5.rad_nonneg ha.1)
    rw [hrnl_eq]; push_cast; linarith
  have hR_bound : |((p0 - q0 * B : ℤ) : ℝ) +
      (((p1 - q1 * B : ℤ) : ℝ) * e1 + ((p2 - q2 * B : ℤ) : ℝ) * e2 +
       ((p3 - q3 * B : ℤ) : ℝ) * e3 + ((p4 - q4 * B : ℤ) : ℝ) * e4 +
       ((p5 - q5 * B : ℤ) : ℝ) * e5)| ≤ (remRound : ℝ) := by
    have hlin := abs_lin_le (c1 := p1 - q1 * B) (c2 := p2 - q2 * B) (c3 := p3 - q3 * B)
      (c4 := p4 - q4 * B) (c5 := p5 - q5 * B) he1 he2 he3 he4 he5
    have ht := abs_add_le ((p0 - q0 * B : ℤ) : ℝ)
      (((p1 - q1 * B : ℤ) : ℝ) * e1 + ((p2 - q2 * B : ℤ) : ℝ) * e2 +
       ((p3 - q3 * B : ℤ) : ℝ) * e3 + ((p4 - q4 * B : ℤ) : ℝ) * e4 +
       ((p5 - q5 * B : ℤ) : ℝ) * e5)
    have hrr_cast : (remRound : ℝ) = |((p0 - q0 * B : ℤ) : ℝ)| + |((p1 - q1 * B : ℤ) : ℝ)| +
        |((p2 - q2 * B : ℤ) : ℝ)| + |((p3 - q3 * B : ℤ) : ℝ)| + |((p4 - q4 * B : ℤ) : ℝ)| +
        |((p5 - q5 * B : ℤ) : ℝ)| := by
      rw [hrr_eq]; simp only [Int.cast_add, Int.cast_abs]
    linarith
  have hprod : (B : ℝ) * (u * v * (B : ℝ) -
      ((q0 : ℝ) + (q1 : ℝ) * e1 + (q2 : ℝ) * e2 + (q3 : ℝ) * e3 + (q4 : ℝ) * e4 + (q5 : ℝ) * e5)) =
      (((p0 - q0 * B : ℤ) : ℝ) +
       (((p1 - q1 * B : ℤ) : ℝ) * e1 + ((p2 - q2 * B : ℤ) : ℝ) * e2 +
        ((p3 - q3 * B : ℤ) : ℝ) * e3 + ((p4 - q4 * B : ℤ) : ℝ) * e4 +
        ((p5 - q5 * B : ℤ) : ℝ) * e5)) +
      ((a.c0 : ℝ) * ηB + (b.c0 : ℝ) * ηA + (LA + ηA) * (LB + ηB)) := by
    have hu : u * (B : ℝ) = (a.c0 : ℝ) + (LA + ηA) := by dsimp [ηA]; ring
    have hv : v * (B : ℝ) = (b.c0 : ℝ) + (LB + ηB) := by dsimp [ηB]; ring
    have hmul : (B : ℝ) * (u * v * (B : ℝ)) = (u * (B : ℝ)) * (v * (B : ℝ)) := by ring
    rw [mul_sub, hmul, hu, hv]
    dsimp [p0, p1, p2, p3, p4, p5, LA, LB]
    push_cast
    ring
  have hBmul : (B : ℝ) * |u * v * (B : ℝ) -
      ((q0 : ℝ) + (q1 : ℝ) * e1 + (q2 : ℝ) * e2 + (q3 : ℝ) * e3 + (q4 : ℝ) * e4 + (q5 : ℝ) * e5)| ≤
      (B : ℝ) * (cdiv (remRound + remNL) B : ℝ) := by
    calc (B : ℝ) * |u * v * (B : ℝ) -
            ((q0 : ℝ) + (q1 : ℝ) * e1 + (q2 : ℝ) * e2 + (q3 : ℝ) * e3 + (q4 : ℝ) * e4 + (q5 : ℝ) * e5)|
        = |(B : ℝ) * (u * v * (B : ℝ) -
            ((q0 : ℝ) + (q1 : ℝ) * e1 + (q2 : ℝ) * e2 + (q3 : ℝ) * e3 + (q4 : ℝ) * e4 + (q5 : ℝ) * e5))| := by
            rw [abs_mul, abs_of_pos B_pos]
      _ = |(((p0 - q0 * B : ℤ) : ℝ) +
            (((p1 - q1 * B : ℤ) : ℝ) * e1 + ((p2 - q2 * B : ℤ) : ℝ) * e2 +
             ((p3 - q3 * B : ℤ) : ℝ) * e3 + ((p4 - q4 * B : ℤ) : ℝ) * e4 +
             ((p5 - q5 * B : ℤ) : ℝ) * e5)) +
            ((a.c0 : ℝ) * ηB + (b.c0 : ℝ) * ηA + (LA + ηA) * (LB + ηB))| := by rw [hprod]
      _ ≤ (remRound : ℝ) + (remNL : ℝ) := (abs_add_le _ _).trans (add_le_add hR_bound hNL_bound)
      _ ≤ (B : ℝ) * (cdiv (remRound + remNL) B : ℝ) := hcdiv
  exact le_of_mul_le_mul_left hBmul B_pos

/-! ## Box Verifier for the `141 / 100` Algebraic Contradiction -/

/-- Integer box in scale `B = 65536` for `(s, d, mx, my, t)`. -/
structure Box5 where
  sLo : ℤ
  sHi : ℤ
  dLo : ℤ
  dHi : ℤ
  mxLo : ℤ
  mxHi : ℤ
  myLo : ℤ
  myHi : ℤ
  tLo : ℤ
  tHi : ℤ

def Box5.Contains (b : Box5) (s d mx my t : ℝ) : Prop :=
  (b.sLo : ℝ) ≤ s * (B : ℝ) ∧ s * (B : ℝ) ≤ (b.sHi : ℝ) ∧
  (b.dLo : ℝ) ≤ d * (B : ℝ) ∧ d * (B : ℝ) ≤ (b.dHi : ℝ) ∧
  (b.mxLo : ℝ) ≤ mx * (B : ℝ) ∧ mx * (B : ℝ) ≤ (b.mxHi : ℝ) ∧
  (b.myLo : ℝ) ≤ my * (B : ℝ) ∧ my * (B : ℝ) ≤ (b.myHi : ℝ) ∧
  (b.tLo : ℝ) ≤ t * (B : ℝ) ∧ t * (B : ℝ) ≤ (b.tHi : ℝ)

/-- Upper integer bound on `400 / 141` in scale `B = 65536`: `400 / 141 ≤ 185918 / 65536`. -/
def S2Hi : ℤ := 185918

/-- Exact enclosure of `400 / 141` in `IAF5` (since `185917 / B ≤ 400 / 141 ≤ 185918 / B`). -/
def S2AF : IAF5 := IAF5.const S2Hi 1

def ONE : IAF5 := IAF5.const B 0

def mkVarAF (lo hi : ℤ) (idx : Nat) : IAF5 :=
  let mid := fdiv2 (lo + hi)
  let rad := hi - mid
  match idx with
  | 0 => ⟨mid, rad, 0, 0, 0, 0, 0⟩
  | 1 => ⟨mid, 0, rad, 0, 0, 0, 0⟩
  | 2 => ⟨mid, 0, 0, rad, 0, 0, 0⟩
  | 3 => ⟨mid, 0, 0, 0, rad, 0, 0⟩
  | _ => ⟨mid, 0, 0, 0, 0, rad, 0⟩

/-- Kernel-reducible integer lower-bound square root via two Newton steps plus an explicit
verification check `0 ≤ g ∧ g * g ≤ n`. -/
def isqrtNear (n : ℤ) : ℤ :=
  let g0 : ℤ := 185363
  let g1 : ℤ := Int.ediv (g0 + Int.ediv n g0) 2
  let g2 : ℤ := Int.ediv (g1 + Int.ediv n g1) 2
  if 0 ≤ g2 ∧ g2 * g2 ≤ n then g2
  else if 0 ≤ g2 - 1 ∧ (g2 - 1) * (g2 - 1) ≤ n then g2 - 1
  else 0

lemma isqrtNear_sq_le {n : ℤ} (hn : 0 ≤ n) : isqrtNear n * isqrtNear n ≤ n := by
  dsimp only [isqrtNear]
  split_ifs with h1 h2
  · exact h1.2
  · exact h2.2
  · simpa using hn

/-- Geometric feasibility inequalities produced by `BoxAndTrapezoids` and `CornerQuad`
for the normalized `(s, d, mx, my, t)` parameters at bound `C = 141 / 100`. -/
structure GeomFeasible (s d mx my t : ℝ) : Prop where
  hs0 : 0 ≤ s
  harea : 8 ≤ s ^ 2 - d ^ 2
  hs_hi : s ≤ 400 / 141
  hmx0 : 0 ≤ mx
  hmx_hi : 2 * mx ≤ s + d - 2
  hmy0 : 0 ≤ my
  hmy_hi : 2 * my ≤ s - d - 2
  ht_north : ((s - d) / 2 + my - 1 - (s ^ 2 - d ^ 2 - 8) / (s + d)) * |t| ≤
    4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2
  ht_east : ((s + d) / 2 + mx - 1 - (s ^ 2 - d ^ 2 - 8) / (s - d)) * t ≤
    4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2

/-- Positivity of the four `Q_SW1` coefficients and its numerator polynomial
`G = 16 A₂ B₁ (A₁ B₂ + A₂ B₁) - (B₂ A₂ P₁² + 2 A₂ B₁ P₁ P₂ - A₁ B₁ P₂²) > 0`,
which yields `Area(Q_SW1) < 8`. -/
def QuadPolyPos (s d mx my t d₁ d₂ : ℝ) : Prop :=
  let a1 := mx - (s + d) / 2
  let b1 := mx + (s + d) / 2
  let a2 := my - (s - d) / 2
  let b2 := my + (s - d) / 2
  let A1 := b2 - 1
  let B1 := 1 - mx - t
  let A2 := 1 + my + t
  let B2 := b1 - 1
  let P1 := A1 * (1 - a1) + B1 * (1 - a2) + d₁
  let P2 := A2 * (1 - a1) + B2 * (1 + a2) + d₂
  0 < A1 ∧ 0 < B1 ∧ 0 < A2 ∧ 0 < B2 ∧
  0 < 16 * A2 * B1 * (A1 * B2 + A2 * B1) -
      (B2 * A2 * P1 ^ 2 + 2 * A2 * B1 * P1 * P2 - A1 * B1 * P2 ^ 2)

/-- Fast integer domain tightening and feasibility pruning on a box (zero `IAF5` multiplications). -/
def tightenBox (b : Box5) : Option Box5 :=
  let d2Lo : ℤ := if b.dLo ≤ 0 ∧ 0 ≤ b.dHi then 0 else imin (b.dLo * b.dLo) (b.dHi * b.dHi)
  let sMinInt : ℤ := isqrtNear (8 * B * B + d2Lo)
  let sLo := imax b.sLo sMinInt
  let sHi := b.sHi
  if sHi < sLo ∨ sHi * sHi < 8 * B * B + d2Lo then none
  else
    let xHi := sHi + b.dHi
    let yHi := sHi - b.dLo
    if 2 * b.mxLo > xHi - 2 * B ∨ 2 * b.myLo > yHi - 2 * B then none
    else
      let mxHi := imin b.mxHi (cdiv2 (xHi - 2 * B))
      let myHi := imin b.myHi (cdiv2 (yHi - 2 * B))
      if mxHi < b.mxLo ∨ myHi < b.myLo then none
      else
        let xy8HiB2 := imax 0 (sHi * sHi - d2Lo - 8 * B * B)
        let rhsHiB2 := 4 * (S2Hi - sLo) * B + cdiv (imax 0 (sLo * sLo - d2Lo - 8 * B * B)) 2
        let xLo := sLo + b.dLo
        let yLo := sLo - b.dHi
        let (tLo1, tHi1) :=
          if 0 < xLo then
            let b2m1Lo := fdiv2 (sLo - b.dHi) + b.myLo - B
            let denNLo := b2m1Lo - cdiv xy8HiB2 xLo
            if 3276 < denNLo then
              let tHiB := cdiv rhsHiB2 denNLo
              (imax b.tLo (-tHiB), imin b.tHi tHiB)
            else (b.tLo, b.tHi)
          else (b.tLo, b.tHi)
        let tHi2 :=
          if 0 < yLo then
            let b1m1Lo := fdiv2 (sLo + b.dLo) + b.mxLo - B
            let denELo := b1m1Lo - cdiv xy8HiB2 yLo
            if 3276 < denELo then
              let tHiE := cdiv rhsHiB2 denELo
              imin tHi1 tHiE
            else tHi1
          else tHi1
        if tHi2 < tLo1 then none
        else some ⟨sLo, sHi, b.dLo, b.dHi, b.mxLo, mxHi, b.myLo, myHi, tLo1, tHi2⟩

/-- Final integer lower-bound check on `G0, G1, G2, A1, B1, A2, B2`. -/
def certLeafCheckBounds (A1 B1 A2 B2 G0 G1 G2 : IAF5) (qCoeffHi D0Hi : ℤ) : Bool :=
  let qErr := cdiv (qCoeffHi * D0Hi * D0Hi) (B * B)
  decide (0 < imin G0.lo (imin G1.lo G2.lo) - qErr ∧
    0 < A1.lo ∧ 0 < B1.lo ∧ 0 < A2.lo ∧ 0 < B2.lo)

/-- Evaluate simplex vertex polynomials `G0, G1, G2` and quadratic tail bound `qCoeffHi`. -/
def certLeafEvalSimplex (A1 B1 A2 B2 A2B1 A1B2 B2A2 A2P10 B1P20 U1 U2 D0 : IAF5) (D0Hi : ℤ) : Bool :=
  let G0 := ((A2B1.mul (A1B2.add A2B1)).scale 16).sub ((U1.mul A2P10).add (U2.mul B1P20))
  let c1 := (A2.mul U1).scale 2
  let c2 := (B1.mul U2).scale 2
  let qCoeffHi := imax 0 ((B2A2.add A2B1).hi)
  let G1 := G0.sub (c1.mul D0)
  let G2 := G0.sub (c2.mul D0)
  certLeafCheckBounds A1 B1 A2 B2 G0 G1 G2 qCoeffHi D0Hi

/-- Form quadratic products and linear forms `U1, U2`. -/
def certLeafEvalQuadratic (A1 B1 A2 B2 P10 P20 D0 : IAF5) (D0Hi : ℤ) : Bool :=
  let A2B1 := A2.mul B1
  let A1B2 := A1.mul B2
  let B2A2 := B2.mul A2
  let A2P10 := A2.mul P10
  let B1P20 := B1.mul P20
  let U1 := (B2.mul P10).add B1P20
  let U2 := A2P10.sub (A1.mul P20)
  certLeafEvalSimplex A1 B1 A2 B2 A2B1 A1B2 B2A2 A2P10 B1P20 U1 U2 D0 D0Hi

/-- Form geometric quantities `A1, B1, A2, B2, P10, P20, D0` from variable enclosures. -/
def certLeafEvalGeometry (s d mx my t : IAF5) (D0Hi : ℤ) : Bool :=
  let xh := (s.add d).div2
  let yh := (s.sub d).div2
  let b1 := xh.add mx
  let a1 := mx.sub xh
  let b2 := yh.add my
  let a2 := my.sub yh
  let A1 := b2.sub ONE
  let B1 := (ONE.sub mx).sub t
  let A2 := (ONE.add my).add t
  let B2 := b1.sub ONE
  let D0 := (S2AF.sub s).scale 4
  let P10 := (A1.mul (ONE.sub a1)).add (B1.mul (ONE.sub a2))
  let P20 := (A2.mul (ONE.sub a1)).add (B2.mul (ONE.add a2))
  certLeafEvalQuadratic A1 B1 A2 B2 P10 P20 D0 D0Hi

/-- Factored `IAF5` leaf evaluator (14 `IAF5.mul` calls; checks all 3 simplex vertices `G0, G1, G2`). -/
def certLeaf (b : Box5) : Bool :=
  certLeafEvalGeometry (mkVarAF b.sLo b.sHi 0) (mkVarAF b.dLo b.dHi 1)
    (mkVarAF b.mxLo b.mxHi 2) (mkVarAF b.myLo b.myHi 3) (mkVarAF b.tLo b.tHi 4)
    (imax 0 (4 * (S2Hi - b.sLo)))

def splitBox (b : Box5) (axis : Nat) : Box5 × Box5 :=
  match axis with
  | 0 =>
    let mid := fdiv2 (b.sLo + b.sHi)
    (⟨b.sLo, mid, b.dLo, b.dHi, b.mxLo, b.mxHi, b.myLo, b.myHi, b.tLo, b.tHi⟩,
     ⟨mid, b.sHi, b.dLo, b.dHi, b.mxLo, b.mxHi, b.myLo, b.myHi, b.tLo, b.tHi⟩)
  | 1 =>
    let mid := fdiv2 (b.dLo + b.dHi)
    (⟨b.sLo, b.sHi, b.dLo, mid, b.mxLo, b.mxHi, b.myLo, b.myHi, b.tLo, b.tHi⟩,
     ⟨b.sLo, b.sHi, mid, b.dHi, b.mxLo, b.mxHi, b.myLo, b.myHi, b.tLo, b.tHi⟩)
  | 2 =>
    let mid := fdiv2 (b.mxLo + b.mxHi)
    (⟨b.sLo, b.sHi, b.dLo, b.dHi, b.mxLo, mid, b.myLo, b.myHi, b.tLo, b.tHi⟩,
     ⟨b.sLo, b.sHi, b.dLo, b.dHi, mid, b.mxHi, b.myLo, b.myHi, b.tLo, b.tHi⟩)
  | 3 =>
    let mid := fdiv2 (b.myLo + b.myHi)
    (⟨b.sLo, b.sHi, b.dLo, b.dHi, b.mxLo, b.mxHi, b.myLo, mid, b.tLo, b.tHi⟩,
     ⟨b.sLo, b.sHi, b.dLo, b.dHi, b.mxLo, b.mxHi, mid, b.myHi, b.tLo, b.tHi⟩)
  | _ =>
    let mid := fdiv2 (b.tLo + b.tHi)
    (⟨b.sLo, b.sHi, b.dLo, b.dHi, b.mxLo, b.mxHi, b.myLo, b.myHi, b.tLo, mid⟩,
     ⟨b.sLo, b.sHi, b.dLo, b.dHi, b.mxLo, b.mxHi, b.myLo, b.myHi, mid, b.tHi⟩)

/-- Binary partition certificate tree: `.c` certifies/prunes a leaf, `.s ax l r` splits along `ax`. -/
inductive CertTree
  | c
  | s (ax : Nat) (l r : CertTree)

/-- Kernel-reducible certificate checker (runs `certLeaf` only on leaves). -/
def checkTree : CertTree → Box5 → Bool
  | .c, b =>
    match tightenBox b with
    | none => true
    | some b' => certLeaf b'
  | .s ax l r, b =>
    match tightenBox b with
    | none => true
    | some b' =>
      let p := splitBox b' ax
      checkTree l p.1 && checkTree r p.2

/-! ## Soundness of `tightenBox`, `certLeaf`, and `checkTree` -/

lemma S2Hi_ge : (400 / 141 : ℝ) * (B : ℝ) ≤ (S2Hi : ℝ) := by
  unfold B S2Hi; norm_num

lemma S2AF_contains (e1 e2 e3 e4 e5 : ℝ) :
    S2AF.Contains e1 e2 e3 e4 e5 (400 / 141 : ℝ) := by
  apply IAF5.contains_const (by norm_num)
  unfold B S2Hi
  rw [abs_le]
  constructor <;> norm_num

lemma ONE_contains (e1 e2 e3 e4 e5 : ℝ) :
    ONE.Contains e1 e2 e3 e4 e5 1 := by
  apply IAF5.contains_const le_rfl
  simp

lemma exists_noise_of_bounds {lo hi : ℤ} {v : ℝ}
    (hlo : (lo : ℝ) ≤ v * (B : ℝ)) (hhi : v * (B : ℝ) ≤ (hi : ℝ)) :
    ∃ e : ℝ, |e| ≤ 1 ∧ v * (B : ℝ) = (fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e := by
  set mid : ℤ := fdiv2 (lo + hi)
  set rad : ℤ := hi - mid
  have h2le : 2 * mid ≤ lo + hi := fdiv2_mul_le (lo + hi)
  have hle2 : lo + hi ≤ 2 * mid + 1 := le_fdiv2_add_one (lo + hi)
  have hlo_hi : lo ≤ hi := by exact_mod_cast (hlo.trans hhi)
  have hrad_nn : 0 ≤ rad := by dsimp [rad]; omega
  have hlo_ge : mid - rad ≤ lo := by dsimp [rad]; omega
  have hlo_ge' : (mid : ℝ) - (rad : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo_ge
  have hhi_eq : (hi : ℝ) = (mid : ℝ) + (rad : ℝ) := by
    have : hi = mid + rad := by dsimp [rad]; ring
    exact_mod_cast this
  by_cases hrz : rad = 0
  · refine ⟨0, by norm_num, ?_⟩
    have hrad0 : (rad : ℝ) = 0 := by exact_mod_cast hrz
    linarith
  · have hrad_pos : (0 : ℝ) < (rad : ℝ) := by
      have : 0 < rad := lt_of_le_of_ne hrad_nn (Ne.symm hrz)
      exact_mod_cast this
    refine ⟨(v * (B : ℝ) - (mid : ℝ)) / (rad : ℝ), ?_, ?_⟩
    · rw [abs_le, le_div_iff₀ hrad_pos, div_le_iff₀ hrad_pos]
      constructor <;> linarith
    · rw [mul_div_cancel₀ _ hrad_pos.ne']
      ring

lemma mkVarAF_contains_s {lo hi : ℤ} {s e1 e2 e3 e4 e5 : ℝ}
    (hs : s * (B : ℝ) = (fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e1) :
    (mkVarAF lo hi 0).Contains e1 e2 e3 e4 e5 s := by
  refine ⟨le_rfl, ?_⟩
  change |s * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e1 +
      ((0 : ℤ) : ℝ) * e2 + ((0 : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 + ((0 : ℤ) : ℝ) * e5)| ≤
      ((0 : ℤ) : ℝ)
  have h0 : s * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e1 +
      ((0 : ℤ) : ℝ) * e2 + ((0 : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 + ((0 : ℤ) : ℝ) * e5) = 0 := by
    rw [hs]; push_cast; ring
  rw [h0, abs_zero]; norm_num

lemma mkVarAF_contains_d {lo hi : ℤ} {d e1 e2 e3 e4 e5 : ℝ}
    (hd : d * (B : ℝ) = (fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e2) :
    (mkVarAF lo hi 1).Contains e1 e2 e3 e4 e5 d := by
  refine ⟨le_rfl, ?_⟩
  change |d * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 +
      ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e2 + ((0 : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 +
      ((0 : ℤ) : ℝ) * e5)| ≤ ((0 : ℤ) : ℝ)
  have h0 : d * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 +
      ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e2 + ((0 : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 +
      ((0 : ℤ) : ℝ) * e5) = 0 := by
    rw [hd]; push_cast; ring
  rw [h0, abs_zero]; norm_num

lemma mkVarAF_contains_mx {lo hi : ℤ} {mx e1 e2 e3 e4 e5 : ℝ}
    (hmx : mx * (B : ℝ) = (fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e3) :
    (mkVarAF lo hi 2).Contains e1 e2 e3 e4 e5 mx := by
  refine ⟨le_rfl, ?_⟩
  change |mx * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 + ((0 : ℤ) : ℝ) * e2 +
      ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 + ((0 : ℤ) : ℝ) * e5)| ≤
      ((0 : ℤ) : ℝ)
  have h0 : mx * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 + ((0 : ℤ) : ℝ) * e2 +
      ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 + ((0 : ℤ) : ℝ) * e5) = 0 := by
    rw [hmx]; push_cast; ring
  rw [h0, abs_zero]; norm_num

lemma mkVarAF_contains_my {lo hi : ℤ} {my e1 e2 e3 e4 e5 : ℝ}
    (hmy : my * (B : ℝ) = (fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e4) :
    (mkVarAF lo hi 3).Contains e1 e2 e3 e4 e5 my := by
  refine ⟨le_rfl, ?_⟩
  change |my * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 + ((0 : ℤ) : ℝ) * e2 +
      ((0 : ℤ) : ℝ) * e3 + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e4 + ((0 : ℤ) : ℝ) * e5)| ≤
      ((0 : ℤ) : ℝ)
  have h0 : my * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 + ((0 : ℤ) : ℝ) * e2 +
      ((0 : ℤ) : ℝ) * e3 + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e4 + ((0 : ℤ) : ℝ) * e5) = 0 := by
    rw [hmy]; push_cast; ring
  rw [h0, abs_zero]; norm_num

lemma mkVarAF_contains_t {lo hi : ℤ} {t e1 e2 e3 e4 e5 : ℝ}
    (ht : t * (B : ℝ) = (fdiv2 (lo + hi) : ℝ) + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e5) :
    (mkVarAF lo hi 4).Contains e1 e2 e3 e4 e5 t := by
  refine ⟨le_rfl, ?_⟩
  change |t * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 + ((0 : ℤ) : ℝ) * e2 +
      ((0 : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e5)| ≤
      ((0 : ℤ) : ℝ)
  have h0 : t * (B : ℝ) - ((fdiv2 (lo + hi) : ℝ) + ((0 : ℤ) : ℝ) * e1 + ((0 : ℤ) : ℝ) * e2 +
      ((0 : ℤ) : ℝ) * e3 + ((0 : ℤ) : ℝ) * e4 + ((hi - fdiv2 (lo + hi) : ℤ) : ℝ) * e5) = 0 := by
    rw [ht]; push_cast; ring
  rw [h0, abs_zero]; norm_num

lemma frac_mul_B_eq {num den : ℝ} (hB : (B : ℝ) ≠ 0) :
    num / den * (B : ℝ) = (num * (B : ℝ) ^ 2) / (den * (B : ℝ)) := by
  rw [div_mul_eq_mul_div, ← mul_div_mul_right (num * (B : ℝ)) den hB]
  congr 1; ring

lemma tighten_north_bound {s d mx my t : ℝ} {sLo dLo dHi myLo xy8HiB2 rhsHiB2 : ℤ}
    (hF : GeomFeasible s d mx my t)
    (hsLo : (sLo : ℝ) ≤ s * (B : ℝ)) (hdLo : (dLo : ℝ) ≤ d * (B : ℝ))
    (hdHi : d * (B : ℝ) ≤ (dHi : ℝ)) (hmyLo : (myLo : ℝ) ≤ my * (B : ℝ))
    (hxy8_nn : 0 ≤ xy8HiB2) (hxy8_le : (s ^ 2 - d ^ 2 - 8) * (B : ℝ) ^ 2 ≤ (xy8HiB2 : ℝ))
    (hrhs_le : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 ≤ (rhsHiB2 : ℝ))
    (hx : 0 < sLo + dLo)
    (hden : 3276 < fdiv2 (sLo - dHi) + myLo - B - cdiv xy8HiB2 (sLo + dLo)) :
    |t * (B : ℝ)| ≤ (cdiv rhsHiB2 (fdiv2 (sLo - dHi) + myLo - B - cdiv xy8HiB2 (sLo + dLo)) : ℝ) := by
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  set xLo := sLo + dLo
  set b2m1Lo := fdiv2 (sLo - dHi) + myLo - B
  set denNLo := b2m1Lo - cdiv xy8HiB2 xLo
  set tHiB := cdiv rhsHiB2 denNLo
  have hxR : (0 : ℝ) < (xLo : ℝ) := by exact_mod_cast hx
  have hxle : (xLo : ℝ) ≤ (s + d) * (B : ℝ) := by dsimp [xLo]; push_cast; linarith
  have hsd_pos : 0 < s + d := by nlinarith
  have hden_pos : (0 : ℝ) < (denNLo : ℝ) := by
    have : (0 : ℤ) < denNLo := by omega
    exact_mod_cast this
  have hden_le : (denNLo : ℝ) ≤
      ((s - d) / 2 + my - 1 - (s ^ 2 - d ^ 2 - 8) / (s + d)) * (B : ℝ) := by
    have hf2 : 2 * (fdiv2 (sLo - dHi) : ℝ) ≤ ((sLo - dHi : ℤ) : ℝ) := by
      exact_mod_cast fdiv2_mul_le (sLo - dHi)
    have hb2 : (b2m1Lo : ℝ) ≤ ((s - d) / 2 + my - 1) * (B : ℝ) := by
      dsimp [b2m1Lo]; push_cast at hf2 ⊢; linarith
    have hcdiv : (xy8HiB2 : ℝ) ≤ (xLo : ℝ) * (cdiv xy8HiB2 xLo : ℝ) := by
      exact_mod_cast le_mul_cdiv (n := xy8HiB2) hx
    have hfrac : (s ^ 2 - d ^ 2 - 8) / (s + d) * (B : ℝ) ≤ (cdiv xy8HiB2 xLo : ℝ) := by
      rw [frac_mul_B_eq hB.ne', div_le_iff₀ (mul_pos hsd_pos hB)]
      have hc_nn : (0 : ℝ) ≤ (cdiv xy8HiB2 xLo : ℝ) := by
        exact_mod_cast cdiv_nonneg hxy8_nn hx
      nlinarith
    dsimp [denNLo]; push_cast; linarith
  have htabs : |t| * (B : ℝ) ≤ (tHiB : ℝ) := by
    have h1 : (denNLo : ℝ) * (|t| * (B : ℝ)) ≤ (rhsHiB2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hF.ht_north (sq_nonneg (B : ℝ))
      have hL : (denNLo : ℝ) * (|t| * (B : ℝ)) ≤
          ((s - d) / 2 + my - 1 - (s ^ 2 - d ^ 2 - 8) / (s + d)) * |t| * (B : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hden_le (mul_nonneg (abs_nonneg t) hB.le)
        linarith
      linarith
    have h2 : (rhsHiB2 : ℝ) ≤ (denNLo : ℝ) * (tHiB : ℝ) := by
      exact_mod_cast le_mul_cdiv (n := rhsHiB2) (by omega : (0 : ℤ) < denNLo)
    nlinarith
  rw [abs_mul, abs_of_pos hB]; exact htabs

lemma tighten_east_bound {s d mx my t : ℝ} {sLo dLo dHi mxLo xy8HiB2 rhsHiB2 : ℤ}
    (hF : GeomFeasible s d mx my t)
    (hsLo : (sLo : ℝ) ≤ s * (B : ℝ)) (hdLo : (dLo : ℝ) ≤ d * (B : ℝ))
    (hdHi : d * (B : ℝ) ≤ (dHi : ℝ)) (hmxLo : (mxLo : ℝ) ≤ mx * (B : ℝ))
    (hxy8_nn : 0 ≤ xy8HiB2) (hxy8_le : (s ^ 2 - d ^ 2 - 8) * (B : ℝ) ^ 2 ≤ (xy8HiB2 : ℝ))
    (hrhs_nn : 0 ≤ rhsHiB2)
    (hrhs_le : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 ≤ (rhsHiB2 : ℝ))
    (hy : 0 < sLo - dHi)
    (hden : 3276 < fdiv2 (sLo + dLo) + mxLo - B - cdiv xy8HiB2 (sLo - dHi)) :
    t * (B : ℝ) ≤ (cdiv rhsHiB2 (fdiv2 (sLo + dLo) + mxLo - B - cdiv xy8HiB2 (sLo - dHi)) : ℝ) := by
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  set yLo := sLo - dHi
  set b1m1Lo := fdiv2 (sLo + dLo) + mxLo - B
  set denELo := b1m1Lo - cdiv xy8HiB2 yLo
  set tHiE := cdiv rhsHiB2 denELo
  by_cases htpos : 0 ≤ t
  · have hyR : (0 : ℝ) < (yLo : ℝ) := by exact_mod_cast hy
    have hyle : (yLo : ℝ) ≤ (s - d) * (B : ℝ) := by dsimp [yLo]; push_cast; linarith
    have hsd_pos : 0 < s - d := by nlinarith
    have hden_pos : (0 : ℝ) < (denELo : ℝ) := by
      have : (0 : ℤ) < denELo := by omega
      exact_mod_cast this
    have hden_le : (denELo : ℝ) ≤
        ((s + d) / 2 + mx - 1 - (s ^ 2 - d ^ 2 - 8) / (s - d)) * (B : ℝ) := by
      have hf2 : 2 * (fdiv2 (sLo + dLo) : ℝ) ≤ ((sLo + dLo : ℤ) : ℝ) := by
        exact_mod_cast fdiv2_mul_le (sLo + dLo)
      have hb1 : (b1m1Lo : ℝ) ≤ ((s + d) / 2 + mx - 1) * (B : ℝ) := by
        dsimp [b1m1Lo]; push_cast at hf2 ⊢; linarith
      have hcdiv : (xy8HiB2 : ℝ) ≤ (yLo : ℝ) * (cdiv xy8HiB2 yLo : ℝ) := by
        exact_mod_cast le_mul_cdiv (n := xy8HiB2) hy
      have hfrac : (s ^ 2 - d ^ 2 - 8) / (s - d) * (B : ℝ) ≤ (cdiv xy8HiB2 yLo : ℝ) := by
        rw [frac_mul_B_eq hB.ne', div_le_iff₀ (mul_pos hsd_pos hB)]
        have hc_nn : (0 : ℝ) ≤ (cdiv xy8HiB2 yLo : ℝ) := by
          exact_mod_cast cdiv_nonneg hxy8_nn hy
        nlinarith
      dsimp [denELo]; push_cast; linarith
    have h1 : (denELo : ℝ) * (t * (B : ℝ)) ≤ (rhsHiB2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hF.ht_east (sq_nonneg (B : ℝ))
      have hL : (denELo : ℝ) * (t * (B : ℝ)) ≤
          ((s + d) / 2 + mx - 1 - (s ^ 2 - d ^ 2 - 8) / (s - d)) * t * (B : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hden_le (mul_nonneg htpos hB.le)
        linarith
      linarith
    have h2 : (rhsHiB2 : ℝ) ≤ (denELo : ℝ) * (tHiE : ℝ) := by
      exact_mod_cast le_mul_cdiv (n := rhsHiB2) (by omega : (0 : ℤ) < denELo)
    nlinarith
  · push Not at htpos
    have htE_nn : (0 : ℝ) ≤ (tHiE : ℝ) := by
      exact_mod_cast cdiv_nonneg hrhs_nn (by omega : (0 : ℤ) < denELo)
    nlinarith

lemma tightenBox_sound {b : Box5} {s d mx my t : ℝ}
    (hF : GeomFeasible s d mx my t) (hb : b.Contains s d mx my t) :
    ∃ b', tightenBox b = some b' ∧ b'.Contains s d mx my t := by
  rcases hb with ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  -- Step 1: d2Lo ≤ (d * B)^2
  set d2Lo : ℤ := if b.dLo ≤ 0 ∧ 0 ≤ b.dHi then 0 else imin (b.dLo * b.dLo) (b.dHi * b.dHi)
  have hd2Lo_nn : 0 ≤ d2Lo := by
    dsimp [d2Lo]; split_ifs
    · exact le_rfl
    · rw [imin_eq_min]; exact le_min (mul_self_nonneg b.dLo) (mul_self_nonneg b.dHi)
  have hd2Lo_le : (d2Lo : ℝ) ≤ (d * (B : ℝ)) ^ 2 := by
    dsimp [d2Lo]; split_ifs with h
    · push_cast; exact sq_nonneg _
    · rw [imin_eq_min]; push_cast
      have hnot : 0 < b.dLo ∨ b.dHi < 0 := by omega
      rcases hnot with hpos | hneg
      · have hposR : (0 : ℝ) < (b.dLo : ℝ) := by exact_mod_cast hpos
        exact le_trans (min_le_left _ _) (by nlinarith)
      · have hnegR : (b.dHi : ℝ) < 0 := by exact_mod_cast hneg
        exact le_trans (min_le_right _ _) (by nlinarith)
  -- Step 2: sMinInt ≤ s * B
  set sMinInt : ℤ := isqrtNear (8 * B * B + d2Lo)
  have h8d2_nn : 0 ≤ 8 * B * B + d2Lo := by
    have : 0 ≤ 8 * B * B := by unfold B; norm_num
    linarith
  have hsMin_le : (sMinInt : ℝ) ≤ s * (B : ℝ) := by
    have hsqZ : sMinInt * sMinInt ≤ 8 * B * B + d2Lo := isqrtNear_sq_le h8d2_nn
    have hsqR : (sMinInt : ℝ) ^ 2 ≤ 8 * (B : ℝ) ^ 2 + (d2Lo : ℝ) := by
      have : ((sMinInt * sMinInt : ℤ) : ℝ) ≤ ((8 * B * B + d2Lo : ℤ) : ℝ) := by exact_mod_cast hsqZ
      push_cast at this; linarith
    have hs2 : 8 * (B : ℝ) ^ 2 + (d2Lo : ℝ) ≤ (s * (B : ℝ)) ^ 2 := by
      have h1 : 8 * (B : ℝ) ^ 2 ≤ (s ^ 2 - d ^ 2) * (B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hF.harea (sq_nonneg _)
      nlinarith
    have hnn : 0 ≤ s * (B : ℝ) := mul_nonneg hF.hs0 hB.le
    nlinarith [sq_nonneg (s * (B : ℝ) - (sMinInt : ℝ))]
  set sLo := imax b.sLo sMinInt
  have hsLo' : (sLo : ℝ) ≤ s * (B : ℝ) := by
    dsimp [sLo]; rw [imax_eq_max]; push_cast; exact max_le hsLo hsMin_le
  have hsHi_ge_sLo : ¬(b.sHi < sLo ∨ b.sHi * b.sHi < 8 * B * B + d2Lo) := by
    rintro (h1 | h2)
    · have : (b.sHi : ℝ) < (sLo : ℝ) := by exact_mod_cast h1
      linarith
    · have h2R : ((b.sHi : ℝ)) ^ 2 < 8 * (B : ℝ) ^ 2 + (d2Lo : ℝ) := by
        have : ((b.sHi * b.sHi : ℤ) : ℝ) < ((8 * B * B + d2Lo : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith
      have h1 : 8 * (B : ℝ) ^ 2 ≤ (s ^ 2 - d ^ 2) * (B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hF.harea (sq_nonneg _)
      have hnn : 0 ≤ s * (B : ℝ) := mul_nonneg hF.hs0 hB.le
      nlinarith
  -- Step 3: mxHi, myHi bounds
  set xHi := b.sHi + b.dHi
  set yHi := b.sHi - b.dLo
  have h2mx_le : 2 * (mx * (B : ℝ)) ≤ (xHi : ℝ) - 2 * (B : ℝ) := by
    have : 2 * mx * (B : ℝ) ≤ (s + d - 2) * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hF.hmx_hi hB.le
    dsimp [xHi]; push_cast; linarith
  have h2my_le : 2 * (my * (B : ℝ)) ≤ (yHi : ℝ) - 2 * (B : ℝ) := by
    have : 2 * my * (B : ℝ) ≤ (s - d - 2) * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hF.hmy_hi hB.le
    dsimp [yHi]; push_cast; linarith
  have hmxmy_ok : ¬(2 * b.mxLo > xHi - 2 * B ∨ 2 * b.myLo > yHi - 2 * B) := by
    rintro (h1 | h2)
    · have : ((xHi - 2 * B : ℤ) : ℝ) < ((2 * b.mxLo : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    · have : ((yHi - 2 * B : ℤ) : ℝ) < ((2 * b.myLo : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
  set mxHi := imin b.mxHi (cdiv2 (xHi - 2 * B))
  set myHi := imin b.myHi (cdiv2 (yHi - 2 * B))
  have hmxHi' : mx * (B : ℝ) ≤ (mxHi : ℝ) := by
    dsimp [mxHi]; rw [imin_eq_min]; push_cast
    apply le_min hmxHi
    have hc : ((xHi - 2 * B : ℤ) : ℝ) ≤ 2 * (cdiv2 (xHi - 2 * B) : ℝ) := by
      exact_mod_cast le_two_mul_cdiv2 (xHi - 2 * B)
    push_cast at hc; linarith
  have hmyHi' : my * (B : ℝ) ≤ (myHi : ℝ) := by
    dsimp [myHi]; rw [imin_eq_min]; push_cast
    apply le_min hmyHi
    have hc : ((yHi - 2 * B : ℤ) : ℝ) ≤ 2 * (cdiv2 (yHi - 2 * B) : ℝ) := by
      exact_mod_cast le_two_mul_cdiv2 (yHi - 2 * B)
    push_cast at hc; linarith
  have hmxmy_ord : ¬(mxHi < b.mxLo ∨ myHi < b.myLo) := by
    rintro (h1 | h2)
    · have : (mxHi : ℝ) < (b.mxLo : ℝ) := by exact_mod_cast h1
      linarith
    · have : (myHi : ℝ) < (b.myLo : ℝ) := by exact_mod_cast h2
      linarith
  -- Step 4: xy8HiB2 and rhsHiB2 bounds
  set xy8HiB2 := imax 0 (b.sHi * b.sHi - d2Lo - 8 * B * B)
  have hxy8_nn : 0 ≤ xy8HiB2 := by dsimp [xy8HiB2]; rw [imax_eq_max]; exact le_max_left _ _
  have hxy8_le : (s ^ 2 - d ^ 2 - 8) * (B : ℝ) ^ 2 ≤ (xy8HiB2 : ℝ) := by
    have hnn : 0 ≤ s * (B : ℝ) := mul_nonneg hF.hs0 hB.le
    have h1 : (s ^ 2 - d ^ 2 - 8) * (B : ℝ) ^ 2 ≤
        (b.sHi : ℝ) * (b.sHi : ℝ) - (d2Lo : ℝ) - 8 * (B : ℝ) * (B : ℝ) := by nlinarith
    dsimp [xy8HiB2]; rw [imax_eq_max]; push_cast
    exact le_trans h1 (le_max_right _ _)
  set rhsHiB2 := 4 * (S2Hi - sLo) * B + cdiv (imax 0 (sLo * sLo - d2Lo - 8 * B * B)) 2
  have hsLo_le_S2 : sLo ≤ S2Hi := by
    have h1 : (sLo : ℝ) ≤ (S2Hi : ℝ) := by
      have : s * (B : ℝ) ≤ (400 / 141 : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hF.hs_hi hB.le
      linarith [S2Hi_ge]
    exact_mod_cast h1
  have hrhs_nn : 0 ≤ rhsHiB2 := by
    dsimp [rhsHiB2]
    have h1 : 0 ≤ 4 * (S2Hi - sLo) * B := by
      have : 0 ≤ B := by unfold B; norm_num
      nlinarith
    have h2 : 0 ≤ cdiv (imax 0 (sLo * sLo - d2Lo - 8 * B * B)) 2 :=
      cdiv_nonneg (by rw [imax_eq_max]; exact le_max_left _ _) (by norm_num)
    linarith
  have hrhs_le : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 ≤ (rhsHiB2 : ℝ) := by
    have hS2 : (400 / 141 : ℝ) * (B : ℝ) ≤ (S2Hi : ℝ) := S2Hi_ge
    have hs_lt4 : s * (B : ℝ) + (sLo : ℝ) ≤ 8 * (B : ℝ) := by
      have h1 : s * (B : ℝ) ≤ (400 / 141 : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hF.hs_hi hB.le
      nlinarith [hF.hs_hi]
    have hmono : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 ≤
        4 * ((S2Hi : ℝ) - (sLo : ℝ)) * (B : ℝ) +
          ((sLo : ℝ) * (sLo : ℝ) - (d2Lo : ℝ) - 8 * (B : ℝ) * (B : ℝ)) / 2 := by
      have hdiff : (4 * ((400 / 141 : ℝ) * (B : ℝ) - s * (B : ℝ)) * (B : ℝ) +
            ((s * (B : ℝ)) ^ 2 - (d * (B : ℝ)) ^ 2 - 8 * (B : ℝ) ^ 2) / 2) -
          (4 * ((400 / 141 : ℝ) * (B : ℝ) - (sLo : ℝ)) * (B : ℝ) +
            ((sLo : ℝ) ^ 2 - (d2Lo : ℝ) - 8 * (B : ℝ) ^ 2) / 2) =
          -((s * (B : ℝ) - (sLo : ℝ)) * (8 * (B : ℝ) - (s * (B : ℝ) + (sLo : ℝ)))) / 2 -
          ((d * (B : ℝ)) ^ 2 - (d2Lo : ℝ)) / 2 := by ring
      have hmain : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 =
          4 * ((400 / 141 : ℝ) * (B : ℝ) - s * (B : ℝ)) * (B : ℝ) +
          ((s * (B : ℝ)) ^ 2 - (d * (B : ℝ)) ^ 2 - 8 * (B : ℝ) ^ 2) / 2 := by ring
      nlinarith
    have hcdiv : (((imax 0 (sLo * sLo - d2Lo - 8 * B * B) : ℤ) : ℝ)) ≤
        2 * (cdiv (imax 0 (sLo * sLo - d2Lo - 8 * B * B)) 2 : ℝ) := by
      exact_mod_cast le_mul_cdiv (n := imax 0 (sLo * sLo - d2Lo - 8 * B * B)) (by norm_num)
    have hmax : (sLo : ℝ) * (sLo : ℝ) - (d2Lo : ℝ) - 8 * (B : ℝ) * (B : ℝ) ≤
        ((imax 0 (sLo * sLo - d2Lo - 8 * B * B) : ℤ) : ℝ) := by
      rw [imax_eq_max]; push_cast; exact le_max_right _ _
    dsimp [rhsHiB2]; push_cast; linarith
  -- Step 5: North and East trapezoid clamping of t
  set xLo := sLo + b.dLo
  set yLo := sLo - b.dHi
  set tPair :=
    if 0 < xLo then
      let b2m1Lo := fdiv2 (sLo - b.dHi) + b.myLo - B
      let denNLo := b2m1Lo - cdiv xy8HiB2 xLo
      if 3276 < denNLo then
        let tHiB := cdiv rhsHiB2 denNLo
        (imax b.tLo (-tHiB), imin b.tHi tHiB)
      else (b.tLo, b.tHi)
    else (b.tLo, b.tHi)
  have ht1 : (tPair.1 : ℝ) ≤ t * (B : ℝ) ∧ t * (B : ℝ) ≤ (tPair.2 : ℝ) := by
    dsimp only [tPair]
    split_ifs with hx hden
    · have htb := abs_le.mp (tighten_north_bound hF hsLo' hdLo hdHi hmyLo hxy8_nn hxy8_le hrhs_le hx hden)
      constructor
      · rw [imax_eq_max]; push_cast; exact max_le htLo htb.1
      · rw [imin_eq_min]; push_cast; exact le_min htHi htb.2
    · exact ⟨htLo, htHi⟩
    · exact ⟨htLo, htHi⟩
  set tHi2 :=
    if 0 < yLo then
      let b1m1Lo := fdiv2 (sLo + b.dLo) + b.mxLo - B
      let denELo := b1m1Lo - cdiv xy8HiB2 yLo
      if 3276 < denELo then
        let tHiE := cdiv rhsHiB2 denELo
        imin tPair.2 tHiE
      else tPair.2
    else tPair.2
  have ht2 : t * (B : ℝ) ≤ (tHi2 : ℝ) := by
    dsimp only [tHi2]
    split_ifs with hy hden
    · have hte := tighten_east_bound hF hsLo' hdLo hdHi hmxLo hxy8_nn hxy8_le hrhs_nn hrhs_le hy hden
      rw [imin_eq_min]; push_cast; exact le_min ht1.2 hte
    · exact ht1.2
    · exact ht1.2
  have ht_ord : ¬(tHi2 < tPair.1) := by
    intro hlt
    have : (tHi2 : ℝ) < (tPair.1 : ℝ) := by exact_mod_cast hlt
    linarith [ht1.1]
  refine ⟨⟨sLo, b.sHi, b.dLo, b.dHi, b.mxLo, mxHi, b.myLo, myHi, tPair.1, tHi2⟩, ?_,
    ⟨hsLo', hsHi, hdLo, hdHi, hmxLo, hmxHi', hmyLo, hmyHi', ht1.1, ht2⟩⟩
  unfold tightenBox
  change (if b.sHi < sLo ∨ b.sHi * b.sHi < 8 * B * B + d2Lo then none
    else if 2 * b.mxLo > xHi - 2 * B ∨ 2 * b.myLo > yHi - 2 * B then none
    else if mxHi < b.mxLo ∨ myHi < b.myLo then none
    else if tHi2 < tPair.1 then none
    else some (⟨sLo, b.sHi, b.dLo, b.dHi, b.mxLo, mxHi, b.myLo, myHi, tPair.1, tHi2⟩ : Box5)) = _
  rw [ite_eq_right hsHi_ge_sLo, ite_eq_right hmxmy_ok, ite_eq_right hmxmy_ord, ite_eq_right ht_ord]

lemma quad_poly_pos_core {A1R B1R A2R B2R P10R P20R D0R d₁ d₂ : ℝ} {mLo qCoeffHi D0Hi : ℤ}
    (hA1pos : 0 < A1R) (hB1pos : 0 < B1R) (hA2pos : 0 < A2R) (hB2pos : 0 < B2R)
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd12 : d₁ + d₂ ≤ D0R) (hD0_nn : 0 ≤ D0R)
    (hd0 : 0 ≤ D0Hi)
    (hD0_le : D0R * (B : ℝ) ≤ (D0Hi : ℝ))
    (hqC_le : (B2R * A2R + A2R * B1R) * (B : ℝ) ≤ (qCoeffHi : ℝ))
    (hGpos : cdiv (qCoeffHi * D0Hi * D0Hi) (B * B) < mLo)
    (hm0 : (mLo : ℝ) ≤ (16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
      ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) * (B : ℝ))
    (hm1 : (mLo : ℝ) ≤ ((16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
      ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) -
      (2 * (A2R * (B2R * P10R + B1R * P20R))) * D0R) * (B : ℝ))
    (hm2 : (mLo : ℝ) ≤ ((16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
      ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) -
      (2 * (B1R * (A2R * P10R - A1R * P20R))) * D0R) * (B : ℝ)) :
    0 < 16 * A2R * B1R * (A1R * B2R + A2R * B1R) -
      (B2R * A2R * (P10R + d₁) ^ 2 + 2 * A2R * B1R * (P10R + d₁) * (P20R + d₂) -
        A1R * B1R * (P20R + d₂) ^ 2) := by
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  set qErr := cdiv (qCoeffHi * D0Hi * D0Hi) (B * B)
  set G0R := 16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
    ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))
  set c1R := 2 * (A2R * (B2R * P10R + B1R * P20R))
  set c2R := 2 * (B1R * (A2R * P10R - A1R * P20R))
  have hqTail_le : (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2) * (B : ℝ) ≤
      (qErr : ℝ) := by
    have hd1_sq : d₁ ^ 2 ≤ D0R ^ 2 := by nlinarith
    have h2d1d2 : 2 * d₁ * d₂ ≤ D0R ^ 2 := by nlinarith [sq_nonneg (d₁ - d₂)]
    have hneg_d2 : 0 ≤ A1R * B1R * d₂ ^ 2 := by positivity
    have hB2A2_nn : 0 ≤ B2R * A2R := by positivity
    have hA2B1_nn : 0 ≤ A2R * B1R := by positivity
    have h1 : B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2 ≤
        (B2R * A2R + A2R * B1R) * D0R ^ 2 := by nlinarith
    have h2 : (B2R * A2R + A2R * B1R) * D0R ^ 2 * (B : ℝ) ^ 3 ≤
        (qCoeffHi : ℝ) * (D0Hi : ℝ) * (D0Hi : ℝ) := by
      have hqnn : 0 ≤ (B2R * A2R + A2R * B1R) * (B : ℝ) := by positivity
      have hDnn : 0 ≤ D0R * (B : ℝ) := by positivity
      have hDhi_nn : (0 : ℝ) ≤ (D0Hi : ℝ) := by exact_mod_cast hd0
      have hsq : (D0R * (B : ℝ)) ^ 2 ≤ (D0Hi : ℝ) * (D0Hi : ℝ) := by nlinarith
      calc (B2R * A2R + A2R * B1R) * D0R ^ 2 * (B : ℝ) ^ 3
          = ((B2R * A2R + A2R * B1R) * (B : ℝ)) * (D0R * (B : ℝ)) ^ 2 := by ring
        _ ≤ (qCoeffHi : ℝ) * ((D0Hi : ℝ) * (D0Hi : ℝ)) :=
          mul_le_mul hqC_le hsq (sq_nonneg _) (le_trans hqnn hqC_le)
        _ = (qCoeffHi : ℝ) * (D0Hi : ℝ) * (D0Hi : ℝ) := by ring
    have hcdiv : ((qCoeffHi * D0Hi * D0Hi : ℤ) : ℝ) ≤ ((B * B : ℤ) : ℝ) * (qErr : ℝ) := by
      exact_mod_cast le_mul_cdiv (n := qCoeffHi * D0Hi * D0Hi) (by unfold B; norm_num)
    push_cast at hcdiv
    have h1b : (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2) * (B : ℝ) ^ 3 ≤
        (B2R * A2R + A2R * B1R) * D0R ^ 2 * (B : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpow1 : (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2) * (B : ℝ) * (B : ℝ) ^ 2 =
        (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2) * (B : ℝ) ^ 3 := by ring
    have hpow2 : (B : ℝ) * (B : ℝ) * (qErr : ℝ) = (qErr : ℝ) * (B : ℝ) ^ 2 := by ring
    have h3 : (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2) * (B : ℝ) * (B : ℝ) ^ 2 ≤
        (qErr : ℝ) * (B : ℝ) ^ 2 := by linarith
    nlinarith [sq_pos_of_pos hB]
  have hlin_ge : (mLo : ℝ) ≤ (G0R - c1R * d₁ - c2R * d₂) * (B : ℝ) := by
    rcases hD0_nn.eq_or_lt with h0 | hpos
    · have hd10 : d₁ = 0 := by linarith
      have hd20 : d₂ = 0 := by linarith
      rw [hd10, hd20]; simpa [G0R] using hm0
    · have hcomb : D0R * ((G0R - c1R * d₁ - c2R * d₂) * (B : ℝ)) =
          (D0R - d₁ - d₂) * (G0R * (B : ℝ)) + d₁ * ((G0R - c1R * D0R) * (B : ℝ)) +
          d₂ * ((G0R - c2R * D0R) * (B : ℝ)) := by ring
      have hge : D0R * (mLo : ℝ) ≤ D0R * ((G0R - c1R * d₁ - c2R * d₂) * (B : ℝ)) := by
        rw [hcomb]; nlinarith
      nlinarith
  have hm_gt : (qErr : ℝ) < (mLo : ℝ) := by exact_mod_cast hGpos
  have hG_expand : 16 * A2R * B1R * (A1R * B2R + A2R * B1R) -
      (B2R * A2R * (P10R + d₁) ^ 2 + 2 * A2R * B1R * (P10R + d₁) * (P20R + d₂) -
        A1R * B1R * (P20R + d₂) ^ 2) =
      (G0R - c1R * d₁ - c2R * d₂) -
      (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2) := by
    dsimp [G0R, c1R, c2R]; ring
  rw [hG_expand]
  have hBmul : 0 < ((G0R - c1R * d₁ - c2R * d₂) -
      (B2R * A2R * d₁ ^ 2 + 2 * A2R * B1R * d₁ * d₂ - A1R * B1R * d₂ ^ 2)) * (B : ℝ) := by
    linarith
  nlinarith

lemma certLeafCheckBounds_sound {A1AF B1AF A2AF B2AF G0AF G1AF G2AF : IAF5} {qCoeffHi D0Hi : ℤ}
    {e1 e2 e3 e4 e5 A1R B1R A2R B2R P10R P20R D0R d₁ d₂ : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (hcert : certLeafCheckBounds A1AF B1AF A2AF B2AF G0AF G1AF G2AF qCoeffHi D0Hi = true)
    (hA1C : A1AF.Contains e1 e2 e3 e4 e5 A1R)
    (hB1C : B1AF.Contains e1 e2 e3 e4 e5 B1R)
    (hA2C : A2AF.Contains e1 e2 e3 e4 e5 A2R)
    (hB2C : B2AF.Contains e1 e2 e3 e4 e5 B2R)
    (hG0C : G0AF.Contains e1 e2 e3 e4 e5
      (16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
        ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))))
    (hG1C : G1AF.Contains e1 e2 e3 e4 e5
      ((16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
        ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) -
        (2 * (A2R * (B2R * P10R + B1R * P20R))) * D0R))
    (hG2C : G2AF.Contains e1 e2 e3 e4 e5
      ((16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
        ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) -
        (2 * (B1R * (A2R * P10R - A1R * P20R))) * D0R))
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd12 : d₁ + d₂ ≤ D0R) (hD0_nn : 0 ≤ D0R)
    (hd0 : 0 ≤ D0Hi)
    (hD0_le : D0R * (B : ℝ) ≤ (D0Hi : ℝ))
    (hqC_le : (B2R * A2R + A2R * B1R) * (B : ℝ) ≤ (qCoeffHi : ℝ)) :
    0 < A1R ∧ 0 < B1R ∧ 0 < A2R ∧ 0 < B2R ∧
    0 < 16 * A2R * B1R * (A1R * B2R + A2R * B1R) -
      (B2R * A2R * (P10R + d₁) ^ 2 + 2 * A2R * B1R * (P10R + d₁) * (P20R + d₂) -
        A1R * B1R * (P20R + d₂) ^ 2) := by
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  have hchk := of_decide_eq_true hcert
  rcases hchk with ⟨hGpos, hA1l, hB1l, hA2l, hB2l⟩
  have hA1pos : 0 < A1R := by
    have h1 := IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hA1C
    have h2 : (0 : ℝ) < (A1AF.lo : ℝ) := by exact_mod_cast hA1l
    nlinarith
  have hB1pos : 0 < B1R := by
    have h1 := IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hB1C
    have h2 : (0 : ℝ) < (B1AF.lo : ℝ) := by exact_mod_cast hB1l
    nlinarith
  have hA2pos : 0 < A2R := by
    have h1 := IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hA2C
    have h2 : (0 : ℝ) < (A2AF.lo : ℝ) := by exact_mod_cast hA2l
    nlinarith
  have hB2pos : 0 < B2R := by
    have h1 := IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hB2C
    have h2 : (0 : ℝ) < (B2AF.lo : ℝ) := by exact_mod_cast hB2l
    nlinarith
  set mLo : ℤ := imin G0AF.lo (imin G1AF.lo G2AF.lo)
  have hm0 : (mLo : ℝ) ≤ (16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
      ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) * (B : ℝ) := by
    have h1 : (mLo : ℝ) ≤ (G0AF.lo : ℝ) := by
      dsimp [mLo]; rw [imin_eq_min]; push_cast; exact min_le_left _ _
    exact h1.trans (IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hG0C)
  have hm1 : (mLo : ℝ) ≤ ((16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
      ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) -
      (2 * (A2R * (B2R * P10R + B1R * P20R))) * D0R) * (B : ℝ) := by
    have h1 : (mLo : ℝ) ≤ (G1AF.lo : ℝ) := by
      dsimp [mLo]; rw [imin_eq_min, imin_eq_min]; push_cast
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    exact h1.trans (IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hG1C)
  have hm2 : (mLo : ℝ) ≤ ((16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
      ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) -
      (2 * (B1R * (A2R * P10R - A1R * P20R))) * D0R) * (B : ℝ) := by
    have h1 : (mLo : ℝ) ≤ (G2AF.lo : ℝ) := by
      dsimp [mLo]; rw [imin_eq_min, imin_eq_min]; push_cast
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    exact h1.trans (IAF5.lo_le_mul_B he1 he2 he3 he4 he5 hG2C)
  exact ⟨hA1pos, hB1pos, hA2pos, hB2pos,
    quad_poly_pos_core hA1pos hB1pos hA2pos hB2pos hd1 hd2 hd12 hD0_nn hd0 hD0_le hqC_le
      (by omega : cdiv (qCoeffHi * D0Hi * D0Hi) (B * B) < mLo) hm0 hm1 hm2⟩

lemma certLeafEvalSimplex_sound
    {A1AF B1AF A2AF B2AF A2B1AF A1B2AF B2A2AF A2P10AF B1P20AF U1AF U2AF D0AF : IAF5} {D0Hi : ℤ}
    {e1 e2 e3 e4 e5 A1R B1R A2R B2R P10R P20R D0R d₁ d₂ : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (hcert : certLeafEvalSimplex A1AF B1AF A2AF B2AF A2B1AF A1B2AF B2A2AF A2P10AF B1P20AF U1AF U2AF D0AF D0Hi = true)
    (hA1C : A1AF.Contains e1 e2 e3 e4 e5 A1R)
    (hB1C : B1AF.Contains e1 e2 e3 e4 e5 B1R)
    (hA2C : A2AF.Contains e1 e2 e3 e4 e5 A2R)
    (hB2C : B2AF.Contains e1 e2 e3 e4 e5 B2R)
    (hA2B1C : A2B1AF.Contains e1 e2 e3 e4 e5 (A2R * B1R))
    (hA1B2C : A1B2AF.Contains e1 e2 e3 e4 e5 (A1R * B2R))
    (hB2A2C : B2A2AF.Contains e1 e2 e3 e4 e5 (B2R * A2R))
    (hA2P10C : A2P10AF.Contains e1 e2 e3 e4 e5 (A2R * P10R))
    (hB1P20C : B1P20AF.Contains e1 e2 e3 e4 e5 (B1R * P20R))
    (hU1C : U1AF.Contains e1 e2 e3 e4 e5 (B2R * P10R + B1R * P20R))
    (hU2C : U2AF.Contains e1 e2 e3 e4 e5 (A2R * P10R - A1R * P20R))
    (hD0C : D0AF.Contains e1 e2 e3 e4 e5 D0R)
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd12 : d₁ + d₂ ≤ D0R) (hD0_nn : 0 ≤ D0R)
    (hd0 : 0 ≤ D0Hi) (hD0_le : D0R * (B : ℝ) ≤ (D0Hi : ℝ)) :
    0 < A1R ∧ 0 < B1R ∧ 0 < A2R ∧ 0 < B2R ∧
    0 < 16 * A2R * B1R * (A1R * B2R + A2R * B1R) -
      (B2R * A2R * (P10R + d₁) ^ 2 + 2 * A2R * B1R * (P10R + d₁) * (P20R + d₂) -
        A1R * B1R * (P20R + d₂) ^ 2) := by
  have hG0C : (((A2B1AF.mul (A1B2AF.add A2B1AF)).scale 16).sub
      ((U1AF.mul A2P10AF).add (U2AF.mul B1P20AF))).Contains e1 e2 e3 e4 e5
      (16 * (A2R * B1R * (A1R * B2R + A2R * B1R)) -
        ((B2R * P10R + B1R * P20R) * (A2R * P10R) + (A2R * P10R - A1R * P20R) * (B1R * P20R))) := by
    have h1 := IAF5.contains_scale 16
      (IAF5.contains_mul he1 he2 he3 he4 he5 hA2B1C (IAF5.contains_add hA1B2C hA2B1C))
    have h2 := IAF5.contains_add
      (IAF5.contains_mul he1 he2 he3 he4 he5 hU1C hA2P10C)
      (IAF5.contains_mul he1 he2 he3 he4 he5 hU2C hB1P20C)
    have h16 : ((16 : ℤ) : ℝ) = 16 := by norm_num
    rw [h16] at h1
    exact IAF5.contains_sub h1 h2
  have hc1C : ((A2AF.mul U1AF).scale 2).Contains e1 e2 e3 e4 e5
      (2 * (A2R * (B2R * P10R + B1R * P20R))) := by
    have h := IAF5.contains_scale 2 (IAF5.contains_mul he1 he2 he3 he4 he5 hA2C hU1C)
    have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  have hc2C : ((B1AF.mul U2AF).scale 2).Contains e1 e2 e3 e4 e5
      (2 * (B1R * (A2R * P10R - A1R * P20R))) := by
    have h := IAF5.contains_scale 2 (IAF5.contains_mul he1 he2 he3 he4 he5 hB1C hU2C)
    have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  have hG1C := IAF5.contains_sub hG0C (IAF5.contains_mul he1 he2 he3 he4 he5 hc1C hD0C)
  have hG2C := IAF5.contains_sub hG0C (IAF5.contains_mul he1 he2 he3 he4 he5 hc2C hD0C)
  have hqC_le : (B2R * A2R + A2R * B1R) * (B : ℝ) ≤ (imax 0 ((B2A2AF.add A2B1AF).hi) : ℝ) := by
    have h1 := IAF5.mul_B_le_hi he1 he2 he3 he4 he5 (IAF5.contains_add hB2A2C hA2B1C)
    rw [imax_eq_max]; push_cast; exact le_trans h1 (le_max_right _ _)
  exact certLeafCheckBounds_sound he1 he2 he3 he4 he5 hcert hA1C hB1C hA2C hB2C hG0C hG1C hG2C
    hd1 hd2 hd12 hD0_nn hd0 hD0_le hqC_le

lemma certLeafEvalQuadratic_sound {A1AF B1AF A2AF B2AF P10AF P20AF D0AF : IAF5} {D0Hi : ℤ}
    {e1 e2 e3 e4 e5 A1R B1R A2R B2R P10R P20R D0R d₁ d₂ : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (hcert : certLeafEvalQuadratic A1AF B1AF A2AF B2AF P10AF P20AF D0AF D0Hi = true)
    (hA1C : A1AF.Contains e1 e2 e3 e4 e5 A1R)
    (hB1C : B1AF.Contains e1 e2 e3 e4 e5 B1R)
    (hA2C : A2AF.Contains e1 e2 e3 e4 e5 A2R)
    (hB2C : B2AF.Contains e1 e2 e3 e4 e5 B2R)
    (hP10C : P10AF.Contains e1 e2 e3 e4 e5 P10R)
    (hP20C : P20AF.Contains e1 e2 e3 e4 e5 P20R)
    (hD0C : D0AF.Contains e1 e2 e3 e4 e5 D0R)
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd12 : d₁ + d₂ ≤ D0R) (hD0_nn : 0 ≤ D0R)
    (hd0 : 0 ≤ D0Hi) (hD0_le : D0R * (B : ℝ) ≤ (D0Hi : ℝ)) :
    0 < A1R ∧ 0 < B1R ∧ 0 < A2R ∧ 0 < B2R ∧
    0 < 16 * A2R * B1R * (A1R * B2R + A2R * B1R) -
      (B2R * A2R * (P10R + d₁) ^ 2 + 2 * A2R * B1R * (P10R + d₁) * (P20R + d₂) -
        A1R * B1R * (P20R + d₂) ^ 2) := by
  have hA2B1C := IAF5.contains_mul he1 he2 he3 he4 he5 hA2C hB1C
  have hA1B2C := IAF5.contains_mul he1 he2 he3 he4 he5 hA1C hB2C
  have hB2A2C := IAF5.contains_mul he1 he2 he3 he4 he5 hB2C hA2C
  have hA2P10C := IAF5.contains_mul he1 he2 he3 he4 he5 hA2C hP10C
  have hB1P20C := IAF5.contains_mul he1 he2 he3 he4 he5 hB1C hP20C
  have hU1C := IAF5.contains_add (IAF5.contains_mul he1 he2 he3 he4 he5 hB2C hP10C) hB1P20C
  have hU2C := IAF5.contains_sub hA2P10C (IAF5.contains_mul he1 he2 he3 he4 he5 hA1C hP20C)
  exact certLeafEvalSimplex_sound he1 he2 he3 he4 he5 hcert hA1C hB1C hA2C hB2C
    hA2B1C hA1B2C hB2A2C hA2P10C hB1P20C hU1C hU2C hD0C hd1 hd2 hd12 hD0_nn hd0 hD0_le

lemma certLeafEvalGeometry_sound {sAF dAF mxAF myAF tAF : IAF5} {D0Hi : ℤ}
    {e1 e2 e3 e4 e5 s d mx my t d₁ d₂ : ℝ}
    (he1 : |e1| ≤ 1) (he2 : |e2| ≤ 1) (he3 : |e3| ≤ 1) (he4 : |e4| ≤ 1) (he5 : |e5| ≤ 1)
    (hcert : certLeafEvalGeometry sAF dAF mxAF myAF tAF D0Hi = true)
    (hsC : sAF.Contains e1 e2 e3 e4 e5 s)
    (hdC : dAF.Contains e1 e2 e3 e4 e5 d)
    (hmxC : mxAF.Contains e1 e2 e3 e4 e5 mx)
    (hmyC : myAF.Contains e1 e2 e3 e4 e5 my)
    (htC : tAF.Contains e1 e2 e3 e4 e5 t)
    (hs_hi : s ≤ 400 / 141) (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂)
    (hd12 : d₁ + d₂ ≤ 4 * (400 / 141 - s))
    (hd0 : 0 ≤ D0Hi) (hD0_le : 4 * (400 / 141 - s) * (B : ℝ) ≤ (D0Hi : ℝ)) :
    QuadPolyPos s d mx my t d₁ d₂ := by
  have h1C := ONE_contains e1 e2 e3 e4 e5
  have hS2C := S2AF_contains e1 e2 e3 e4 e5
  have hxhC := IAF5.contains_div2 he1 he2 he3 he4 he5 (IAF5.contains_add hsC hdC)
  have hyhC := IAF5.contains_div2 he1 he2 he3 he4 he5 (IAF5.contains_sub hsC hdC)
  have hb1C := IAF5.contains_add hxhC hmxC
  have ha1C := IAF5.contains_sub hmxC hxhC
  have hb2C := IAF5.contains_add hyhC hmyC
  have ha2C := IAF5.contains_sub hmyC hyhC
  have hA1C := IAF5.contains_sub hb2C h1C
  have hB1C := IAF5.contains_sub (IAF5.contains_sub h1C hmxC) htC
  have hA2C := IAF5.contains_add (IAF5.contains_add h1C hmyC) htC
  have hB2C := IAF5.contains_sub hb1C h1C
  have hD0C : ((S2AF.sub sAF).scale 4).Contains e1 e2 e3 e4 e5 (4 * (400 / 141 - s)) := by
    have h := IAF5.contains_scale 4 (IAF5.contains_sub hS2C hsC)
    have h4 : ((4 : ℤ) : ℝ) = 4 := by norm_num
    rwa [h4] at h
  have hP10C := IAF5.contains_add
    (IAF5.contains_mul he1 he2 he3 he4 he5 hA1C (IAF5.contains_sub h1C ha1C))
    (IAF5.contains_mul he1 he2 he3 he4 he5 hB1C (IAF5.contains_sub h1C ha2C))
  have hP20C := IAF5.contains_add
    (IAF5.contains_mul he1 he2 he3 he4 he5 hA2C (IAF5.contains_sub h1C ha1C))
    (IAF5.contains_mul he1 he2 he3 he4 he5 hB2C (IAF5.contains_add h1C ha2C))
  have hres := certLeafEvalQuadratic_sound he1 he2 he3 he4 he5 hcert hA1C hB1C hA2C hB2C hP10C hP20C hD0C
    hd1 hd2 hd12 (by linarith) hd0 hD0_le
  have hb1_comm : (s + d) / 2 + mx = mx + (s + d) / 2 := add_comm _ _
  have hb2_comm : (s - d) / 2 + my = my + (s - d) / 2 := add_comm _ _
  dsimp only [QuadPolyPos]
  rw [hb1_comm, hb2_comm] at hres
  exact hres

lemma certLeaf_sound {b : Box5} {s d mx my t d₁ d₂ : ℝ}
    (hcert : certLeaf b = true)
    (hb : b.Contains s d mx my t)
    (hs_hi : s ≤ 400 / 141)
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd12 : d₁ + d₂ ≤ 4 * (400 / 141 - s)) :
    QuadPolyPos s d mx my t d₁ d₂ := by
  rcases hb with ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
  rcases exists_noise_of_bounds hsLo hsHi with ⟨e1, he1, hs_eq⟩
  rcases exists_noise_of_bounds hdLo hdHi with ⟨e2, he2, hd_eq⟩
  rcases exists_noise_of_bounds hmxLo hmxHi with ⟨e3, he3, hmx_eq⟩
  rcases exists_noise_of_bounds hmyLo hmyHi with ⟨e4, he4, hmy_eq⟩
  rcases exists_noise_of_bounds htLo htHi with ⟨e5, he5, ht_eq⟩
  have hd0 : 0 ≤ imax 0 (4 * (S2Hi - b.sLo)) := by rw [imax_eq_max]; exact le_max_left _ _
  have hD0_le : 4 * (400 / 141 - s) * (B : ℝ) ≤ (imax 0 (4 * (S2Hi - b.sLo)) : ℝ) := by
    have h1 : 4 * (400 / 141 - s) * (B : ℝ) ≤ 4 * ((S2Hi : ℝ) - (b.sLo : ℝ)) := by
      linarith [S2Hi_ge]
    rw [imax_eq_max]; push_cast; exact le_trans h1 (le_max_right _ _)
  exact certLeafEvalGeometry_sound he1 he2 he3 he4 he5 hcert
    (mkVarAF_contains_s hs_eq) (mkVarAF_contains_d hd_eq) (mkVarAF_contains_mx hmx_eq)
    (mkVarAF_contains_my hmy_eq) (mkVarAF_contains_t ht_eq) hs_hi hd1 hd2 hd12 hd0 hD0_le

lemma splitBox_contains {b : Box5} {ax : Nat} {s d mx my t : ℝ}
    (hb : b.Contains s d mx my t) :
    (splitBox b ax).1.Contains s d mx my t ∨ (splitBox b ax).2.Contains s d mx my t := by
  rcases hb with ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
  match ax with
  | 0 =>
    rcases le_total (s * (B : ℝ)) (fdiv2 (b.sLo + b.sHi) : ℝ) with h | h
    · left; exact ⟨hsLo, h, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
    · right; exact ⟨h, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
  | 1 =>
    rcases le_total (d * (B : ℝ)) (fdiv2 (b.dLo + b.dHi) : ℝ) with h | h
    · left; exact ⟨hsLo, hsHi, hdLo, h, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
    · right; exact ⟨hsLo, hsHi, h, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
  | 2 =>
    rcases le_total (mx * (B : ℝ)) (fdiv2 (b.mxLo + b.mxHi) : ℝ) with h | h
    · left; exact ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, h, hmyLo, hmyHi, htLo, htHi⟩
    · right; exact ⟨hsLo, hsHi, hdLo, hdHi, h, hmxHi, hmyLo, hmyHi, htLo, htHi⟩
  | 3 =>
    rcases le_total (my * (B : ℝ)) (fdiv2 (b.myLo + b.myHi) : ℝ) with h | h
    · left; exact ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, h, htLo, htHi⟩
    · right; exact ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, h, hmyHi, htLo, htHi⟩
  | _ + 4 =>
    rcases le_total (t * (B : ℝ)) (fdiv2 (b.tLo + b.tHi) : ℝ) with h | h
    · left; exact ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, htLo, h⟩
    · right; exact ⟨hsLo, hsHi, hdLo, hdHi, hmxLo, hmxHi, hmyLo, hmyHi, h, htHi⟩

lemma checkTree_sound {tr : CertTree} {b : Box5} (hchk : checkTree tr b = true) :
    ∀ {s d mx my t d₁ d₂ : ℝ}, GeomFeasible s d mx my t → b.Contains s d mx my t →
      0 ≤ d₁ → 0 ≤ d₂ → d₁ + d₂ ≤ 4 * (400 / 141 - s) → QuadPolyPos s d mx my t d₁ d₂ := by
  induction tr generalizing b with
  | c =>
    intro s d mx my t d₁ d₂ hF hb hd1 hd2 hd12
    rcases tightenBox_sound hF hb with ⟨b', ht, hb'⟩
    dsimp only [checkTree] at hchk
    rw [ht] at hchk
    exact certLeaf_sound hchk hb' hF.hs_hi hd1 hd2 hd12
  | s ax l r ihl ihr =>
    intro s d mx my t d₁ d₂ hF hb hd1 hd2 hd12
    rcases tightenBox_sound hF hb with ⟨b', ht, hb'⟩
    dsimp only [checkTree] at hchk
    rw [ht, Bool.and_eq_true] at hchk
    rcases splitBox_contains (ax := ax) hb' with hL | hR
    · exact ihl hchk.1 hF hL hd1 hd2 hd12
    · exact ihr hchk.2 hF hR hd1 hd2 hd12

lemma tighten_split_sound {b b' : Box5} {ax : Nat}
    (ht : tightenBox b = some b')
    (hL : ∀ {s d mx my t d₁ d₂ : ℝ}, GeomFeasible s d mx my t → (splitBox b' ax).1.Contains s d mx my t →
      0 ≤ d₁ → 0 ≤ d₂ → d₁ + d₂ ≤ 4 * (400 / 141 - s) → QuadPolyPos s d mx my t d₁ d₂)
    (hR : ∀ {s d mx my t d₁ d₂ : ℝ}, GeomFeasible s d mx my t → (splitBox b' ax).2.Contains s d mx my t →
      0 ≤ d₁ → 0 ≤ d₂ → d₁ + d₂ ≤ 4 * (400 / 141 - s) → QuadPolyPos s d mx my t d₁ d₂) :
    ∀ {s d mx my t d₁ d₂ : ℝ}, GeomFeasible s d mx my t → b.Contains s d mx my t →
      0 ≤ d₁ → 0 ≤ d₂ → d₁ + d₂ ≤ 4 * (400 / 141 - s) → QuadPolyPos s d mx my t d₁ d₂ := by
  intro s d mx my t d₁ d₂ hF hb hd1 hd2 hd12
  rcases tightenBox_sound hF hb with ⟨b'', ht'', hb''⟩
  rw [ht] at ht''
  cases ht''
  rcases splitBox_contains (ax := ax) hb'' with h1 | h2
  · exact hL hF h1 hd1 hd2 hd12
  · exact hR hF h2 hd1 hd2 hd12

/-- Root box enclosing all feasible `(s, d, mx, my, t)` at `C = 141 / 100`. -/
def rootBox : Box5 :=
  ⟨185363, S2Hi, -14418, 14418, 0, 34735, 0, 34735, -8192, 8192⟩

lemma rootBox_contains {s d mx my t : ℝ} (hF : GeomFeasible s d mx my t) :
    rootBox.Contains s d mx my t := by
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  have hBeq : (B : ℝ) = 65536 := by unfold B; norm_num
  have hsLo : (185363 : ℝ) ≤ s * (B : ℝ) := by
    have h1 : (185363 : ℝ) ^ 2 ≤ 8 * (B : ℝ) ^ 2 := by rw [hBeq]; norm_num
    have h2 : 8 * (B : ℝ) ^ 2 ≤ (s * (B : ℝ)) ^ 2 := by
      have : 8 ≤ s ^ 2 := by nlinarith [hF.harea, sq_nonneg d]
      nlinarith [sq_nonneg (B : ℝ)]
    have hnn : 0 ≤ s * (B : ℝ) := mul_nonneg hF.hs0 hB.le
    nlinarith [sq_nonneg (s * (B : ℝ) - 185363)]
  have hsHi : s * (B : ℝ) ≤ (S2Hi : ℝ) := by
    have : s * (B : ℝ) ≤ (400 / 141 : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hF.hs_hi hB.le
    linarith [S2Hi_ge]
  have hd_abs : |d * (B : ℝ)| ≤ 14418 := by
    have h1 : (d * (B : ℝ)) ^ 2 ≤ (s * (B : ℝ)) ^ 2 - 8 * (B : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hF.harea (sq_nonneg (B : ℝ))
      nlinarith
    have h2 : (s * (B : ℝ)) ^ 2 ≤ (185918 : ℝ) ^ 2 := by
      have hS : (S2Hi : ℝ) = 185918 := by unfold S2Hi; norm_num
      have hnn : 0 ≤ s * (B : ℝ) := mul_nonneg hF.hs0 hB.le
      nlinarith
    have h3 : (d * (B : ℝ)) ^ 2 ≤ (14418 : ℝ) ^ 2 := by rw [hBeq] at h1 h2 ⊢; linarith
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_le] at hd_abs
  have hmxLo : (0 : ℝ) ≤ mx * (B : ℝ) := mul_nonneg hF.hmx0 hB.le
  have hmyLo : (0 : ℝ) ≤ my * (B : ℝ) := mul_nonneg hF.hmy0 hB.le
  have hS : (S2Hi : ℝ) = 185918 := by unfold S2Hi; norm_num
  have hmxHi : mx * (B : ℝ) ≤ 34735 := by
    have : 2 * mx * (B : ℝ) ≤ (s + d - 2) * (B : ℝ) := mul_le_mul_of_nonneg_right hF.hmx_hi hB.le
    rw [hBeq] at *; linarith
  have hmyHi : my * (B : ℝ) ≤ 34735 := by
    have : 2 * my * (B : ℝ) ≤ (s - d - 2) * (B : ℝ) := mul_le_mul_of_nonneg_right hF.hmy_hi hB.le
    rw [hBeq] at *; linarith
  have ht_abs : |t * (B : ℝ)| ≤ 8192 := by
    have hsd_lb : (170945 : ℝ) ≤ (s + d) * (B : ℝ) := by linarith
    have hsd_pos : 0 < s + d := by nlinarith
    have hxy8 : (s ^ 2 - d ^ 2 - 8) * (B : ℝ) ^ 2 ≤ 205764356 := by
      have hnn : 0 ≤ s * (B : ℝ) := mul_nonneg hF.hs0 hB.le
      have h1 : (s * (B : ℝ)) ^ 2 ≤ (185918 : ℝ) ^ 2 := by nlinarith
      rw [hBeq] at *; nlinarith [sq_nonneg (d * (65536 : ℝ))]
    have hfrac : (s ^ 2 - d ^ 2 - 8) / (s + d) * (B : ℝ) ≤ 1204 := by
      rw [frac_mul_B_eq hB.ne', div_le_iff₀ (mul_pos hsd_pos hB)]
      linarith
    have hden_lb : (18700 : ℝ) ≤ ((s - d) / 2 + my - 1 - (s ^ 2 - d ^ 2 - 8) / (s + d)) * (B : ℝ) := by
      rw [hBeq] at *; linarith
    have hrhs_ub : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 ≤ 150000000 := by
      have hS2 : (400 / 141 : ℝ) * (B : ℝ) ≤ 185918 := by rw [← hS]; exact S2Hi_ge
      have h1 : (4 * (400 / 141 - s) + (s ^ 2 - d ^ 2 - 8) / 2) * (B : ℝ) ^ 2 =
          4 * ((400 / 141 : ℝ) * (B : ℝ) - s * (B : ℝ)) * (B : ℝ) +
          ((s * (B : ℝ)) ^ 2 - (d * (B : ℝ)) ^ 2 - 8 * (B : ℝ) ^ 2) / 2 := by ring
      have hmono : ((s * (B : ℝ)) ^ 2 - 8 * (B : ℝ) ^ 2) / 2 - 4 * (s * (B : ℝ) - 185363) * (B : ℝ) ≤
          ((185363 : ℝ) ^ 2 - 8 * (B : ℝ) ^ 2) / 2 := by
        have : (((s * (B : ℝ)) ^ 2 - 8 * (B : ℝ) ^ 2) / 2 - 4 * (s * (B : ℝ) - 185363) * (B : ℝ)) -
            (((185363 : ℝ) ^ 2 - 8 * (B : ℝ) ^ 2) / 2) =
            -(s * (B : ℝ) - 185363) * (8 * (B : ℝ) - (s * (B : ℝ) + 185363)) / 2 := by ring
        rw [hBeq] at *
        nlinarith
      rw [h1, hBeq] at *
      nlinarith [sq_nonneg (d * (65536 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hF.ht_north (sq_nonneg (B : ℝ))
    have hL : (18700 : ℝ) * (|t| * (B : ℝ)) ≤
        ((s - d) / 2 + my - 1 - (s ^ 2 - d ^ 2 - 8) / (s + d)) * |t| * (B : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hden_lb (mul_nonneg (abs_nonneg t) hB.le)
      linarith
    have htabs : |t| * (B : ℝ) ≤ 8192 := by nlinarith
    rw [abs_mul, abs_of_pos hB]; exact htabs
  rw [abs_le] at ht_abs
  dsimp only [Box5.Contains, rootBox]
  exact ⟨by push_cast; exact hsLo, hsHi, by push_cast; exact hd_abs.1, by push_cast; exact hd_abs.2,
    by push_cast; exact hmxLo, by push_cast; exact hmxHi, by push_cast; exact hmyLo,
    by push_cast; exact hmyHi, by push_cast; exact ht_abs.1, by push_cast; exact ht_abs.2⟩

/-! ## Pure-Kernel Chunked Certificate (26 Subtrees, 1,188 Leaves Total, Zero `native_decide`) -/

theorem cert_mxLL_myLL_dNegLo : checkTree
    (.s 2 (.s 3 (.s 4 (.s 1 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 1 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 1 (.s 2 .c .c) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))) (.s 3 (.s 4 (.s 1 .c (.s 2 .c .c)) (.s 1 .c (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 2 .c .c) (.s 4 (.s 2 .c .c) (.s 2 .c .c)))))
    ⟨185363, 185918, -14418, -7209, 0, 8658, 0, 8658, -5609, 5609⟩ = true := by decide +kernel

theorem cert_mxLL_myLL_dNegHi_tNeg : checkTree
    (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c)))) (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c))) (.s 1 (.s 2 .c .c) (.s 4 .c (.s 2 .c .c)))))
    ⟨185363, 185918, -7209, 0, 0, 8658, 0, 8658, -5598, 0⟩ = true := by decide +kernel

theorem cert_mxLL_myLL_dNegHi_tPos : checkTree
    (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 4 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 (.s 1 .c .c) (.s 1 .c .c)) (.s 3 .c .c)))) (.s 1 (.s 2 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) (.s 3 (.s 4 .c .c) .c)) (.s 4 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))) (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))))
    ⟨185363, 185918, -7209, 0, 0, 8658, 0, 8658, 0, 5598⟩ = true := by decide +kernel

theorem cert_mxLL_myLR_dNegLo : checkTree
    (.s 2 (.s 3 (.s 1 (.s 2 .c .c) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 2 .c .c) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)))) (.s 3 (.s 1 (.s 2 .c .c) (.s 4 .c (.s 2 .c .c))) (.s 1 .c (.s 4 .c (.s 2 .c .c)))))
    ⟨185363, 185918, -14418, -7209, 0, 8658, 8658, 17316, -4206, 4206⟩ = true := by decide +kernel

theorem cert_mxLL_myLR_dNegHi : checkTree
    (.s 2 (.s 3 (.s 4 (.s 1 (.s 2 (.s 3 .c .c) .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 1 (.s 2 (.s 3 (.s 4 .c .c) (.s 1 .c .c)) (.s 3 .c .c)) (.s 2 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) (.s 3 (.s 4 .c .c) (.s 4 .c .c))))) (.s 4 (.s 1 (.s 2 .c .c) (.s 2 .c .c)) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 (.s 4 .c .c) (.s 1 .c .c)) (.s 3 (.s 4 .c .c) .c))))) (.s 3 (.s 4 (.s 1 (.s 2 .c .c) (.s 2 .c .c)) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 4 (.s 1 (.s 2 .c .c) (.s 2 .c .c)) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))))
    ⟨185363, 185918, -7209, 0, 0, 8658, 8658, 17316, -4206, 4206⟩ = true := by decide +kernel

theorem cert_mxLR_myLL_dNeg : checkTree
    (.s 1 (.s 2 (.s 3 (.s 4 (.s 1 .c (.s 2 .c .c)) (.s 1 .c (.s 2 .c .c))) (.s 1 .c (.s 4 .c (.s 2 .c .c)))) (.s 3 (.s 1 .c (.s 4 .c (.s 2 .c .c))) (.s 1 .c (.s 4 .c .c)))) (.s 4 (.s 2 (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 2 .c .c) (.s 4 .c .c))) (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c .c)) (.s 1 .c (.s 4 .c .c)))) (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c)))) (.s 3 (.s 1 (.s 2 .c .c) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 2 .c .c) (.s 4 .c (.s 2 .c .c)))))))
    ⟨185363, 185918, -14418, 0, 8658, 17316, 0, 8658, -5609, 5294⟩ = true := by decide +kernel

theorem cert_mxLR_myLR_dNeg : checkTree
    (.s 1 (.s 2 (.s 3 (.s 1 .c (.s 4 .c (.s 2 .c .c))) (.s 1 .c (.s 4 .c .c))) (.s 3 (.s 1 .c (.s 4 .c .c)) (.s 1 .c (.s 4 .c .c)))) (.s 2 (.s 3 (.s 4 (.s 1 .c (.s 2 .c .c)) (.s 1 (.s 2 (.s 3 .c .c) .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))) (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) (.s 2 .c .c))))))
    ⟨185363, 185918, -14418, 0, 8658, 17316, 8658, 17316, -5609, 5294⟩ = true := by decide +kernel

theorem cert_mxLL_myLL_dPosLo_tLo : checkTree
    (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c)))) (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c)))))
    ⟨185363, 185918, 0, 7209, 0, 8658, 0, 8658, -6487, -445⟩ = true := by decide +kernel

theorem cert_mxLL_myLL_dPosLo_tHi : checkTree
    (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 (.s 1 .c .c) (.s 1 .c .c)) (.s 3 .c .c))) (.s 4 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 1 (.s 4 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 (.s 1 .c .c) .c) (.s 3 .c .c))) (.s 4 (.s 2 (.s 3 .c .c) .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))) (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c)))))
    ⟨185363, 185918, 0, 7209, 0, 8658, 0, 8658, -445, 5598⟩ = true := by decide +kernel

theorem cert_mxLL_myLL_dPosHi : checkTree
    (.s 4 (.s 2 (.s 3 (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 .c .c)) (.s 1 (.s 2 .c .c) .c)) (.s 3 (.s 1 (.s 2 .c .c) .c) (.s 1 (.s 2 .c .c) .c))) (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 2 .c .c)) (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 2 .c .c))) (.s 3 (.s 1 (.s 2 (.s 3 .c .c) .c) (.s 2 .c .c)) (.s 1 (.s 2 (.s 3 .c .c) .c) .c))))
    ⟨185363, 185918, 7209, 14418, 0, 8658, 0, 8658, -7729, 5609⟩ = true := by decide +kernel

theorem cert_mxLL_myLR_dPosLo : checkTree
    (.s 4 (.s 2 (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 2 (.s 3 .c .c) .c) (.s 2 .c .c))) (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c .c)) (.s 1 (.s 2 .c .c) (.s 2 .c .c)))) (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 (.s 3 .c .c) .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 1 (.s 2 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) (.s 3 (.s 4 .c .c) .c)) (.s 2 (.s 3 (.s 4 .c .c) .c) (.s 3 .c .c)))) (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) (.s 3 .c .c))))))
    ⟨185363, 185918, 0, 7209, 0, 8658, 8658, 17316, -5294, 5294⟩ = true := by decide +kernel

theorem cert_mxLL_myLR_dPosHi : checkTree
    (.s 2 (.s 3 (.s 4 (.s 1 (.s 2 .c .c) .c) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) .c)) (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c)) (.s 2 .c .c))) (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 2 .c .c)) (.s 1 (.s 4 .c (.s 2 .c .c)) .c)))
    ⟨185363, 185918, 7209, 14418, 0, 8658, 8658, 17316, -5294, 5294⟩ = true := by decide +kernel

theorem cert_mxLR_myLL_dPos : checkTree
    (.s 1 (.s 4 (.s 2 (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c .c)) (.s 1 (.s 2 .c .c) (.s 2 .c .c))) (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c .c)) (.s 1 .c .c))) (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 (.s 2 .c .c) (.s 2 .c .c))) (.s 1 (.s 4 (.s 2 .c .c) (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c)))) (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c .c))))) (.s 2 (.s 3 (.s 4 (.s 1 (.s 2 .c .c) .c) (.s 1 (.s 2 .c .c) .c)) (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) .c))) (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) .c)) (.s 1 (.s 4 .c (.s 2 .c .c)) .c))))
    ⟨185363, 185918, 0, 14418, 8658, 17316, 0, 8658, -7729, 4206⟩ = true := by decide +kernel

theorem cert_mxLR_myLR_dPos : checkTree
    (.s 1 (.s 4 (.s 2 (.s 3 (.s 1 (.s 2 .c .c) (.s 2 .c .c)) (.s 1 .c .c)) (.s 3 (.s 1 .c .c) (.s 1 .c .c))) (.s 2 (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 2 (.s 3 .c .c) .c)) (.s 1 (.s 2 (.s 3 .c .c) (.s 3 .c .c)) (.s 2 (.s 3 .c .c) .c))) (.s 3 (.s 1 (.s 2 .c .c) (.s 2 .c .c)) (.s 1 (.s 2 .c .c) (.s 2 .c .c))))) (.s 2 (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) .c) (.s 1 (.s 4 .c (.s 2 .c .c)) .c)) (.s 3 (.s 1 (.s 4 .c .c) .c) (.s 1 (.s 4 .c .c) .c))))
    ⟨185363, 185918, 0, 14418, 8658, 17316, 8658, 17316, -7729, 4206⟩ = true := by decide +kernel

theorem cert_mxLL_myRL_dNegLo : checkTree
    (.s 2 (.s 3 (.s 1 (.s 2 .c .c) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 3 (.s 1 .c (.s 4 .c (.s 2 .c .c))) (.s 1 .c (.s 2 (.s 3 .c .c) .c))))
    ⟨185363, 185918, -14418, -7209, 0, 8658, 17316, 25974, -3364, 3364⟩ = true := by decide +kernel

theorem cert_mxLL_myRL_dNegHi : checkTree
    (.s 2 (.s 3 (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 (.s 1 .c .c) (.s 1 .c .c)) (.s 3 .c .c)))) (.s 1 (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 (.s 1 .c .c) (.s 1 .c .c)) (.s 3 .c .c))))) (.s 3 (.s 1 (.s 4 .c (.s 2 (.s 3 .c .c) .c)) (.s 4 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c)))) (.s 1 (.s 4 .c (.s 2 (.s 3 .c .c) .c)) (.s 4 .c (.s 2 (.s 3 .c .c) (.s 3 .c .c))))))
    ⟨185363, 185918, -7209, 0, 0, 8658, 17316, 25974, -3364, 3364⟩ = true := by decide +kernel

theorem cert_mxLL_myRR_dNeg : checkTree
    (.s 1 (.s 2 (.s 3 (.s 1 (.s 2 .c .c) (.s 2 (.s 3 .c .c) (.s 3 .c .c))) (.s 1 (.s 2 .c .c) (.s 2 .c .c))) (.s 3 (.s 1 .c (.s 2 (.s 3 .c .c) .c)) (.s 1 .c (.s 2 .c .c)))) (.s 2 (.s 1 (.s 4 (.s 3 .c .c) (.s 3 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 2 (.s 1 (.s 3 .c .c) .c) (.s 1 .c .c)))) (.s 1 (.s 4 (.s 3 .c .c) (.s 3 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 2 (.s 1 .c .c) .c)))))
    ⟨185363, 185918, -14418, 0, 0, 8658, 25974, 34632, -3364, 3364⟩ = true := by decide +kernel

theorem cert_mxLR_myR_dNeg : checkTree
    (.s 3 (.s 1 (.s 2 (.s 3 (.s 1 .c (.s 4 .c .c)) (.s 1 .c (.s 2 .c .c))) (.s 3 (.s 1 .c (.s 4 .c .c)) (.s 1 .c (.s 2 .c .c)))) (.s 2 (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 (.s 3 .c .c) .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 (.s 3 .c .c) .c)))) (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c)))))) (.s 1 (.s 2 (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c .c)) (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c .c))) (.s 2 (.s 1 (.s 4 .c (.s 3 .c .c)) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 3 .c .c)) (.s 4 .c (.s 2 .c .c))))))
    ⟨185363, 185918, -14418, 0, 8658, 17316, 17316, 34632, -3364, 3364⟩ = true := by decide +kernel

theorem cert_mxLL_myR_dPos : checkTree
    (.s 1 (.s 3 (.s 2 (.s 4 (.s 1 (.s 3 .c .c) (.s 3 .c .c)) (.s 1 (.s 3 (.s 2 (.s 1 (.s 4 .c .c) .c) (.s 1 .c .c)) (.s 2 (.s 1 .c .c) (.s 1 .c .c))) (.s 3 (.s 2 (.s 1 .c .c) .c) (.s 2 .c .c)))) (.s 4 (.s 1 (.s 3 .c .c) (.s 3 .c .c)) (.s 1 (.s 3 (.s 2 .c .c) (.s 2 .c .c)) (.s 3 (.s 2 .c .c) (.s 2 .c .c))))) (.s 2 (.s 1 (.s 4 (.s 3 .c .c) (.s 3 (.s 2 (.s 1 .c .c) .c) (.s 2 (.s 1 .c .c) .c))) (.s 4 .c (.s 2 (.s 1 .c .c) .c))) (.s 1 (.s 4 (.s 3 .c .c) (.s 3 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 2 .c .c))))) (.s 2 (.s 1 (.s 3 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c))) (.s 3 .c .c)) (.s 1 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) .c)))
    ⟨185363, 185918, 0, 14418, 0, 8658, 17316, 27423, -4026, 4026⟩ = true := by decide +kernel

theorem cert_mxLR_myR_dPos : checkTree
    (.s 1 (.s 3 (.s 2 (.s 4 (.s 1 (.s 3 .c .c) (.s 3 .c .c)) (.s 1 (.s 3 (.s 2 .c .c) (.s 2 .c .c)) (.s 3 (.s 2 .c .c) .c))) (.s 4 (.s 1 .c .c) (.s 1 (.s 3 .c .c) (.s 3 .c .c)))) (.s 2 (.s 1 (.s 4 .c (.s 3 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 3 .c (.s 2 .c .c))) (.s 4 .c (.s 2 .c .c))))) (.s 2 (.s 1 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) .c) (.s 1 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) .c)))
    ⟨185363, 185918, 0, 14418, 8658, 17316, 17316, 27423, -4026, 4026⟩ = true := by decide +kernel

theorem cert_mxR_myL_dNeg : checkTree
    (.s 3 (.s 1 (.s 3 (.s 1 .c (.s 2 (.s 4 .c .c) (.s 4 .c .c))) (.s 1 .c (.s 2 (.s 4 .c .c) (.s 4 .c .c)))) (.s 2 (.s 4 (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c .c)) (.s 3 (.s 1 (.s 2 .c .c) (.s 2 .c .c)) (.s 1 (.s 2 .c .c) (.s 2 .c .c)))) (.s 4 (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c .c)) (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c (.s 2 .c .c)))))) (.s 1 (.s 3 (.s 1 .c (.s 2 (.s 4 .c .c) .c)) (.s 1 .c (.s 2 .c .c))) (.s 2 (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) (.s 2 .c .c)))) (.s 3 (.s 4 (.s 1 .c .c) (.s 1 .c (.s 2 .c .c))) (.s 1 (.s 4 .c .c) (.s 4 .c (.s 2 .c .c)))))))
    ⟨185363, 185918, -14418, 0, 17316, 34632, 0, 17316, -7767, 4037⟩ = true := by decide +kernel

theorem cert_mxRL_myLL_dPos : checkTree
    (.s 1 (.s 4 (.s 2 (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c .c)) (.s 1 .c .c)) (.s 3 (.s 1 .c .c) .c)) (.s 2 (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c .c)) (.s 1 (.s 4 .c .c) (.s 4 .c .c))) (.s 3 (.s 1 (.s 4 .c .c) (.s 2 .c .c)) (.s 1 (.s 4 .c .c) (.s 2 .c .c))))) (.s 2 (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) .c)) (.s 1 (.s 4 .c .c) .c)) (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) .c)) (.s 1 (.s 4 .c .c) .c))))
    ⟨185363, 185918, 0, 14418, 17316, 25974, 0, 8658, -7729, 3364⟩ = true := by decide +kernel

theorem cert_mxRL_myLR_dPos : checkTree
    (.s 1 (.s 2 (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 1 (.s 2 .c .c) (.s 2 .c .c)))) (.s 3 (.s 4 .c (.s 1 (.s 2 .c .c) (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c))))) (.s 2 (.s 3 (.s 1 (.s 4 .c .c) .c) (.s 1 (.s 4 .c .c) .c)) (.s 3 (.s 1 (.s 4 .c .c) .c) (.s 1 (.s 4 .c .c) .c))))
    ⟨185363, 185918, 0, 14418, 17316, 25974, 8658, 17316, -7729, 3364⟩ = true := by decide +kernel

theorem cert_mxRR_myL_dPos : checkTree
    (.s 3 (.s 1 (.s 4 (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c .c)) (.s 3 (.s 1 (.s 4 .c .c) (.s 2 .c .c)) (.s 1 (.s 4 .c .c) (.s 2 .c .c)))) (.s 2 (.s 3 (.s 4 (.s 1 .c .c) (.s 1 (.s 2 .c .c) .c)) (.s 1 (.s 4 .c .c) .c)) (.s 3 (.s 4 (.s 1 .c .c) (.s 1 .c .c)) (.s 1 (.s 4 .c .c) .c)))) (.s 1 (.s 3 (.s 4 (.s 1 .c .c) (.s 1 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 3 .c .c)) (.s 4 .c (.s 2 .c .c)))) (.s 2 (.s 3 (.s 1 (.s 4 .c .c) .c) (.s 1 (.s 4 .c .c) .c)) (.s 3 (.s 1 (.s 4 .c .c) .c) (.s 1 (.s 4 .c .c) .c)))))
    ⟨185363, 185918, 0, 14418, 25974, 34632, 0, 17316, -7729, 3364⟩ = true := by decide +kernel

theorem cert_mxR_myR_dNeg : checkTree
    (.s 3 (.s 1 (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c (.s 2 .c .c))) (.s 2 (.s 3 (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 2 .c .c)) (.s 4 .c (.s 2 .c .c)))) (.s 3 (.s 1 (.s 4 .c .c) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 3 .c .c)) (.s 4 .c (.s 2 (.s 3 .c .c) (.s 3 .c .c))))))) (.s 1 (.s 3 (.s 1 .c (.s 2 .c .c)) (.s 1 .c (.s 2 .c .c))) (.s 2 (.s 1 (.s 4 .c (.s 3 .c (.s 2 .c .c))) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 3 .c .c)) (.s 4 .c (.s 2 .c (.s 1 .c .c)))))))
    ⟨185363, 185918, -14418, 0, 17316, 34632, 17316, 34632, -4037, 4037⟩ = true := by decide +kernel

theorem cert_mxR_myR_dPos : checkTree
    (.s 2 (.s 1 (.s 3 (.s 2 (.s 1 (.s 4 .c (.s 3 .c (.s 2 .c .c))) (.s 4 .c (.s 3 .c .c))) (.s 1 (.s 4 .c (.s 3 .c (.s 2 .c .c))) (.s 4 .c (.s 3 .c .c)))) (.s 2 (.s 1 (.s 4 .c (.s 3 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 2 .c .c))) (.s 1 (.s 4 .c (.s 3 (.s 2 .c .c) (.s 2 .c .c))) (.s 4 .c (.s 2 .c .c))))) (.s 2 (.s 1 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) .c) (.s 1 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) .c))) (.s 1 (.s 3 (.s 1 (.s 4 .c (.s 3 .c .c)) (.s 4 .c (.s 2 .c (.s 3 .c .c)))) (.s 1 (.s 4 .c (.s 3 (.s 1 .c .c) (.s 1 .c .c))) (.s 4 .c (.s 2 .c (.s 1 .c .c))))) (.s 2 (.s 1 (.s 3 (.s 4 .c .c) (.s 4 .c .c)) .c) (.s 1 (.s 3 .c .c) .c))))
    ⟨185363, 185918, 0, 14418, 17316, 34632, 17316, 34632, -4037, 4037⟩ = true := by decide +kernel

theorem root_poly_pos :
    ∀ {s d mx my t d₁ d₂ : ℝ}, GeomFeasible s d mx my t → rootBox.Contains s d mx my t →
      0 ≤ d₁ → 0 ≤ d₂ → d₁ + d₂ ≤ 4 * (400 / 141 - s) → QuadPolyPos s d mx my t d₁ d₂ :=
  tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 0, 34632, 0, 34632, -7767, 7767⟩) (ax := 2) rfl
  (tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 0, 17316, 0, 34632, -7767, 7767⟩) (ax := 3) rfl
    (tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 0, 17316, 0, 17316, -7767, 7767⟩) (ax := 1) rfl
      (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 17316, 0, 17316, -5609, 5609⟩) (ax := 2) rfl
        (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 8658, 0, 17316, -5609, 5609⟩) (ax := 3) rfl
          (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 8658, 0, 8658, -5609, 5609⟩) (ax := 1) rfl
            (checkTree_sound cert_mxLL_myLL_dNegLo)
            (tighten_split_sound (b' := ⟨185363, 185918, -7209, 0, 0, 8658, 0, 8658, -5598, 5598⟩) (ax := 4) rfl
              (checkTree_sound cert_mxLL_myLL_dNegHi_tNeg)
              (checkTree_sound cert_mxLL_myLL_dNegHi_tPos)))
          (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 8658, 8658, 17316, -4206, 4206⟩) (ax := 1) rfl
            (checkTree_sound cert_mxLL_myLR_dNegLo)
            (checkTree_sound cert_mxLL_myLR_dNegHi)))
        (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 8658, 17316, 0, 17316, -5609, 5294⟩) (ax := 3) rfl
          (checkTree_sound cert_mxLR_myLL_dNeg)
          (checkTree_sound cert_mxLR_myLR_dNeg)))
      (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 0, 17316, 0, 17316, -7729, 5609⟩) (ax := 2) rfl
        (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 0, 8658, 0, 17316, -7729, 5609⟩) (ax := 3) rfl
          (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 0, 8658, 0, 8658, -7729, 5609⟩) (ax := 1) rfl
            (tighten_split_sound (b' := ⟨185363, 185918, 0, 7209, 0, 8658, 0, 8658, -6487, 5598⟩) (ax := 4) rfl
              (checkTree_sound cert_mxLL_myLL_dPosLo_tLo)
              (checkTree_sound cert_mxLL_myLL_dPosLo_tHi))
            (checkTree_sound cert_mxLL_myLL_dPosHi))
          (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 0, 8658, 8658, 17316, -5294, 5294⟩) (ax := 1) rfl
            (checkTree_sound cert_mxLL_myLR_dPosLo)
            (checkTree_sound cert_mxLL_myLR_dPosHi)))
        (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 8658, 17316, 0, 17316, -7729, 4206⟩) (ax := 3) rfl
          (checkTree_sound cert_mxLR_myLL_dPos)
          (checkTree_sound cert_mxLR_myLR_dPos))))
    (tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 0, 17316, 17316, 34632, -4037, 4037⟩) (ax := 1) rfl
      (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 17316, 17316, 34632, -3364, 3364⟩) (ax := 2) rfl
        (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 8658, 17316, 34632, -3364, 3364⟩) (ax := 3) rfl
          (tighten_split_sound (b' := ⟨185363, 185918, -14418, 0, 0, 8658, 17316, 25974, -3364, 3364⟩) (ax := 1) rfl
            (checkTree_sound cert_mxLL_myRL_dNegLo)
            (checkTree_sound cert_mxLL_myRL_dNegHi))
          (checkTree_sound cert_mxLL_myRR_dNeg))
        (checkTree_sound cert_mxLR_myR_dNeg))
      (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 0, 17316, 17316, 27423, -4026, 4026⟩) (ax := 2) rfl
        (checkTree_sound cert_mxLL_myR_dPos)
        (checkTree_sound cert_mxLR_myR_dPos))))
  (tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 17316, 34632, 0, 34632, -7767, 4037⟩) (ax := 3) rfl
    (tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 17316, 34632, 0, 17316, -7767, 4037⟩) (ax := 1) rfl
      (checkTree_sound cert_mxR_myL_dNeg)
      (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 17316, 34632, 0, 17316, -7729, 3364⟩) (ax := 2) rfl
        (tighten_split_sound (b' := ⟨185363, 185918, 0, 14418, 17316, 25974, 0, 17316, -7729, 3364⟩) (ax := 3) rfl
          (checkTree_sound cert_mxRL_myLL_dPos)
          (checkTree_sound cert_mxRL_myLR_dPos))
        (checkTree_sound cert_mxRR_myL_dPos)))
    (tighten_split_sound (b' := ⟨185363, 185918, -14418, 14418, 17316, 34632, 17316, 34632, -4037, 4037⟩) (ax := 1) rfl
      (checkTree_sound cert_mxR_myR_dNeg)
      (checkTree_sound cert_mxR_myR_dPos)))


/-- **Main Algebraic Positivity Certificate** at `C = 141 / 100`:
every geometrically feasible `(s, d, mx, my, t, d₁, d₂)` satisfies `QuadPolyPos`, i.e.
the four coefficients `A₁, B₁, A₂, B₂` of `Q_SW1` are strictly positive and its area is strictly less than `8`. -/
theorem kuperberg_poly_pos {s d mx my t d₁ d₂ : ℝ}
    (hF : GeomFeasible s d mx my t)
    (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd12 : d₁ + d₂ ≤ 4 * (400 / 141 - s)) :
    QuadPolyPos s d mx my t d₁ d₂ :=
  root_poly_pos hF (rootBox_contains hF) hd1 hd2 hd12

end KuperbergQuadrilateral.AffineCert
