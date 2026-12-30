module

public import RealRooted.CombinatorialExamples.RossiPermutohedronEulerian
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rossi's Conjecture 6.16: the permutohedron at `q = 1` (issue #2971)

We prove Rossi's Conjecture 6.16 (G. Rossi, arXiv:2611.25741): for `n ≥ 3` the characteristic
polynomial `χ_n(1;t)` of the face lattice of the permutohedron has `n` distinct positive roots
(`rossiChi_one_roots_nodup`).  We follow the sample-point argument of the first comment of
RealRooted issue #2971.  Write `N = n + 1` and `B(y) = (1 + y) S_n(y)` at `q = 1`.

* `tsum_pow_mul_neg_exp_eq`: Lipschitz summation `∑_m m ^ n (-e^{-s}) ^ m = n! L_n(s)` for the
  lattice sum `L_n(s) = ∑_{j ∈ ℤ} (s - (2 j + 1) π i) ^ (-(n + 1))` (`rossiLattice`), from
  Mathlib's `EisensteinSeries.qExpansion_identity`.  This replaces the contour integral of the
  issue.
* `rossi_B_eq_lattice`: `B(e^{-s}) = -(1 + e^{-s}) ^ (n + 2) e^s n! L_n(s)` for `s ≥ 0`
  (the case `s = 0` by continuity).
* `le_neg_one_pow_mul_rossiLattice`: the residue estimate.  At `s = π cot θ` with `N θ = k π`,
  the nearest pair of poles gives `(-1) ^ k L_n(s) ≥ (sin θ / π) ^ N (2 - 1 / (N sin² θ))`.
* `one_lt_rossiB_of_le_angle`, `one_lt_rossiB_of_angle_le`: the two regimes `k π ≤ N` and
  `k π > N` of the second range, giving `(-1) ^ (k + 1) B(y_k) > 1`.
* `rossiChi_one_roots_nodup`: Conjecture 6.16.  For `n ≥ 8` we use the sample points
  `y_2 = 3 / 2 ^ n`, `y_k = e^{-n/k}` (`4 k ^ 2 ≤ n`) and `y_k = e^{-π cot(k π / N)}` otherwise,
  reflected by `y_{N-k} = 1 / y_k`.  For `3 ≤ n ≤ 7` we use explicit rational points.

The estimate in the issue's second range is not correct as written (`r ≤ N / (2 k)` should be
`r ≤ π N / (2 k)`); the regimes above replace it.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted
/-! ### The lattice sum -/

open Complex in
/-- Rossi's lattice sum `L_n(s) = ∑_{j ∈ ℤ} (s - (2 j + 1) π i) ^ (-(n + 1))`, folded to `j ≥ 0`:
the terms `j` and `-1 - j` are complex conjugate. -/
def rossiLattice (n : ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, 2 * (((s : ℂ) - (2 * j + 1) * Real.pi * I) ^ (n + 1))⁻¹.re

open Complex in
private theorem norm_lattice_ge (s : ℝ) (c : ℝ) :
    |c| ≤ ‖(s : ℂ) - c * I‖ := by
  have := Complex.abs_im_le_norm ((s : ℂ) - c * I)
  simpa using this

private theorem summable_inv_sq :
    Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using h

open Complex in
/-- The terms of the lattice sum are bounded by `1 / (j + 1) ^ 2`. -/
private theorem norm_lattice_term_le {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (σ : ℝ) (hσ : |σ| = 1)
    (j : ℕ) : ‖(((s : ℂ) - σ * ((2 * j + 1) * Real.pi) * I) ^ (n + 1))⁻¹‖ ≤
      1 / ((j : ℝ) + 1) ^ 2 := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hge : (j : ℝ) + 1 ≤ ‖(s : ℂ) - σ * ((2 * j + 1) * Real.pi) * I‖ := by
    have h := norm_lattice_ge s (σ * ((2 * j + 1) * Real.pi))
    push_cast at h
    rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)] at h
    nlinarith
  rw [norm_inv, norm_pow]
  have h1 : ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ (n + 1) :=
    pow_le_pow_right₀ (by linarith) (by lia)
  have h2 : ((j : ℝ) + 1) ^ (n + 1) ≤ ‖(s : ℂ) - σ * ((2 * j + 1) * Real.pi) * I‖ ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) hge _
  rw [one_div]
  exact inv_anti₀ (by positivity) (h1.trans h2)

open Complex in
private theorem summable_lattice {n : ℕ} (hn : 1 ≤ n) (s σ : ℝ) (hσ : |σ| = 1) :
    Summable fun j : ℕ => (((s : ℂ) - σ * ((2 * j + 1) * Real.pi) * I) ^ (n + 1))⁻¹ :=
  Summable.of_norm_bounded summable_inv_sq (norm_lattice_term_le hn s σ hσ)

open Complex in
private theorem lattice_term_eq (s : ℝ) (j : ℕ) :
    (s : ℂ) - (2 * j + 1) * Real.pi * I =
      (s : ℂ) - ((1 : ℝ) : ℂ) * ((2 * j + 1) * Real.pi) * I := by
  push_cast
  ring

open Complex in
private theorem summable_lattice_re {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    Summable fun j : ℕ => 2 * (((s : ℂ) - (2 * j + 1) * Real.pi * I) ^ (n + 1))⁻¹.re := by
  refine Summable.of_norm_bounded (summable_inv_sq.mul_left 2) fun j => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  rw [lattice_term_eq]
  exact norm_lattice_term_le hn s 1 (by simp) j

open Complex in
/-- Folding the integer lattice sum to `j ≥ 0`. -/
private theorem tsum_int_lattice {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∑' j : ℤ, (((s : ℂ) - (2 * j + 1) * Real.pi * I) ^ (n + 1))⁻¹ = (rossiLattice n s : ℂ) := by
  have h1 : Summable fun j : ℕ =>
      (((s : ℂ) - (2 * ((j : ℤ) : ℂ) + 1) * Real.pi * I) ^ (n + 1))⁻¹ := by
    refine (summable_lattice hn s 1 (by simp)).congr fun j => ?_
    push_cast
    ring_nf
  have h2 : Summable fun j : ℕ =>
      (((s : ℂ) - (2 * ((-((j : ℤ) + 1) : ℤ) : ℂ) + 1) * Real.pi * I) ^ (n + 1))⁻¹ := by
    refine (summable_lattice hn s (-1) (by simp)).congr fun j => ?_
    push_cast
    ring_nf
  rw [tsum_of_nat_of_neg_add_one h1 h2, ← h1.tsum_add h2, rossiLattice, Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  have hconj : ((s : ℂ) - (2 * ((-((j : ℤ) + 1) : ℤ) : ℂ) + 1) * Real.pi * I) =
      (starRingEnd ℂ) ((s : ℂ) - (2 * j + 1) * Real.pi * I) := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [hconj, ← map_pow, ← map_inv₀]
  push_cast
  rw [Complex.add_conj]
  push_cast
  ring

open Complex in
/-- **Lipschitz summation for the Eulerian series.**  For `s > 0` and `n ≥ 1`,
`∑_m m ^ n (-e^{-s}) ^ m = n! L_n(s)`; this is `EisensteinSeries.qExpansion_identity` at
`z = 1/2 + i s / (2π)`. -/
theorem tsum_pow_mul_neg_exp_eq {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, (m : ℝ) ^ n * (-Real.exp (-s)) ^ m = n.factorial * rossiLattice n s := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let z : UpperHalfPlane := ⟨1 / 2 + (s / (2 * Real.pi) : ℝ) * I, by
    simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
    norm_num
    positivity⟩
  have h := EisensteinSeries.qExpansion_identity hn z
  have hz : (z : ℂ) = 1 / 2 + (s / (2 * Real.pi) : ℝ) * I := rfl
  have hexp : cexp (2 * Real.pi * I * z) = -(Real.exp (-s) : ℂ) := by
    rw [hz]
    have : 2 * (Real.pi : ℂ) * I * (1 / 2 + (s / (2 * Real.pi) : ℝ) * I) =
        Real.pi * I + (-s : ℂ) := by
      push_cast
      field_simp
      linear_combination (s : ℂ) * Complex.I_sq
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]
    push_cast
    ring
  rw [hexp] at h
  have hterm : ∀ j : ℤ, 1 / ((z : ℂ) + j) ^ (n + 1) =
      (-2 * Real.pi * I) ^ (n + 1) * (((s : ℂ) - (2 * j + 1) * Real.pi * I) ^ (n + 1))⁻¹ := by
    intro j
    have hne : ((s : ℂ) - (2 * j + 1) * Real.pi * I) ≠ 0 := by
      have h := norm_lattice_ge s ((2 * j + 1) * Real.pi)
      have hc : (2 * (j : ℝ) + 1) ≠ 0 := by
        intro h3
        have : (2 * j + 1 : ℤ) = 0 := by exact_mod_cast h3
        lia
      intro h0
      rw [show ((s : ℂ) - (((2 * j + 1) * Real.pi : ℝ) : ℂ) * I) =
        (s : ℂ) - (2 * j + 1) * Real.pi * I by push_cast; ring, h0, norm_zero] at h
      have : 0 < |(2 * (j : ℝ) + 1) * Real.pi| := abs_pos.2 (mul_ne_zero hc hpi.ne')
      linarith
    have hw : (-2 * Real.pi * I) * ((z : ℂ) + j) = (s : ℂ) - (2 * j + 1) * Real.pi * I := by
      rw [hz]
      push_cast
      field_simp
      linear_combination (-(s : ℂ)) * Complex.I_sq
    rw [← hw, mul_pow (-2 * (Real.pi : ℂ) * I) ((z : ℂ) + j), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by simp [hpi.ne'])), one_mul, one_div]
  rw [tsum_congr hterm, tsum_mul_left, tsum_int_lattice hn] at h
  have hne : (-2 * Real.pi * I : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by simp [hpi.ne'])
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have key : (∑' m : ℕ, (m : ℂ) ^ n * (-(Real.exp (-s) : ℂ)) ^ m) =
      n.factorial * (rossiLattice n s : ℂ) := by
    field_simp at h
    linear_combination (-1 : ℂ) * h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  simpa [Complex.ofReal_exp] using key

open Complex in
private theorem lattice_ne_zero (s : ℝ) (j : ℕ) :
    (s : ℂ) - (2 * j + 1) * Real.pi * I ≠ 0 := by
  have h := norm_lattice_ge s ((2 * j + 1) * Real.pi)
  intro h0
  rw [show ((s : ℂ) - (((2 * j + 1) * Real.pi : ℝ) : ℂ) * I) =
    (s : ℂ) - (2 * j + 1) * Real.pi * I by push_cast; ring, h0, norm_zero] at h
  have : 0 < |(2 * (j : ℝ) + 1) * Real.pi| := abs_pos.2 (by positivity)
  linarith

open Complex in
private theorem continuous_rossiLattice {n : ℕ} (hn : 1 ≤ n) : Continuous (rossiLattice n) := by
  refine continuous_tsum (u := fun j : ℕ => 2 * (1 / ((j : ℝ) + 1) ^ 2)) (fun j => ?_)
    (summable_inv_sq.mul_left 2) (fun j s => ?_)
  · exact continuous_const.mul (Complex.continuous_re.comp
      (((Complex.continuous_ofReal.sub continuous_const).pow _).inv₀
        fun s => pow_ne_zero _ (lattice_ne_zero s j)))
  · rw [norm_mul, Real.norm_eq_abs, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
    rw [lattice_term_eq]
    exact norm_lattice_term_le hn s 1 (by simp) j

/-- The identity of `rossi_B_eq_lattice` for `s > 0`. -/
private theorem rossi_B_eq_lattice_pos (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (1 + Real.exp (-s)) * (rossiInvDes 1 m).eval (Real.exp (-s)) =
      -((1 + Real.exp (-s)) ^ (m + 3) * Real.exp s * (m + 1).factorial *
        rossiLattice (m + 1) s) := by
  set y := Real.exp (-s) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hya : |y| < 1 := by rw [abs_of_pos hy0]; exact hy1
  have hS := eval_rossiInvDes_one_eq_tsum hya m
  have hL := tsum_pow_mul_neg_exp_eq (n := m + 1) (by lia) hs
  rw [← hy] at hL
  have hsum : Summable fun k : ℕ => (k : ℝ) ^ (m + 1) * (-y) ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one (m + 1) (by rwa [Real.norm_eq_abs, abs_neg])
  have hshift : ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (-y) ^ k =
      -y * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (-y) ^ j := by
    rw [hsum.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_add,
      Nat.cast_add, Nat.cast_one]
    refine tsum_congr fun j => ?_
    ring
  have hyes : y * Real.exp s = 1 := by rw [hy, ← Real.exp_add]; simp
  rw [hS]
  linear_combination ((1 + y) ^ (m + 3) * Real.exp s) * (hL.symm.trans hshift) -
    (1 + y) ^ (m + 3) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (-y) ^ j) * hyes

/-- **The lattice-sum formula.**  For `s ≥ 0`, writing `B(y) = (1 + y) S_{m+1}(y)` at `q = 1`,
`B(e^{-s}) = -(1 + e^{-s}) ^ (m + 3) e^s (m + 1)! L_{m+1}(s)`.  For `s > 0` this is the Eulerian
series combined with Lipschitz summation; `s = 0` follows by continuity. -/
theorem rossi_B_eq_lattice (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + Real.exp (-s)) * (rossiInvDes 1 m).eval (Real.exp (-s)) =
      -((1 + Real.exp (-s)) ^ (m + 3) * Real.exp s * (m + 1).factorial *
        rossiLattice (m + 1) s) := by
  have hF : Continuous fun s : ℝ =>
      (1 + Real.exp (-s)) * (rossiInvDes 1 m).eval (Real.exp (-s)) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).mul
      ((rossiInvDes 1 m).continuous.comp (Real.continuous_exp.comp continuous_neg))
  have hG : Continuous fun s : ℝ => -((1 + Real.exp (-s)) ^ (m + 3) * Real.exp s *
      (m + 1).factorial * rossiLattice (m + 1) s) :=
    (((((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow _).mul
      Real.continuous_exp).mul continuous_const).mul (continuous_rossiLattice (by lia))).neg
  have hEq : Set.EqOn (fun s : ℝ => (1 + Real.exp (-s)) * (rossiInvDes 1 m).eval (Real.exp (-s)))
      (fun s : ℝ => -((1 + Real.exp (-s)) ^ (m + 3) * Real.exp s * (m + 1).factorial *
        rossiLattice (m + 1) s)) (Set.Ioi 0) := fun s hs => rossi_B_eq_lattice_pos m hs
  have := hEq.closure hF hG
  rw [closure_Ioi] at this
  exact this hs

/-! ### The dominant pair and the tail -/

/-- `(1 + N x / 2) ^ 2 ≤ (1 + x) ^ N` for `x ≥ 0` and `N ≥ 2`. -/
private theorem one_add_half_sq_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ N : ℕ, (1 + ((N : ℝ) + 2) * x / 2) ^ 2 ≤ (1 + x) ^ (N + 2)
  | 0 => by norm_num
  | N + 1 => by
    have ih := one_add_half_sq_le hx N
    have hM : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have key : (1 + (((N + 1 : ℕ) : ℝ) + 2) * x / 2) ^ 2 ≤
        (1 + ((N : ℝ) + 2) * x / 2) ^ 2 * (1 + x) := by
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hx hx) hM, mul_nonneg (mul_nonneg hx hx) (mul_nonneg hM hM),
        mul_nonneg (mul_nonneg hx hx) hx, mul_nonneg (mul_nonneg (mul_nonneg hx hx) hx) hM,
        mul_nonneg (mul_nonneg (mul_nonneg hx hx) hx) (mul_nonneg hM hM)]
    rw [show N + 1 + 2 = (N + 2) + 1 by ring, pow_succ]
    exact key.trans (mul_le_mul_of_nonneg_right ih (by linarith))

private theorem sum_inv_mul_succ (L : ℕ) :
    ∑ j ∈ range L, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) = 1 - 1 / ((L : ℝ) + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    push_cast
    field_simp
    ring

private theorem summable_inv_mul_succ :
    Summable fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
  Summable.of_nonneg_of_le (fun j => by positivity)
    (fun j => one_div_le_one_div_of_le (by positivity) (by nlinarith)) summable_inv_sq

private theorem tsum_inv_mul_succ_le : ∑' j : ℕ, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ 1 :=
  summable_inv_mul_succ.tsum_le_of_sum_range_le fun L => by
    rw [sum_inv_mul_succ]
    have : 0 ≤ 1 / ((L : ℝ) + 1) := by positivity
    linarith

open Complex in
/-- The dominant term: at `s = π cot θ` with `(n + 2) θ = k π`, the term `j = 0` is
`(-1) ^ k (sin θ / π) ^ (n + 2)`. -/
private theorem lattice_term_zero {n k : ℕ} {θ : ℝ} (hsin : 0 < Real.sin θ)
    (hk : ((n : ℝ) + 2) * θ = k * Real.pi) :
    ((((Real.pi * Real.cos θ / Real.sin θ : ℝ) : ℂ) - (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi * I) ^
      (n + 2))⁻¹.re = (-1) ^ k * (Real.sin θ / Real.pi) ^ (n + 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hw : ((Real.pi * Real.cos θ / Real.sin θ : ℝ) : ℂ) - (2 * ((0 : ℕ) : ℂ) + 1) * Real.pi * I
      = ((Real.pi / Real.sin θ : ℝ) : ℂ) *
        (Complex.cos ((-θ : ℝ) : ℂ) + Complex.sin ((-θ : ℝ) : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    apply Complex.ext
    · simp only [sub_re, ofReal_re, mul_re, add_re, I_re, I_im, ofReal_im, mul_im, add_im]
      norm_num
      field_simp
    · simp only [sub_im, ofReal_re, mul_re, add_re, I_re, I_im, ofReal_im, mul_im, add_im]
      norm_num
      field_simp
  have hN : ((n + 2 : ℕ) : ℂ) * ((-θ : ℝ) : ℂ) = ((-(k * Real.pi) : ℝ) : ℂ) := by
    push_cast
    have : ((n : ℂ) + 2) * (θ : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by exact_mod_cast hk
    linear_combination -this
  have hc : Complex.cos ((-(k * Real.pi) : ℝ) : ℂ) + Complex.sin ((-(k * Real.pi) : ℝ) : ℂ) * I =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp
  have hpow : (((Real.pi / Real.sin θ : ℝ) : ℂ) *
      (Complex.cos ((-θ : ℝ) : ℂ) + Complex.sin ((-θ : ℝ) : ℂ) * I)) ^ (n + 2) =
      (((Real.pi / Real.sin θ) ^ (n + 2) * (-1) ^ k : ℝ) : ℂ) := by
    rw [mul_pow, Complex.cos_add_sin_mul_I_pow, hN, hc]
    push_cast
    ring
  rw [hw, hpow, ← Complex.ofReal_inv, Complex.ofReal_re, mul_inv, ← inv_pow, inv_div]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> ring

open Complex in
/-- The tail terms `j ≥ 1` are at most `(sin θ / π) ^ N / (N sin² θ (j + 1) (j + 2))` in modulus,
where `N = n + 2`. -/
private theorem lattice_tail_le (n : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) (j : ℕ) :
    |2 * ((((Real.pi * Real.cos θ / Real.sin θ : ℝ) : ℂ) -
      (2 * ((j + 1 : ℕ) : ℂ) + 1) * Real.pi * I) ^ (n + 2))⁻¹.re| ≤
      1 / (((n : ℝ) + 2) * Real.sin θ ^ 2) * (Real.sin θ / Real.pi) ^ (n + 2) *
        (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set S := Real.sin θ with hS
  set w : ℂ := ((Real.pi * Real.cos θ / S : ℝ) : ℂ) - (2 * ((j + 1 : ℕ) : ℂ) + 1) * Real.pi * I
    with hw
  set x : ℝ := 4 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * S ^ 2 with hx
  set r : ℝ := Real.pi / S with hr
  have hx0 : 0 < x := by positivity
  have hr0 : 0 < r := by positivity
  have hw' : w = ((Real.pi * Real.cos θ / S : ℝ) : ℂ) +
      ((-((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * I := by
    rw [hw]
    push_cast
    ring
  have hnorm : ‖w‖ ^ 2 = r ^ 2 * (1 + x) := by
    rw [hw', Complex.sq_norm, Complex.normSq_add_mul_I]
    push_cast
    have hcs : Real.cos θ ^ 2 + S ^ 2 = 1 := by rw [hS, add_comm]; exact Real.sin_sq_add_cos_sq θ
    rw [hr, hx]
    field_simp
    linear_combination hcs
  have hsq : (r ^ (n + 2) * (1 + ((n : ℝ) + 2) * x / 2)) ^ 2 ≤ (‖w‖ ^ (n + 2)) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n + 2) 2, pow_mul, pow_mul, hnorm, mul_pow,
      ← pow_mul, mul_comm 2 (n + 2), pow_mul]
    have hb := one_add_half_sq_le hx0.le n
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hwN : r ^ (n + 2) * (1 + ((n : ℝ) + 2) * x / 2) ≤ ‖w‖ ^ (n + 2) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hre : |2 * ((w ^ (n + 2))⁻¹).re| ≤ 2 / ‖w‖ ^ (n + 2) := by
    rw [abs_mul, abs_two, div_eq_mul_inv, ← norm_pow, ← norm_inv]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
  refine hre.trans ?_
  have hpos : 0 < r ^ (n + 2) * (1 + ((n : ℝ) + 2) * x / 2) := by positivity
  rw [div_le_iff₀ (hpos.trans_le hwN)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hwN (by positivity))
  have hrS : (S / Real.pi) ^ (n + 2) * r ^ (n + 2) = 1 := by
    rw [← mul_pow, hr, div_mul_div_comm, mul_comm S, div_self (by positivity), one_pow]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have heq : 1 / (((n : ℝ) + 2) * S ^ 2) * (S / Real.pi) ^ (n + 2) *
      (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * (r ^ (n + 2) * (1 + ((n : ℝ) + 2) * x / 2)) =
      ((S / Real.pi) ^ (n + 2) * r ^ (n + 2)) *
        ((1 + ((n : ℝ) + 2) * x / 2) /
          (((n : ℝ) + 2) * S ^ 2 * (((j : ℝ) + 1) * ((j : ℝ) + 2)))) := by
    field_simp
  rw [heq, hrS, one_mul, le_div_iff₀ (by positivity), hx]
  nlinarith [mul_pos hpi (pow_pos hsin 2)]

open Complex in
/-- **Residue estimate.**  If `(n + 2) θ = k π` with `sin θ > 0`, then at `s = π cot θ` the dominant
pair of poles controls the sign of the lattice sum:
`(-1) ^ k L_{n+1}(s) ≥ (sin θ / π) ^ (n + 2) (2 - 1 / ((n + 2) sin² θ))`. -/
theorem le_neg_one_pow_mul_rossiLattice (n : ℕ) {k : ℕ} {θ : ℝ} (hsin : 0 < Real.sin θ)
    (hk : ((n : ℝ) + 2) * θ = k * Real.pi) :
    (Real.sin θ / Real.pi) ^ (n + 2) * (2 - 1 / (((n : ℝ) + 2) * Real.sin θ ^ 2)) ≤
      (-1) ^ k * rossiLattice (n + 1) (Real.pi * Real.cos θ / Real.sin θ) := by
  set s := Real.pi * Real.cos θ / Real.sin θ with hs
  set f : ℕ → ℝ := fun j => 2 * (((s : ℂ) - (2 * (j : ℂ) + 1) * Real.pi * I) ^ (n + 2))⁻¹.re
    with hf
  have hdef : rossiLattice (n + 1) s = ∑' j, f j := rfl
  have hsum : Summable f := summable_lattice_re (n := n + 1) (by lia) s
  set c : ℝ := 1 / (((n : ℝ) + 2) * Real.sin θ ^ 2) * (Real.sin θ / Real.pi) ^ (n + 2) with hc
  set b : ℕ → ℝ := fun j => c * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) with hb
  have hbs : Summable b := summable_inv_mul_succ.mul_left c
  have hc0 : 0 ≤ c := by
    have := Real.pi_pos
    positivity
  have hbnd : ∀ j, |f (j + 1)| ≤ b j := fun j => lattice_tail_le n hsin j
  have hsum1 : Summable fun j => f (j + 1) := (summable_nat_add_iff 1).2 hsum
  have hT1 : ∑' j, f (j + 1) ≤ c := by
    have h1 := hsum1.tsum_le_tsum (fun j => (le_abs_self _).trans (hbnd j)) hbs
    have h2 : ∑' j, b j ≤ c := by
      rw [hb, tsum_mul_left]
      exact mul_le_of_le_one_right hc0 tsum_inv_mul_succ_le
    linarith
  have hT2 : -c ≤ ∑' j, f (j + 1) := by
    have h1 := hbs.neg.tsum_le_tsum (fun j => neg_le.1 ((neg_le_abs _).trans (hbnd j))) hsum1
    have h2 : ∑' j, b j ≤ c := by
      rw [hb, tsum_mul_left]
      exact mul_le_of_le_one_right hc0 tsum_inv_mul_succ_le
    rw [tsum_neg] at h1
    linarith
  have h0 : f 0 = 2 * ((-1) ^ k * (Real.sin θ / Real.pi) ^ (n + 2)) := by
    rw [hf]
    exact congrArg (2 * ·) (lattice_term_zero hsin hk)
  rw [hdef, hsum.tsum_eq_zero_add, h0]
  have hexp : (Real.sin θ / Real.pi) ^ (n + 2) * (2 - 1 / (((n : ℝ) + 2) * Real.sin θ ^ 2)) =
      2 * (Real.sin θ / Real.pi) ^ (n + 2) - c := by
    rw [hc]
    ring
  rw [hexp]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> linarith

/-- **Sample values from the residue estimate.**  With `s = π cot θ ≥ 0` and `(m + 2) θ = k π`,
the value `B(y) = (1 + y) S_{m+1}(y)` at `y = e^{-s}` (for `q = 1`) satisfies
`(-1) ^ (k + 1) B(y) ≥ (1 + y) ^ (m + 3) e^s (m + 1)! (sin θ / π) ^ (m + 2) (2 - ρ)`. -/
theorem le_neg_one_pow_mul_rossiB (m k : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ)
    (hcos : 0 ≤ Real.cos θ) (hk : ((m : ℝ) + 2) * θ = k * Real.pi) :
    (1 + Real.exp (-(Real.pi * Real.cos θ / Real.sin θ))) ^ (m + 3) *
        Real.exp (Real.pi * Real.cos θ / Real.sin θ) * (m + 1).factorial *
        ((Real.sin θ / Real.pi) ^ (m + 2) * (2 - 1 / (((m : ℝ) + 2) * Real.sin θ ^ 2))) ≤
      (-1) ^ (k + 1) * ((1 + Real.exp (-(Real.pi * Real.cos θ / Real.sin θ))) *
        (rossiInvDes 1 m).eval (Real.exp (-(Real.pi * Real.cos θ / Real.sin θ)))) := by
  have hs : 0 ≤ Real.pi * Real.cos θ / Real.sin θ := by
    have := Real.pi_pos
    positivity
  rw [rossi_B_eq_lattice m hs]
  have hL := le_neg_one_pow_mul_rossiLattice m hsin hk
  set X := (1 + Real.exp (-(Real.pi * Real.cos θ / Real.sin θ))) ^ (m + 3) *
    Real.exp (Real.pi * Real.cos θ / Real.sin θ) * (m + 1).factorial with hX
  have hX0 : 0 ≤ X := by positivity
  have : (-1) ^ (k + 1) * -(X * rossiLattice (m + 1) (Real.pi * Real.cos θ / Real.sin θ)) =
      X * ((-1) ^ k * rossiLattice (m + 1) (Real.pi * Real.cos θ / Real.sin θ)) := by
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hL hX0

/-! ### Elementary estimates for the two regimes -/

private theorem four_fifths_le_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    4 * θ / 5 ≤ Real.sin θ := by
  have h := Real.sin_bound (x := θ) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have h3 : θ ^ 3 ≤ θ := by
    calc θ ^ 3 = θ * θ ^ 2 := by ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
      _ = θ := by ring
  have h5 : θ ^ 5 ≤ θ := by
    calc θ ^ 5 = θ * θ ^ 4 := by ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
      _ = θ := by ring
  have := neg_abs_le (Real.sin θ - (θ - θ ^ 3 / 6))
  linarith

private theorem sub_two_le_pi_cot {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Real.pi / θ - 2 ≤ Real.pi * Real.cos θ / Real.sin θ := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 3.14 < Real.pi := Real.pi_gt_d2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsle : Real.sin θ ≤ θ := Real.sin_le h0.le
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hc0 : 0 ≤ 1 - θ ^ 2 / 2 := by nlinarith
  have step : Real.pi * (1 - θ ^ 2 / 2) / θ ≤ Real.pi * Real.cos θ / Real.sin θ := by
    calc Real.pi * (1 - θ ^ 2 / 2) / θ ≤ Real.pi * (1 - θ ^ 2 / 2) / Real.sin θ :=
          div_le_div_of_nonneg_left (by positivity) hsin hsle
      _ ≤ Real.pi * Real.cos θ / Real.sin θ := by gcongr
  have heq : Real.pi * (1 - θ ^ 2 / 2) / θ = Real.pi / θ - Real.pi * θ / 2 := by
    field_simp
  nlinarith

/-- Stirling's lower bound `√(2 π N) (N / e) ^ N ≤ N!`. -/
private theorem sqrt_mul_pow_le_factorial {N : ℕ} (hN : N ≠ 0) :
    √Real.pi * √(2 * N) * (N / Real.exp 1) ^ N ≤ N.factorial := by
  have h := Stirling.sqrt_pi_le_stirlingSeq hN
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at h
  linarith

private theorem factorial_ge_of_ten {N : ℕ} (hN : 10 ≤ N) :
    7.9 * (N / Real.exp 1) ^ N ≤ N.factorial := by
  have h := sqrt_mul_pow_le_factorial (N := N) (by lia)
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 7.9 ≤ √Real.pi * √(2 * N) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    apply Real.le_sqrt_of_sq_le
    have := Real.pi_gt_d2
    nlinarith
  have : 0 ≤ ((N : ℝ) / Real.exp 1) ^ N := by positivity
  nlinarith

private theorem pow_ge_mul_of_ten {b : ℝ} (hb : 1.2262 ≤ b) :
    ∀ N : ℕ, 10 ≤ N → 0.76 * (N : ℝ) ≤ b ^ N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h : (1.2262 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) hb 10
    norm_num at h ⊢
    linarith
  | succ N hN ih =>
    have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
    rw [pow_succ]
    push_cast
    nlinarith

private theorem le_mul_exp_inv {k : ℕ} (hk : 3 ≤ k) : 25 / 6 ≤ (k : ℝ) * Real.exp (1 / k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / (k : ℝ)) (by positivity)
  have h2 : (k : ℝ) * (1 + 1 / k + (1 / k) ^ 2 / 2) = k + 1 + 1 / (2 * k) := by
    field_simp
  have h3 : 25 / 6 ≤ (k : ℝ) + 1 + 1 / (2 * k) := by
    rw [← sub_nonneg]
    have : (k : ℝ) + 1 + 1 / (2 * k) - 25 / 6 = (k - 3) * (6 * k - 1) / (6 * k) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg _ (by positivity)
    nlinarith
  calc (25 / 6 : ℝ) ≤ k + 1 + 1 / (2 * k) := h3
    _ = (k : ℝ) * (1 + 1 / k + (1 / k) ^ 2 / 2) := h2.symm
    _ ≤ k * Real.exp (1 / k) := mul_le_mul_of_nonneg_left h (by positivity)

private theorem regime_one_numeric {N k : ℕ} (hk : 3 ≤ k) (hN : 10 ≤ N) :
    1 < Real.exp (N / k) / Real.exp 1 ^ 2 * (7.9 * (N / Real.exp 1) ^ N / N) *
      ((4 * k / (5 * N)) ^ N * 1.36) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by lia : 0 < N)
  set b := 4 * ((k : ℝ) * Real.exp (1 / k)) / (5 * Real.exp 1) with hb
  have hb1 : 1.2262 ≤ b := by
    rw [hb, le_div_iff₀ (by positivity)]
    have := le_mul_exp_inv hk
    nlinarith
  have hpow := pow_ge_mul_of_ten hb1 N hN
  have hexp : Real.exp (N / k) = Real.exp (1 / k) ^ N := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hbase : (N / Real.exp 1) * (4 * k / (5 * N)) * Real.exp (1 / k) = b := by
    rw [hb]
    field_simp
  have heq : Real.exp (N / k) / Real.exp 1 ^ 2 * (7.9 * (N / Real.exp 1) ^ N / N) *
      ((4 * k / (5 * N)) ^ N * 1.36) = 10.744 / Real.exp 1 ^ 2 * (b ^ N / N) := by
    rw [hexp, ← hbase, mul_pow, mul_pow]
    field_simp
    ring
  rw [heq]
  have he2 : Real.exp 1 ^ 2 < 7.39 := by nlinarith
  have h1 : 0.76 ≤ b ^ N / N := by rw [le_div_iff₀ hN0]; linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **First regime of the residue estimate.**  If `3 ≤ k`, `k π ≤ N` and `N ≤ 4 k ^ 2` for
`N = m + 2`, then the sample value at `θ = k π / N` satisfies `(-1) ^ (k + 1) B(y) > 1`. -/
theorem one_lt_rossiB_of_le_angle {m k : ℕ} (hk : 3 ≤ k) (hkN : k * Real.pi ≤ m + 2)
    (hN : m + 2 ≤ 4 * k ^ 2) :
    1 < (-1) ^ (k + 1) * ((1 + Real.exp (-(Real.pi * Real.cos (k * Real.pi / (m + 2)) /
        Real.sin (k * Real.pi / (m + 2))))) * (rossiInvDes 1 m).eval
        (Real.exp (-(Real.pi * Real.cos (k * Real.pi / (m + 2)) /
          Real.sin (k * Real.pi / (m + 2)))))) := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi' : Real.pi < 3.1416 := Real.pi_lt_d4
  set N : ℕ := m + 2 with hNdef
  have hNr : ((m : ℝ) + 2) = N := by rw [hNdef]; push_cast; ring
  have hk0 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hN10 : 10 ≤ N := by
    have : (9.42 : ℝ) < N := by rw [← hNr]; nlinarith
    have : (9 : ℝ) < N := by linarith
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by lia : 0 < N)
  rw [hNr]
  set θ := k * Real.pi / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hN0, ← hNr]; exact hkN
  have hθk : (N : ℝ) * θ = k * Real.pi := by rw [hθ]; field_simp
  have hsin : 4 * θ / 5 ≤ Real.sin θ := four_fifths_le_sin hθ0.le hθ1
  have hsin0 : 0 < Real.sin θ := by linarith
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hmain := le_neg_one_pow_mul_rossiB m k hsin0 hcos (by rw [hNr]; exact hθk)
  rw [hNr, ← hNdef] at hmain
  refine lt_of_lt_of_le ?_ hmain
  set s := Real.pi * Real.cos θ / Real.sin θ with hs
  have hs2 : Real.pi / θ - 2 ≤ s := sub_two_le_pi_cot hθ0 hθ1
  have hpiθ : Real.pi / θ = N / k := by rw [hθ]; field_simp
  -- the individual factors
  have hA : 1 ≤ (1 + Real.exp (-s)) ^ (m + 3) :=
    one_le_pow₀ (by linarith [Real.exp_pos (-s)])
  have hE : Real.exp (N / k) / Real.exp 1 ^ 2 ≤ Real.exp s := by
    rw [div_le_iff₀ (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    linarith
  have hF : 7.9 * (N / Real.exp 1) ^ N / N ≤ ((m + 1).factorial : ℝ) := by
    have h := factorial_ge_of_ten hN10
    have hfac : (N.factorial : ℝ) = N * (m + 1).factorial := by
      rw [hNdef, Nat.factorial_succ]
      push_cast
      ring
    rw [div_le_iff₀ hN0]
    linarith
  have hP : (4 * k / (5 * N)) ^ N ≤ (Real.sin θ / Real.pi) ^ N := by
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ (by linarith)]
    have : 4 * k / (5 * N) * Real.pi = 4 * θ / 5 := by rw [hθ]; field_simp
    linarith
  have hR : 1.36 ≤ 2 - 1 / ((N : ℝ) * Real.sin θ ^ 2) := by
    have hNs : 1.57 ≤ (N : ℝ) * Real.sin θ ^ 2 := by
      have h1 : (N : ℝ) * (4 * θ / 5) ^ 2 ≤ N * Real.sin θ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin 2) hN0.le
      have h2 : (N : ℝ) * (4 * θ / 5) ^ 2 = 16 * (k : ℝ) ^ 2 * Real.pi ^ 2 / (25 * N) := by
        rw [hθ]
        field_simp
        norm_num
      have hN4 : (N : ℝ) ≤ 4 * k ^ 2 := by exact_mod_cast hN
      have h3 : 1.57 ≤ 16 * (k : ℝ) ^ 2 * Real.pi ^ 2 / (25 * N) := by
        rw [le_div_iff₀ (by positivity)]
        have hpi2 : 9.85 ≤ Real.pi ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hpi2 (sq_nonneg (k : ℝ))]
      linarith
    have : 1 / ((N : ℝ) * Real.sin θ ^ 2) ≤ 1 / 1.57 :=
      one_div_le_one_div_of_le (by norm_num) hNs
    linarith
  have hnum := regime_one_numeric (N := N) hk hN10
  calc (1 : ℝ) < Real.exp (N / k) / Real.exp 1 ^ 2 * (7.9 * (N / Real.exp 1) ^ N / N) *
        ((4 * k / (5 * N)) ^ N * 1.36) := hnum
    _ ≤ 1 * Real.exp (N / k) / Real.exp 1 ^ 2 * (7.9 * (N / Real.exp 1) ^ N / N) *
        ((4 * k / (5 * N)) ^ N * 1.36) := by rw [one_mul]
    _ ≤ (1 + Real.exp (-s)) ^ (m + 3) * Real.exp s * ((m + 1).factorial : ℝ) *
        ((Real.sin θ / Real.pi) ^ N * (2 - 1 / ((N : ℝ) * Real.sin θ ^ 2))) := by
      rw [mul_div_assoc]
      gcongr

private theorem regime_two_numeric :
    ∀ m : ℕ, 7 ≤ m → 1 < (10 / 9 : ℝ) ^ (m + 3) * (m + 1).factorial * 0.261 ^ (m + 2) * 1.83 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
    have hfac : ((m + 1 + 1).factorial : ℝ) = (m + 2) * (m + 1).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    set X := (10 / 9 : ℝ) ^ (m + 3) * (m + 1).factorial * 0.261 ^ (m + 2) * 1.83 with hX
    have heq : (10 / 9 : ℝ) ^ (m + 1 + 3) * ((m + 2) * (m + 1).factorial) *
        0.261 ^ (m + 1 + 2) * 1.83 = X * (10 / 9 * (m + 2) * 0.261) := by
      rw [hX]
      ring
    rw [heq]
    have h1 : 1 ≤ 10 / 9 * ((m : ℝ) + 2) * 0.261 := by nlinarith
    nlinarith

private theorem sin_one_ge : 0.82 ≤ Real.sin 1 := by
  have h := Real.sin_bound (x := 1) (by norm_num)
  have := neg_abs_le (Real.sin 1 - (1 - 1 ^ 3 / 6))
  norm_num at h this ⊢
  linarith

private theorem cos_one_le : Real.cos 1 ≤ 53 / 96 := by
  have h := Real.cos_bound (x := 1) (by norm_num)
  have := le_abs_self (Real.cos 1 - (1 - 1 ^ 2 / 2))
  norm_num at h this ⊢
  linarith

private theorem exp_le_nine {s : ℝ} (hs : s ≤ 2.12) : Real.exp s ≤ 9 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : Real.exp 0.12 ≤ 1 / (1 - 0.12) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2 : Real.exp 2.12 = Real.exp 1 ^ 2 * Real.exp 0.12 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h3 : Real.exp 2.12 ≤ 9 := by
    rw [h2]
    have : 0 < Real.exp 1 := Real.exp_pos 1
    have : 0 < Real.exp 0.12 := Real.exp_pos _
    norm_num at h1
    nlinarith
  exact (Real.exp_le_exp.2 hs).trans h3

/-- **Second regime of the residue estimate.**  If `N = m + 2 ≥ 9`, `N < k π` and `2 k ≤ N`, then
the sample value at `θ = k π / N` satisfies `(-1) ^ (k + 1) B(y) > 1`. -/
theorem one_lt_rossiB_of_angle_le {m k : ℕ} (hm : 7 ≤ m) (hkN : m + 2 < k * Real.pi)
    (hk2 : 2 * k ≤ m + 2) :
    1 < (-1) ^ (k + 1) * ((1 + Real.exp (-(Real.pi * Real.cos (k * Real.pi / (m + 2)) /
        Real.sin (k * Real.pi / (m + 2))))) * (rossiInvDes 1 m).eval
        (Real.exp (-(Real.pi * Real.cos (k * Real.pi / (m + 2)) /
          Real.sin (k * Real.pi / (m + 2)))))) := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi' : Real.pi < 3.1416 := Real.pi_lt_d4
  have hN0 : (0 : ℝ) < m + 2 := by positivity
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  set θ := k * Real.pi / (m + 2) with hθ
  have hθ1 : 1 < θ := by rw [hθ, lt_div_iff₀ hN0]; linarith
  have hθ2 : θ ≤ Real.pi / 2 := by
    rw [hθ, div_le_iff₀ hN0]
    have : (2 * k : ℝ) ≤ m + 2 := by exact_mod_cast hk2
    nlinarith
  have hθk : ((m : ℝ) + 2) * θ = k * Real.pi := by rw [hθ]; field_simp
  have hsin : 0.82 ≤ Real.sin θ :=
    sin_one_ge.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ2 hθ1.le)
  have hsin0 : 0 < Real.sin θ := by linarith
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hθ2
  have hcos1 : Real.cos θ ≤ 53 / 96 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) hθ1.le).trans cos_one_le
  have hmain := le_neg_one_pow_mul_rossiB m k hsin0 hcos hθk
  refine lt_of_lt_of_le ?_ hmain
  set s := Real.pi * Real.cos θ / Real.sin θ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 2.12 := by
    rw [hs, div_le_iff₀ hsin0]
    nlinarith
  have hy : 1 / 9 ≤ Real.exp (-s) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos s) (exp_le_nine hs2)
  have hA : (10 / 9 : ℝ) ^ (m + 3) ≤ (1 + Real.exp (-s)) ^ (m + 3) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hE : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have hP : (0.261 : ℝ) ^ (m + 2) ≤ (Real.sin θ / Real.pi) ^ (m + 2) := by
    apply pow_le_pow_left₀ (by norm_num)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hR : 1.83 ≤ 2 - 1 / (((m : ℝ) + 2) * Real.sin θ ^ 2) := by
    have hNs : 6 ≤ ((m : ℝ) + 2) * Real.sin θ ^ 2 := by nlinarith
    have : 1 / (((m : ℝ) + 2) * Real.sin θ ^ 2) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) hNs
    linarith
  calc (1 : ℝ) < (10 / 9 : ℝ) ^ (m + 3) * (m + 1).factorial * 0.261 ^ (m + 2) * 1.83 :=
        regime_two_numeric m hm
    _ = (10 / 9 : ℝ) ^ (m + 3) * 1 * (m + 1).factorial * (0.261 ^ (m + 2) * 1.83) := by ring
    _ ≤ (1 + Real.exp (-s)) ^ (m + 3) * Real.exp s * ((m + 1).factorial : ℝ) *
        ((Real.sin θ / Real.pi) ^ (m + 2) * (2 - 1 / (((m : ℝ) + 2) * Real.sin θ ^ 2))) := by
      gcongr
private theorem rossiEntry_one_1_0 :
    rossiEntry 1 1 0 = 1 := by
  refine (rossiEntry_succ 1 0 0).trans ?_
  simp only [sum_range_zero, one_pow, map_one, one_mul, rossiInvDes_zero]
  ring

private theorem rossiEntry_one_1_1 :
    rossiEntry 1 1 1 = -X := by
  refine (rossiEntry_succ 1 0 1).trans ?_
  simp only [sum_range_succ, sum_range_zero, one_pow, map_one, one_mul, rossiEntry_zero,
    rossiInvDes_zero]
  ring

private theorem rossiInvDes_one_1 :
    rossiInvDes 1 1 = 1 - X := by
  simp only [rossiInvDes, sum_range_succ, sum_range_zero, rossiEntry_one_1_0, rossiEntry_one_1_1]
  ring

private theorem rossiEntry_one_2_0 :
    rossiEntry 1 2 0 = 1 - X := by
  refine (rossiEntry_succ 1 1 0).trans ?_
  simp only [rossiInvDes_one_1, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_2_1 :
    rossiEntry 1 2 1 = -2 * X := by
  refine (rossiEntry_succ 1 1 1).trans ?_
  simp only [rossiInvDes_one_1, rossiEntry_one_1_0, sum_range_succ, sum_range_zero, one_pow,
    map_one, one_mul]
  ring

private theorem rossiEntry_one_2_2 :
    rossiEntry 1 2 2 = -X + X ^ 2 := by
  refine (rossiEntry_succ 1 1 2).trans ?_
  simp only [rossiInvDes_one_1, rossiEntry_one_1_0, rossiEntry_one_1_1, sum_range_succ,
    sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiInvDes_one_2 :
    rossiInvDes 1 2 = 1 - 4 * X + X ^ 2 := by
  simp only [rossiInvDes, sum_range_succ, sum_range_zero, rossiEntry_one_2_0, rossiEntry_one_2_1,
    rossiEntry_one_2_2]
  ring

private theorem rossiEntry_one_3_0 :
    rossiEntry 1 3 0 = 1 - 4 * X + X ^ 2 := by
  refine (rossiEntry_succ 1 2 0).trans ?_
  simp only [rossiInvDes_one_2, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_3_1 :
    rossiEntry 1 3 1 = -4 * X + 2 * X ^ 2 := by
  refine (rossiEntry_succ 1 2 1).trans ?_
  simp only [rossiInvDes_one_2, rossiEntry_one_2_0, sum_range_succ, sum_range_zero, one_pow,
    map_one, one_mul]
  ring

private theorem rossiEntry_one_3_2 :
    rossiEntry 1 3 2 = -2 * X + 4 * X ^ 2 := by
  refine (rossiEntry_succ 1 2 2).trans ?_
  simp only [rossiInvDes_one_2, rossiEntry_one_2_0, rossiEntry_one_2_1, sum_range_succ,
    sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_3_3 :
    rossiEntry 1 3 3 = -X + 4 * X ^ 2 - X ^ 3 := by
  refine (rossiEntry_succ 1 2 3).trans ?_
  simp only [rossiInvDes_one_2, rossiEntry_one_2_0, rossiEntry_one_2_1, rossiEntry_one_2_2,
    sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiInvDes_one_3 :
    rossiInvDes 1 3 = 1 - 11 * X + 11 * X ^ 2 - X ^ 3 := by
  simp only [rossiInvDes, sum_range_succ, sum_range_zero, rossiEntry_one_3_0, rossiEntry_one_3_1,
    rossiEntry_one_3_2, rossiEntry_one_3_3]
  ring

private theorem rossiEntry_one_4_0 :
    rossiEntry 1 4 0 = 1 - 11 * X + 11 * X ^ 2 - X ^ 3 := by
  refine (rossiEntry_succ 1 3 0).trans ?_
  simp only [rossiInvDes_one_3, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_4_1 :
    rossiEntry 1 4 1 = -8 * X + 14 * X ^ 2 - 2 * X ^ 3 := by
  refine (rossiEntry_succ 1 3 1).trans ?_
  simp only [rossiInvDes_one_3, rossiEntry_one_3_0, sum_range_succ, sum_range_zero, one_pow,
    map_one, one_mul]
  ring

private theorem rossiEntry_one_4_2 :
    rossiEntry 1 4 2 = -4 * X + 16 * X ^ 2 - 4 * X ^ 3 := by
  refine (rossiEntry_succ 1 3 2).trans ?_
  simp only [rossiInvDes_one_3, rossiEntry_one_3_0, rossiEntry_one_3_1, sum_range_succ,
    sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_4_3 :
    rossiEntry 1 4 3 = -2 * X + 14 * X ^ 2 - 8 * X ^ 3 := by
  refine (rossiEntry_succ 1 3 3).trans ?_
  simp only [rossiInvDes_one_3, rossiEntry_one_3_0, rossiEntry_one_3_1, rossiEntry_one_3_2,
    sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_4_4 :
    rossiEntry 1 4 4 = -X + 11 * X ^ 2 - 11 * X ^ 3 + X ^ 4 := by
  refine (rossiEntry_succ 1 3 4).trans ?_
  simp only [rossiInvDes_one_3, rossiEntry_one_3_0, rossiEntry_one_3_1, rossiEntry_one_3_2,
    rossiEntry_one_3_3, sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiInvDes_one_4 :
    rossiInvDes 1 4 = 1 - 26 * X + 66 * X ^ 2 - 26 * X ^ 3 + X ^ 4 := by
  simp only [rossiInvDes, sum_range_succ, sum_range_zero, rossiEntry_one_4_0, rossiEntry_one_4_1,
    rossiEntry_one_4_2, rossiEntry_one_4_3, rossiEntry_one_4_4]
  ring

private theorem rossiEntry_one_5_0 :
    rossiEntry 1 5 0 = 1 - 26 * X + 66 * X ^ 2 - 26 * X ^ 3 + X ^ 4 := by
  refine (rossiEntry_succ 1 4 0).trans ?_
  simp only [rossiInvDes_one_4, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_5_1 :
    rossiEntry 1 5 1 = -16 * X + 66 * X ^ 2 - 36 * X ^ 3 + 2 * X ^ 4 := by
  refine (rossiEntry_succ 1 4 1).trans ?_
  simp only [rossiInvDes_one_4, rossiEntry_one_4_0, sum_range_succ, sum_range_zero, one_pow,
    map_one, one_mul]
  ring

private theorem rossiEntry_one_5_2 :
    rossiEntry 1 5 2 = -8 * X + 60 * X ^ 2 - 48 * X ^ 3 + 4 * X ^ 4 := by
  refine (rossiEntry_succ 1 4 2).trans ?_
  simp only [rossiInvDes_one_4, rossiEntry_one_4_0, rossiEntry_one_4_1, sum_range_succ,
    sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_5_3 :
    rossiEntry 1 5 3 = -4 * X + 48 * X ^ 2 - 60 * X ^ 3 + 8 * X ^ 4 := by
  refine (rossiEntry_succ 1 4 3).trans ?_
  simp only [rossiInvDes_one_4, rossiEntry_one_4_0, rossiEntry_one_4_1, rossiEntry_one_4_2,
    sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_5_4 :
    rossiEntry 1 5 4 = -2 * X + 36 * X ^ 2 - 66 * X ^ 3 + 16 * X ^ 4 := by
  refine (rossiEntry_succ 1 4 4).trans ?_
  simp only [rossiInvDes_one_4, rossiEntry_one_4_0, rossiEntry_one_4_1, rossiEntry_one_4_2,
    rossiEntry_one_4_3, sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_5_5 :
    rossiEntry 1 5 5 = -X + 26 * X ^ 2 - 66 * X ^ 3 + 26 * X ^ 4 - X ^ 5 := by
  refine (rossiEntry_succ 1 4 5).trans ?_
  simp only [rossiInvDes_one_4, rossiEntry_one_4_0, rossiEntry_one_4_1, rossiEntry_one_4_2,
    rossiEntry_one_4_3, rossiEntry_one_4_4, sum_range_succ, sum_range_zero, one_pow, map_one,
    one_mul]
  ring

private theorem rossiInvDes_one_5 :
    rossiInvDes 1 5 = 1 - 57 * X + 302 * X ^ 2 - 302 * X ^ 3 + 57 * X ^ 4 - X ^ 5 := by
  simp only [rossiInvDes, sum_range_succ, sum_range_zero, rossiEntry_one_5_0, rossiEntry_one_5_1,
    rossiEntry_one_5_2, rossiEntry_one_5_3, rossiEntry_one_5_4, rossiEntry_one_5_5]
  ring

private theorem rossiEntry_one_6_0 :
    rossiEntry 1 6 0 = 1 - 57 * X + 302 * X ^ 2 - 302 * X ^ 3 + 57 * X ^ 4 - X ^ 5 := by
  refine (rossiEntry_succ 1 5 0).trans ?_
  simp only [rossiInvDes_one_5, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_6_1 :
    rossiEntry 1 6 1 = -32 * X + 262 * X ^ 2 - 342 * X ^ 3 + 82 * X ^ 4 - 2 * X ^ 5 := by
  refine (rossiEntry_succ 1 5 1).trans ?_
  simp only [rossiInvDes_one_5, rossiEntry_one_5_0, sum_range_succ, sum_range_zero, one_pow,
    map_one, one_mul]
  ring

private theorem rossiEntry_one_6_2 :
    rossiEntry 1 6 2 = -16 * X + 212 * X ^ 2 - 372 * X ^ 3 + 116 * X ^ 4 - 4 * X ^ 5 := by
  refine (rossiEntry_succ 1 5 2).trans ?_
  simp only [rossiInvDes_one_5, rossiEntry_one_5_0, rossiEntry_one_5_1, sum_range_succ,
    sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_6_3 :
    rossiEntry 1 6 3 = -8 * X + 160 * X ^ 2 - 384 * X ^ 3 + 160 * X ^ 4 - 8 * X ^ 5 := by
  refine (rossiEntry_succ 1 5 3).trans ?_
  simp only [rossiInvDes_one_5, rossiEntry_one_5_0, rossiEntry_one_5_1, rossiEntry_one_5_2,
    sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_6_4 :
    rossiEntry 1 6 4 = -4 * X + 116 * X ^ 2 - 372 * X ^ 3 + 212 * X ^ 4 - 16 * X ^ 5 := by
  refine (rossiEntry_succ 1 5 4).trans ?_
  simp only [rossiInvDes_one_5, rossiEntry_one_5_0, rossiEntry_one_5_1, rossiEntry_one_5_2,
    rossiEntry_one_5_3, sum_range_succ, sum_range_zero, one_pow, map_one, one_mul]
  ring

private theorem rossiEntry_one_6_5 :
    rossiEntry 1 6 5 = -2 * X + 82 * X ^ 2 - 342 * X ^ 3 + 262 * X ^ 4 - 32 * X ^ 5 := by
  refine (rossiEntry_succ 1 5 5).trans ?_
  simp only [rossiInvDes_one_5, rossiEntry_one_5_0, rossiEntry_one_5_1, rossiEntry_one_5_2,
    rossiEntry_one_5_3, rossiEntry_one_5_4, sum_range_succ, sum_range_zero, one_pow, map_one,
    one_mul]
  ring

private theorem rossiEntry_one_6_6 :
    rossiEntry 1 6 6 = -X + 57 * X ^ 2 - 302 * X ^ 3 + 302 * X ^ 4 - 57 * X ^ 5 + X ^ 6 := by
  refine (rossiEntry_succ 1 5 6).trans ?_
  simp only [rossiInvDes_one_5, rossiEntry_one_5_0, rossiEntry_one_5_1, rossiEntry_one_5_2,
    rossiEntry_one_5_3, rossiEntry_one_5_4, rossiEntry_one_5_5, sum_range_succ, sum_range_zero,
    one_pow, map_one, one_mul]
  ring

private theorem rossiInvDes_one_6 :
    rossiInvDes 1 6 =
      1 - 120 * X + 1191 * X ^ 2 - 2416 * X ^ 3 + 1191 * X ^ 4 - 120 * X ^ 5 + X ^ 6 := by
  simp only [rossiInvDes, sum_range_succ, sum_range_zero, rossiEntry_one_6_0, rossiEntry_one_6_1,
    rossiEntry_one_6_2, rossiEntry_one_6_3, rossiEntry_one_6_4, rossiEntry_one_6_5,
    rossiEntry_one_6_6]
  ring

/-! ### Small cases -/

/-- `n = 3`: no sample points are needed. -/
private theorem rossiChi_one_three :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 3) ∧ (rossiChi 1 3).roots.Nodup :=
  rossiChi_isRealRootedIn_of_samples (m := 0) le_rfl Fin.elim0 (fun a => a.elim0)
    (fun i => i.elim0) fun i => i.elim0

/-- `n = 4`: explicit rational sample points. -/
private theorem rossiChi_one_four :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 4) ∧ (rossiChi 1 4).roots.Nodup := by
  refine rossiChi_isRealRootedIn_of_samples (m := 1) le_rfl (r := ![3])
    (Fin.strictMono_iff_lt_succ.2 fun i => i.elim0)
    (fun i => by fin_cases i; norm_num) fun i => ?_
  fin_cases i; norm_num [rossiInvDes_one_3]

/-- `n = 5`: explicit rational sample points. -/
private theorem rossiChi_one_five :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 5) ∧ (rossiChi 1 5).roots.Nodup := by
  refine rossiChi_isRealRootedIn_of_samples (m := 2) le_rfl (r := ![1, 6])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num)
    (fun i => by fin_cases i <;> norm_num) fun i => ?_
  fin_cases i <;> norm_num [rossiInvDes_one_4]

/-- `n = 6`: explicit rational sample points. -/
private theorem rossiChi_one_six :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 6) ∧ (rossiChi 1 6).roots.Nodup := by
  refine rossiChi_isRealRootedIn_of_samples (m := 3) le_rfl (r := ![(1 / 2 : ℝ), 2, 12])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) fun i => ?_
  fin_cases i <;> norm_num [rossiInvDes_one_5]

/-- `n = 7`: explicit rational sample points. -/
private theorem rossiChi_one_seven :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 7) ∧ (rossiChi 1 7).roots.Nodup := by
  refine rossiChi_isRealRootedIn_of_samples (m := 4) le_rfl (r := ![(1 / 4 : ℝ), 1, 4, 24])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) fun i => ?_
  fin_cases i <;> norm_num [rossiInvDes_one_6]

/-! ### The sample points for `n ≥ 8` -/

/-- The sample point `y_k` of the first half `2 ≤ k ≤ N / 2`, for `S_{m+1}` (so `n = m + 1` and
`N = m + 2`): `3 / 2 ^ n` for `k = 2`, `e^{-n/k}` in the first range `4 k ^ 2 ≤ n`, and
`e^{-π cot(k π / N)}` in the second range. -/
private def sampleBase (m k : ℕ) : ℝ :=
  if k = 2 then 3 / 2 ^ (m + 1)
  else if 4 * k ^ 2 ≤ m + 1 then Real.exp (-(((m + 1 : ℕ) : ℝ) / k))
  else Real.exp (-(Real.pi * Real.cos (k * Real.pi / (m + 2)) / Real.sin (k * Real.pi / (m + 2))))

/-- All sample points: `y_k` for `2 k ≤ N` and `y_k = 1 / y_{N-k}` above the middle. -/
private def sample (m k : ℕ) : ℝ :=
  if 2 * k ≤ m + 2 then sampleBase m k else (sampleBase m (m + 2 - k))⁻¹

private theorem sampleBase_pos (m k : ℕ) : 0 < sampleBase m k := by
  unfold sampleBase
  split_ifs <;> positivity

private theorem sample_pos (m k : ℕ) : 0 < sample m k := by
  unfold sample
  split_ifs
  · exact sampleBase_pos m k
  · exact inv_pos.2 (sampleBase_pos m _)

/-- The angle `k π / (m + 2)` lies in `(0, π / 2]` when `1 ≤ k` and `2 k ≤ m + 2`. -/
private theorem angle_mem {m k : ℕ} (hk : 1 ≤ k) (hk2 : 2 * k ≤ m + 2) :
    0 < k * Real.pi / (m + 2) ∧ k * Real.pi / (m + 2) ≤ Real.pi / 2 := by
  have hpi := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2' : (2 * k : ℝ) ≤ m + 2 := by exact_mod_cast hk2
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private theorem pi_cot_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ Real.pi / 2) :
    0 ≤ Real.pi * Real.cos x / Real.sin x := by
  have := Real.pi_pos
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  positivity

/-- `π cot x < π / x` on `(0, π / 2]`. -/
private theorem pi_cot_lt {x : ℝ} (h0 : 0 < x) (h1 : x ≤ Real.pi / 2) :
    Real.pi * Real.cos x / Real.sin x < Real.pi / x := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [div_lt_div_iff₀ hs h0]
  rcases h1.lt_or_eq with h1 | h1
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have ht := Real.lt_tan h0 h1
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    nlinarith
  · rw [h1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    nlinarith

/-- `π cot` is strictly decreasing on `(0, π / 2]`. -/
private theorem pi_cot_lt_pi_cot {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ Real.pi / 2) :
    Real.pi * Real.cos b / Real.sin b < Real.pi * Real.cos a / Real.sin a := by
  have hpi := Real.pi_pos
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsub : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hsub
  rw [div_lt_div_iff₀ hsb hsa]
  nlinarith

private theorem exp_third_lt : Real.exp (1 / 3) < 1.4 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h : Real.exp (1 / 3) ^ 3 < (1.4 : ℝ) ^ 3 := by rw [h3]; norm_num; linarith
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 h

private theorem three_mul_pow_lt : ∀ m : ℕ, 7 ≤ m → 3 * (1.4 : ℝ) ^ (m + 2) < 2 ^ (m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 3 * (1.4 : ℝ) ^ (m + 1 + 2) = 3 * 1.4 ^ (m + 2) * 1.4 := by ring
    have h2 : (2 : ℝ) ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := by ring
    rw [h1, h2]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1.4) (m + 2)]

/-- The `k = 2` point lies below `e^{-N/3}`. -/
private theorem three_div_lt_exp {m : ℕ} (hm : 7 ≤ m) :
    3 / 2 ^ (m + 1) < Real.exp (-(((m : ℝ) + 2) / 3)) := by
  have h1 := three_mul_pow_lt m hm
  have h2 : Real.exp (((m : ℝ) + 2) / 3) = Real.exp (1 / 3) ^ (m + 2) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h3 : Real.exp (1 / 3) ^ (m + 2) < (1.4 : ℝ) ^ (m + 2) :=
    pow_lt_pow_left₀ exp_third_lt (Real.exp_pos _).le (by lia)
  rw [Real.exp_neg, div_lt_iff₀ (by positivity), h2]
  have hpos : 0 < Real.exp (1 / 3) ^ (m + 2) := by positivity
  rw [mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hpos]
  nlinarith

private theorem sampleBase_le_one {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hk2 : 2 * k ≤ m + 2) :
    sampleBase m k ≤ 1 := by
  obtain ⟨h0, h1⟩ := angle_mem (by lia : 1 ≤ k) hk2
  unfold sampleBase
  split_ifs with h2 h4
  · rw [div_le_one (by positivity)]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by lia)
    linarith
  · exact Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / k := by positivity
      linarith)
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (pi_cot_nonneg h0 h1))

private theorem sampleBase_lt_one {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hk2 : 2 * k < m + 2) :
    sampleBase m k < 1 := by
  obtain ⟨h0, h1⟩ := angle_mem (by lia : 1 ≤ k) hk2.le
  unfold sampleBase
  split_ifs with h2 h4
  · rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by lia)
    linarith
  · exact Real.exp_lt_one_iff.2 (by
      have : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / k := by positivity
      linarith)
  · apply Real.exp_lt_one_iff.2
    have hpi := Real.pi_pos
    have hlt : k * Real.pi / (m + 2) < Real.pi / 2 := by
      have hk2' : (2 * k : ℝ) < m + 2 := by exact_mod_cast hk2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hs : 0 < Real.sin (k * Real.pi / (m + 2)) :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hc : 0 < Real.cos (k * Real.pi / (m + 2)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    have : 0 < Real.pi * Real.cos (k * Real.pi / (m + 2)) / Real.sin (k * Real.pi / (m + 2)) := by
      positivity
    linarith

/-- From the Eulerian series: if `0 < y < 1` and the alternating series has the sign `ε`, with
`1 < ε ∑ ...`, then `1 < ε B(y)`. -/
private theorem one_lt_of_series {m : ℕ} {y ε : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (h : 1 < ε * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (-y) ^ j) :
    1 < ε * ((1 + y) * (rossiInvDes 1 m).eval y) := by
  have hya : |y| < 1 := by rw [abs_of_pos hy0]; exact hy1
  rw [eval_rossiInvDes_one_eq_tsum hya m]
  have h1 : 1 ≤ (1 + y) ^ (m + 3) := one_le_pow₀ (by linarith)
  have heq : ε * ((1 + y) * ((1 + y) ^ (m + 2) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (-y) ^ j)) =
      (1 + y) ^ (m + 3) * (ε * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (-y) ^ j) := by ring
  rw [heq]
  nlinarith

/-- **The sign at the first-half sample points**: `(-1) ^ (k + 1) B(y_k) > 1` for `n ≥ 8`. -/
private theorem one_lt_sampleBase {m k : ℕ} (hm : 7 ≤ m) (hk : 2 ≤ k) (hk2 : 2 * k ≤ m + 2) :
    1 < (-1) ^ (k + 1) * ((1 + sampleBase m k) * (rossiInvDes 1 m).eval (sampleBase m k)) := by
  have hlt := sampleBase_lt_one (m := m) (k := k) (by lia) hk
  have hpos := sampleBase_pos m k
  unfold sampleBase at hlt hpos ⊢
  split_ifs at hlt hpos ⊢ with h2 h4
  · subst h2
    refine one_lt_of_series hpos (hlt (by lia)) ?_
    have := alt_series_lt_neg_one_two (n := m + 1) (by lia)
    norm_num
    linarith
  · have hk3 : 3 ≤ k := by lia
    have hsign : (-1 : ℝ) ^ (k + 1) = (-1) ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by lia, pow_add, neg_one_sq, mul_one]
    have hy1 : Real.exp (-(((m + 1 : ℕ) : ℝ) / k)) < 1 := Real.exp_lt_one_iff.2 (by
      have : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / k := by positivity
      linarith)
    rw [hsign]
    exact one_lt_of_series hpos hy1 (one_lt_alt_series_first_range hk3 h4)
  · have hN : m + 2 ≤ 4 * k ^ 2 := by lia
    by_cases hreg : (k : ℝ) * Real.pi ≤ m + 2
    · exact one_lt_rossiB_of_le_angle (by lia) hreg hN
    · exact one_lt_rossiB_of_angle_le hm (not_le.1 hreg) hk2

private theorem sampleBase_two (m : ℕ) : sampleBase m 2 = 3 / 2 ^ (m + 1) := by
  simp [sampleBase]

private theorem sampleBase_first {m k : ℕ} (hk : k ≠ 2) (h : 4 * k ^ 2 ≤ m + 1) :
    sampleBase m k = Real.exp (-(((m + 1 : ℕ) : ℝ) / k)) := by
  simp only [sampleBase, hk, h, ↓reduceIte]

private theorem sampleBase_second {m k : ℕ} (hk : k ≠ 2) (h : ¬4 * k ^ 2 ≤ m + 1) :
    sampleBase m k = Real.exp (-(Real.pi * Real.cos (k * Real.pi / (m + 2)) /
      Real.sin (k * Real.pi / (m + 2)))) := by
  simp only [sampleBase, hk, h, ↓reduceIte]

/-- Consecutive first-half sample points increase. -/
private theorem sampleBase_lt_succ {m k : ℕ} (hm : 7 ≤ m) (hk : 2 ≤ k)
    (hk2 : 2 * (k + 1) ≤ m + 2) : sampleBase m k < sampleBase m (k + 1) := by
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  obtain ⟨hb0, hb1⟩ := angle_mem (m := m) (k := k + 1) (by lia) hk2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
  have hk1 : k + 1 ≠ 2 := by lia
  have hcot := pi_cot_lt hb0 hb1
  have he : Real.pi / (((k + 1 : ℕ) : ℝ) * Real.pi / (m + 2)) = ((m : ℝ) + 2) / (k + 1) := by
    field_simp
    push_cast
    ring
  rw [he] at hcot
  by_cases h2 : k = 2
  · subst h2
    rw [sampleBase_two]
    refine (three_div_lt_exp hm).trans_le ?_
    by_cases h4' : 4 * (2 + 1) ^ 2 ≤ m + 1
    · rw [sampleBase_first hk1 h4']
      apply Real.exp_le_exp.2
      push_cast
      linarith
    · rw [sampleBase_second hk1 h4']
      apply Real.exp_le_exp.2
      norm_num at hcot ⊢
      linarith
  by_cases h4 : 4 * k ^ 2 ≤ m + 1
  · rw [sampleBase_first h2 h4]
    by_cases h4' : 4 * (k + 1) ^ 2 ≤ m + 1
    · -- both in the first range
      rw [sampleBase_first hk1 h4']
      apply Real.exp_lt_exp.2
      rw [neg_lt_neg_iff]
      exact div_lt_div_of_pos_left (by positivity) hk0 (by push_cast; linarith)
    · -- `k` in the first range, `k + 1` in the second
      rw [sampleBase_second hk1 h4']
      apply Real.exp_lt_exp.2
      rw [neg_lt_neg_iff]
      refine hcot.trans_le ?_
      rw [div_le_div_iff₀ (by positivity) hk0]
      have hkm : (k : ℝ) ≤ m + 1 := by
        have : k ≤ m + 1 := by nlinarith
        exact_mod_cast this
      push_cast
      nlinarith
  · have h4' : ¬4 * (k + 1) ^ 2 ≤ m + 1 := fun h => h4 (le_trans (by nlinarith) h)
    rw [sampleBase_second h2 h4, sampleBase_second hk1 h4']
    apply Real.exp_lt_exp.2
    rw [neg_lt_neg_iff]
    have ha : 0 < (k : ℝ) * Real.pi / (m + 2) := by positivity
    have hab : (k : ℝ) * Real.pi / (m + 2) < ((k + 1 : ℕ) : ℝ) * Real.pi / (m + 2) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      push_cast
      nlinarith
    exact pi_cot_lt_pi_cot ha hab hb1

/-- **Eulerian reflection of the sample signs**: from `y` to `1 / y` with `k + k' = N`. -/
private theorem one_lt_reflect {m k k' : ℕ} (hk : 1 ≤ k) (hkk : k + k' = m + 2) {y : ℝ}
    (hy0 : 0 < y)
    (hy1 : y ≤ 1) (h : 1 < (-1) ^ (k' + 1) * ((1 + y) * (rossiInvDes 1 m).eval y)) :
    1 < (-1) ^ (k + 1) * ((1 + y⁻¹) * (rossiInvDes 1 m).eval y⁻¹) := by
  have hS := eval_rossiInvDes_one_inv m (inv_ne_zero hy0.ne')
  rw [inv_inv] at hS
  have hpar : (-1 : ℝ) ^ (k + 1) * (-1) ^ m = (-1) ^ (k' + 1) := by
    rw [← pow_add, show k + 1 + m = (k' + 1) + 2 * (m + 1 - k') by lia, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  have hyp : 1 ≤ (y⁻¹) ^ (m + 1) := one_le_pow₀ (one_le_inv₀ hy0 |>.2 hy1)
  have heq : (-1) ^ (k + 1) * ((1 + y⁻¹) * ((-y⁻¹) ^ m * (rossiInvDes 1 m).eval y)) =
      (y⁻¹) ^ (m + 1) * (((-1) ^ (k + 1) * (-1) ^ m) * ((1 + y) * (rossiInvDes 1 m).eval y)) := by
    rw [neg_pow]
    linear_combination (-((-1) ^ (k + 1) * (-1) ^ m * (y⁻¹) ^ m * (rossiInvDes 1 m).eval y)) *
      inv_mul_cancel₀ hy0.ne'
  rw [hS, heq, hpar]
  nlinarith

private theorem one_lt_sample {m k : ℕ} (hm : 7 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m) :
    1 < (-1) ^ (k + 1) * ((1 + sample m k) * (rossiInvDes 1 m).eval (sample m k)) := by
  unfold sample
  split_ifs with h
  · exact one_lt_sampleBase hm (by lia) h
  · exact one_lt_reflect (k' := m + 2 - k) (by lia) (by lia) (sampleBase_pos m _)
      (sampleBase_le_one (by lia) (by lia) (by lia)) (one_lt_sampleBase hm (by lia) (by lia))

private theorem sample_lt_succ {m k : ℕ} (hm : 7 ≤ m) (hk : 3 ≤ k) (hkm : k + 1 ≤ m) :
    sample m k < sample m (k + 1) := by
  unfold sample
  split_ifs with h1 h2 h2
  · exact sampleBase_lt_succ hm (by lia) h2
  · rw [show m + 2 - (k + 1) = m + 1 - k by lia]
    have hlt := sampleBase_lt_one (m := m) (k := m + 1 - k) (by lia) (by lia) (by lia)
    have hpos := sampleBase_pos m (m + 1 - k)
    exact (sampleBase_le_one (by lia) (by lia) h1).trans_lt (one_lt_inv₀ hpos |>.2 hlt)
  · lia
  · rw [show m + 2 - (k + 1) = m + 1 - k by lia, show m + 2 - k = (m + 1 - k) + 1 by lia]
    exact (inv_lt_inv₀ (sampleBase_pos m _) (sampleBase_pos m _)).2
      (sampleBase_lt_succ hm (by lia) (by lia))

/-- The case `n ≥ 8` of Conjecture 6.16. -/
private theorem rossiChi_one_of_eight {M : ℕ} (hM : 5 ≤ M) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 (M + 3)) ∧ (rossiChi 1 (M + 3)).roots.Nodup := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by lia⟩
  refine rossiChi_isRealRootedIn_of_samples le_rfl (fun i => sample (M' + 3) (i + 3)) ?_
    (fun i => sample_pos _ _) fun i => ?_
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    simp only [Fin.val_castSucc, Fin.val_succ]
    exact sample_lt_succ (by lia) (by lia) (by lia)
  · have h := one_lt_sample (m := M' + 3) (k := i + 3) (by lia) (by lia) (by lia)
    have hsign : (-1 : ℝ) ^ ((i : ℕ) + 3 + 1) = (-1) ^ (i : ℕ) := by
      rw [show (i : ℕ) + 3 + 1 = (i : ℕ) + 2 * 2 by ring, pow_add, pow_mul, neg_one_sq, one_pow,
        mul_one]
    rw [hsign] at h
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with hs | hs <;> rw [hs] at h ⊢ <;> linarith

/-- **Rossi's Conjecture 6.16.**  For `n ≥ 3` the characteristic polynomial
`χ_n(1;t) = t ^ n - ∑_σ (t - 1) ^ des σ t ^ (n - 1 - des σ)` of the face lattice of the
permutohedron has `n` distinct positive real roots. -/
theorem rossiChi_one_roots_nodup {n : ℕ} (hn : 3 ≤ n) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi 1 n) ∧ (rossiChi 1 n).roots.Nodup := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 3 := ⟨n - 3, by lia⟩
  rcases (by lia : M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ 5 ≤ M) with
    h | h | h | h | h | h
  · subst h; exact rossiChi_one_three
  · subst h; exact rossiChi_one_four
  · subst h; exact rossiChi_one_five
  · subst h; exact rossiChi_one_six
  · subst h; exact rossiChi_one_seven
  · exact rossiChi_one_of_eight h

end RealRooted
