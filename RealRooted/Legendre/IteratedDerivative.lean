/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.Legendre.Unshifted
public import RealRooted.RootLocation.Basic
public import RealRooted.SimpleRoots
import RealRooted.Legendre.Roots
import RealRooted.RootLocation.Derivative
import RealRooted.CriticalValueContinuation
import Mathlib.Tactic

/-!
# Iterated derivatives of the Legendre polynomials

Write `Pₙ = legendreReal n` and `Pₙ⁽ᵏ⁾ = derivative^[k] Pₙ`.  Differentiating the classical
Legendre identities `k` times gives, for all `k, m`,

* `P_{m+2}^{(k+1)} - P_m^{(k+1)} = (2m + 3) P_{m+1}^{(k)}`,
* `x P_{m+1}^{(k+1)} - P_m^{(k+1)} = (m + 1 - k) P_{m+1}^{(k)}`,
* `P_{m+1}^{(k+1)} - x P_m^{(k+1)} = (m + 1 + k) P_m^{(k)}`,
* `(1 - x²) P_m^{(k+2)} - 2(k + 1) x P_m^{(k+1)} + (m - k)(m + k + 1) P_m^{(k)} = 0`,
* `(m + 2 - k) P_{m+2}^{(k)} = (2m + 3) x P_{m+1}^{(k)} - (m + 1 + k) P_m^{(k)}`.

The last two say that `P_{n+k}^{(k)}` is a multiple of the Gegenbauer polynomial
`C_n^{(k+1/2)}`.  We also record that `P_n^{(k)}` (`k ≤ n`) has degree `n - k`, positive leading
coefficient, positive value at `1`, and only simple roots, all in `(-1, 1)`.

The identities are those of Section 2 of Khaled Abdelli's preprints on the one-point deformed
monotone Hurwitz numbers; this file ports the corresponding part of his MIT-licensed
formalization, 1khvled/symcat-open-problems @ 4c14afa (files `MonotoneHurwitzG2.lean` and
`MonotoneHurwitzGeneral.lean`).  Changes: the Legendre polynomials are RealRooted's
`legendreReal` instead of a second definition by Bonnet's recurrence, iterated derivatives are
Mathlib's `derivative^[k]`, the base identities are derived from the lowering and raising
identities of `RealRooted.Legendre.Unshifted`, and root location comes from the shifted
Legendre polynomials instead of an explicit root-witness construction.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

local notation "P" => legendreReal

/-- Push `C` through the ring operations and casts, then close the goal by `ring1`. -/
local macro "ring_C" : tactic =>
  `(tactic| ((try simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, map_ofNat,
    map_one, map_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero]); ring1))

private theorem iterate_derivative_succ (k : ℕ) (p : ℝ[X]) :
    derivative^[k + 1] p = derivative (derivative^[k] p) :=
  Function.iterate_succ_apply' _ _ _

private theorem one_sub_X_sq_ne_zero : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
  intro h
  simpa using congrArg (eval 0) h

/-! ### First-order identities -/

/-- `P_{m+1}' - x P_m' = (m + 1) P_m`. -/
theorem derivative_legendreReal_succ_sub_X_mul (m : ℕ) :
    (P (m + 1)).derivative - X * (P m).derivative = C ((m : ℝ) + 1) * P m := by
  refine mul_left_cancel₀ one_sub_X_sq_ne_zero ?_
  linear_combination one_sub_X_sq_mul_derivative_legendreReal_succ m -
    X * one_sub_X_sq_mul_derivative_legendreReal m

/-- `x P_{m+1}' - P_m' = (m + 1) P_{m+1}`. -/
theorem X_mul_derivative_legendreReal_succ_sub (m : ℕ) :
    X * (P (m + 1)).derivative - (P m).derivative = C ((m : ℝ) + 1) * P (m + 1) := by
  refine mul_left_cancel₀ one_sub_X_sq_ne_zero ?_
  linear_combination X * one_sub_X_sq_mul_derivative_legendreReal_succ m -
    one_sub_X_sq_mul_derivative_legendreReal m

/-- `P_{m+2}' - P_m' = (2m + 3) P_{m+1}`. -/
theorem derivative_legendreReal_add_two_sub (m : ℕ) :
    (P (m + 2)).derivative - (P m).derivative = C (2 * (m : ℝ) + 3) * P (m + 1) := by
  refine mul_left_cancel₀ one_sub_X_sq_ne_zero ?_
  linear_combination (norm := ring_C) one_sub_X_sq_mul_derivative_legendreReal_succ (m + 1) -
    one_sub_X_sq_mul_derivative_legendreReal m - X * legendreReal_succ_succ m

/-! ### Iterated identities -/

/-- `P_{m+2}^{(k+1)} - P_m^{(k+1)} = (2m + 3) P_{m+1}^{(k)}`. -/
theorem iterate_derivative_legendreReal_add_two_sub (k m : ℕ) :
    derivative^[k + 1] (P (m + 2)) - derivative^[k + 1] (P m) =
      C (2 * (m : ℝ) + 3) * derivative^[k] (P (m + 1)) := by
  induction k with
  | zero => simpa using derivative_legendreReal_add_two_sub m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_C_mul, ← iterate_derivative_succ] at hd
    exact hd

/-- `x P_{m+1}^{(k+1)} - P_m^{(k+1)} = (m + 1 - k) P_{m+1}^{(k)}`. -/
theorem X_mul_iterate_derivative_legendreReal_succ_sub (k m : ℕ) :
    X * derivative^[k + 1] (P (m + 1)) - derivative^[k + 1] (P m) =
      C ((m : ℝ) + 1 - k) * derivative^[k] (P (m + 1)) := by
  induction k with
  | zero => simpa using X_mul_derivative_legendreReal_succ_sub m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, zero_mul, zero_add,
      one_mul, ← iterate_derivative_succ] at hd
    linear_combination (norm := ring_C) hd

/-- `P_{m+1}^{(k+1)} - x P_m^{(k+1)} = (m + 1 + k) P_m^{(k)}`. -/
theorem iterate_derivative_legendreReal_succ_sub_X_mul (k m : ℕ) :
    derivative^[k + 1] (P (m + 1)) - X * derivative^[k + 1] (P m) =
      C ((m : ℝ) + 1 + k) * derivative^[k] (P m) := by
  induction k with
  | zero => simpa using derivative_legendreReal_succ_sub_X_mul m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, zero_mul, zero_add,
      one_mul, ← iterate_derivative_succ] at hd
    linear_combination (norm := ring_C) hd

/-- The differential equation of `P_m^{(k)}`:
`(1 - x²) P_m^{(k+2)} - 2(k + 1) x P_m^{(k+1)} + (m - k)(m + k + 1) P_m^{(k)} = 0`. -/
theorem iterate_derivative_legendreReal_differential_equation (k m : ℕ) :
    (1 - X ^ 2) * derivative^[k + 2] (P m) - C (2 * ((k : ℝ) + 1)) * X * derivative^[k + 1] (P m) +
      C (((m : ℝ) - k) * ((m : ℝ) + k + 1)) * derivative^[k] (P m) = 0 := by
  induction k with
  | zero =>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    linear_combination (norm := ring_C) legendreReal_differential_equation m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_one, derivative_C, derivative_zero, zero_mul, zero_add, mul_one, zero_sub,
      Nat.reduceSub, pow_one, ← iterate_derivative_succ] at hd
    linear_combination (norm := ring_C) hd

/-- Bonnet's recurrence for `P^{(k)}`:
`(m + 2 - k) P_{m+2}^{(k)} = (2m + 3) x P_{m+1}^{(k)} - (m + 1 + k) P_m^{(k)}`. -/
theorem iterate_derivative_legendreReal_add_two (k m : ℕ) :
    C ((m : ℝ) + 2 - k) * derivative^[k] (P (m + 2)) =
      C (2 * (m : ℝ) + 3) * X * derivative^[k] (P (m + 1)) -
        C ((m : ℝ) + 1 + k) * derivative^[k] (P m) := by
  induction k with
  | zero => simpa using legendreReal_succ_succ m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
      mul_one, ← iterate_derivative_succ] at hd
    linear_combination (norm := ring_C) hd - iterate_derivative_legendreReal_add_two_sub k m

/-! ### Degree, leading coefficient and the top derivatives -/

/-- `P_n^{(k)}` has degree `n - k`. -/
theorem natDegree_iterate_derivative_legendreReal (k n : ℕ) :
    (derivative^[k] (P n)).natDegree = n - k := by
  refine le_antisymm ((natDegree_iterate_derivative _ _).trans (by simp)) ?_
  rcases le_or_gt k n with h | h
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
    refine mul_ne_zero (by exact_mod_cast (Nat.descFactorial_pos.2 h).ne') ?_
    have := (legendreReal_hasPosLeadingCoeff n).ne'
    rwa [leadingCoeff, legendreReal_natDegree] at this
  · simp [Nat.sub_eq_zero_of_le h.le]

/-- `P_n^{(k)}` has positive leading coefficient for `k ≤ n`. -/
theorem hasPosLeadingCoeff_iterate_derivative_legendreReal {k n : ℕ} (h : k ≤ n) :
    HasPosLeadingCoeff (derivative^[k] (P n)) := by
  rw [HasPosLeadingCoeff, leadingCoeff, natDegree_iterate_derivative_legendreReal,
    coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
  refine mul_pos (by exact_mod_cast Nat.descFactorial_pos.2 h) ?_
  have := legendreReal_hasPosLeadingCoeff n
  rwa [HasPosLeadingCoeff, leadingCoeff, legendreReal_natDegree] at this

/-- `P_n^{(k)} = 0` for `n < k`. -/
theorem iterate_derivative_legendreReal_eq_zero {k n : ℕ} (h : n < k) :
    derivative^[k] (P n) = 0 :=
  iterate_derivative_eq_zero (by rw [legendreReal_natDegree]; exact h)

/-- The odd double factorial `1 · 3 ⋯ (2k - 1)`, the constant `P_k^{(k)}`. -/
private def oddProduct (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)

/-- `P_k^{(k)} = 1 · 3 ⋯ (2k - 1)` and `P_{k+1}^{(k)} = 1 · 3 ⋯ (2k + 1) · x`. -/
private theorem iterate_derivative_legendreReal_top (k : ℕ) :
    derivative^[k] (P k) = C (oddProduct k) ∧
      derivative^[k] (P (k + 1)) = C (oddProduct (k + 1)) * X := by
  induction k with
  | zero => simp [oddProduct]
  | succ k ih =>
    have h0 : derivative^[k + 1] (P k) = 0 := iterate_derivative_legendreReal_eq_zero (by lia)
    have h1 := iterate_derivative_legendreReal_succ_sub_X_mul k k
    have h2 := iterate_derivative_legendreReal_succ_sub_X_mul k (k + 1)
    rw [h0, mul_zero, sub_zero, ih.1, ← C_mul] at h1
    have hP : oddProduct (k + 1) = ((k : ℝ) + 1 + k) * oddProduct k := by
      rw [oddProduct, Finset.prod_range_succ, ← oddProduct]
      ring
    have hP2 : oddProduct (k + 2) = (2 * ((k : ℝ) + 1) + 1) * oddProduct (k + 1) := by
      rw [oddProduct, Finset.prod_range_succ, ← oddProduct]
      push_cast
      ring
    refine ⟨by rw [h1, hP], ?_⟩
    rw [h1, ih.2, ← hP] at h2
    rw [show k + 1 + 1 = k + 2 by lia, hP2]
    linear_combination (norm := ring_C) h2

/-- `P_k^{(k)}` is the constant `1 · 3 ⋯ (2k - 1)`. -/
theorem iterate_derivative_legendreReal_self (k : ℕ) :
    derivative^[k] (P k) = C (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) :=
  (iterate_derivative_legendreReal_top k).1

/-- `P_{k+1}^{(k)}` is `1 · 3 ⋯ (2k + 1)` times `x`. -/
theorem iterate_derivative_legendreReal_succ_self (k : ℕ) :
    derivative^[k] (P (k + 1)) = C (∏ i ∈ Finset.range (k + 1), (2 * (i : ℝ) + 1)) * X :=
  (iterate_derivative_legendreReal_top k).2

/-! ### Values at the endpoints -/

/-- The derivatives of `P_n` of order at most `n` are positive at `1`. -/
theorem iterate_derivative_legendreReal_eval_one_pos {k n : ℕ} (h : k ≤ n) :
    0 < (derivative^[k] (P n)).eval 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hode := congrArg (eval 1) (iterate_derivative_legendreReal_differential_equation k n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C,
      eval_zero, one_pow, sub_self, zero_mul, mul_one] at hode
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hpos : 0 < ((n : ℝ) - k) * ((n : ℝ) + k + 1) * (derivative^[k] (P n)).eval 1 :=
      mul_pos (mul_pos (by linarith) (by positivity)) (ih (by lia))
    refine pos_of_mul_pos_right (a := 2 * ((k : ℝ) + 1)) ?_ (by positivity)
    linear_combination hpos + hode

/-- The derivatives of `P_n` of order at most `n` do not vanish at `-1`. -/
theorem iterate_derivative_legendreReal_eval_neg_one_ne_zero {k n : ℕ} (h : k ≤ n) :
    (derivative^[k] (P n)).eval (-1) ≠ 0 := by
  induction k with
  | zero => simp [legendreReal_eval_neg]
  | succ k ih =>
    have hode := congrArg (eval (-1)) (iterate_derivative_legendreReal_differential_equation k n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C,
      eval_zero] at hode
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    intro h0
    rw [h0] at hode
    refine ih (by lia) ?_
    have hc : ((n : ℝ) - k) * ((n : ℝ) + k + 1) ≠ 0 := by
      refine mul_ne_zero ?_ ?_ <;> linarith
    refine (mul_eq_zero.1 ?_).resolve_left hc
    linear_combination hode

/-! ### Roots -/

/-- The Legendre polynomial `P_n` is real-rooted with all roots in `(-1, 1)`. -/
theorem legendreReal_isRealRootedIn (n : ℕ) : IsRealRootedIn (Set.Ioo (-1) 1) (P n) := by
  have hS : IsRealRootedIn (Set.Ioo 0 1) (shiftedLegendreReal n) :=
    ⟨shiftedLegendreReal_ne_zero n, shiftedLegendreReal_splits n,
      fun r hr => shiftedLegendreReal_isRoot_mem_Ioo n (isRoot_of_mem_roots hr)⟩
  refine (hS.comp_C_mul_X_add_C 2⁻¹ (by norm_num : (-2⁻¹ : ℝ) ≠ 0)).mono ?_
  rintro x ⟨h0, h1⟩
  constructor <;> linarith

/-- The Legendre polynomial `P_n` has only simple roots. -/
theorem legendreReal_hasSimpleRoots (n : ℕ) : HasSimpleRoots (P n) :=
  (shiftedLegendreReal_hasSimpleRoots n).comp_C_mul_X_add_C (by norm_num)

/-- For `k ≤ n`, `P_n^{(k)}` is real-rooted with all roots in `(-1, 1)`. -/
theorem iterate_derivative_legendreReal_isRealRootedIn {k n : ℕ} (h : k ≤ n) :
    IsRealRootedIn (Set.Ioo (-1) 1) (derivative^[k] (P n)) := by
  have hI := ((legendreReal_isRealRootedIn n).mono Set.Ioo_subset_Icc_self).iterate_derivative_Icc
    (r := k) (by rw [legendreReal_natDegree]; exact h)
  refine ⟨hI.ne_zero, hI.splits, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hI.mem_of_mem_roots hr
  have hroot := isRoot_of_mem_roots hr
  refine ⟨lt_of_le_of_ne h1 fun he => ?_, lt_of_le_of_ne h2 fun he => ?_⟩
  · exact iterate_derivative_legendreReal_eval_neg_one_ne_zero h (he ▸ hroot)
  · exact (iterate_derivative_legendreReal_eval_one_pos h).ne' (he ▸ hroot)

/-- For `k ≤ n`, `P_n^{(k)}` has only simple roots. -/
theorem iterate_derivative_legendreReal_hasSimpleRoots {k n : ℕ} (h : k ≤ n) :
    HasSimpleRoots (derivative^[k] (P n)) := by
  induction k with
  | zero => simpa using legendreReal_hasSimpleRoots n
  | succ k ih =>
    rw [iterate_derivative_succ]
    exact (ih (by lia)).derivative_of_splits
      (iterate_derivative_legendreReal_isRealRootedIn (by lia)).splits
      (by rw [natDegree_iterate_derivative_legendreReal]; lia)

end RealRooted
