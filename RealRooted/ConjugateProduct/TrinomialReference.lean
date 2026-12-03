/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import Mathlib.Algebra.Polynomial.UnitTrinomial
import TauCeti.Analysis.Polynomial.Irreducible
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonreal dominant roots of the reference trinomial

The reference polynomial in the Polytool trinomial certificate is exactly
`q(s) = s^d - (-1)^(d*m) s^m + 1`; we use Mathlib's existing `trinomial` API.
Every real root is in the open unit disk, while the product of all complex
root moduli is one. Hence a dominant root is nonreal, and its conjugate is
another distinct dominant root. Source:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372069995.
-/

public section

open scoped ComplexConjugate

namespace Polynomial

/-- Every real root of the reference trinomial has modulus strictly below one. -/
theorem trinomial_reference_abs_lt_one {d m : ℕ} (hmd : m < d)
    {x : ℝ} (hx : (trinomial 0 m d 1 (-(-1 : ℝ) ^ (d * m)) 1).IsRoot x) :
    |x| < 1 := by
  have he : x ^ d - (-1 : ℝ) ^ (d * m) * x ^ m + 1 = 0 := by
    simpa only [IsRoot, trinomial_def, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, pow_zero, mul_one, one_mul, neg_mul, sub_eq_add_neg, add_comm,
      add_left_comm, add_assoc] using hx
  by_contra! habs
  by_cases hx0 : 0 ≤ x
  · have hx1 : 1 ≤ x := by simpa only [abs_of_nonneg hx0] using habs
    have hpow : x ^ m ≤ x ^ d := pow_le_pow_right₀ hx1 hmd.le
    have hpos : 0 ≤ x ^ m := pow_nonneg hx0 _
    rcases neg_one_pow_eq_or ℝ (d * m) with hs | hs
    · rw [hs, one_mul] at he
      linarith
    · rw [hs, neg_one_mul] at he
      have := pow_nonneg hx0 d
      linarith
  · have hx1 : 1 ≤ -x := by simpa only [abs_of_neg (lt_of_not_ge hx0)] using habs
    have hp : 1 ≤ (-x) ^ d := one_le_pow₀ hx1
    have hq : 1 ≤ (-x) ^ m := one_le_pow₀ hx1
    have hd : x ^ d = (-1 : ℝ) ^ d * (-x) ^ d := by rw [← mul_pow]; congr 1; ring
    have hmul : (-1 : ℝ) ^ (d * m) * x ^ m =
        ((-1 : ℝ) ^ d * -1) ^ m * (-x) ^ m := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [hd, hmul] at he
    rcases neg_one_pow_eq_or ℝ d with hs | hs
    · rw [hs, one_mul, one_mul] at he
      have hpow : (-x) ^ m ≤ (-x) ^ d := pow_le_pow_right₀ hx1 hmd.le
      rcases neg_one_pow_eq_or ℝ m with ht | ht
      · rw [ht, one_mul] at he
        linarith
      · rw [ht, neg_one_mul] at he
        linarith
    · rw [hs, neg_one_mul, neg_one_mul, neg_neg, one_pow, one_mul] at he
      linarith

/-- The product of all root moduli of the reference trinomial is exactly one. -/
theorem trinomial_reference_prod_norm_roots {d m : ℕ} (hm : 0 < m) (hmd : m < d) :
    ((trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1).roots.map (‖·‖)).prod = 1 := by
  let q := trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1
  have he := (IsAlgClosed.splits q).coeff_zero_eq_prod_roots_of_monic
    (trinomial_monic hm hmd)
  have hc : q.coeff 0 = 1 := trinomial_trailing_coeff' hm hmd
  have hn := congrArg norm he
  simpa only [hc, norm_one, norm_mul, norm_pow, norm_neg, one_pow, one_mul,
    Multiset.norm_prod] using hn.symm

/-- The reference trinomial has a nonreal root attaining the maximum root modulus. -/
theorem trinomial_reference_exists_nonreal_dominant {d m : ℕ}
    (hm : 0 < m) (hmd : m < d) :
    ∃ z ∈ (trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1).roots,
      z.im ≠ 0 ∧ ‖z‖ = (trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1).rootRadius := by
  let q : ℤ[X] := trinomial 0 m d 1 (-(-1 : ℤ) ^ (d * m)) 1
  have hqm : q.Monic := trinomial_monic hm hmd
  have hqd : 0 < q.natDegree := by rw [trinomial_natDegree hm hmd one_ne_zero]; lia
  have hqc : q.coeff 0 ≠ 0 := by rw [trinomial_trailing_coeff' hm hmd]; exact one_ne_zero
  obtain ⟨w, hw, hw1⟩ := hqm.exists_mem_roots_one_le_norm hqd hqc
  have heq : q.map (Int.castRingHom ℂ) =
      trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1 := by
    simp [q, trinomial_def]
  rw [heq] at hw
  obtain ⟨z, hz, hzn⟩ := exists_norm_eq_rootRadius
    (show (trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1).natDegree ≠ 0 by
      rw [trinomial_natDegree hm hmd one_ne_zero]; lia)
  refine ⟨z, hz, ?_, hzn⟩
  intro hi
  have hzreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hi.symm)
  have hr : (trinomial 0 m d 1 (-(-1 : ℝ) ^ (d * m)) 1).IsRoot z.re := by
    have hh := isRoot_of_mem_roots hz
    rw [← hzreal] at hh
    simp only [IsRoot, trinomial_def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hh ⊢
    exact_mod_cast hh
  have hlt := trinomial_reference_abs_lt_one hmd hr
  have hnorm : ‖z‖ < 1 := by
    rw [← hzreal, Complex.norm_real, Real.norm_eq_abs]
    exact hlt
  have := norm_le_rootRadius hw
  linarith

end Polynomial
