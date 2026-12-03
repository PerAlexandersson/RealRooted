module

public import RealRooted.FiniteFreeAdditive
import RealRooted.FiniteFreeAdditive.RootWindow
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The MSS differential operator as finite-free convolution

The specialization `r = X ^ n - n * α * X ^ (n - 1)` in Leake--Ryder,
*On the Further Structure of the Finite Free Convolutions*,
arXiv:1811.06382v1, Section 1.2, gives the operator `I - α D`.
This module proves the identity uniformly for all positive ambient degrees
and all inputs in the degree box. It does not assert the MSS root inequality.
-/

public section

open Polynomial

namespace RealRooted

/-- Convolution with `X ^ n - n * α * X ^ (n - 1)` is exactly `I - α D`.
The input may have deficient degree, and `α` can be any real number. -/
theorem finiteFreeAdditiveConvolution_X_pow_sub
    {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n) (α : ℝ) :
    finiteFreeAdditiveConvolution n p (X ^ n - C ((n : ℝ) * α) * X ^ (n - 1)) =
      p - C α * p.derivative := by
  let r : ℝ[X] := X ^ n - C ((n : ℝ) * α) * X ^ (n - 1)
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      r.coeff (n - k) =
        (if k = 0 then 1 else 0) - (n : ℝ) * α * (if k = 1 then 1 else 0) := by
    have hzero : (n - k = n) ↔ k = 0 := by lia
    have hone : (n - k = n - 1) ↔ k = 1 := by lia
    simp only [r, coeff_sub, coeff_C_mul, coeff_X_pow, hzero, hone]
  rw [finiteFreeAdditiveConvolution_comm,
    finiteFreeAdditiveConvolution_eq_sum_iterate_derivative n r hp]
  rw [Finset.sum_eq_add_of_mem 0 1 (by simp) (by simp only [Finset.mem_range]; lia)
    (by decide) (fun k hk hkn => ?_)]
  · rw [hcoeff 0 (by lia), hcoeff 1 (by lia)]
    simp only [↓reduceIte, Nat.sub_zero, div_self (by positivity : (n.factorial : ℝ) ≠ 0),
      Function.iterate_zero_apply, Function.iterate_one, one_mul, mul_zero, sub_zero,
      zero_sub, mul_one, Nat.zero_ne_one, Nat.one_ne_zero, C_1]
    have hfactorial : ((n - 1).factorial : ℝ) * n = n.factorial := by
      have hnat := Nat.factorial_succ (n - 1)
      rw [Nat.sub_add_cancel (by lia : 1 ≤ n)] at hnat
      exact_mod_cast (hnat.trans (Nat.mul_comm _ _)).symm
    have hscale : ((n - 1).factorial : ℝ) / n.factorial * (n : ℝ) * α = α := by
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      rw [hfactorial]
    have hneg : ((n - 1).factorial : ℝ) / n.factorial * (-((n : ℝ) * α)) = -α := by
      rw [mul_neg, ← mul_assoc, hscale]
    rw [hneg, map_neg]
    ring
  · rw [hcoeff k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)]
    simp only [hkn.1, hkn.2, ↓reduceIte, mul_zero, sub_zero, C_0, zero_mul]

end RealRooted
