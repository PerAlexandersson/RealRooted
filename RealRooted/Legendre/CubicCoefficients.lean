/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.CubicBinomial
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
public import RealRooted.Legendre.CubicSections
public import RealRooted.Legendre.CubicFourier
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Coefficient extraction for transformed binomial sections

The quadratic coefficient model connects the binomial sections to the
Laplace kernel in Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.LegendrePerturbation

private theorem coeff_linear_pow {R : Type*} [CommRing R] (a b : R) (m k : ℕ) :
    ((C a + C b * X) ^ m).coeff k = a ^ (m - k) * (m.choose k : R) * b ^ k := by
  rw [show (C a + C b * X : R[X]) = (X + C a).comp (C b * X) by simp [add_comm],
    ← pow_comp, comp_C_mul_X_coeff, coeff_X_add_C_pow]

/-- The transformed binomial section is a coefficient of a quadratic power. -/
theorem mobiusTransform_binomialSection_eval (m j : ℕ) (u : ℝ) :
    (mobiusTransform (m + j) (-1) 0 (-1) 1 (binomialSection (m + j) j)).eval u =
      (1 - u) ^ j *
        (((C (1 - u) + C (-u) * X) * (1 + X)) ^ m).coeff (m + j) := by
  rw [mobiusTransform_eq_sum _ _ _ _ _ (natDegree_binomialSection_le _ _), eval_finsetSum,
    mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ m + j := by have := mem_range.mp hk; lia
  rw [coeff_binomialSection _ _ _ hkn, Nat.add_sub_cancel, coeff_linear_pow,
    show (1 + X : ℝ[X]) ^ m = (X + C 1) ^ m by simp [add_comm], coeff_X_add_C_pow]
  simp only [one_pow, one_mul, eval_mul, eval_C, eval_pow, eval_add,
    eval_X, neg_one_mul, add_zero,
    show -u + 1 = 1 - u by ring]
  by_cases hkm : k ≤ m
  · have he : j + (m - k) = m + j - k := by lia
    rw [show (1 - u) ^ (m + j - k) = (1 - u) ^ j * (1 - u) ^ (m - k) by
      rw [← pow_add, he]]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by lia : m < k)]
    simp

private theorem laplaceKernel_eq_comp {u : ℝ} (hu : u ≠ 1) {z : ℂ}
    (hz : z ≠ 0) (hzz : z ^ 2 = -(u : ℂ) * (1 - u)) :
    C z * (X ^ 2 + 1) + C (1 - 2 * (u : ℂ)) * X =
      C (z / (1 - (u : ℂ))) *
        (((C (1 - (u : ℂ)) + C (-(u : ℂ)) * X) * (1 + X)).comp
          (C ((1 - (u : ℂ)) / z) * X)) := by
  have hu' : 1 - (u : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hu)
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_comp]
  field_simp
  linear_combination t ^ 2 * hzz

/-- The Fourier coefficient formula for a transformed binomial section. -/
theorem transformedSection_eval_eq_coeff (m j : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (((transformedSection (m + j) j).eval u : ℝ) : ℂ) =
      (-Complex.I * (Real.sqrt (u * (1 - u)) : ℂ)) ^ j *
        ((laplaceKernel (1 - 2 * u) (2 * Real.sqrt (u * (1 - u)))) ^ m).coeff (m + j) := by
  let r := Real.sqrt (u * (1 - u))
  let z : ℂ := Complex.I * r
  let q : ℝ[X] := (C (1 - u) + C (-u) * X) * (1 + X)
  have hr : r ^ 2 = u * (1 - u) := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hr0.ne')
  have hzz : z ^ 2 = -(u : ℂ) * (1 - u) := by
    dsimp [z]
    rw [mul_pow, Complex.I_sq]
    have he : (r : ℂ) ^ 2 = (u : ℂ) * (1 - u) := by exact_mod_cast hr
    rw [he]
    ring
  have hpoly := laplaceKernel_eq_comp (ne_of_lt hu1) hz hzz
  have hkernel : laplaceKernel (1 - 2 * u) (2 * r) =
      C (z / (1 - (u : ℂ))) *
        (q.map (Complex.ofRealHom)).comp (C ((1 - (u : ℂ)) / z) * X) := by
    convert hpoly using 1 <;>
      simp only [laplaceKernel, q, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_C, Polynomial.map_one, Polynomial.map_X, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    · congr 2
      dsimp [z]
      ring
    · simp [Complex.ofRealHom]
  have hc := congrArg (fun p : ℂ[X] => (p ^ m).coeff (m + j)) hkernel
  rw [mul_pow, ← C_pow, ← pow_comp, coeff_C_mul, comp_C_mul_X_coeff,
    ← Polynomial.map_pow, Polynomial.coeff_map] at hc
  have hq := congrArg (fun x : ℝ => (x : ℂ)) (mobiusTransform_binomialSection_eval m j u)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one] at hq
  rw [transformedSection, eval_mul, eval_C, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, hq, hc]
  change (-1 : ℂ) ^ j * ((1 - (u : ℂ)) ^ j * ((q ^ m).coeff (m + j) : ℂ)) = _
  have hu' : 1 - (u : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hu1))
  dsimp [r] at *
  rw [show -Complex.I * (Real.sqrt (u * (1 - u)) : ℂ) = -z by dsimp [z, r]; ring,
    pow_add, div_pow, div_pow]
  rw [neg_pow z j]
  simp only [div_pow]
  field_simp

end RealRooted.LegendrePerturbation
