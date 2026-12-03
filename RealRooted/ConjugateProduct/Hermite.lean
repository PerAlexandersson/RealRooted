/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.RootVieta.Newton
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted Hermite matrices from Newton sums

The coefficient construction of the weighted Hermite matrix in Section 3 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
The degree is the degree of the original polynomial, so repeated roots retain
their multiplicities in the Newton sums and no squarefree reduction is made.
-/

@[expose] public section

noncomputable section

namespace Polynomial

/-- The linear functional sending a weight `g` to the `k`th weighted Newton sum.
Its value on `a * X ^ j` is `a * newtonSum p (k + j)`. -/
def weightedNewtonSum (p : ℝ[X]) (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  lsum fun j => newtonSum p (k + j) • LinearMap.id

/-- The weighted Hermite matrix, obtained by applying the weight to the Newton
sums of the original polynomial. -/
def weightedHermiteMatrix (p g : ℝ[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) ℝ :=
  fun i j => weightedNewtonSum p (i + j) g

/-- Each entry is a finite coefficient combination of ordinary Newton sums. -/
theorem weightedHermiteMatrix_apply (p g : ℝ[X]) (i j : Fin p.natDegree) :
    weightedHermiteMatrix p g i j =
      ∑ k ∈ g.support, g.coeff k * newtonSum p (i + j + k) := by
  simp only [weightedHermiteMatrix, weightedNewtonSum, lsum_apply, sum_def,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Weighted Hermite matrices are real symmetric, without a simplicity hypothesis. -/
theorem weightedHermiteMatrix_isHermitian (p g : ℝ[X]) :
    (weightedHermiteMatrix p g).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [weightedHermiteMatrix, star_trivial, add_comm]

/-- A monomial weight shifts the Newton-sum index. -/
theorem weightedHermiteMatrix_C_mul_X_pow (p : ℝ[X]) (a : ℝ) (k : ℕ)
    (i j : Fin p.natDegree) :
    weightedHermiteMatrix p (C a * X ^ k) i j = a * newtonSum p (i + j + k) := by
  simp only [weightedHermiteMatrix, weightedNewtonSum, lsum_apply,
    C_mul_X_pow_eq_monomial, sum_monomial_index, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, smul_eq_mul, mul_zero]
  ring

/-- The matrix construction is additive in the weight. -/
theorem weightedHermiteMatrix_add (p g h : ℝ[X]) :
    weightedHermiteMatrix p (g + h) =
      weightedHermiteMatrix p g + weightedHermiteMatrix p h := by
  ext i j
  exact map_add (weightedNewtonSum p (i + j)) g h

/-- The matrix construction is linear in a real scalar multiplying the weight. -/
theorem weightedHermiteMatrix_smul (p g : ℝ[X]) (a : ℝ) :
    weightedHermiteMatrix p (a • g) = a • weightedHermiteMatrix p g := by
  ext i j
  exact map_smul (weightedNewtonSum p (i + j)) a g

/-- The constant weight one gives the existing unweighted Hermite matrix. -/
theorem weightedHermiteMatrix_one (p : ℝ[X]) :
    weightedHermiteMatrix p 1 = hermiteMatrix p := by
  ext i j
  simpa only [C_1, pow_zero, mul_one, Nat.add_zero, one_mul, hermiteMatrix] using
    weightedHermiteMatrix_C_mul_X_pow p 1 0 i j

/-- The linear endpoint weight has entries `q_(i+j+1) - R * q_(i+j)`. -/
theorem weightedHermiteMatrix_X_sub_C (p : ℝ[X]) (R : ℝ) (i j : Fin p.natDegree) :
    weightedHermiteMatrix p (X - C R) i j =
      newtonSum p (i + j + 1) - R * newtonSum p (i + j) := by
  change weightedNewtonSum p (i + j) (X - C R) = _
  rw [map_sub]
  have hX := weightedHermiteMatrix_C_mul_X_pow p 1 1 i j
  have hC := weightedHermiteMatrix_C_mul_X_pow p R 0 i j
  simp only [C_1, pow_one, one_mul, pow_zero, mul_one, Nat.add_zero] at hX hC
  exact congrArg₂ (· - ·) hX hC

/-- The squared endpoint weight also uses only ordinary Newton sums. -/
theorem weightedHermiteMatrix_X_sub_C_sq (p : ℝ[X]) (R : ℝ)
    (i j : Fin p.natDegree) :
    weightedHermiteMatrix p ((X - C R) ^ 2) i j =
      newtonSum p (i + j + 2) - 2 * R * newtonSum p (i + j + 1) +
        R ^ 2 * newtonSum p (i + j) := by
  have hpoly : (X - C R) ^ 2 = C (1 : ℝ) * X ^ 2 - C (2 * R) * X + C (R ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat, C_1]
    ring
  rw [hpoly]
  change weightedNewtonSum p (i + j) (_ + _) = _
  rw [map_add, map_sub]
  have hX2 := weightedHermiteMatrix_C_mul_X_pow p 1 2 i j
  have hX := weightedHermiteMatrix_C_mul_X_pow p (2 * R) 1 i j
  have hC := weightedHermiteMatrix_C_mul_X_pow p (R ^ 2) 0 i j
  simp only [one_mul, pow_one, pow_zero, mul_one, Nat.add_zero] at hX2 hX hC
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) hX2 hX) hC

/-- Weighted moments are the real parts of the weighted complex-root sums,
with every root counted with its original algebraic multiplicity. -/
theorem weightedNewtonSum_eq_sum_complexRoots (p g : ℝ[X]) (k : ℕ) :
    weightedNewtonSum p k g =
      ((p.complexRoots.map fun z => g.eval₂ Complex.ofRealHom z * z ^ k).sum).re := by
  induction g using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, ihg, ihh]
    simp only [eval₂_add, add_mul, Multiset.sum_map_add, Complex.add_re]
  | monomial j a =>
    simp only [weightedNewtonSum, lsum_apply, sum_monomial_index,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_zero,
      newtonSum, complexNewtonSum, Multiset.powerSum, eval₂_monomial,
      Complex.ofRealHom_eq_coe]
    have he (z : ℂ) : (a : ℂ) * z ^ j * z ^ k = (a : ℂ) * z ^ (k + j) := by
      rw [pow_add]
      ring
    simp_rw [he]
    rw [Multiset.sum_map_mul_left]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_comm _ _

/-- The weighted Hermite matrix has the root-sum entries expected from the
trace form, including repeated complex roots. -/
theorem weightedHermiteMatrix_eq_sum_complexRoots (p g : ℝ[X])
    (i j : Fin p.natDegree) :
    weightedHermiteMatrix p g i j =
      ((p.complexRoots.map fun z => g.eval₂ Complex.ofRealHom z * z ^ (i.val + j.val)).sum).re :=
  weightedNewtonSum_eq_sum_complexRoots p g _

/-- The complex root multiset of a real polynomial is invariant under conjugation. -/
theorem complexRoots_map_conj (p : ℝ[X]) :
    p.complexRoots.map (starRingEnd ℂ) = p.complexRoots := by
  have hp : (p.map Complex.ofRealHom).map (starRingEnd ℂ) = p.map Complex.ofRealHom := by
    ext k
    simp only [coeff_map, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
  have he := (IsAlgClosed.splits (p.map Complex.ofRealHom)).roots_map (starRingEnd ℂ)
  rw [hp] at he
  exact he.symm

/-- For real-splitting polynomials, weighted moments are weighted real-root sums
with the original multiplicities. -/
theorem weightedNewtonSum_eq_sum_roots {p : ℝ[X]} (hp : p.Splits) (g : ℝ[X]) (k : ℕ) :
    weightedNewtonSum p k g = (p.roots.map fun r => g.eval r * r ^ k).sum := by
  induction g using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, ihg, ihh]
    simp only [eval_add, add_mul, Multiset.sum_map_add]
  | monomial j a =>
    simp only [weightedNewtonSum, lsum_apply, sum_monomial_index,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_zero,
      eval_monomial, newtonSum_eq_roots_powerSum hp, Multiset.powerSum]
    have he (r : ℝ) : a * r ^ j * r ^ k = a * r ^ (k + j) := by
      rw [pow_add]
      ring
    simp_rw [he]
    rw [Multiset.sum_map_mul_left]
    exact mul_comm _ _

end Polynomial
