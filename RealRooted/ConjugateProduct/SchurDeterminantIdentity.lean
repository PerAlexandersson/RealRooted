/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import RealRooted.ConjugateProduct.Resultant
import RealRooted.ConjugateProduct.SchurDeterminantResultant
public import RealRooted.ToeplitzFin

/-!
# The full Schur determinant and the conjugate product

The matrix and common-scale convention is exactly that of the coverage map in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
The radial monomial is removed as a polynomial, so zero radius is included.
-/

public section

noncomputable section

namespace Polynomial

open Matrix RealRooted
open scoped ComplexConjugate

/-- Evaluation identifies the full radial Schur matrix with its Toeplitz coefficient products. -/
theorem eval_radialSchurMatrix {p : ℂ[X]} {n : ℕ} (hp : p.natDegree = n + 1)
    (r : ℂ) :
    (evalRingHom r).mapMatrix (radialSchurMatrix p.coeff (n + 1) (n + 1)) =
      toeplitzFin (p.reciprocalConjugate r).coeff n *
          (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ -
        toeplitzFin p.coeff n *
          (toeplitzFin (fun k => (p.reciprocalConjugate r).coeff (n + 1 - k)) n)ᵀ := by
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom, radialSchurMatrix,
    eval_finsetSum,
    eval_sub, eval_mul, eval_C, eval_pow, eval_X, Matrix.sub_apply, Matrix.mul_apply,
    transpose_apply, toeplitzFin_apply, Fin.le_iff_val_le_val, ← Finset.sum_sub_distrib]
  let F (l : ℕ) : ℂ :=
    (if l ≤ i.val then (p.reciprocalConjugate r).coeff (i.val - l) else 0) *
        (if l ≤ j.val then p.coeff (n + 1 - (j.val - l)) else 0) -
      (if l ≤ i.val then p.coeff (i.val - l) else 0) *
        (if l ≤ j.val then (p.reciprocalConjugate r).coeff (n + 1 - (j.val - l)) else 0)
  change _ = ∑ l : Fin (n + 1), F l.val
  rw [Fin.sum_univ_eq_sum_range F (n + 1)]
  dsimp only [F]
  symm
  apply (Finset.sum_subset (s₁ := Finset.range (min i.val j.val + 1))
    (s₂ := Finset.range (n + 1)) (by
    intro l hl
    have := Finset.mem_range.1 hl
    exact Finset.mem_range.2 (by lia : l < n + 1)) (by
      intro l hl hn
      have h : ¬ (l ≤ i.val ∧ l ≤ j.val) := by
        simpa only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] using hn
      by_cases hli : l ≤ i.val
      · have hlj : ¬ l ≤ j.val := fun hj => h ⟨hli, hj⟩
        simp only [hli, hlj, ↓reduceIte, mul_zero, sub_self]
      · simp only [hli, ↓reduceIte, zero_mul, sub_self])).symm.trans
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlij : l ≤ i.val ∧ l ≤ j.val := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] using hl
  simp only [hlij.1, hlij.2, ↓reduceIte]
  rw [coeff_reciprocalConjugate p r (i.val - l) (by lia),
    coeff_reciprocalConjugate p r (n + 1 - (j.val - l)) (by lia)]
  rw [hp]
  have hi : n + 1 - (i.val - l) = n + 1 - i.val + l := by lia
  have hj : n + 1 - (j.val - l) = n + 1 - j.val + l := by lia
  have hj' : n + 1 - (n + 1 - (j.val - l)) = j.val - l := by lia
  have hi' : n + 1 + l - i.val = n + 1 - i.val + l := by lia
  rw [hi, hj', hj, hi']
  ring

/-- The full normalized Schur determinant is the fixed-degree resultant with
the reciprocal-conjugate polynomial, with the original coefficient scale. -/
theorem eval_radialSchurMinor_eq_resultant {p : ℂ[X]} (hp : p ≠ 0) (r : ℂ) :
    (radialSchurMinor p.coeff p.natDegree p.natDegree).eval r =
      resultant p (p.reciprocalConjugate r) p.natDegree p.natDegree := by
  rcases eq_or_ne p.natDegree 0 with hd | hd
  · rw [hd]
    change ((radialSchurMatrix p.coeff 0 0).det).eval r = _
    rw [Matrix.det_isEmpty, eval_one, resultant_zero_left_deg, pow_zero]
  · obtain ⟨n, hd⟩ := Nat.exists_eq_add_one_of_ne_zero hd
    rw [hd]
    change (evalRingHom r) (radialSchurMatrix p.coeff (n + 1) (n + 1)).det = _
    rw [RingHom.map_det (evalRingHom r), eval_radialSchurMatrix hd]
    exact (resultant_eq_det_coefficient_products p (p.reciprocalConjugate r) n
      (by rw [← hd, coeff_natDegree]; exact leadingCoeff_ne_zero.2 hp)).symm

/-- For monic input, the full radial Schur determinant is exactly the
conjugate-product polynomial, including zero and all singular radii. -/
theorem radialSchurMinor_eq_conjugateProduct {p : ℂ[X]} (hp : p.Monic) :
    radialSchurMinor p.coeff p.natDegree p.natDegree = p.conjugateProduct := by
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro r _
  change (radialSchurMinor p.coeff p.natDegree p.natDegree).eval r =
    p.conjugateProduct.eval r
  rw [eval_radialSchurMinor_eq_resultant hp.ne_zero, resultant_reciprocalConjugate hp]

/-- The full radial Schur minor has the exact normalization used in Polytool:
it is `‖c_d‖ ^ (2 * d)` times the monic conjugate-product polynomial. No
coefficient scale is suppressed. -/
theorem radialSchurMinor_eq_norm_pow_mul_conjugateProduct {p : ℂ[X]} (hp : p ≠ 0) :
    radialSchurMinor p.coeff p.natDegree p.natDegree =
      C ((‖p.leadingCoeff‖ : ℂ) ^ (2 * p.natDegree)) * p.conjugateProduct := by
  let q := p * C p.leadingCoeff⁻¹
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp
  have hdeg : q.natDegree = p.natDegree := natDegree_mul_C (inv_ne_zero hlc)
  have hcoeff : (fun j => p.leadingCoeff * q.coeff j) = p.coeff := by
    funext j
    dsimp [q]
    rw [coeff_mul_C]
    rw [mul_left_comm, mul_inv_cancel₀ hlc, mul_one]
  have hroots : q.conjugateProduct = p.conjugateProduct := by
    have hqroots : q.roots = p.roots := by
      dsimp [q]
      rw [mul_comm, roots_C_mul _ (inv_ne_zero hlc)]
    simp only [conjugateProduct, conjugateProducts, hqroots]
  calc
    _ = C ((‖p.leadingCoeff‖ : ℂ) ^ (2 * p.natDegree)) *
        radialSchurMinor q.coeff p.natDegree p.natDegree := by
      simpa only [hcoeff] using
        radialSchurMinor_const_mul q.coeff p.natDegree p.natDegree p.leadingCoeff
    _ = C ((‖p.leadingCoeff‖ : ℂ) ^ (2 * p.natDegree)) * q.conjugateProduct := by
      rw [← hdeg, radialSchurMinor_eq_conjugateProduct hq]
    _ = _ := by rw [hroots]

/-- The determinant identity as exact polynomial division, including the
zero-radius specialization where division of numerical values is undefined. -/
theorem det_schurPolynomialMatrix_divByMonic_eq {p : ℂ[X]} (hp : p ≠ 0) :
    (schurPolynomialMatrix p.coeff p.natDegree p.natDegree).det /ₘ
        X ^ (p.natDegree * (p.natDegree - 1) / 2) =
      C ((‖p.leadingCoeff‖ : ℂ) ^ (2 * p.natDegree)) * p.conjugateProduct := by
  rw [det_schurPolynomialMatrix_divByMonic p.coeff le_rfl,
    radialSchurMinor_eq_norm_pow_mul_conjugateProduct hp]

end Polynomial
