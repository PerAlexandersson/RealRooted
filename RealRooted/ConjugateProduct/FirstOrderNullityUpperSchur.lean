/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import RealRooted.ConjugateProduct.Resultant
public import Mathlib.LinearAlgebra.Matrix.Rank
import RealRooted.ConjugateProduct.FirstOrderNullityUpperCoefficients
import RealRooted.ConjugateProduct.FirstOrderNullityUpperReflection
public import RealRooted.ToeplitzFin
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The upper Schur nullity bound

The evaluated radial Schur matrix is the difference of the two coefficient
products used in the Sylvester reduction. At nonzero radius, the row powers
are invertible. Thus Schur nullity is at most the reflected gcd degree, and
under containment at most total boundary multiplicity.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

open Matrix RealRooted
open scoped ComplexConjugate

/-- The exact coefficient-product identity behind the Schur determinant.
Unlike the determinant identity, this retains the matrix kernel. -/
theorem eval_radialSchurMatrix_eq_coefficient_products {p : ℂ[X]} {n : ℕ} (hp : p.natDegree = n + 1)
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


/-- The nonzero radial row powers preserve the evaluated Schur nullity,
with no monicity or nonzero coefficient-vector hypothesis. -/
theorem finrank_ker_schurPolynomialMatrix_eq_radial
    (c : ℕ → ℂ) (d : ℕ) {k : ℕ} (hk : k ≤ d) {r : ℂ} (hr : r ≠ 0) :
    Module.finrank ℂ (LinearMap.ker
      ((schurPolynomialMatrix c d k).map (eval r)).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker
        ((radialSchurMatrix c d k).map (eval r)).mulVecLin) := by
  classical
  let D : Matrix (Fin k) (Fin k) ℂ := diagonal fun i => r ^ i.val
  let A := (evalRingHom r).mapMatrix
    (radialSchurMatrix c d k)
  have hD : IsUnit D := by
    apply (isUnit_iff_isUnit_det D).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hr
  have hrow : (schurPolynomialMatrix c d k).map (eval r) =
      D * A := by
    change (evalRingHom r).mapMatrix _ = _
    rw [schurPolynomialMatrix_eq_diagonal_mul c hk, map_mul]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [D]
    · simp [D, h]
  have hker : LinearMap.ker
      ((schurPolynomialMatrix c d k).map (eval r)).mulVecLin =
        LinearMap.ker A.mulVecLin := by
    rw [hrow, mulVecLin_mul]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff_isUnit.mpr hD))
  exact congrArg (fun S : Submodule ℂ (Fin k → ℂ) => Module.finrank ℂ S) hker

private theorem finrank_ker_schurPolynomialMatrix_le_gcd_of_degree
    {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n) {r : ℂ} (hr : r ≠ 0) :
    Module.finrank ℂ (LinearMap.ker
      ((schurPolynomialMatrix p.coeff n n).map (eval r)).mulVecLin) ≤
      (EuclideanDomain.gcd p (p.reciprocalConjugate r)).natDegree := by
  classical
  cases n with
  | zero =>
    have hdim := Submodule.finrank_le
      (LinearMap.ker ((schurPolynomialMatrix p.coeff 0 0).map (eval r)).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    exact hdim.trans (Nat.zero_le _)
  | succ n =>
    have he := finrank_ker_schurPolynomialMatrix_eq_radial p.coeff (n + 1) le_rfl hr
    have hec := congrArg
      (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
        Module.finrank ℂ (LinearMap.ker M.mulVecLin))
      (eval_radialSchurMatrix_eq_coefficient_products hn r)
    exact he.trans_le (hec.trans_le
      (finrank_ker_coefficient_products_le_natDegree_gcd hp hn
        (by simpa only [hn] using natDegree_reciprocalConjugate_le p r)))

/-- At nonzero radius, the evaluated Schur kernel has dimension at most
the gcd degree of the input and its original-degree reflected conjugate. -/
theorem finrank_ker_schurPolynomialMatrix_le_gcd
    {p : ℂ[X]} (hp : p ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    Module.finrank ℂ (LinearMap.ker
      ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map (eval r)).mulVecLin) ≤
      (EuclideanDomain.gcd p (p.reciprocalConjugate r)).natDegree := by
  exact finrank_ker_schurPolynomialMatrix_le_gcd_of_degree hp rfl hr

/-- Under containment at positive squared radius, Schur nullity is at most
the sum of the boundary-root multiplicities. This is the upper nullity bound. -/
theorem finrank_ker_schurPolynomialMatrix_le_sum
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) :
    Module.finrank ℂ (LinearMap.ker
      ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
        (eval (R : ℂ))).mulVecLin) ≤
      ∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z := by
  exact (finrank_ker_schurPolynomialMatrix_le_gcd hp
    (Complex.ofReal_ne_zero.mpr hR.ne')).trans
      (natDegree_gcd_reciprocalConjugate_le_sum hp hR hdisk)

end Polynomial
