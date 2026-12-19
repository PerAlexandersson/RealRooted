module

import RealRooted.ClassicalHurwitzMatrix.Routh.ReverseTotallyNonnegative
import RealRooted.ClassicalHurwitzMatrix.Stability.Converse
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh.WeakReverse
import RealRooted.ClassicalHurwitzMatrix.Stability.Terminal
import RealRooted.ClassicalHurwitzMatrix.Stability.Closure
import RealRooted.ClassicalHurwitzMatrix.TotallyNonnegative
import RealRooted.ClassicalHurwitzMatrix.Stability.Extraction
public import RealRooted.Mathlib.LinearAlgebra.Matrix.Hurwitz
public import RealRooted.HermiteBiehler.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-!
# Converse weak Hurwitz criterion

This module proves that a nonzero real polynomial with a totally nonnegative
corrected Hurwitz matrix is weakly Hurwitz stable. Together with the forward
theorem, this gives the corrected nonzero equivalence.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A nonzero polynomial whose corrected infinite Hurwitz matrix is totally
nonnegative is weakly Hurwitz stable. -/
theorem isHurwitzStable_of_hurwitz_isTotallyNonneg
    {p : ℝ[X]} (hp : p ≠ 0)
    (h : (Matrix.hurwitz p.coeff).IsTotallyNonneg) :
    IsHurwitzStable p := by
  by_cases hzero : p.coeff 0 = 0
  · have hpdegree : p.natDegree ≠ 0 := by
      intro hd
      exact hp (by simpa [hzero] using eq_C_of_natDegree_eq_zero hd)
    have hpdiv : p.divX ≠ 0 := by simp [divX_eq_zero_iff, hzero, hp]
    exact (isHurwitzStable_iff_divX_of_coeff_zero hzero).2
      (isHurwitzStable_of_hurwitz_isTotallyNonneg hpdiv
        (h.hurwitz_divX_of_coeff_zero hzero))
  have hnn : HasNonnegCoeffs p := h.hurwitz_coeff_nonneg
  have hpzero := (hnn 0).lt_of_ne (Ne.symm hzero)
  by_cases hone : p.coeff 1 = 0
  · exact isHurwitzStable_of_classicalHurwitzMatrix_isTotallyNonneg_of_coeff_one_eq_zero
      h hpzero hone
  have hpone := (hnn 1).lt_of_ne (Ne.symm hone)
  by_cases hlow : p.natDegree ≤ 1
  · have hfactor : p = C (p.coeff 1) * (X + C (p.coeff 0 / p.coeff 1)) := by
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hpone.ne']
      exact eq_X_add_C_of_natDegree_le_one hlow
    apply IsStrictlyHurwitzStable.isHurwitzStable _ hnn
    rw [hfactor]
    exact ((IsStrictlyHurwitzStable.C _).2 hpone.ne').mul
      ((IsStrictlyHurwitzStable.X_add_C _).2 (div_pos hpzero hpone))
  have hd : 2 ≤ p.natDegree := by lia
  let odd := contract 2 p.divX
  let even := contract 2 p
  let c := routhCoefficient odd even
  have heq : oddEvenPolynomial odd even = p := oddEvenPolynomial_contract_divX_contract p
  have ho : 0 < odd.coeff 0 := by simpa [odd, coeff_contract, coeff_divX] using hpone
  have he : 0 < even.coeff 0 := by simpa [even, coeff_contract] using hpzero
  obtain ⟨hqdeg, hqlead⟩ :=
    canonicalRouthReducedPolynomial_degree_and_pos (hnn.pos_leadingCoeff hp) hd c
  have htn : (Matrix.hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg := by
    rwa [heq]
  have hq := isHurwitzStable_of_hurwitz_isTotallyNonneg hqlead.ne_zero
    (htn.hurwitz_routhReducedPolynomial_ratio ho)
  rw [← heq]
  exact hq.oddEvenPolynomial_of_routhReducedPolynomial_of_natDegree_ne_zero
    (routhCoefficient_pos ho he) ho (routhCoefficient_mul_coeff_zero odd even ho.ne') (by lia)
termination_by p.natDegree
decreasing_by
  · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    lia
  · lia

/-- For a nonzero real polynomial, weak Hurwitz stability is equivalent to
total nonnegativity of its corrected infinite Hurwitz matrix. -/
theorem isHurwitzStable_iff_hurwitz_isTotallyNonneg {p : ℝ[X]} (hp : p ≠ 0) :
    IsHurwitzStable p ↔ (Matrix.hurwitz p.coeff).IsTotallyNonneg := by
  constructor
  · exact Matrix.hurwitz_isTotallyNonneg_of_hurwitzStable
  · exact isHurwitzStable_of_hurwitz_isTotallyNonneg hp

end RealRooted
