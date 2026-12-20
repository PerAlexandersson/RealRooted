module

import RealRooted.ClassicalHurwitzMatrix.Stability.Extraction
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh.Sequence
import RealRooted.ClassicalHurwitzMatrix.Stability.Vieta
import RealRooted.ClassicalHurwitzMatrix.TotallyNonnegative
public import RealRooted.ClassicalHurwitzMatrix.Stability
public import RealRooted.Mathlib.LinearAlgebra.Matrix.Hurwitz

/-!
# The strict classical Hurwitz criterion

This file applies the explicit odd/even Routh theorem to the canonical parity
contractions of an arbitrary polynomial.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private theorem natDegree_contract_two_of_coeff_ne_zero {p : ℝ[X]} {n : ℕ}
    (hdegree : p.natDegree ≤ 2 * n + 1) (hcoeff : p.coeff (2 * n) ≠ 0) :
    (Polynomial.contract 2 p).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_contract_two_le_of_natDegree_le hdegree
  · rwa [Polynomial.coeff_contract (by decide), Nat.mul_comm n 2]

private theorem natDegree_contract_two_divX_of_coeff_ne_zero
    {p : ℝ[X]} {n : ℕ} (hdegree : p.natDegree ≤ 2 * n + 2)
    (hcoeff : p.coeff (2 * n + 1) ≠ 0) :
    (Polynomial.contract 2 p.divX).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_contract_two_divX_le_of_natDegree_le hdegree
  · rw [Polynomial.coeff_contract (by decide), Polynomial.coeff_divX,
      Nat.mul_comm n 2]
    exact hcoeff

private theorem hasPosLeadingCoeff_contract_two {p : ℝ[X]} {n : ℕ}
    (hdegree : (Polynomial.contract 2 p).natDegree = n)
    (hcoeff : 0 < p.coeff (2 * n)) :
    HasPosLeadingCoeff (Polynomial.contract 2 p) := by
  unfold HasPosLeadingCoeff Polynomial.leadingCoeff
  rwa [hdegree, Polynomial.coeff_contract (by decide), Nat.mul_comm n 2]

private theorem hasPosLeadingCoeff_contract_two_divX {p : ℝ[X]} {n : ℕ}
    (hdegree : (Polynomial.contract 2 p.divX).natDegree = n)
    (hcoeff : 0 < p.coeff (2 * n + 1)) :
    HasPosLeadingCoeff (Polynomial.contract 2 p.divX) := by
  unfold HasPosLeadingCoeff Polynomial.leadingCoeff
  rw [hdegree, Polynomial.coeff_contract (by decide), Polynomial.coeff_divX,
    Nat.mul_comm n 2]
  exact hcoeff

/-- For a nonconstant strictly stable polynomial with positive leading
coefficient, its canonical parity contractions have positive leading
coefficients and one of the two natural adjacent-degree shapes. -/
theorem IsStrictlyHurwitzStable.canonicalParityData {p : ℝ[X]}
    (h : IsStrictlyHurwitzStable p) (hlead : HasPosLeadingCoeff p)
    (hdegree : p.natDegree ≠ 0) :
    HasPosLeadingCoeff (Polynomial.contract 2 p.divX) ∧
      HasPosLeadingCoeff (Polynomial.contract 2 p) ∧
      ((Polynomial.contract 2 p).natDegree =
          (Polynomial.contract 2 p.divX).natDegree + 1 ∨
        (Polynomial.contract 2 p).natDegree =
          (Polynomial.contract 2 p.divX).natDegree) := by
  have hnext := h.nextCoeff_pos hlead hdegree
  rw [Polynomial.nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero hdegree)] at hnext
  have E : ∀ m, p.natDegree ≤ 2 * m + 1 → 0 < p.coeff (2 * m) →
      HasPosLeadingCoeff (Polynomial.contract 2 p) ∧ (Polynomial.contract 2 p).natDegree = m :=
    fun m hd hc => have := natDegree_contract_two_of_coeff_ne_zero hd hc.ne'
      ⟨hasPosLeadingCoeff_contract_two this hc, this⟩
  have O : ∀ m, p.natDegree ≤ 2 * m + 2 → 0 < p.coeff (2 * m + 1) →
      HasPosLeadingCoeff (Polynomial.contract 2 p.divX) ∧
        (Polynomial.contract 2 p.divX).natDegree = m :=
    fun m hd hc => have := natDegree_contract_two_divX_of_coeff_ne_zero hd hc.ne'
      ⟨hasPosLeadingCoeff_contract_two_divX this hc, this⟩
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' p.natDegree
  · cases k with
    | zero => exact (hdegree hk).elim
    | succ k =>
      obtain ⟨h1, h2⟩ := E (k + 1) (by lia) (hk ▸ hlead)
      obtain ⟨h3, h4⟩ := O k (by lia) ((by lia : p.natDegree - 1 = 2 * k + 1) ▸ hnext)
      exact ⟨h3, h1, .inl (by lia)⟩
  · obtain ⟨h1, h2⟩ := E k (by lia) ((by lia : p.natDegree - 1 = 2 * k) ▸ hnext)
    obtain ⟨h3, h4⟩ := O k (by lia) (hk ▸ hlead)
    exact ⟨h3, h1, .inr (by lia)⟩

end RealRooted

namespace Matrix

open RealRooted

/-- A strictly Hurwitz-stable real polynomial with positive leading
coefficient has a totally nonnegative corrected infinite Hurwitz matrix. -/
theorem hurwitz_isTotallyNonneg_of_strictlyStable {p : ℝ[X]}
    (h : IsStrictlyHurwitzStable p) (hlead : HasPosLeadingCoeff p) :
    (hurwitz p.coeff).IsTotallyNonneg := by
  by_cases hdegree : p.natDegree = 0
  · have hp : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdegree
    rw [hp] at hlead ⊢
    exact hurwitz_C_isTotallyNonneg _ (by simpa using hlead.le)
  · obtain ⟨hodd, heven, hshape⟩ := h.canonicalParityData hlead hdegree
    have hreconstruct := oddEvenPolynomial_contract_divX_contract p
    have hstable : IsStrictlyHurwitzStable
        (oddEvenPolynomial (Polynomial.contract 2 p.divX)
          (Polynomial.contract 2 p)) := by
      rwa [hreconstruct]
    rw [← hreconstruct]
    exact hurwitz_oddEvenPolynomial_isTotallyNonneg_of_strictlyStable
      hstable hodd heven hshape

end Matrix
