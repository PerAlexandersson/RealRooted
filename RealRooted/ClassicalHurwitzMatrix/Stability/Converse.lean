module

import RealRooted.ClassicalHurwitzMatrix.Stability.Criterion
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh.Reverse
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh.Sequence
import RealRooted.ClassicalHurwitzMatrix.Routh.Determinant
import RealRooted.Mathlib.LinearAlgebra.Matrix.Hurwitz.Determinant
public import RealRooted.ClassicalHurwitzMatrix.Routh
import RealRooted.ClassicalHurwitzMatrix.Stability.Extraction
public import RealRooted.ClassicalHurwitzMatrix.Stability

/-!
# Converse strict Hurwitz criterion

Positivity of the leading classical Hurwitz determinants is propagated down
the canonical Routh reduction and then converted back to root location.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- For a polynomial of degree at least two, its canonical Routh reduction
has degree exactly one less and positive leading coefficient. -/
theorem canonicalRouthReducedPolynomial_degree_and_pos {p : ℝ[X]}
    (hlead : HasPosLeadingCoeff p) (hdegree : 2 ≤ p.natDegree) (c : ℝ) :
    let odd := Polynomial.contract 2 p.divX
    let even := Polynomial.contract 2 p
    let q := routhReducedPolynomial c odd even
    q.natDegree + 1 = p.natDegree ∧ HasPosLeadingCoeff q := by
  intro odd even q
  have htop : 0 < p.coeff p.natDegree := by simpa [HasPosLeadingCoeff] using hlead
  have hq (m : ℕ) (hm : p.natDegree ≤ m + 1) : q.coeff m = p.coeff (m + 1) := by
    obtain ⟨e, he⟩ : ∃ e : ℝ, q.coeff m = p.coeff (m + 1) - e * p.coeff (m + 2) := by
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
      · exact ⟨0, by
          simp [q, odd, routhReducedPolynomial, coeff_contract, coeff_divX, Nat.mul_comm i 2]⟩
      · refine ⟨c, ?_⟩
        simp [q, odd, even, routhReducedPolynomial, coeff_contract, coeff_divX]
        ring_nf
    rw [he, coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < m + 2)]
    ring
  have hN : q.natDegree = p.natDegree - 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ ?_) ?_
    · rw [hq m (by lia), coeff_eq_zero_of_natDegree_lt (by lia)]
    · rw [hq _ (by lia), Nat.sub_add_cancel (by lia)]
      exact htop.ne'
  refine ⟨by lia, ?_⟩
  rw [HasPosLeadingCoeff, leadingCoeff, hN, hq _ (by lia), Nat.sub_add_cancel (by lia)]
  exact htop

end RealRooted

namespace Matrix

open RealRooted

/-- Positive leading coefficient and positive leading Hurwitz determinants
through the polynomial degree imply strict Hurwitz stability. -/
theorem strictlyHurwitzStable_of_hurwitzLeadingPrincipal_det_pos
    {p : ℝ[X]} (hlead : HasPosLeadingCoeff p)
    (hdet : ∀ n, 0 < n → n ≤ p.natDegree →
      0 < (hurwitzLeadingPrincipal p.coeff n).det) :
    IsStrictlyHurwitzStable p := by
  by_cases hdegreeZero : p.natDegree = 0
  · have hp : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdegreeZero
    rw [hp] at hlead ⊢
    apply (IsStrictlyHurwitzStable.C _).2
    simpa using hlead.ne'
  by_cases hdegreeOne : p.natDegree = 1
  · have hconstant : 0 < p.coeff 0 := by simpa using hdet 1 (by simp) (by rw [hdegreeOne])
    have hlinear : 0 < p.coeff 1 := by
      simpa [HasPosLeadingCoeff, Polynomial.leadingCoeff, hdegreeOne]
        using hlead
    have hp := Polynomial.eq_X_add_C_of_natDegree_le_one
      (show p.natDegree ≤ 1 by rw [hdegreeOne])
    rw [hp]
    have hfactor :
        Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) =
          Polynomial.C (p.coeff 1) *
            (Polynomial.X + Polynomial.C (p.coeff 0 / p.coeff 1)) := by
      rw [mul_add, ← Polynomial.C_mul]
      field_simp
    rw [hfactor]
    apply IsStrictlyHurwitzStable.mul
    · exact (IsStrictlyHurwitzStable.C _).2 hlinear.ne'
    · apply (IsStrictlyHurwitzStable.X_add_C _).2
      exact div_pos hconstant hlinear
  have hdegreeTwo : 2 ≤ p.natDegree := by lia
  let odd := Polynomial.contract 2 p.divX
  let even := Polynomial.contract 2 p
  let c := routhCoefficient odd even
  let q := routhReducedPolynomial c odd even
  have hreconstruct : oddEvenPolynomial odd even = p :=
    oddEvenPolynomial_contract_divX_contract p
  have hevenZero : 0 < even.coeff 0 := by
    have hfirst := hdet 1 (by simp) (by lia)
    rw [← hreconstruct, Matrix.hurwitzLeadingPrincipal_det_one] at hfirst
    change 0 < (oddEvenPolynomial odd even).coeff (2 * 0) at hfirst
    rwa [coeff_oddEvenPolynomial_even] at hfirst
  have hoddZero : 0 < odd.coeff 0 := by
    have hsecond := hdet 2 (by simp) hdegreeTwo
    rw [← hreconstruct] at hsecond
    have hproduct : 0 < even.coeff 0 * odd.coeff 0 := by
      rw [Matrix.hurwitzLeadingPrincipal_det_two] at hsecond
      change 0 < (oddEvenPolynomial odd even).coeff (2 * 0) *
        (oddEvenPolynomial odd even).coeff (2 * 0 + 1) at hsecond
      rw [coeff_oddEvenPolynomial_even,
        coeff_oddEvenPolynomial_odd] at hsecond
      exact hsecond
    exact (mul_pos_iff_of_pos_left hevenZero).mp hproduct
  have hc : 0 < c := routhCoefficient_pos hoddZero hevenZero
  have hzero : even.coeff 0 = c * odd.coeff 0 :=
    routhCoefficient_mul_coeff_zero odd even hoddZero.ne'
  obtain ⟨hqDegree, hqLead⟩ :=
    canonicalRouthReducedPolynomial_degree_and_pos hlead hdegreeTwo c
  have hqDet : ∀ n, 0 < n → n ≤ q.natDegree →
      0 < (hurwitzLeadingPrincipal q.coeff n).det := by
    intro n hn hnq
    apply (hurwitzLeadingPrincipal_oddEvenPolynomial_det_succ_pos_iff
      c odd even hzero hevenZero n).mp
    rw [hreconstruct]
    apply hdet (n + 1) (by lia)
    lia
  have hqStable := strictlyHurwitzStable_of_hurwitzLeadingPrincipal_det_pos
    hqLead hqDet
  have hqDegreeNe : q.natDegree ≠ 0 := by lia
  have hparts : HasPosLeadingCoeff (routhReducedOddPart c odd even) ∧
      HasPosLeadingCoeff odd ∧
      (odd.natDegree = (routhReducedOddPart c odd even).natDegree + 1 ∨
        odd.natDegree = (routhReducedOddPart c odd even).natDegree) := by
    simpa [q, routhReducedPolynomial] using
      hqStable.canonicalParityData hqLead hqDegreeNe
  rw [← hreconstruct]
  exact hqStable.oddEvenPolynomial_of_routhReducedPolynomial
    hc hzero hparts.2.1 hparts.1 hparts.2.2
termination_by p.natDegree
decreasing_by lia

/-- Strict stability with positive leading coefficient makes every leading
Hurwitz determinant through the polynomial degree positive. -/
theorem hurwitzLeadingPrincipal_det_pos_of_strictlyStable {p : ℝ[X]}
    (h : IsStrictlyHurwitzStable p) (hlead : HasPosLeadingCoeff p) :
    ∀ n, n ≤ p.natDegree →
      0 < (hurwitzLeadingPrincipal p.coeff n).det := by
  by_cases hdegree : p.natDegree = 0
  · intro n hn
    have hnZero : n = 0 := by lia
    subst n
    simp
  · obtain ⟨hodd, heven, hshape⟩ := h.canonicalParityData hlead hdegree
    rw [← oddEvenPolynomial_contract_divX_contract p] at h ⊢
    exact hurwitzLeadingPrincipal_oddEvenPolynomial_det_pos_of_strictlyStable
      h hodd heven hshape

/-- The strict Routh--Hurwitz criterion in the constant-term-first matrix
convention. -/
theorem strictlyHurwitzStable_iff_hurwitzLeadingPrincipal_det_pos
    {p : ℝ[X]} (hlead : HasPosLeadingCoeff p) :
    IsStrictlyHurwitzStable p ↔
      ∀ n, n ≤ p.natDegree →
        0 < (hurwitzLeadingPrincipal p.coeff n).det := by
  constructor
  · exact fun h => hurwitzLeadingPrincipal_det_pos_of_strictlyStable h hlead
  · intro h
    apply strictlyHurwitzStable_of_hurwitzLeadingPrincipal_det_pos hlead
    exact fun n hn hnDegree => h n hnDegree

/-- Strict stability is exactly corrected infinite Hurwitz total
nonnegativity together with strict positivity of the leading determinants. -/
theorem strictlyHurwitzStable_iff_hurwitz_isTotallyNonneg_and_det_pos
    {p : ℝ[X]} (hlead : HasPosLeadingCoeff p) :
    IsStrictlyHurwitzStable p ↔
      (hurwitz p.coeff).IsTotallyNonneg ∧
        ∀ n, n ≤ p.natDegree →
          0 < (hurwitzLeadingPrincipal p.coeff n).det := by
  constructor
  · intro h
    exact
      ⟨hurwitz_isTotallyNonneg_of_strictlyStable h hlead,
        hurwitzLeadingPrincipal_det_pos_of_strictlyStable h hlead⟩
  · intro h
    exact (strictlyHurwitzStable_iff_hurwitzLeadingPrincipal_det_pos hlead).2
      h.2

end Matrix
