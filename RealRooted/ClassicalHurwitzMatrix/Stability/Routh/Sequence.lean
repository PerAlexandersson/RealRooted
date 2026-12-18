module

public import RealRooted.ClassicalHurwitzMatrix.Routh.Sequence
import RealRooted.ClassicalHurwitzMatrix.Routh.TotallyNonnegative
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh.ProperPosition
import RealRooted.ClassicalHurwitzMatrix.TotallyNonnegative
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh
import RealRooted.ClassicalHurwitzMatrix.Stability.Parity
import RealRooted.ClassicalHurwitzMatrix.Routh.Determinant
public import RealRooted.ClassicalHurwitzMatrix.Routh
public import RealRooted.ClassicalHurwitzMatrix.Stability

/-!
# Stable Routh sequences and leading Hurwitz determinants

The one-step strict-stability theorem is iterated here by induction on the
order of the requested leading principal determinant.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A nonterminal odd-shape Routh step lowers the degree of the represented
polynomial by exactly one. -/
theorem IsStrictlyHurwitzStable.natDegree_routhReducedPolynomial_add_one_of_oddShape
    {odd even : ℝ[X]}
    (h : IsStrictlyHurwitzStable (oddEvenPolynomial odd even))
    (hodd : HasPosLeadingCoeff odd) (heven : HasPosLeadingCoeff even)
    (hdegree : even.natDegree = odd.natDegree)
    (hdegreePos : 0 < odd.natDegree) :
    (routhReducedPolynomial (routhCoefficient odd even) odd even).natDegree + 1 =
      (oddEvenPolynomial odd even).natDegree := by
  have hredDegree :=
    h.natDegree_routhReducedOddPart_add_one_of_oddShape
      hodd heven hdegree hdegreePos
  have hredData :=
    h.strictInterl_routhReducedOddPart_of_oddShape
      hodd heven hdegree hdegreePos
  have hredPos : HasPosLeadingCoeff
      (routhReducedOddPart (routhCoefficient odd even) odd even) :=
    HasNonnegCoeffs.pos_leadingCoeff hredData.2 hredData.1.1.1
  rw [routhReducedPolynomial,
    natDegree_oddEvenPolynomial hredPos.ne_zero,
    natDegree_oddEvenPolynomial hodd.ne_zero, hdegree]
  rw [max_eq_left (by lia), max_eq_right (by lia)]

end RealRooted

namespace Matrix

open RealRooted

/-- Strict Hurwitz stability and the natural positive-leading parity shape
force every leading classical Hurwitz determinant through the polynomial's
degree to be positive. -/
theorem hurwitzLeadingPrincipal_oddEvenPolynomial_det_pos_of_strictlyStable
    {odd even : ℝ[X]}
    (h : IsStrictlyHurwitzStable (oddEvenPolynomial odd even))
    (hodd : HasPosLeadingCoeff odd) (heven : HasPosLeadingCoeff even)
    (hshape : even.natDegree = odd.natDegree + 1 ∨
      even.natDegree = odd.natDegree) :
    ∀ n, n ≤ (oddEvenPolynomial odd even).natDegree →
      0 < (hurwitzLeadingPrincipal
        (oddEvenPolynomial odd even).coeff n).det := by
  intro n hn
  induction n generalizing odd even with
  | zero => simp
  | succ n ih =>
    obtain ⟨ho, he⟩ := hshape.elim
      (h.coeff_zero_pos_parts_of_evenShape hodd heven)
      (h.coeff_zero_pos_parts_of_oddShape hodd heven)
    rw [hurwitzLeadingPrincipal_oddEvenPolynomial_det_succ_ratio odd even ho.ne' n]
    apply mul_pos he
    let c := routhCoefficient odd even
    let p := routhReducedOddPart c odd even
    have step (hs : IsStrictlyHurwitzStable (routhReducedPolynomial c odd even))
        (hi : StrictInterl p odd ∧ HasNonnegCoeffs p)
        (hd : (routhReducedPolynomial c odd even).natDegree + 1 =
          (oddEvenPolynomial odd even).natDegree) :
        0 < (hurwitzLeadingPrincipal (oddEvenPolynomial p odd).coeff n).det := by
      exact ih (odd := p) (even := odd) hs (hi.2.pos_leadingCoeff hi.1.1.1) hodd
        hi.1.natDegree_eq_or_eq_succ.symm (Nat.le_of_succ_le_succ (hn.trans_eq hd.symm))
    rcases hshape with hE | hO
    · exact step (h.routhReducedPolynomial_of_evenShape hodd heven hE)
        (h.strictInterl_routhReducedOddPart_of_evenShape hodd heven hE)
        (natDegree_routhReducedPolynomial_add_one_of_evenShape c hodd heven hE)
    rcases Nat.eq_zero_or_pos odd.natDegree with hz | hp
    · rw [natDegree_oddEvenPolynomial hodd.ne_zero, hO, hz] at hn
      have : n = 0 := by lia
      subst n
      simp
    exact step (h.routhReducedPolynomial_of_oddShape hodd heven hO)
      (h.strictInterl_routhReducedOddPart_of_oddShape hodd heven hO hp)
      (h.natDegree_routhReducedPolynomial_add_one_of_oddShape hodd heven hO hp)

/-- Strict Hurwitz stability and the natural positive-leading parity shape
force total nonnegativity of the infinite classical Hurwitz matrix. -/
theorem hurwitz_oddEvenPolynomial_isTotallyNonneg_of_strictlyStable
    {odd even : ℝ[X]}
    (h : IsStrictlyHurwitzStable (oddEvenPolynomial odd even))
    (hodd : HasPosLeadingCoeff odd) (heven : HasPosLeadingCoeff even)
    (hshape : even.natDegree = odd.natDegree + 1 ∨
      even.natDegree = odd.natDegree) :
    (hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg := by
  have h0 : 0 < odd.coeff 0 ∧ 0 < even.coeff 0 := hshape.elim
    (h.coeff_zero_pos_parts_of_evenShape hodd heven) (h.coeff_zero_pos_parts_of_oddShape hodd heven)
  refine IsTotallyNonneg.hurwitz_oddEvenPolynomial_of_routhReduced_of_pos ?_ h0.1 h0.2
  rcases hshape with hevenShape | hoddShape
  · obtain ⟨hredSI, hrednn⟩ :=
      h.strictInterl_routhReducedOddPart_of_evenShape hodd heven hevenShape
    exact hurwitz_oddEvenPolynomial_isTotallyNonneg_of_strictlyStable
      (h.routhReducedPolynomial_of_evenShape hodd heven hevenShape)
      (hrednn.pos_leadingCoeff hredSI.1.1) hodd
      (Or.inr (natDegree_routhReducedOddPart_of_evenShape _ hevenShape).symm)
  by_cases hdegreeZero : odd.natDegree = 0
  · have hred : routhReducedOddPart (routhCoefficient odd even) odd even = 0 := by
      ext n
      simp [coeff_eq_zero_of_natDegree_lt, hoddShape, hdegreeZero]
    rw [routhReducedPolynomial, hred, oddEvenPolynomial, eq_C_of_natDegree_eq_zero hdegreeZero]
    simpa using hurwitz_C_isTotallyNonneg _ h0.1.le
  have hdegreePos : 0 < odd.natDegree := Nat.pos_of_ne_zero hdegreeZero
  obtain ⟨hredSI, hrednn⟩ :=
    h.strictInterl_routhReducedOddPart_of_oddShape hodd heven hoddShape hdegreePos
  exact hurwitz_oddEvenPolynomial_isTotallyNonneg_of_strictlyStable
    (h.routhReducedPolynomial_of_oddShape hodd heven hoddShape)
    (hrednn.pos_leadingCoeff hredSI.1.1) hodd
    (Or.inl (h.natDegree_routhReducedOddPart_add_one_of_oddShape hodd heven hoddShape
      hdegreePos).symm)
termination_by (oddEvenPolynomial odd even).natDegree
decreasing_by
  · exact (Nat.lt_succ_self _).trans_eq (natDegree_routhReducedPolynomial_add_one_of_evenShape
      (routhCoefficient odd even) hodd heven hevenShape)
  · exact (Nat.lt_succ_self _).trans_eq
      (h.natDegree_routhReducedPolynomial_add_one_of_oddShape hodd heven hoddShape hdegreePos)

end Matrix
