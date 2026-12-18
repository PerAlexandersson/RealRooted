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
      rcases hshape with hevenShape | hoddShape
      · obtain ⟨hodd0, heven0⟩ :=
          h.coeff_zero_pos_parts_of_evenShape hodd heven hevenShape
        obtain ⟨hredStrictInterl, hrednn⟩ :=
          h.strictInterl_routhReducedOddPart_of_evenShape hodd heven hevenShape
        have hredPos : HasPosLeadingCoeff
            (routhReducedOddPart (routhCoefficient odd even) odd even) :=
          HasNonnegCoeffs.pos_leadingCoeff
            hrednn hredStrictInterl.1.1
        have hredStable :=
          h.routhReducedPolynomial_of_evenShape hodd heven hevenShape
        have hredShape : odd.natDegree =
            (routhReducedOddPart
              (routhCoefficient odd even) odd even).natDegree := by
          rw [natDegree_routhReducedOddPart_of_evenShape _ hevenShape]
        have hdegreeDrop :=
          natDegree_routhReducedPolynomial_add_one_of_evenShape
            (routhCoefficient odd even) hodd heven hevenShape
        rw [hurwitzLeadingPrincipal_oddEvenPolynomial_det_succ_ratio
          odd even hodd0.ne' n]
        apply mul_pos heven0
        refine ih (odd := routhReducedOddPart
            (routhCoefficient odd even) odd even) (even := odd)
          hredStable hredPos hodd (Or.inr hredShape) ?_
        change n ≤
          (routhReducedPolynomial
            (routhCoefficient odd even) odd even).natDegree
        lia
      · obtain ⟨hodd0, heven0⟩ :=
          h.coeff_zero_pos_parts_of_oddShape hodd heven hoddShape
        by_cases hdegreeZero : odd.natDegree = 0
        · have hnZero : n = 0 := by
            rw [natDegree_oddEvenPolynomial hodd.ne_zero,
              hoddShape, hdegreeZero] at hn
            simp at hn
            lia
          subst n
          rw [hurwitzLeadingPrincipal_oddEvenPolynomial_det_succ_ratio
            odd even hodd0.ne' 0]
          simpa using heven0
        · have hdegreePos : 0 < odd.natDegree :=
            Nat.pos_of_ne_zero hdegreeZero
          obtain ⟨hredStrictInterl, hrednn⟩ :=
            h.strictInterl_routhReducedOddPart_of_oddShape
              hodd heven hoddShape hdegreePos
          have hredPos : HasPosLeadingCoeff
              (routhReducedOddPart (routhCoefficient odd even) odd even) :=
            HasNonnegCoeffs.pos_leadingCoeff
              hrednn hredStrictInterl.1.1
          have hredStable :=
            h.routhReducedPolynomial_of_oddShape hodd heven hoddShape
          have hredShape :=
            h.natDegree_routhReducedOddPart_add_one_of_oddShape
              hodd heven hoddShape hdegreePos
          have hdegreeDrop :=
            h.natDegree_routhReducedPolynomial_add_one_of_oddShape
              hodd heven hoddShape hdegreePos
          rw [hurwitzLeadingPrincipal_oddEvenPolynomial_det_succ_ratio
            odd even hodd0.ne' n]
          apply mul_pos heven0
          refine ih (odd := routhReducedOddPart
              (routhCoefficient odd even) odd even) (even := odd)
            hredStable hredPos hodd (Or.inl hredShape.symm) ?_
          change n ≤
            (routhReducedPolynomial
              (routhCoefficient odd even) odd even).natDegree
          lia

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
