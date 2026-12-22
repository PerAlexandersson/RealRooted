module

public import RealRooted.EulerianCompletion
public import RealRooted.EulerianMixedCompatibility.Insertion

/-!
# The deletion-stable family

The positive two-step definition below is equation `eq:largerDecomposition`.
It avoids subtraction in coefficient and degree inductions. The signed
one-step identity `eq:largerRecurrence` is proved from it.
-/

@[expose] public section

open Polynomial RealRooted

noncomputable section

namespace RealRooted.EulerianCompendium

/-- The family `Q_r^(a)` in `thm:largerFamily`, in its two-step form. -/
def deletionPolynomial (a : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C ((a : ℝ) + 1) * X
  | r + 2 => eulerInsertionStep 1 (a + r) (deletionPolynomial a r) +
      eulerInsertionStep 0 (a + r + 1) (deletionPolynomial a (r + 1))

/-- The two Euler operators differ by the identity operator. -/
private lemma eulerInsertionStep_one_sub_zero (d : ℕ) (p : ℝ[X]) :
    eulerInsertionStep 1 d p - eulerInsertionStep 0 d p = p := by
  simp only [eulerInsertionStep, map_one, map_zero]
  ring

/-- The signed one-step recurrence of `eq:largerRecurrence`. -/
theorem deletionPolynomial_recurrence (a r : ℕ) :
    deletionPolynomial a (r + 1) =
      eulerInsertionStep 1 (a + r) (deletionPolynomial a r) + C ((-1 : ℝ) ^ (r + 1)) := by
  induction r with
  | zero => simp [deletionPolynomial, eulerInsertionStep]
  | succ r ih =>
      rw [show r + 1 + 1 = r + 2 by rfl, deletionPolynomial]
      have h := eulerInsertionStep_one_sub_zero (a + r + 1)
        (deletionPolynomial a (r + 1))
      rw [pow_succ, map_mul, map_neg, map_one]
      simp only [Nat.add_assoc] at *
      linear_combination -ih - h

/-- Degree and coefficient positivity needed in `thm:largerFamily`. -/
theorem deletionPolynomial_degree_nonneg (a r : ℕ) :
    (deletionPolynomial a r).natDegree = r ∧
      HasPosLeadingCoeff (deletionPolynomial a r) ∧
      HasNonnegCoeffs (deletionPolynomial a r) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [deletionPolynomial, HasPosLeadingCoeff, hasNonnegCoeffs_one]
  | one =>
      have ha : 0 < (a : ℝ) + 1 := by positivity
      exact ⟨natDegree_C_mul_X _ ha.ne',
        lt_of_lt_of_eq ha (leadingCoeff_C_mul_X ((a : ℝ) + 1)).symm,
        hasNonnegCoeffs_C_mul ha.le hasNonnegCoeffs_X⟩
  | more r hprev hcur =>
      obtain ⟨hp1, hp2, hp3⟩ := hprev
      obtain ⟨hc1, hc2, hc3⟩ := hcur
      have hleft := eulerInsertionStep_degree_pos (c := (1 : ℝ)) (d := a + r) (by lia) hp2
      have hright := eulerInsertionStep_degree_pos (c := (0 : ℝ)) (d := a + r + 1) (by lia) hc2
      have hlt := (hleft.1.trans_lt (by lia)).trans_eq hright.1.symm
      rw [deletionPolynomial, HasPosLeadingCoeff, natDegree_add_eq_right_of_natDegree_lt hlt,
        leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), hright.1, hc1]
      exact ⟨rfl, hright.2, (hp3.eulerInsertionStep (by norm_num) (by lia)).add
        (hc3.eulerInsertionStep (by norm_num) (by lia))⟩

end RealRooted.EulerianCompendium
