module

public import RealRooted.ParkingFunctions.Descents.Literal
public import RealRooted.ParkingFunctions.Descents.Words

/-!
# Literal all-word recurrence

This module identifies the literal finite all-word descent enumerator with the
checked threshold-matrix word recurrence.  The Diaconis--Hicks transfer from
all words to parking functions remains a separate combinatorial theorem.
-/

@[expose] public section

open Polynomial

namespace RealRooted.ParkingFunctions

noncomputable section

private theorem staircaseSum_ofFn (m : ℕ) (f : Fin m → ℝ[X]) (i : Fin m) :
    staircaseSum (List.ofFn f) i =
      ∑ j : Fin m, (if j < i then X else 1) * f j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [List.ofFn_succ, List.sum_ofFn, staircaseSum, Fin.sum_univ_succ]
      · change staircaseSum (List.ofFn f) (i.val + 1) = _
        rw [List.ofFn_succ]
        unfold staircaseSum
        rw [List.take_succ_cons, List.drop_succ_cons, List.sum_cons,
          Fin.sum_univ_succ]
        simp only [Fin.succ_lt_succ_iff]
        rw [← ih (fun j => f j.succ) i, ite_eq_left i.succ_pos]
        unfold staircaseSum
        ring

/-- The list `[literalWordDescentRefined m r i]` over `i : Fin m`. -/
def literalWordDescentRefinedList (m r : ℕ) : List ℝ[X] :=
  List.ofFn (literalWordDescentRefined m r)

/-- The literal final-letter refinement is exactly the recursive
threshold-matrix refinement. -/
theorem literalWordDescentRefined_eq_wordDescentRefined (m r : ℕ) :
    literalWordDescentRefinedList m r = wordDescentRefined m r := by
  induction r with
  | zero => simp [literalWordDescentRefinedList, wordDescentRefined, List.ext_getElem_iff]
  | succ r ihr =>
      refine List.ext_getElem (by simp [literalWordDescentRefinedList, wordDescentRefined])
        fun k hk₁ hk₂ => ?_
      have hk : k < m := by simpa [literalWordDescentRefinedList] using hk₁
      have h := wordDescentRefined_succ_get m r ⟨k, hk⟩
      simp only at h
      rw [h, ← ihr]
      simp only [literalWordDescentRefinedList, List.getElem_ofFn, literalWordDescentRefined_succ]
      exact (staircaseSum_ofFn m _ ⟨k, hk⟩).symm

/-- The literal finite all-word descent polynomial agrees with the checked
recursive word polynomial. -/
theorem literalWordDescentPolynomial_eq_wordDescentPolynomial (m n : ℕ) :
    literalWordDescentPolynomial m n = wordDescentPolynomial m n := by
  cases n with
  | zero => simp [literalWordDescentPolynomial, wordDescentPolynomial]
  | succ r =>
      rw [literalWordDescentPolynomial_succ, wordDescentPolynomial, ← List.sum_ofFn]
      change (literalWordDescentRefinedList m r).sum = _
      rw [literalWordDescentRefined_eq_wordDescentRefined]

/-- The literal finite all-word descent polynomial is nonzero on every
nonempty alphabet. -/
theorem literalWordDescentPolynomial_ne_zero (m : ℕ) (hm : 0 < m) (n : ℕ) :
    literalWordDescentPolynomial m n ≠ 0 := by
  rw [literalWordDescentPolynomial_eq_wordDescentPolynomial]
  exact wordDescentPolynomial_ne_zero m hm n

/-- The literal finite all-word descent polynomial splits over the reals on
every nonempty alphabet. -/
theorem literalWordDescentPolynomial_splits (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (literalWordDescentPolynomial m n).Splits := by
  rw [literalWordDescentPolynomial_eq_wordDescentPolynomial]
  exact wordDescentPolynomial_splits m hm n

end

end RealRooted.ParkingFunctions
