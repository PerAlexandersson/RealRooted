module

import RealRooted.ParkingFunctions.Descents.Basic
public import Mathlib.Data.Fin.Rev
public import RealRooted.Mathlib.Combinatorics.Enumerative.Descent
public import RealRooted.Mathlib.Combinatorics.Enumerative.GenPoly
import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Basic.Real.Basic

/-!
# Literal all-word descent polynomials

This module defines the actual finite descent enumerator over all words on a
finite alphabet.  The separate threshold-matrix recurrence in `Words` is
proved split, but identifying it with this literal finite sum is a subsequent
combinatorial theorem.
-/

@[expose] public section

open Polynomial

namespace RealRooted.ParkingFunctions

noncomputable section

/-- The literal descent polynomial of all words of length `n` on an alphabet
of size `m`.  The empty word has weight one. -/
def literalWordDescentPolynomial (m : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (Finset.univ : Finset (Fin (n + 1) → Fin m)).genPoly
      fun w => (List.ofFn w).descentCount

@[simp]
theorem literalWordDescentPolynomial_zero (m : ℕ) :
    literalWordDescentPolynomial m 0 = 1 := rfl

@[simp]
theorem literalWordDescentPolynomial_one (m : ℕ) :
    literalWordDescentPolynomial m 1 = C (m : ℝ) := by
  simp [literalWordDescentPolynomial, Finset.genPoly]

/-- The literal all-word descent enumerator with fixed final letter, encoded
in reverse order to match the threshold-matrix recurrence. -/
def literalWordDescentRefined (m r : ℕ) (i : Fin m) : ℝ[X] :=
  ∑ w : Fin r → Fin m, X ^ (List.ofFn (Fin.snoc w i.rev)).descentCount

@[simp]
theorem literalWordDescentRefined_zero (m : ℕ) (i : Fin m) :
    literalWordDescentRefined m 0 i = 1 := by
  simp [literalWordDescentRefined]

/-- Splitting off the last letter of a word. -/
private theorem sum_snoc_split {M : Type*} [AddCommMonoid M] {m r : ℕ}
    (F : (Fin (r + 1) → Fin m) → M) :
    ∑ w, F w = ∑ x : Fin m, ∑ w : Fin r → Fin m, F (Fin.snoc w x : Fin (r + 1) → Fin m) := by
  symm
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin m)
      (fun x : Fin m × (Fin r → Fin m) => F (Fin.snoc x.2 x.1)) F fun _ => rfl

/-- Splitting the penultimate letter gives the reversed-last-letter threshold
recurrence for the literal refined enumerators. -/
theorem literalWordDescentRefined_succ (m r : ℕ) (i : Fin m) :
    literalWordDescentRefined m (r + 1) i =
      ∑ j : Fin m, (if j < i then X else 1) * literalWordDescentRefined m r j := by
  unfold literalWordDescentRefined
  rw [sum_snoc_split]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun x => ?_
  simp only [descentWeight_snoc, Fin.snoc_last, Finset.mul_sum, Fin.revPerm_apply, Fin.rev_rev,
    Fin.rev_lt_iff.symm]

/-- The literal all-word polynomial is the sum of its reversed-final-letter
refinement. -/
theorem literalWordDescentPolynomial_succ (m r : ℕ) :
    literalWordDescentPolynomial m (r + 1) =
      ∑ i : Fin m, literalWordDescentRefined m r i := by
  unfold literalWordDescentPolynomial Finset.genPoly literalWordDescentRefined
  change (∑ w : Fin (r + 1) → Fin m, (X : ℝ[X]) ^ (List.ofFn w).descentCount) = _
  rw [show (∑ w : Fin (r + 1) → Fin m, (X : ℝ[X]) ^ (List.ofFn w).descentCount) =
      ∑ x : Fin m, ∑ w : Fin r → Fin m,
        X ^ (List.ofFn (Fin.snoc w x)).descentCount by
    symm
    simpa only [Fintype.sum_prod_type] using
      Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin m)
        (fun x => (X : ℝ[X]) ^ (List.ofFn (Fin.snoc x.2 x.1)).descentCount) _
        (fun _ => rfl)]
  symm
  exact Fintype.sum_equiv Fin.revPerm
    (fun i => ∑ w : Fin r → Fin m,
      (X : ℝ[X]) ^ (List.ofFn (Fin.snoc w i.rev)).descentCount)
    (fun x => ∑ w : Fin r → Fin m,
      (X : ℝ[X]) ^ (List.ofFn (Fin.snoc w x)).descentCount)
    (fun _ => rfl)

end

end RealRooted.ParkingFunctions
