module

import RealRooted.Mathlib.Combinatorics.Enumerative.EulerianPeak
public import RealRooted.Mathlib.Combinatorics.Enumerative.GenPoly
public import RealRooted.GeneralizedEulerian
public import RealRooted.Mathlib.Combinatorics.Enumerative.PermStatistics

public section

open scoped BigOperators Polynomial
open Polynomial

noncomputable section

namespace RealRooted

private theorem coeff_eulerianNumber (n k : ℕ) :
    (Equiv.Perm.eulerianNumber (n + 1) k : ℝ) =
      (generalizedEulerian 1 n).coeff k := by
  have hz (n m : ℕ) (h : n < m) : (generalizedEulerian 1 n).coeff m = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rwa [generalizedEulerian_natDegree])
  have h0 (n : ℕ) : (Equiv.Perm.eulerianNumber (n + 1) 0 : ℝ) =
      (generalizedEulerian 1 n).coeff 0 := by
    simp [Equiv.Perm.eulerianNumber_succ_zero]
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · exact h0 0
    · have hzero : Equiv.Perm.eulerianNumber 0 (k + 1) = 0 := by
        simp [Equiv.Perm.eulerianNumber, Equiv.Perm.descentCount,
          Equiv.Perm.descentSet, List.descentSet]
      simp [generalizedEulerian, Equiv.Perm.eulerianNumber_succ_succ, hzero, coeff_one]
  | succ n ih =>
    rcases k with _ | k
    · exact h0 _
    · rw [Equiv.Perm.eulerianNumber_succ_succ, coeff_generalizedEulerian_succ]
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [ih (k + 1), ih k]
      rcases le_or_gt k n with hk | hk
      · rw [Nat.cast_sub (by lia : k ≤ n + 1)]
        push_cast
        ring
      · simp [hz n k hk, hz n (k + 1) (by lia)]

/-- The descent generating polynomial of permutations is the ordinary Eulerian polynomial.

The coefficient of `X ^ k` counts permutations with `k` descents, and the index `n`
corresponds to permutations of `Fin (n + 1)`. -/
theorem genPoly_univ_descentCount (n : ℕ) :
    (Finset.genPoly (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
      Equiv.Perm.descentCount : ℝ[X]) = generalizedEulerian 1 n := by
  apply (AddMonoidAlgebra.ext ∘ Finsupp.ext)
  intro k
  rw [Finset.coeff_genPoly]
  exact coeff_eulerianNumber n k

/-- The descent generating polynomial of permutations has only real roots. -/
theorem isRealRooted_genPoly_univ_descentCount (n : ℕ) :
    (Finset.genPoly (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
      Equiv.Perm.descentCount : ℝ[X]) ≠ 0 ∧
      Polynomial.Splits
        (Finset.genPoly (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
          Equiv.Perm.descentCount : ℝ[X]) := by
  rw [genPoly_univ_descentCount]
  exact ⟨(generalizedEulerian_monic 1 n).ne_zero, generalizedEulerian_splits (by norm_num) n⟩

end RealRooted
