module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Linear recurrences of reflected rows

The substitution `p ↦ p.comp (-X)` is a ring endomorphism and an involution of `R[X]`
(`Polynomial.comp_neg_X_comp_neg_X`).  If the rows `P n` satisfy a linear recurrence
`P (n + k) = ∑ i < k, a n i * P (n + i)` and the rows `R n` satisfy the recurrence with
multipliers `b n i` such that `(b n i).comp (-X) = a n i`, then `P n = C c * (R n).comp (-X)`
for all `n` as soon as this holds for the first `k` rows
(`eq_C_mul_comp_neg_X_of_linearRecurrence`).  Splitting transfers back from `R` to `P`
(`splits_of_eq_C_mul_comp_neg_X`).

This lets a recurrence whose leading multiplier has the wrong sign, for instance
`P (n + 2) = -X * P (n + 1) - P n`, be treated through the reflected rows, whose recurrence
`R (n + 2) = X * R (n + 1) - R n` has the usual signs.

The reflected-recurrence route of the row tactics follows the treatment of recurrences with
negative leading multipliers in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public section

open Polynomial

namespace RealRooted

/-- Rows `R n` with multipliers `b n i` whose reflections `(b n i).comp (-X)` are the
multipliers of the recurrence of `P` determine `P`: if `P i = C c * (R i).comp (-X)` for the
first `k` rows, then for all rows. -/
theorem eq_C_mul_comp_neg_X_of_linearRecurrence {S : Type*} [CommRing S]
    {P R : ℕ → S[X]} {a b : ℕ → ℕ → S[X]} {k : ℕ} {c : S}
    (hP : ∀ n, P (n + k) = ∑ i ∈ Finset.range k, a n i * P (n + i))
    (hR : ∀ n, R (n + k) = ∑ i ∈ Finset.range k, b n i * R (n + i))
    (hb : ∀ n i, i < k → (b n i).comp (-X) = a n i)
    (hinit : ∀ i, i < k → P i = C c * (R i).comp (-X)) :
    ∀ n, P n = C c * (R n).comp (-X) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · exact hinit n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
      rw [Nat.add_comm k m, hP m, hR m, sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [ih (m + i) (by lia), mul_comp, hb m i hi']
      ring

/-- Splitting transfers through `P n = C c * (R n).comp (-X)`. -/
theorem splits_of_eq_C_mul_comp_neg_X {K : Type*} [Field K] {P R : ℕ → K[X]} {c : K}
    (hPR : ∀ n, P n = C c * (R n).comp (-X)) (hR : ∀ n, (R n).Splits) (n : ℕ) :
    (P n).Splits := by
  rw [hPR]
  exact (Splits.C c).mul (hR n).comp_neg_X

end RealRooted
