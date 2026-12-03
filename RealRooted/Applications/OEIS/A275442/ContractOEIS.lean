module

public import RealRooted.Applications.OEIS.A275442.ContractFamily
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
import RealRooted.Applications.OEIS.A275442.ContractRoots
import RealRooted.Recurrence.Uniqueness
import RealRooted.Basic.Coefficients
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# The native A275442 specialization

At `g = 1`, substitution `y = 2x - 1` recovers the four native seeds and recurrence
of OEIS A275442. This module exports the native root package and a recurrence interface
matching the generated downstream `A275442_splits` theorem.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS

open Polynomial

/-- The native OEIS A275442 rows, indexed from their empty row. -/
noncomputable def a275442Polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | n + 4 => a275442Polynomial (n + 3) + a275442Polynomial (n + 2) +
      (-1 + 2 * X) * a275442Polynomial n

/-- The native rows are exactly the `g = 1` specialization under affine substitution. -/
theorem a275442Polynomial_eq_comp (n : ℕ) :
    a275442Polynomial n = (A275442.polynomial 1 n).comp (C 2 * X + C (-1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [a275442Polynomial, A275442.polynomial]
    | 1 => simp [a275442Polynomial, A275442.polynomial]
    | 2 => norm_num [a275442Polynomial, A275442.polynomial]
    | 3 => norm_num [a275442Polynomial, A275442.polynomial, map_ofNat]
    | k + 4 =>
      rw [a275442Polynomial, A275442.polynomial, ih (k + 3) (by lia),
        ih (k + 2) (by lia), ih k (by lia)]
      simp only [add_comp, mul_comp, X_comp, map_ofNat, map_neg, map_one]
      ring

private theorem a275442Polynomial_add_four_sum (n : ℕ) :
    a275442Polynomial (n + 4) = a275442Polynomial (n + 2) + a275442Polynomial (n + 1) +
      2 * X * ∑ i ∈ Finset.range (n + 1), a275442Polynomial i := by
  induction n with
  | zero => norm_num [a275442Polynomial]; ring
  | succ n ih =>
    change a275442Polynomial (n + 5) = a275442Polynomial (n + 3) +
      a275442Polynomial (n + 2) + 2 * X * ∑ i ∈ Finset.range (n + 2), a275442Polynomial i
    rw [show a275442Polynomial (n + 5) = a275442Polynomial (n + 4) +
      a275442Polynomial (n + 3) + (-1 + 2 * X) * a275442Polynomial (n + 1) from rfl,
      ih]
    have hsum : (∑ i ∈ Finset.range (n + 2), a275442Polynomial i) =
        (∑ i ∈ Finset.range (n + 1), a275442Polynomial i) + a275442Polynomial (n + 1) :=
      Finset.sum_range_succ _ _
    rw [hsum]
    ring

/-- The native specialization has nonnegative coefficients. A telescoped recurrence
with positive lags makes this property independent of the affine-substitution formula. -/
theorem a275442Polynomial_hasNonnegCoeffs (n : ℕ) : HasNonnegCoeffs (a275442Polynomial n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact hasNonnegCoeffs_one
    | 1 => exact hasNonnegCoeffs_one
    | 2 => exact hasNonnegCoeffs_one
    | 3 => simpa only [a275442Polynomial, map_ofNat] using
        hasNonnegCoeffs_C (by norm_num : (0 : ℝ) ≤ 2)
    | k + 4 =>
      rw [a275442Polynomial_add_four_sum]
      apply ((ih (k + 2) (by lia)).add (ih (k + 1) (by lia))).add
      have hs := hasNonnegCoeffs_finsetSum (Finset.range (k + 1)) a275442Polynomial
        (fun i hi ↦ ih i (by have := Finset.mem_range.mp hi; lia))
      have ht : HasNonnegCoeffs (2 * X : ℝ[X]) := by
        simpa only [map_ofNat] using
          hasNonnegCoeffs_C_mul (by norm_num : (0 : ℝ) ≤ 2) hasNonnegCoeffs_X
      exact ht.mul hs

/-- The constant coefficient of each native row is strictly positive. -/
theorem a275442Polynomial_coeff_zero_pos (n : ℕ) : 0 < (a275442Polynomial n).coeff 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [a275442Polynomial]
    | 1 => norm_num [a275442Polynomial]
    | 2 => norm_num [a275442Polynomial]
    | 3 => norm_num [a275442Polynomial]
    | k + 4 =>
      rw [a275442Polynomial_add_four_sum]
      simpa only [coeff_add, mul_assoc, coeff_ofNat_mul, coeff_X_mul_zero, mul_zero, add_zero] using
        add_pos (ih (k + 2) (by lia)) (ih (k + 1) (by lia))

/-- Every native A275442 row has exactly `n / 4` distinct, strictly negative roots. -/
theorem a275442Polynomial_roots (n : ℕ) :
    (a275442Polynomial n).Splits ∧ (a275442Polynomial n).roots.Nodup ∧
      (a275442Polynomial n).roots.card = n / 4 ∧
        ∀ x ∈ (a275442Polynomial n).roots, x < 0 := by
  obtain ⟨hs, hn, hcard, _⟩ := A275442.polynomial_roots (by norm_num : (0 : ℝ) ≤ 1) le_rfl n
  have hu : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hmap := map_roots_comp_C_mul_X_add_C (A275442.polynomial 1 n) 2 (-1) hu
  rw [← a275442Polynomial_eq_comp] at hmap
  have hs' : (a275442Polynomial n).Splits := by
    rw [a275442Polynomial_eq_comp]
    exact hs.comp_of_natDegree_le_one (by compute_degree)
  refine ⟨hs', ?_, ?_, roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (a275442Polynomial_hasNonnegCoeffs n) (a275442Polynomial_coeff_zero_pos n).ne'⟩
  · have hm : ((a275442Polynomial n).roots.map (fun x : ℝ ↦ 2 * x + -1)).Nodup := by
      rwa [hmap]
    exact Multiset.Nodup.of_map (fun x : ℝ ↦ 2 * x + -1) hm
  · have hm := congrArg Multiset.card hmap
    simpa only [Multiset.card_map, hcard] using hm

/-- Every native A275442 row splits over the reals. -/
theorem a275442Polynomial_splits (n : ℕ) : (a275442Polynomial n).Splits :=
  (a275442Polynomial_roots n).1

/-- A downstream sequence with the four native seeds and recurrence of A275442
has real-rooted rows. No bridge invariant or coefficient identity is required. -/
theorem splits_of_a275442_recurrence {P : ℕ → ℝ[X]}
    (h0 : P 0 = 1) (h1 : P 1 = 1) (h2 : P 2 = 1) (h3 : P 3 = 2)
    (hrec : ∀ n, P (n + 4) = P (n + 3) + P (n + 2) + (-1 + 2 * X) * P n)
    (n : ℕ) : (P n).Splits := by
  have heq : P n = a275442Polynomial n := sequence_eq_of_same_lag_four_recurrence
    (fun _ a b _ d ↦ a + b + (-1 + 2 * X) * d) h0 h1 h2 h3 hrec (fun _ ↦ rfl) n
  rw [heq]
  exact a275442Polynomial_splits n

end RealRooted.Applications.OEIS
