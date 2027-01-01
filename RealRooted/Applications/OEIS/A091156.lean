module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import RealRooted.ParkingFunctions.ToricContribution.ContributionReversal
public import RealRooted.PFPolynomial
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import RealRooted.Recurrence.RowModel
import RealRooted.Recurrence.Uniqueness

/-!
# The row polynomials of OEIS A091156

The rows count Dyck paths of semilength `n` by long ascents, and 321-avoiding permutations
of `[n]` by descents.  They are the Kazhdan--Lusztig polynomials of the thagomizer matroids
(Gedeon), and

`P n = ∑ j, (n - j).choose j * catalan (n - j) * (X - 1) ^ j`.

This is the toric contribution polynomial with parameters `n / 2`, `n % 2` and `n / 2`, so
its zeros are real by `toricContribution_strictInterl_of_lt`.  Zhang (arXiv:2608.02303,
Theorem 1.2) gives another proof.  The transfer theorem covers every sequence with the same
first rows and lag-three recurrence.

## Catalan-offset path rows

The namespace `RealRooted.CatalanPath` holds the family with an independent Catalan offset
`r`, `row r n = ∑ k, (n - k).choose k * catalan (n - r - k) * X ^ k`, ported from
real-rooted-oeis-proofs.  For `2 * r ≤ n` it is a shifted toric contribution polynomial, so it
is a PF polynomial, and all offsets satisfy one lag-three recurrence (`row_recurrence`).  The
A091156 rows in powers of `X - 1` are the case `r = 0`.
-/

public section

open Polynomial RealRooted.ParkingFunctions.ToricContribution

noncomputable section

namespace RealRooted.CatalanPath

/-- Path coefficients with an independent Catalan offset `r`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
@[expose] def coefficient (r n k : ℕ) : ℝ :=
  ((n - k).choose k : ℝ) * catalan (n - r - k)

/-- The path row `∑ k, coefficient r n k * X ^ k`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
@[expose] def row (r n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n / 2 + 1), monomial k (coefficient r n k)

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem coefficient_zero (r n k : ℕ) (hk : n < 2 * k) :
    coefficient r n k = 0 := by
  simp [coefficient, Nat.choose_eq_zero_of_lt (by lia : n - k < k)]

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem coeff_row (r n k : ℕ) : (row r n).coeff k = coefficient r n k := by
  rw [row, coeff_sum_range_monomial]
  split_ifs with h
  · rfl
  · exact (coefficient_zero r n k (by lia)).symm

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem degree_bound (r n : ℕ) : (row r n).natDegree ≤ n / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_row, coefficient_zero r n k (by lia)]

/-- For `2 * r ≤ n` the path row is a shifted toric contribution polynomial.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem row_eq_shifted (r n : ℕ) (hr : 2 * r ≤ n) :
    row r n = shiftedToricContribution (n / 2) (n % 2) (n / 2 - r) := by
  ext k
  rw [coeff_row, coeff_shiftedToricContribution]
  split_ifs with h
  · simp only [coefficient, shiftedToricContributionCoeff, Nat.cast_mul]
    rw [show 2 * (n / 2) + n % 2 = n by lia,
      show n / 2 + n % 2 + (n / 2 - r) - k = n - r - k by lia]
  · exact coefficient_zero r n k (by lia)

/-- All admissible offsets split, including the degree-zero boundary.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem shifted_splits (m ε d : ℕ) (hε : ε ≤ 1) (hd : d ≤ m) :
    (shiftedToricContribution m ε d).Splits := by
  by_cases hm : m = 0
  · subst m
    obtain rfl : d = 0 := by lia
    simp [shiftedToricContribution]
  · have htoric : (toricContribution m ε d).Splits := by
      by_cases hd0 : d = 0
      · subst d
        exact (toricContribution_strictInterl_of_lt m ε 0 1 (by lia) hε
          (by lia) (by lia)).2.1.2
      · exact (toricContribution_strictInterl_of_lt m ε 0 d (by lia) hε
          (by lia) hd).1.2
    exact (splits_iff_comp_splits_of_natDegree_eq_one
      (f := shiftedToricContribution m ε d) (g := X - 1) (by compute_degree!)).mpr htoric

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem row_isPFPolynomial (r n : ℕ) (hr : 2 * r ≤ n) :
    IsPFPolynomial (row r n) := by
  rw [row_eq_shifted r n hr]
  exact IsPFPolynomial.of_realRooted_nonneg
    (shiftedToricContribution_hasNonnegCoeffs _ _ _)
    (shifted_splits _ _ _ (by lia) (by lia))

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem row_splits (r n : ℕ) (hr : 2 * r ≤ n) : (row r n).Splits :=
  (row_isPFPolynomial r n hr).splits

/-- Scalar multiples of path rows composed with a polynomial of degree at most one split.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPath.lean`). -/
theorem image_splits (r n : ℕ) (scalar : ℝ) (q : ℝ[X])
    (hr : 2 * r ≤ n) (hq : q.natDegree ≤ 1) :
    (C scalar * (row r n).comp q).Splits :=
  ((row_splits r n hr).comp_of_natDegree_le_one hq).C_mul _

/-- The Catalan ratio `(q + 2) C_(q+1) = 2 (2q + 1) C_q`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPathRatio.lean`). -/
theorem catalan_step (q : ℕ) :
    ((q : ℝ) + 2) * catalan (q + 1) =
      2 * (2 * (q : ℝ) + 1) * catalan q := by
  have h := Nat.succ_mul_centralBinom_succ q
  rw [← succ_mul_catalan_eq_centralBinom q,
    ← succ_mul_catalan_eq_centralBinom (q + 1)] at h
  have hreal := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hreal
  apply mul_left_cancel₀ (show (q : ℝ) + 1 ≠ 0 by positivity)
  linear_combination hreal

private theorem choose_step (k t : ℕ) :
    ((k + t + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * (k + t + 2) =
      ((k + t + 2).choose k : ℝ) * ((t : ℝ) + 2) * (t + 1) := by
  have ha := Nat.choose_succ_right_eq (k + t + 1) k
  have hb := Nat.choose_mul_succ_eq (k + t + 1) k
  rw [show k + t + 1 - k = t + 1 by lia] at ha
  rw [show k + t + 1 + 1 = k + t + 2 by lia,
    show k + t + 2 - k = t + 2 by lia] at hb
  have har := congrArg (fun x : ℕ => (x : ℝ)) ha
  have hbr := congrArg (fun x : ℕ => (x : ℝ)) hb
  push_cast at har hbr
  linear_combination ((k : ℝ) + t + 2) * har + ((t : ℝ) + 1) * hbr

/-- The complete coefficient ratio, including both support boundaries.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPathRatio.lean`). -/
theorem coefficient_ratio (r n k : ℕ) (hr : 2 * r ≤ n) :
    2 * ((k : ℝ) + 1) * (n - k) * (2 * (n - r - k) - 1) *
        coefficient r n (k + 1) =
      ((n : ℝ) - 2 * k) * (n - 2 * k - 1) * (n - r - k + 1) *
        coefficient r n k := by
  by_cases hk : 2 * (k + 1) ≤ n
  · obtain ⟨t, hn⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨q, hq'⟩ : ∃ q, n - r - k = q + 1 := ⟨n - r - k - 1, by lia⟩
    have hqR : (n : ℝ) - r - k = q + 1 := by
      have h := congrArg (fun x : ℕ => (x : ℝ)) hq'
      rw [Nat.cast_sub (by lia : k ≤ n - r), Nat.cast_sub (by lia : r ≤ n)] at h
      simpa using h
    have hchoose := choose_step k t
    have hcat := catalan_step q
    have hnR : (n : ℝ) = 2 * (k + 1) + t := by exact_mod_cast hn
    simp only [coefficient, hq', show n - r - (k + 1) = q by lia,
      show n - (k + 1) = k + t + 1 by lia,
      show n - k = k + t + 2 by lia]
    rw [hqR, hnR]
    linear_combination
      (2 * (2 * (q : ℝ) + 1) * catalan q) * hchoose -
        (((k + t + 2).choose k : ℝ) * (t + 2) * (t + 1)) * hcat
  · rw [coefficient_zero r n (k + 1) (by lia), mul_zero]
    by_cases hz : n < 2 * k
    · rw [coefficient_zero r n k hz, mul_zero]
    · have h : n = 2 * k ∨ n = 2 * k + 1 := by lia
      rcases h with rfl | rfl <;> push_cast <;> ring

private theorem coefficient_interior (r t k : ℕ) :
    ((t : ℝ) + k + 4) * catalan (t + 1) * (r + t + 1).choose (k + 2) =
      (4 * t + 4 * k + 10 : ℝ) * catalan t * (r + t).choose (k + 2) +
        ((r : ℝ) - t - k - 4) * catalan (t + 1) * (r + t + 1).choose (k + 1) +
        (8 * t + 8 * k - 4 * r + 14 : ℝ) * catalan t * (r + t).choose (k + 1) +
        (4 * t + 4 * k - 4 * r + 4 : ℝ) * catalan t * (r + t).choose k := by
  have hc := catalan_step t
  have ha := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq (r + t) (k + 1))
  have hb := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq (r + t) k)
  simp only [Nat.choose_succ_succ] at ha hb ⊢
  push_cast at ha hb ⊢
  apply mul_left_cancel₀ (show (t : ℝ) + 2 ≠ 0 by positivity)
  linear_combination
    (((t : ℝ) + k + 4) * ((r + t).choose (k + 2) + 2 * (r + t).choose (k + 1) +
      (r + t).choose k) - r * ((r + t).choose (k + 1) + (r + t).choose k)) * hc +
      (6 * (catalan t : ℝ)) * ha + (6 * (catalan t : ℝ)) * hb

/-- The coefficient recurrence behind `row_recurrence`, for coefficients of index at least two.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPathRecurrence.lean`). -/
theorem coefficient_recurrence (r n k : ℕ) (hr : 2 * r ≤ n) :
    ((n : ℝ) - r + 4) * coefficient r (n + 3) (k + 2) =
      (4 * n - 4 * r + 10 : ℝ) * coefficient r (n + 2) (k + 2) +
        (2 * r - n - 4 : ℝ) * coefficient r (n + 2) (k + 1) +
        (8 * n - 12 * r + 14 : ℝ) * coefficient r (n + 1) (k + 1) +
        (4 * n - 8 * r + 4 : ℝ) * coefficient r n k := by
  by_cases hk : k ≤ n - r
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    obtain rfl : n = r + k + t := by lia
    simp only [coefficient, show r + k + t + 3 - (k + 2) = r + t + 1 by lia,
      show r + k + t + 2 - (k + 2) = r + t by lia,
      show r + k + t + 2 - (k + 1) = r + t + 1 by lia,
      show r + k + t + 1 - (k + 1) = r + t by lia, show r + k + t - k = r + t by lia,
      show r + k + t + 3 - r - (k + 2) = t + 1 by lia,
      show r + k + t + 2 - r - (k + 2) = t by lia,
      show r + k + t + 2 - r - (k + 1) = t + 1 by lia,
      show r + k + t + 1 - r - (k + 1) = t by lia,
      show r + k + t - r - k = t by lia]
    push_cast
    convert coefficient_interior r t k using 1 <;> ring
  · rw [coefficient_zero r (n + 3) (k + 2) (by lia),
      coefficient_zero r (n + 2) (k + 2) (by lia),
      coefficient_zero r (n + 2) (k + 1) (by lia),
      coefficient_zero r (n + 1) (k + 1) (by lia),
      coefficient_zero r n k (by lia)]
    ring

/-- The constant-coefficient case of `coefficient_recurrence`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPathRecurrence.lean`). -/
theorem coefficient_recurrence_zero (r n : ℕ) (hr : r ≤ n) :
    ((n : ℝ) - r + 4) * coefficient r (n + 3) 0 =
      (4 * n - 4 * r + 10 : ℝ) * coefficient r (n + 2) 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [coefficient, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    show r + t + 3 - r = t + 3 by lia, show r + t + 2 - r = t + 2 by lia]
  have h := catalan_step (t + 2)
  push_cast at h ⊢
  linear_combination h

/-- The linear-coefficient case of `coefficient_recurrence`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPathRecurrence.lean`). -/
theorem coefficient_recurrence_one (r n : ℕ) (hr : r ≤ n) :
    ((n : ℝ) - r + 4) * coefficient r (n + 3) 1 =
      (4 * n - 4 * r + 10 : ℝ) * coefficient r (n + 2) 1 +
        (2 * r - n - 4 : ℝ) * coefficient r (n + 2) 0 +
        (8 * n - 12 * r + 14 : ℝ) * coefficient r (n + 1) 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [coefficient, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_one_right,
    show r + t + 3 - 1 = r + t + 2 by lia,
    show r + t + 2 - 1 = r + t + 1 by lia,
    show r + t + 3 - r - 1 = t + 2 by lia,
    show r + t + 2 - r = t + 2 by lia,
    show r + t + 1 - r = t + 1 by lia]
  have h := catalan_step (t + 1)
  push_cast at h ⊢
  linear_combination ((r : ℝ) + t + 4) * h

/-- A single recurrence for every Catalan offset. The initial range is explicit.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCatalanPathRecurrence.lean`). -/
theorem row_recurrence (r n : ℕ) (hr : 2 * r ≤ n) :
    C ((n : ℝ) - r + 4) * row r (n + 3) =
      C (4 * n - 4 * r + 10 : ℝ) * row r (n + 2) +
        C (2 * r - n - 4 : ℝ) * (X * row r (n + 2)) +
        C (8 * n - 12 * r + 14 : ℝ) * (X * row r (n + 1)) +
        C (4 * n - 8 * r + 4 : ℝ) * (X * (X * row r n)) := by
  ext k
  rcases k with _ | _ | k
  · simpa only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_row,
      mul_zero, add_zero] using coefficient_recurrence_zero r n (by lia)
  · simpa only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, coeff_row,
      mul_zero, add_zero] using coefficient_recurrence_one r n (by lia)
  · simpa only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_row] using
      coefficient_recurrence r n k hr

end RealRooted.CatalanPath

namespace RealRooted.Applications.OEIS.A091156

/-- The lag-three recurrence operator for A091156. -/
@[expose] def nextRow (n : ℕ) (p q r : ℝ[X]) : ℝ[X] :=
  (C ((14 + 5 * (n : ℝ)) / (4 + (n : ℝ))) - X) * p +
    C ((14 + 8 * (n : ℝ)) / (4 + (n : ℝ))) * (X - 1) * q +
    C ((4 + 4 * (n : ℝ)) / (4 + (n : ℝ))) * (X - 1) ^ 2 * r

/-- The A091156 row polynomials, as toric contribution polynomials. -/
def polynomial (n : ℕ) : ℝ[X] :=
  toricContribution (n / 2) (n % 2) (n / 2)

/-- The rows in powers of `X - 1` are the Catalan path rows with offset zero. -/
private lemma polynomial_eq (n : ℕ) : polynomial n = (CatalanPath.row 0 n).comp (X - 1) := by
  rw [CatalanPath.row_eq_shifted 0 n (by lia), Nat.sub_zero]
  rfl

/-- Row `n` in powers of `X - 1`. -/
theorem polynomial_eq_sum (n : ℕ) :
    polynomial n = ∑ j ∈ Finset.range (n / 2 + 1),
      C (((n - j).choose j * catalan (n - j) : ℕ) : ℝ) * (X - 1) ^ j := by
  rw [polynomial, toricContribution_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftedToricContributionCoeff, show 2 * (n / 2) + n % 2 - j = n - j by lia,
    show n / 2 + n % 2 + n / 2 - j = n - j by lia]

private lemma polynomial_step (n : ℕ) :
    polynomial (n + 3) =
      nextRow n (polynomial (n + 2)) (polynomial (n + 1)) (polynomial n) := by
  have h := congrArg (fun p : ℝ[X] => p.comp (X - 1)) (CatalanPath.row_recurrence 0 n (by lia))
  simp only [add_comp, mul_comp, C_comp, X_comp, ← polynomial_eq, Nat.cast_zero, sub_zero,
    mul_zero, zero_sub] at h
  have hn : (n : ℝ) + 4 ≠ 0 := by positivity
  have hn' : 4 + (n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [h]
  apply Polynomial.funext
  intro x
  simp only [nextRow, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  field_simp
  ring

private lemma polynomial_zero : polynomial 0 = 1 := by
  simp [polynomial_eq_sum]

private lemma polynomial_one : polynomial 1 = 1 := by
  simp [polynomial_eq_sum]

private lemma polynomial_two : polynomial 2 = 1 + X := by
  simp [polynomial_eq_sum, Finset.sum_range_succ, catalan_two]
  ring

/-- Every A091156 row splits over the reals. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits := by
  match n with
  | 0 => simp [polynomial_zero]
  | 1 => simp [polynomial_one]
  | n + 2 =>
    exact (toricContribution_strictInterl_of_lt ((n + 2) / 2) ((n + 2) % 2) 0 ((n + 2) / 2)
      (by lia) (by lia) (by lia) le_rfl).1.2

/-- A sequence with the A091156 initial rows and recurrence has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence
    {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1)
    (hone : P 1 = 1)
    (htwo : P 2 = 1 + X)
    (hrec : ∀ n : ℕ, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) :
    (P n).Splits := by
  rw [sequence_eq_of_same_lag_three_recurrence (Q := polynomial) nextRow
    (hzero.trans polynomial_zero.symm) (hone.trans polynomial_one.symm)
    (htwo.trans polynomial_two.symm) hrec polynomial_step n]
  exact polynomial_splits n

end RealRooted.Applications.OEIS.A091156
