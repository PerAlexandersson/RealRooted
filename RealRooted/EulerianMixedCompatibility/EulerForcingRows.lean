module

public import RealRooted.EulerianMixedCompatibility.Insertion
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Constant-anchored Euler rows and their deflation

The parameter family in the application of the unpublished A157012 short-proof
manuscript is `P₀ = 1`, `Pₙ₊₁ = E(cₙ,n) Pₙ + 1 - cₙ`.
The ordinary OEIS A157012 rows have `cₙ = 2`. The deflated rows satisfy a
positive-forcing Euler recurrence.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.EulerForcing

/-- Euler insertion rows with constant coefficient anchored at one. -/
def row (c : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => eulerInsertionStep (c n) n (row c n) + C (1 - c n)

/-- The nonconstant part of an anchored Euler row, divided by `X`. -/
def deflatedRow (c : ℕ → ℝ) (n : ℕ) : ℝ[X] := (row c n).divX

/-- Every anchored Euler row has constant coefficient one. -/
theorem row_coeff_zero (c : ℕ → ℝ) (n : ℕ) : (row c n).coeff 0 = 1 := by
  induction n with
  | zero => simp [row]
  | succ n ih => simp [row, ih]

/-- The defining factorization of the deflated row, including rank zero. -/
theorem row_eq_one_add_X_mul (c : ℕ → ℝ) (n : ℕ) :
    row c n = 1 + X * deflatedRow c n := by
  have h := X_mul_divX_add (row c n)
  rw [row_coeff_zero, C_1] at h
  exact h.symm.trans (add_comm _ _)

/-- The first anchored row is independent of the boundary parameter. -/
theorem row_one (c : ℕ → ℝ) : row c 1 = 1 + X := by
  simp only [row, eulerInsertionStep, derivative_one, mul_zero, sub_zero, add_zero,
    mul_one, Nat.cast_zero, zero_add, C_1, one_mul]
  rw [map_sub, C_1]
  ring

/-- Exact degree and positive leading coefficient of all anchored Euler rows. -/
theorem row_degree_pos (c : ℕ → ℝ) (n : ℕ) :
    (row c n).natDegree = n ∧ HasPosLeadingCoeff (row c n) := by
  induction n with
  | zero => simp [row, HasPosLeadingCoeff]
  | succ n ih =>
    have he := eulerInsertionStep_degree_pos (c := c n) (d := n) ih.1.le ih.2
    have hlt : (C (1 - c n) : ℝ[X]).degree <
        (eulerInsertionStep (c n) n (row c n)).degree := by
      apply lt_of_le_of_lt degree_C_le
      rw [degree_eq_natDegree he.2.ne_zero, he.1, ih.1]
      exact_mod_cast Nat.zero_lt_succ n
    exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans (by lia),
      by simpa only [row, HasPosLeadingCoeff, leadingCoeff_add_of_degree_lt' hlt]
        using he.2⟩

/-- Nonnegative boundary parameters give nonnegative anchored row coefficients. -/
theorem row_hasNonnegCoeffs {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    HasNonnegCoeffs (row c n) := by
  induction n with
  | zero => exact hasNonnegCoeffs_one
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [row_coeff_zero]; positivity
    | succ k =>
      have hn := ih.eulerInsertionStep (hc n) (row_degree_pos c n).1.le (k + 1)
      simpa only [row, coeff_add, coeff_C, Nat.succ_ne_zero, ite_false, add_zero] using hn

/-- The deflated recurrence has positive constant forcing `n + 1`. -/
theorem deflatedRow_succ (c : ℕ → ℝ) (n : ℕ) :
    deflatedRow c (n + 1) =
      (C (c n + 1) + C (n : ℝ) * X) * deflatedRow c n +
        X * (1 - X) * (deflatedRow c n).derivative + C ((n : ℝ) + 1) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  have he := row_eq_one_add_X_mul c (n + 1)
  rw [row, eulerInsertionStep_eq, row_eq_one_add_X_mul c n] at he
  simp only [derivative_add, derivative_one, derivative_mul, derivative_X,
    zero_add, one_mul] at he
  simp only [map_add, map_sub, map_one] at he ⊢
  linear_combination -he

/-- The deflated seed is the constant polynomial one. -/
theorem deflatedRow_one (c : ℕ → ℝ) : deflatedRow c 1 = 1 := by
  simp only [deflatedRow, row_one, divX_add, divX_one, zero_add]
  ext k
  simp [coeff_divX, coeff_X, coeff_one]

/-- The first nonconstant deflated row. -/
theorem deflatedRow_two (c : ℕ → ℝ) :
    deflatedRow c 2 = X + C (c 1 + 3) := by
  change deflatedRow c (1 + 1) = X + C (c 1 + 3)
  rw [deflatedRow_succ, deflatedRow_one]
  simp only [derivative_one, mul_zero, add_zero, mul_one, Nat.cast_one, C_1, one_mul]
  simp only [map_add, map_ofNat, map_one]
  ring

/-- Exact degree of a nonzero-rank deflated row. -/
theorem deflatedRow_natDegree (c : ℕ → ℝ) (n : ℕ) :
    (deflatedRow c n).natDegree = n - 1 := by
  rw [deflatedRow, natDegree_divX_eq_natDegree_tsub_one, (row_degree_pos c n).1]

/-- Every positive-rank deflated row has positive leading coefficient. -/
theorem deflatedRow_hasPosLeadingCoeff (c : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    HasPosLeadingCoeff (deflatedRow c n) := by
  have h := row_eq_one_add_X_mul c n
  have hnonzero : deflatedRow c n ≠ 0 := by
    intro hz
    have hdeg := congrArg natDegree h
    simp only [hz, mul_zero, add_zero, natDegree_one, (row_degree_pos c n).1] at hdeg
    exact hn hdeg
  have hlt : (1 : ℝ[X]).degree < (X * deflatedRow c n).degree := by
    apply degree_lt_degree
    rw [natDegree_one, natDegree_X_mul hnonzero]
    lia
  have hp := (row_degree_pos c n).2
  rw [h] at hp
  simpa only [HasPosLeadingCoeff, leadingCoeff_add_of_degree_lt hlt,
    leadingCoeff_mul, leadingCoeff_X, one_mul] using hp

/-- Deflation retains coefficient nonnegativity. -/
theorem deflatedRow_hasNonnegCoeffs {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    HasNonnegCoeffs (deflatedRow c n) :=
  fun k => by simpa only [deflatedRow, coeff_divX] using row_hasNonnegCoeffs hc n (k + 1)

/-- The positive-rank deflated rows have positive constant terms. -/
theorem deflatedRow_eval_zero_pos {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    {n : ℕ} (hn : n ≠ 0) : 0 < (deflatedRow c n).eval 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [deflatedRow_succ]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_mul]
  have hnn : 0 ≤ (deflatedRow c m).eval 0 := by
    simpa only [← coeff_zero_eq_eval_zero] using deflatedRow_hasNonnegCoeffs hc m 0
  have hprod := mul_nonneg (by linarith [hc m] : 0 ≤ c m + 1) hnn
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Boundary parameters at least two make the deflated constant terms triple. -/
theorem deflatedRow_eval_zero_growth {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) (n : ℕ) :
    3 * (deflatedRow c n).eval 0 ≤ (deflatedRow c (n + 1)).eval 0 := by
  rw [deflatedRow_succ]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_mul]
  have hnn : 0 ≤ (deflatedRow c n).eval 0 := by
    simpa only [← coeff_zero_eq_eval_zero] using
      deflatedRow_hasNonnegCoeffs (fun k => (by linarith [hc k])) n 0
  nlinarith [hc n, Nat.cast_nonneg (α := ℝ) n]

end RealRooted.EulerForcing
