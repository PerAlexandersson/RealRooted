/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic

/-!
# Extra lemmas about casts of binomial coefficients

This file contains small compatibility lemmas for `Mathlib.Data.Nat.Choose.Cast`.
-/

public section

namespace Nat

/-- A binomial coefficient remains nonzero after casting to a characteristic-zero
target. -/
theorem cast_choose_ne_zero {R : Type*} [AddMonoidWithOne R] [CharZero R]
    {n k : ℕ} (h : k ≤ n) : (Nat.choose n k : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_ne_zero h)

/-- Casted form of `Nat.choose_succ_right_eq`. -/
theorem cast_choose_succ_right_eq {R : Type*} [NonAssocSemiring R] (n k : ℕ) :
    (Nat.choose n (k + 1) : R) * (k + 1 : R) =
      (Nat.choose n k : R) * (n - k : R) := by
  simpa [Nat.cast_mul] using
    congrArg (fun m : ℕ => (m : R)) (Nat.choose_succ_right_eq n k)

/-- Ratio form of `Nat.choose_succ_right_eq` over a field of characteristic zero; both sides
vanish when `n < k`. -/
theorem cast_choose_succ_eq_div_mul {R : Type*} [Field R] [CharZero R] (n k : ℕ) :
    (n.choose (k + 1) : R) = ((n : R) - k) / (k + 1) * n.choose k := by
  rcases le_or_gt k n with h | h
  · have := congrArg (fun m : ℕ => (m : R)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_add_one_ne_zero k)]
    linear_combination this
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by lia : n < k + 1)]

/-- Casted form of `Nat.add_one_mul_choose_eq`, rewritten with Pascal's identity. -/
theorem cast_add_one_mul_choose_eq {R : Type*} [CommSemiring R] (n k : ℕ) :
    ((n + 1 : ℕ) : R) * (Nat.choose n k : R) =
      ((k + 1 : ℕ) : R) *
        ((Nat.choose n k : R) + (Nat.choose n (k + 1) : R)) := by
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ,
    mul_comm] using
    congrArg (fun m : ℕ => (m : R)) (Nat.add_one_mul_choose_eq n k)

/-- Casted adjacent binomial determinant identity. -/
theorem cast_choose_sq_sub_choose_pred_mul_choose_succ_eq
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [CharZero R]
    {n k : ℕ} (hkpos : 0 < k) (hkn : k ≤ n) :
    (Nat.choose n k : R) ^ 2 -
        (Nat.choose n (k - 1) : R) * (Nat.choose n (k + 1) : R) =
      (Nat.choose n k : R) * (Nat.choose (n + 1) k : R) / (k + 1 : R) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  have h1 := cast_choose_succ_right_eq (R := R) n j
  have h2 := cast_choose_succ_right_eq (R := R) n (j + 1)
  have h3 : ((n - j : ℕ) : R) = ((n - (j + 1) : ℕ) : R) + 1 := by
    exact_mod_cast (by lia : n - j = n - (j + 1) + 1)
  rw [Nat.add_sub_cancel, Nat.choose_succ_succ', eq_div_iff (by positivity)]
  push_cast at h2 ⊢
  linear_combination (Nat.choose n (j + 1) : R) * h1 - (Nat.choose n j : R) * h2 +
    (Nat.choose n (j + 1) : R) * (Nat.choose n j : R) * h3

/-- Casted descending factorial of length three. -/
theorem cast_descFactorial_three {R : Type*} [CommRing R] (n : ℕ) :
    (n.descFactorial 3 : R) = n * (n - 1) * (n - 2) := by
  rcases n with (_ | _ | _ | n) <;>
    simp [descFactorial]
  ring

/-- Casted form of `Nat.choose n 3`. -/
theorem cast_choose_three {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (Nat.choose n 3 : R) = n * (n - 1) * (n - 2) / 6 := by
  rw [← cast_descFactorial_three, descFactorial_eq_factorial_mul_choose]
  norm_num [factorial]

end Nat
