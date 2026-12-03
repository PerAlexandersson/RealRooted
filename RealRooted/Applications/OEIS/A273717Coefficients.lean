module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import RealRooted.Recurrence.ReciprocalFactorial
import RealRooted.Recurrence.Telescoping
import Mathlib.Tactic

/-!
# The native A273717 recurrence and its coefficients

The row at index `m` counts bargraphs of semiperimeter `m + 2`.
We retain the first factorial telescope and its coefficient endpoint from
`sqrt-of-2/real-rooted-oeis-proofs`, `ProofsOeis/A273717.lean` at `9686881`.
The cubic multiplier in the sibling application replaces the separate tail telescope.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Applications.OEIS

/-- The native derivative recurrence for the A273717 rows. -/
def A273717 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2
  | n + 2 =>
      (C (-7 * (1 / ((5 / 2) + (1 / 2) * (n : ℝ)))) * X) *
          (A273717 (n + 1)).derivative +
        (C (6 * (1 / ((5 / 2) + (1 / 2) * (n : ℝ)))) * X +
          C (-4 * (1 / ((5 / 2) + (1 / 2) * (n : ℝ)))) * X ^ 2) *
          (A273717 n).derivative +
        C ((1 / ((5 / 2) + (1 / 2) * (n : ℝ))) * (8 + 4 * (n : ℝ))) *
          A273717 (n + 1) +
        (C ((1 / ((5 / 2) + (1 / 2) * (n : ℝ))) * (-6 - 6 * (n : ℝ))) +
          C ((1 / ((5 / 2) + (1 / 2) * (n : ℝ))) * ((5 / 2) + (5 / 2) * (n : ℝ))) *
            X) * A273717 n

/-- The constant coefficient of each native row is `2^n`. -/
lemma A273717_eval_zero : ∀ n : ℕ, (A273717 n).eval 0 = (2 : ℝ) ^ n
  | 0 => by
      norm_num [A273717]
  | 1 => by
      norm_num [A273717]
  | n + 2 => by
      have h₁ := A273717_eval_zero (n + 1)
      have h₀ := A273717_eval_zero n
      simp only [A273717, eval_add, eval_mul, eval_C, eval_X, zero_mul, mul_zero,
        zero_add, add_zero, eval_pow]
      grind

/-- Cleaned recurrence: multiply through by the shared denominator `D = (n+5)/2`. -/
lemma A273717_rec (n : ℕ) :
    C ((n : ℝ) + 5) * A273717 (n + 2) =
      C (-14) * X * (A273717 (n + 1)).derivative
      + (C 12 * X + C (-8) * X ^ 2) * (A273717 n).derivative
      + C (16 + 8 * (n : ℝ)) * A273717 (n + 1)
      + (C (-12 - 12 * (n : ℝ)) + C (5 + 5 * (n : ℝ)) * X) * A273717 n := by
  rw [A273717]
  apply Polynomial.funext
  intro r
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  grind

/-- Coefficient recurrence (multiplied through by `D`). -/
lemma A273717_coeff_succ (n m : ℕ) :
    ((n : ℝ) + 5) * (A273717 (n + 2)).coeff m =
      -14 * (m : ℝ) * (A273717 (n + 1)).coeff m
      + (12 * (m : ℝ) * (A273717 n).coeff m
          - (if 2 ≤ m then 8 * ((m : ℝ) - 1) * (A273717 n).coeff (m - 1) else 0))
      + (16 + 8 * (n : ℝ)) * (A273717 (n + 1)).coeff m
      + ((-12 - 12 * (n : ℝ)) * (A273717 n).coeff m
          + (if 1 ≤ m then (5 + 5 * (n : ℝ)) * (A273717 n).coeff (m - 1) else 0)) := by
  have hrec := A273717_rec n
  have hlhs : (C ((n : ℝ) + 5) * A273717 (n + 2)).coeff m
      = ((n : ℝ) + 5) * (A273717 (n + 2)).coeff m := by grind
  rw [← hlhs, hrec]
  rw [coeff_add, coeff_add, coeff_add]
  have t1 : (C (-14 : ℝ) * X * (A273717 (n + 1)).derivative).coeff m
      = -14 * (m : ℝ) * (A273717 (n + 1)).coeff m := by
    rw [show C (-14 : ℝ) * X * (A273717 (n + 1)).derivative
        = X ^ 1 * (C (-14 : ℝ) * (A273717 (n + 1)).derivative) by ring, coeff_X_pow_mul']
    by_cases h : 1 ≤ m
    · rw [ite_eq_left h, coeff_C_mul, coeff_derivative, show m - 1 + 1 = m by lia, Nat.cast_sub h]
      grind
    · simp_all
  have t2 : ((C (12 : ℝ) * X + C (-8 : ℝ) * X ^ 2) * (A273717 n).derivative).coeff m
      = 12 * (m : ℝ) * (A273717 n).coeff m
        - (if 2 ≤ m then 8 * ((m : ℝ) - 1) * (A273717 n).coeff (m - 1) else 0) := by
    rw [add_mul, coeff_add]
    have a : (C (12 : ℝ) * X * (A273717 n).derivative).coeff m
        = 12 * (m : ℝ) * (A273717 n).coeff m := by
      rw [show C (12 : ℝ) * X * (A273717 n).derivative
          = X ^ 1 * (C (12 : ℝ) * (A273717 n).derivative) by ring, coeff_X_pow_mul']
      by_cases h : 1 ≤ m
      · rw [ite_eq_left h, coeff_C_mul, coeff_derivative, show m - 1 + 1 = m by lia, Nat.cast_sub h]
        grind
      · simp_all
    have b : (C (-8 : ℝ) * X ^ 2 * (A273717 n).derivative).coeff m
        = -(if 2 ≤ m then 8 * ((m : ℝ) - 1) * (A273717 n).coeff (m - 1) else 0) := by
      rw [show C (-8 : ℝ) * X ^ 2 * (A273717 n).derivative
          = X ^ 2 * (C (-8 : ℝ) * (A273717 n).derivative) by ring, coeff_X_pow_mul']
      by_cases h : 2 ≤ m
      · rw [ite_eq_left h, ite_eq_left h, coeff_C_mul, coeff_derivative,
          show m - 2 + 1 = m - 1 by lia]
        have hc : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
          have : 2 ≤ m := h
          push_cast [Nat.cast_sub this]; ring
        grind
      · grind
    grind
  have t3 : (C (16 + 8 * (n : ℝ)) * A273717 (n + 1)).coeff m
      = (16 + 8 * (n : ℝ)) * (A273717 (n + 1)).coeff m := by grind
  have t4 : ((C (-12 - 12 * (n : ℝ)) + C (5 + 5 * (n : ℝ)) * X) * A273717 n).coeff m
      = (-12 - 12 * (n : ℝ)) * (A273717 n).coeff m
        + (if 1 ≤ m then (5 + 5 * (n : ℝ)) * (A273717 n).coeff (m - 1) else 0) := by
    rw [add_mul, coeff_add, coeff_C_mul]
    congr 1
    rw [show C (5 + 5 * (n : ℝ)) * X * A273717 n
        = X ^ 1 * (C (5 + 5 * (n : ℝ)) * A273717 n) by ring, coeff_X_pow_mul']
    grind
  simp_all

/-- Coefficients strictly above `n/2` vanish. -/
lemma A273717_above : ∀ n : ℕ, ∀ m, n / 2 < m → (A273717 n).coeff m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro m hm; rw [A273717]; exact coeff_eq_zero_of_natDegree_lt (by simpa using hm)
    | 1 => intro m hm; rw [A273717, show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm, coeff_C,
             ite_eq_right (by lia)]
    | (k + 2) =>
        intro m hm
        have hk1 : (A273717 (k + 1)).coeff m = 0 := ih (k + 1) (by lia) m (by lia)
        have hk : (A273717 k).coeff m = 0 := ih k (by lia) m (by lia)
        have hk' : (A273717 k).coeff (m - 1) = 0 := ih k (by lia) (m - 1) (by lia)
        have hkey := A273717_coeff_succ k m
        rw [hk1, hk, hk', ite_eq_left (by lia : 1 ≤ m)] at hkey
        have h5 : ((k : ℝ) + 5) ≠ 0 := by positivity
        simp_all

/-- The factorial extended by zero to negative integers. -/
def a273717Factorial (z : ℤ) : ℝ :=
  if 0 ≤ z then (Nat.factorial z.toNat : ℝ) else 0

/-- The existing reciprocal factorial, embedded in the reals. -/
def a273717ReciprocalFactorial (z : ℤ) : ℝ :=
  (reciprocalFactorial z : ℝ)

private lemma a273717Factorial_neg {z : ℤ} (hz : z < 0) : a273717Factorial z = 0 :=
  ite_eq_right (by lia)

private lemma a273717ReciprocalFactorial_neg {z : ℤ} (hz : z < 0) :
    a273717ReciprocalFactorial z = 0 := by
  simp [a273717ReciprocalFactorial, reciprocalFactorial_of_neg hz]

private lemma a273717ReciprocalFactorial_eq_reciprocalFactorial (z : ℤ) :
    a273717ReciprocalFactorial z = (reciprocalFactorial z : ℝ) := by
  rfl

private lemma a273717ReciprocalFactorial_shift (z : ℤ) :
    a273717ReciprocalFactorial z = ((z : ℝ) + 1) * a273717ReciprocalFactorial (z + 1) := by
  rw [a273717ReciprocalFactorial_eq_reciprocalFactorial,
    a273717ReciprocalFactorial_eq_reciprocalFactorial]
  exact_mod_cast (by simpa using reciprocalFactorial_sub_nat (z + 1) 1)

private lemma a273717Factorial_shift {z : ℤ} (hz : 0 ≤ z) :
    a273717Factorial (z + 1) = ((z : ℝ) + 1) * a273717Factorial z := by
  have h1 : (z + 1).toNat = z.toNat + 1 := by lia
  have hc : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    exact_mod_cast congrArg (fun w : ℤ => (w : ℝ)) (Int.toNat_of_nonneg hz)
  rw [a273717Factorial, a273717Factorial, ite_eq_left hz,
    ite_eq_left (by lia : (0 : ℤ) ≤ z + 1), h1,
    Nat.factorial_succ]
  push_cast
  rw [hc]

/-! ### The closed coefficient formula for `A273717` -/

/-- The factorial summand in the A273717 coefficient formula. -/
def a273717Term (m k j : ℤ) : ℝ :=
  a273717Factorial (m - k) * (2 : ℝ) ^ (m - 2 * k - j) * a273717ReciprocalFactorial j *
    a273717ReciprocalFactorial (j + 1) *
    a273717ReciprocalFactorial (k - j) * a273717ReciprocalFactorial (m - 2 * k - j)

private lemma a273717Term_zero_of_lt {m k j : ℤ} (h : k < j ∨ m < k) :
    a273717Term m k j = 0 := by
  rcases h with h | h
  · rw [a273717Term, a273717ReciprocalFactorial_neg (by lia : k - j < 0)]; ring
  · rw [a273717Term, a273717Factorial_neg (by lia : m - k < 0)]; ring

private lemma a273717Term_zero_of_two_lt {m k j : ℤ} (hj : 0 ≤ j) (h : m < 2 * k) :
    a273717Term m k j = 0 := by
  rw [a273717Term, a273717ReciprocalFactorial_neg (by lia : m - 2 * k - j < 0)]; ring

/-- The first-telescope coefficient formula for the native A273717 recurrence. -/
def a273717Coeff (m : ℕ) (k : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (m + 2), a273717Term (m : ℤ) k (j : ℤ)

private lemma a273717Coeff_eq_sum_range (m : ℕ) (k : ℤ) {B : ℕ} (hB : m + 2 ≤ B) :
    a273717Coeff m k = ∑ j ∈ Finset.range B, a273717Term (m : ℤ) k (j : ℤ) := by
  have hsub : Finset.range (m + 2) ⊆ Finset.range B := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    lia
  rw [a273717Coeff]
  refine Finset.sum_subset hsub ?_
  intro x _ hxs
  have hx' : m + 2 ≤ x := by simpa using hxs
  refine a273717Term_zero_of_lt ?_
  rcases le_or_gt k (m : ℤ) with h | h
  · exact Or.inl (by exact_mod_cast lt_of_le_of_lt h (by exact_mod_cast (by lia : m < x)))
  · exact Or.inr h

private lemma a273717Coeff_zero_of_two_lt (m : ℕ) {k : ℤ} (h : (m : ℤ) < 2 * k) :
    a273717Coeff m k = 0 := by
  refine Finset.sum_eq_zero ?_
  intro x _
  exact a273717Term_zero_of_two_lt (by positivity) h

private lemma a273717Coeff_zero_of_neg (m : ℕ) {k : ℤ} (h : k < 0) : a273717Coeff m k = 0 := by
  refine Finset.sum_eq_zero ?_
  intro x _
  exact a273717Term_zero_of_lt (Or.inl (lt_of_lt_of_le h (by positivity)))

private def A273717Pg (m k j : ℤ) : ℝ :=
  -24 * ((m : ℝ) + 1 - (k : ℝ)) * a273717Factorial (m - k) * (2 : ℝ) ^ (m - 2 * k - j) *
    a273717ReciprocalFactorial (j - 1) * a273717ReciprocalFactorial j *
    a273717ReciprocalFactorial (k - j) * a273717ReciprocalFactorial (m - 2 * k - j + 2)

/-- The common atom product appearing in every term of the Gosper certificate. -/
private def A273717Pat (m k j : ℤ) : ℝ :=
  a273717Factorial (m - k) * (2 : ℝ) ^ (m - 2 * k - j) * a273717ReciprocalFactorial (j + 1) ^ 2 *
    a273717ReciprocalFactorial (k - j) * a273717ReciprocalFactorial (m - 2 * k - j + 2)

private lemma A273717pow_two (m k j : ℤ) :
    (2 : ℝ) ^ (m - 2 * k - j + 2) = 4 * (2 : ℝ) ^ (m - 2 * k - j) := by
  rw [zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)]; norm_num; ring

private lemma A273717pow_one (m k j : ℤ) :
    (2 : ℝ) ^ (m - 2 * k - j + 1) = 2 * (2 : ℝ) ^ (m - 2 * k - j) := by
  rw [zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)]; norm_num; ring

private lemma A273717pow_neg (m k j : ℤ) :
    (2 : ℝ) ^ (m - 2 * k - j - 1) = (2 : ℝ) ^ (m - 2 * k - j) / 2 := by
  rw [zpow_sub₀ (two_ne_zero : (2:ℝ) ≠ 0)]; norm_num

private lemma a273717Term_expand0 (m k j : ℤ) :
    a273717Term m k j =
      ((j : ℝ) + 1) * ((m : ℝ) + 1 - 2 * k - j) * ((m : ℝ) + 2 - 2 * k - j) *
        A273717Pat m k j := by
  rw [a273717Term, A273717Pat, a273717ReciprocalFactorial_shift j,
    a273717ReciprocalFactorial_shift (m - 2 * k - j),
    a273717ReciprocalFactorial_shift (m - 2 * k - j + 1),
    show m - 2 * k - j + 1 + 1 = m - 2 * k - j + 2 from by ring]
  push_cast
  ring

private lemma a273717Term_expand1 (m k j : ℤ) (hkm : k ≤ m) :
    a273717Term (m + 1) k j =
      2 * ((m : ℝ) + 1 - k) * ((j : ℝ) + 1) * ((m : ℝ) + 2 - 2 * k - j) *
        A273717Pat m k j := by
  rw [a273717Term, A273717Pat,
    show m + 1 - k = m - k + 1 from by ring,
    show m + 1 - 2 * k - j = m - 2 * k - j + 1 from by ring,
    a273717Factorial_shift (by lia : (0:ℤ) ≤ m - k), a273717ReciprocalFactorial_shift j,
    a273717ReciprocalFactorial_shift (m - 2 * k - j + 1),
    show m - 2 * k - j + 1 + 1 = m - 2 * k - j + 2 from by ring,
    A273717pow_one]
  push_cast
  ring

private lemma a273717Term_expand2 (m k j : ℤ) (hkm : k ≤ m) :
    a273717Term (m + 2) k j =
      4 * ((m : ℝ) + 2 - k) * ((m : ℝ) + 1 - k) * ((j : ℝ) + 1) *
        A273717Pat m k j := by
  rw [a273717Term, A273717Pat,
    show m + 2 - k = m - k + 1 + 1 from by ring,
    show m + 2 - 2 * k - j = m - 2 * k - j + 2 from by ring,
    a273717Factorial_shift (by lia : (0:ℤ) ≤ m - k + 1),
    a273717Factorial_shift (by lia : (0:ℤ) ≤ m - k), a273717ReciprocalFactorial_shift j,
    A273717pow_two]
  push_cast
  ring

private lemma a273717Term_expand3 (m k j : ℤ) (hkm : k ≤ m) :
    a273717Term m (k - 1) j =
      4 * ((m : ℝ) + 1 - k) * ((j : ℝ) + 1) * ((k : ℝ) - j) *
        A273717Pat m k j := by
  rw [a273717Term, A273717Pat,
    show m - (k - 1) = m - k + 1 from by ring,
    show m - 2 * (k - 1) - j = m - 2 * k - j + 2 from by ring,
    show k - 1 - j = k - j - 1 from by ring,
    a273717Factorial_shift (by lia : (0:ℤ) ≤ m - k), a273717ReciprocalFactorial_shift j,
    a273717ReciprocalFactorial_shift (k - j - 1), show k - j - 1 + 1 = k - j from by ring,
    A273717pow_two]
  push_cast
  ring

private lemma A273717Pg_expand (m k j : ℤ) :
    A273717Pg m k j =
      -24 * ((m : ℝ) + 1 - k) * (j : ℝ) * ((j : ℝ) + 1) ^ 2 * A273717Pat m k j := by
  rw [A273717Pg, A273717Pat, a273717ReciprocalFactorial_shift (j - 1),
    show j - 1 + 1 = j from by ring,
    a273717ReciprocalFactorial_shift j]
  push_cast
  ring

private lemma A273717Pg_expand_succ (m k j : ℤ) :
    A273717Pg m k (j + 1) =
      -12 * ((m : ℝ) + 1 - k) * ((j : ℝ) + 1) * ((k : ℝ) - j) * ((m : ℝ) + 2 - 2 * k - j) *
        A273717Pat m k j := by
  rw [A273717Pg, A273717Pat,
    show m - 2 * k - (j + 1) = m - 2 * k - j - 1 from by ring,
    show j + 1 - 1 = j from by ring,
    show k - (j + 1) = k - j - 1 from by ring,
    show m - 2 * k - j - 1 + 2 = m - 2 * k - j + 1 from by ring,
    a273717ReciprocalFactorial_shift j, a273717ReciprocalFactorial_shift (k - j - 1),
    show k - j - 1 + 1 = k - j from by ring,
    a273717ReciprocalFactorial_shift (m - 2 * k - j + 1),
    show m - 2 * k - j + 1 + 1 = m - 2 * k - j + 2 from by ring,
    A273717pow_neg]
  push_cast
  ring

private lemma A273717Pstep (m k j : ℤ) (hkm : k ≤ m) :
    ((m : ℝ) + 5) * a273717Term (m + 2) k j
      - (16 + 8 * (m : ℝ) - 14 * (k : ℝ)) * a273717Term (m + 1) k j
      - (12 * (k : ℝ) - 12 - 12 * (m : ℝ)) * a273717Term m k j
      - (13 + 5 * (m : ℝ) - 8 * (k : ℝ)) * a273717Term m (k - 1) j
    = A273717Pg m k (j + 1) - A273717Pg m k j := by
  rw [a273717Term_expand2 m k j hkm, a273717Term_expand1 m k j hkm,
    a273717Term_expand3 m k j hkm, a273717Term_expand0 m k j,
    A273717Pg_expand_succ, A273717Pg_expand]
  ring

private lemma A273717Pg_zero_of_zero (m k : ℤ) : A273717Pg m k 0 = 0 := by
  rw [A273717Pg, show (0 : ℤ) - 1 = -1 from by ring,
    a273717ReciprocalFactorial_neg (by norm_num : (-1 : ℤ) < 0)]
  ring

private lemma A273717Pg_zero_of_lt (m k j : ℤ) (h : k < j) : A273717Pg m k j = 0 := by
  rw [A273717Pg, a273717ReciprocalFactorial_neg (by lia : k - j < 0)]
  ring

private lemma a273717Coeff_rec (m : ℕ) (k : ℤ) (hkm : k ≤ (m : ℤ)) :
    ((m : ℝ) + 5) * a273717Coeff (m + 2) k
      = (16 + 8 * (m : ℝ) - 14 * (k : ℝ)) * a273717Coeff (m + 1) k
        + (12 * (k : ℝ) - 12 - 12 * (m : ℝ)) * a273717Coeff m k
        + (13 + 5 * (m : ℝ) - 8 * (k : ℝ)) * a273717Coeff m (k - 1) := by
  have hs2 : a273717Coeff (m + 2) k
      = ∑ j ∈ Finset.range (m + 4), a273717Term ((m : ℤ) + 2) k (j : ℤ) := by
    rw [a273717Coeff]
    refine Finset.sum_congr rfl ?_
    intro x _
    push_cast
    rfl
  have hs1 : a273717Coeff (m + 1) k
      = ∑ j ∈ Finset.range (m + 4), a273717Term ((m : ℤ) + 1) k (j : ℤ) := by
    rw [a273717Coeff_eq_sum_range (m + 1) k (by lia : m + 1 + 2 ≤ m + 4)]
    refine Finset.sum_congr rfl ?_
    intro x _
    push_cast
    rfl
  have hs0 : a273717Coeff m k
      = ∑ j ∈ Finset.range (m + 4), a273717Term (m : ℤ) k (j : ℤ) :=
    a273717Coeff_eq_sum_range m k (by lia)
  have hs0' : a273717Coeff m (k - 1)
      = ∑ j ∈ Finset.range (m + 4), a273717Term (m : ℤ) (k - 1) (j : ℤ) :=
    a273717Coeff_eq_sum_range m (k - 1) (by lia)
  have key : ∑ j ∈ Finset.range (m + 4),
      (((m : ℝ) + 5) * a273717Term ((m : ℤ) + 2) k (j : ℤ)
        - (16 + 8 * (m : ℝ) - 14 * (k : ℝ)) * a273717Term ((m : ℤ) + 1) k (j : ℤ)
        - (12 * (k : ℝ) - 12 - 12 * (m : ℝ)) * a273717Term (m : ℤ) k (j : ℤ)
        - (13 + 5 * (m : ℝ) - 8 * (k : ℝ)) * a273717Term (m : ℤ) (k - 1) (j : ℤ)) = 0 := by
    refine sum_range_eq_zero_of_certificate _
      (fun j : ℕ => A273717Pg (m : ℤ) k (j : ℤ)) (m + 4) ?_ ?_ ?_
    · intro j _
      simpa only [Nat.cast_add, Nat.cast_one, Int.cast_natCast] using
        A273717Pstep (m : ℤ) k (j : ℤ) hkm
    · simpa using A273717Pg_zero_of_zero (m : ℤ) k
    · apply A273717Pg_zero_of_lt
      push_cast
      lia
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  rw [hs2, hs1, hs0, hs0']
  linarith [key]

/-! ### Agreement of the closed formula with the recurrence -/

private lemma A273717_two_eq : A273717 2 = 4 + X := by
  apply Polynomial.funext
  intro r
  simp only [A273717, one_div, CharP.cast_eq_zero, mul_zero, add_zero, inv_div,
    neg_mul, map_neg, map_mul, derivative_ofNat, derivative_one, zero_add, sub_zero,
    mul_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_mul_div_cancel₀',
    div_self, map_one, one_mul, mul_one, eval_add, eval_mul, eval_C, eval_ofNat,
    eval_neg, eval_X]
  grind

private lemma A273717_three_eq : A273717 3 = 8 + 5 * X := by
  apply Polynomial.funext
  intro r
  simp only [A273717, one_div, Nat.cast_one, mul_one, neg_mul, map_neg, map_mul,
    CharP.cast_eq_zero, mul_zero, add_zero, inv_div, derivative_ofNat, derivative_one,
    zero_add, sub_zero, mul_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    div_mul_div_cancel₀', div_self, map_one, one_mul, derivative_mul,
    derivative_C, zero_mul, neg_zero, derivative_X, map_add, map_sub,
    add_halves, eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_ofNat, eval_sub]
  grind

private lemma A273717_coeff_eq_Pc_small (m : ℕ) (hm : m ≤ 3) (k : ℕ) :
    (A273717 m).coeff k = a273717Coeff m (k : ℤ) := by
  match k with
  | 0 =>
      interval_cases m
      · rw [A273717]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
      · rw [A273717]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
      · rw [A273717_two_eq]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
      · rw [A273717_three_eq]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
  | 1 =>
      interval_cases m
      · rw [A273717]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
      · rw [A273717]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
      · rw [A273717_two_eq]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
      · rw [A273717_three_eq]
        norm_num [a273717Coeff, Finset.sum_range_succ, a273717Term, a273717Factorial,
          a273717ReciprocalFactorial, reciprocalFactorial,
          Nat.factorial, Polynomial.coeff_one,
          show ((0 : ℤ)).toNat = 0 from rfl, show ((1 : ℤ)).toNat = 1 from rfl,
          show ((2 : ℤ)).toNat = 2 from rfl, show ((3 : ℤ)).toNat = 3 from rfl]
  | (k + 2) =>
      rw [A273717_above m (k + 2) (by lia),
        a273717Coeff_zero_of_two_lt m (by push_cast; lia)]

/-- The native recurrence agrees with its factorial coefficient sum. -/
lemma A273717_coeff_eq_Pc : ∀ (m k : ℕ),
    (A273717 m).coeff k = a273717Coeff m (k : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact A273717_coeff_eq_Pc_small 0 (by lia)
    | 1 => exact A273717_coeff_eq_Pc_small 1 (by lia)
    | 2 => exact A273717_coeff_eq_Pc_small 2 (by lia)
    | 3 => exact A273717_coeff_eq_Pc_small 3 (by lia)
    | (n + 4) =>
        intro k
        by_cases hk : k ≤ n + 2
        · have hrec := A273717_coeff_succ (n + 2) k
          have hPrec := a273717Coeff_rec (n + 2) (k : ℤ) (by exact_mod_cast hk)
          have h1 : (A273717 (n + 3)).coeff k = a273717Coeff (n + 3) (k : ℤ) :=
            ih (n + 3) (by lia) k
          have h2 : (A273717 (n + 2)).coeff k = a273717Coeff (n + 2) (k : ℤ) :=
            ih (n + 2) (by lia) k
          have h5 : ((n : ℝ) + 2 + 5) ≠ 0 := by positivity
          simp only [show n + 2 + 2 = n + 4 by lia, show n + 2 + 1 = n + 3 by lia] at hrec hPrec
          refine mul_left_cancel₀ h5 ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · rw [ite_eq_right (by lia), ite_eq_right (by lia)] at hrec
            push_cast at hrec hPrec h1 h2 ⊢
            rw [a273717Coeff_zero_of_neg (n + 2) (show (-1 : ℤ) < 0 by norm_num)] at hPrec
            rw [hrec, hPrec, h1, h2]
            ring
          · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by lia⟩
            have h3 : (A273717 (n + 2)).coeff t = a273717Coeff (n + 2) (t : ℤ) :=
              ih (n + 2) (by lia) t
            rw [ite_eq_left (by lia : 1 ≤ t + 1)] at hrec
            rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring] at hPrec
            rw [show t + 1 - 1 = t by lia] at hrec
            rcases Nat.eq_zero_or_pos t with rfl | ht0
            · rw [ite_eq_right (by lia)] at hrec
              push_cast at hrec hPrec h1 h2 h3 ⊢
              rw [hrec, hPrec, h1, h2, h3]
              ring
            · rw [ite_eq_left (by lia : 2 ≤ t + 1)] at hrec
              push_cast at hrec hPrec h1 h2 h3 ⊢
              rw [hrec, hPrec, h1, h2, h3]
              ring
        · rw [A273717_above (n + 4) k (by lia),
            a273717Coeff_zero_of_two_lt (n + 4) (by push_cast; lia)]

end RealRooted.Applications.OEIS
