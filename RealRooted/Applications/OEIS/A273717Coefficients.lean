module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import RealRooted.Recurrence.ReciprocalFactorial
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# The native A273717 recurrence and its coefficients

The row at index `m` counts bargraphs of semiperimeter `m + 2`.
The recurrence and the factorial coefficient sum `a273717Coeff` are from
`sqrt-of-2/real-rooted-oeis-proofs`, `ProofsOeis/A273717.lean` at `9686881`.
Their agreement, `A273717_coeff_eq_Pc`, is proved in `A273717/Identification.lean`
through the Catalan generating function instead of a factorial telescope.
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
  have h := congrArg (fun p : ℝ[X] => p.coeff m) (A273717_rec n)
  simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_derivative] at h
  rcases m with _ | _ | m <;>
    norm_num [coeff_X_pow_mul', coeff_X_mul, coeff_derivative, Nat.cast_add] at h ⊢ <;>
    linear_combination h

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
        refine (mul_eq_zero_iff_left (by positivity : ((k : ℝ) + 5) ≠ 0)).mp ?_
        simp [A273717_coeff_succ, ih (k + 1) (by lia) m (by lia), ih k (by lia) m (by lia),
          ih k (by lia) (m - 1) (by lia)]

/-- The factorial extended by zero to negative integers. -/
def a273717Factorial (z : ℤ) : ℝ :=
  if 0 ≤ z then (Nat.factorial z.toNat : ℝ) else 0

/-- The existing reciprocal factorial, embedded in the reals. -/
def a273717ReciprocalFactorial (z : ℤ) : ℝ :=
  (reciprocalFactorial z : ℝ)

/-! ### The closed coefficient formula for `A273717` -/

/-- The factorial summand in the A273717 coefficient formula. -/
def a273717Term (m k j : ℤ) : ℝ :=
  a273717Factorial (m - k) * (2 : ℝ) ^ (m - 2 * k - j) * a273717ReciprocalFactorial j *
    a273717ReciprocalFactorial (j + 1) *
    a273717ReciprocalFactorial (k - j) * a273717ReciprocalFactorial (m - 2 * k - j)

/-- The factorial-sum coefficient formula for the native A273717 recurrence. -/
def a273717Coeff (m : ℕ) (k : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (m + 2), a273717Term (m : ℤ) k (j : ℤ)

end RealRooted.Applications.OEIS
