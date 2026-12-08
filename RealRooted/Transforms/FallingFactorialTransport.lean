module

public import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
import RealRooted.Recurrence.Transform

/-!
# Falling-factorial recurrence transport

For a fixed real parameter `c`, the falling-factorial transform sends
Poisson products with parameter `c` to ordinary products. The resulting
recurrence certificate identifies independently defined sequences from
their recurrences and every seed in the exceptional prefix.

The parameter may have either sign, and the factors and seed are arbitrary
real polynomials. These are algebraic identities; falling-factorial
transport does not in general preserve PF or splitting.
-/

public section

open Polynomial
open scoped BigOperators

namespace RealRooted.Poisson

/-- Identify an independently defined product recurrence as the
falling-factorial image of a Poisson recurrence. The fixed parameter `c`
is shared by the transform and every recurrence step. The function `F`
uses the relative recurrence index, and the initial identities include
every exceptional prefix row and the seed at `start`. -/
theorem eq_fallingFactorialTransform_of_starC_recurrence
    {P Q : ℕ → ℝ[X]} (c : ℝ) (start : ℕ) (F : ℕ → ℝ[X])
    (hinit : ∀ i < start + 1, Q i = fallingFactorialTransform c (P i))
    (hsource : ∀ n,
      P (start + n + 1) = starC c (F n) (P (start + n)))
    (htarget : ∀ n,
      Q (start + n + 1) = fallingFactorialTransform c (F n) * Q (start + n))
    (n : ℕ) : Q n = fallingFactorialTransform c (P n) := by
  let source : ℕ → (Fin 1 → ℝ[X]) → ℝ[X] := fun m w => starC c (F m) (w 0)
  let target : ℕ → (Fin 1 → ℝ[X]) → ℝ[X] := fun m w =>
    fallingFactorialTransform c (F m) * w 0
  have hcert :
      RecurrenceTransformCertificate (fallingFactorialTransform c) P Q start 1 source target := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      simpa [source, Nat.add_assoc] using hsource m
    · intro m
      simpa [target, Nat.add_assoc] using htarget m
    · intro i hi
      exact hinit (start + i) (by lia)
    · intro m w
      exact fallingFactorialTransform_starC c (F m) (w 0)
  exact hcert.eq_transform_of_prefix (fun i hi => hinit i (by lia)) n

/-- The transformed tail of a fixed-parameter Poisson recurrence is the
ordinary product of its transformed factors times its transformed seed.
The factors and initial polynomial need no root or sign assumptions. -/
theorem fallingFactorialTransform_eq_prod_of_starC_recurrence
    {P : ℕ → ℝ[X]} (c : ℝ) (start : ℕ) (F : ℕ → ℝ[X])
    (hrec : ∀ n,
      P (start + n + 1) = starC c (F n) (P (start + n))) (n : ℕ) :
    fallingFactorialTransform c (P (start + n)) =
      (∏ k ∈ Finset.range n, fallingFactorialTransform c (F k)) *
        fallingFactorialTransform c (P start) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show start + (n + 1) = start + n + 1 by lia,
        hrec n, fallingFactorialTransform_starC, ih, Finset.prod_range_succ]
      ring

end RealRooted.Poisson
