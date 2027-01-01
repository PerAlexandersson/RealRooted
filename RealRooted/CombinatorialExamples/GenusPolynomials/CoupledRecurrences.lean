module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
import RealRooted.Recurrence.Uniqueness
import Mathlib.Tactic

/-!
# Coupled recurrence identities

We derive the two wheel--prism identities in Shi-Mei Ma, *Interlacing of genus
polynomials for iterated 3-wheels and 3-prisms*, arXiv:2612.06072, Section 3.
The polynomials are defined by recurrence; their identification with embedding
counts is in the paper and is not formalized. These identities connect the
GMTW conjecture with the prism case of Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- A relation `F (n + 2) = a W (n + 1) + b P (n + 1) + c P n` between solutions of the common
wheel--prism recurrence is propagated from three initial values. -/
private theorem coupled_of_base {F : ℕ → ℝ[X]} (hF : ∀ n, F (n + 3) = (1 + 144 * X) * F (n + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * F (n + 1) - 5832 * X ^ 3 * (1 - 11 * X) * F n)
    (a b c : ℝ[X])
    (hbase : ∀ k < 3, F (k + 2) - (a * wheel (k + 1) + b * prism (k + 1) + c * prism k) = 0)
    (n : ℕ) : F (n + 2) = a * wheel (n + 1) + b * prism (n + 1) + c * prism n := by
  let H := fun n => F (n + 2) - (a * wheel (n + 1) + b * prism (n + 1) + c * prism n)
  have hrec : ∀ k, H (k + 3) = (1 + 144 * X) * H (k + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * H (k + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * H k := by
    intro k
    dsimp [H]
    simp only [Nat.add_assoc]
    rw [show k + 5 = (k + 2) + 3 by lia, hF,
      show k + 4 = (k + 1) + 3 by lia, wheel_add_three, prism_add_three,
      prism_add_three k]
    simp only [Nat.add_assoc]
    ring
  exact sub_eq_zero.mp (sequence_eq_of_same_lag_three_recurrence (Q := fun _ => 0)
    (fun _ f₂ f₁ f₀ => (1 + 144 * X) * f₂ +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * f₁ -
      5832 * X ^ 3 * (1 - 11 * X) * f₀)
    (hbase 0 (by lia)) (hbase 1 (by lia)) (hbase 2 (by lia)) hrec (by simp) n)

/-- Equation (3.2): the next wheel in terms of the current wheel and prisms. -/
theorem wheel_coupled (n : ℕ) :
    wheel (n + 2) = (33 * X - 4) * wheel (n + 1) +
      (39 * X + 5) * prism (n + 1) + 594 * X ^ 2 * prism n := by
  refine coupled_of_base wheel_add_three _ _ _ (fun k hk => ?_) n
  interval_cases k <;> apply Polynomial.funext <;> intro x <;>
    norm_num [wheel, prism, recurrence] <;> ring

/-- Equation (3.3): the next prism in terms of the current wheel and prisms. -/
theorem prism_coupled (n : ℕ) :
    prism (n + 2) = (324 * X ^ 2 - 3 * X - 4) * wheel (n + 1) +
      (111 * X + 5) * prism (n + 1) + 54 * X ^ 2 * (72 * X + 11) * prism n := by
  refine coupled_of_base prism_add_three _ _ _ (fun k hk => ?_) n
  interval_cases k <;> apply Polynomial.funext <;> intro x <;>
    norm_num [wheel, prism, recurrence] <;> ring

/-- Equation (3.5), retaining the quadratic that supplies the prism insertion point. -/
theorem prism_elimination (n : ℕ) :
    (324 * X ^ 2 - 3 * X - 4) * wheel (n + 2) =
      (33 * X - 4) * prism (n + 2) +
      108 * X * (117 * X ^ 2 - 20 * X + 1) * prism (n + 1) +
      5832 * X ^ 3 * (11 * X - 1) * prism n := by
  linear_combination (324 * X ^ 2 - 3 * X - 4) * wheel_coupled n -
    (33 * X - 4) * prism_coupled n

/-- Equation (3.10), retaining the quadratic that supplies the wheel insertion point. -/
theorem wheel_elimination (n : ℕ) :
    (2028 * X ^ 2 - 173 * X - 40) * prism (n + 2) =
      4 * (13 * X - 2) * wheel (n + 3) -
      (2508 * X ^ 2 - 351 * X + 32) * wheel (n + 2) -
      1188 * X ^ 2 * (11 * X - 1) * wheel (n + 1) := by
  have hs : 11 * prism (n + 2) = (72 * X + 11) * wheel (n + 2) +
      108 * X * (11 * X - 1) * wheel (n + 1) -
      216 * X * (13 * X - 2) * prism (n + 1) := by
    linear_combination 11 * prism_coupled n - (72 * X + 11) * wheel_coupled n
  have hw := wheel_coupled (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hw
  linear_combination -11 * X * hs - 4 * (13 * X - 2) * hw

end RealRooted.GenusPolynomials
