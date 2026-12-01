module

public import RealRooted.Transforms.PoissonTransport

/-! Generated Poisson recurrence certificate; Lean replay has not been attempted by polytool.
Poisson API source revision: 12c92de88e88aa2b8aa497dc8fc456d92f145d4c.
This pin identifies the imported API; it is not replay evidence.
Coefficient identities hold symbolically in the absolute target index and X.
Factor PF, every seed PF, and any external-family identification remain separate obligations. -/

@[expose] public section
noncomputable section
open Polynomial RealRooted
open scoped BigOperators
namespace RealRooted.Tactic.Examples.PoissonReplayGenerated

/-- The nonnegative rational Poisson parameter. -/
def parameter : ℝ := (1 : ℝ)

/-- The factor A₀, evaluated at the absolute target index; PF is a separate hypothesis. -/
def poissonFactor : ℕ → ℝ[X] := fun _ =>
  C ((9 : ℝ) / 8) + C ((15 : ℝ) / 4) * X + C ((7 : ℝ) / 2) * X ^ 2 + C ((1 : ℝ)) * X ^ 3

/-- All differential coefficients, including the zero tail, at the absolute target index. -/
def coefficients : ℕ → ℕ → ℝ[X] := fun _ j =>
  match j with
  | 0 => C ((9 : ℝ) / 8) + C ((15 : ℝ) / 4) * X + C ((7 : ℝ) / 2) * X ^ 2 + C ((1 : ℝ)) * X ^ 3
  | 1 => C ((15 : ℝ) / 4) * X + C ((7 : ℝ)) * X ^ 2 + C ((3 : ℝ)) * X ^ 3
  | 2 => C ((7 : ℝ) / 2) * X ^ 2 + C ((3 : ℝ)) * X ^ 3
  | 3 => C ((1 : ℝ)) * X ^ 3
  | _ => 0

/-- Rows defined independently by the complete differential recurrence and all seeds. -/
def rows : ℕ → ℝ[X]
  | 0 => C ((1 : ℝ))
  | n + 1 =>
      ∑ j ∈ Finset.range (3 + 1),
        coefficients (n + 1) j * (derivative^[j]) (rows n)

/-- Complete factorial coefficient identities, with no row-index specialization. -/
theorem coefficient_identity (n j : ℕ) (hj : j ≤ 3) :
    C (j.factorial : ℝ) * coefficients n j =
      C (parameter ^ j) * X ^ j * (derivative^[j]) (poissonFactor n) := by
  interval_cases j <;> apply Polynomial.funext <;> intro x <;>
    first
    | solve
      | norm_num [coefficients, poissonFactor, parameter, Function.iterate_succ_apply,
          derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
          eval_add, eval_mul, eval_pow, eval_C, eval_X]
    | norm_num [coefficients, poissonFactor, parameter, Function.iterate_succ_apply,
        derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
        eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring

/-- Every specialization has degree bounded by the exported finite derivative range. -/
theorem factor_degree (n : ℕ) : (poissonFactor n).natDegree ≤ 3 := by
  unfold poissonFactor
  compute_degree!

/-- The complete differential operator is the Poisson product with the recorded factor. -/
theorem operator_eq_starC (n : ℕ) (p : ℝ[X]) :
    (∑ j ∈ Finset.range (3 + 1), coefficients n j * (derivative^[j]) p) =
      Poisson.starC parameter (poissonFactor n) p := by
  exact RealRooted.Poisson.sum_mul_iterate_derivative_eq_starC
    (coefficient_identity n) (factor_degree n) p

/-- Conditional certificate: the factor and all seed PF obligations must be supplied. -/
def certificate
    (hfactor : ∀ n : ℕ, IsPFPolynomial (poissonFactor (n + 1)))
    (hseeds : ∀ i : ℕ, i < 1 → IsPFPolynomial (rows i)) :
    RealRooted.Poisson.RecurrenceCertificate rows where
  start := 0
  parameter := fun _ => parameter
  factor := fun n => poissonFactor (n + 1)
  nonneg_parameter := by intro n; norm_num [parameter]
  factor_isPFPolynomial := hfactor
  seeds_isPFPolynomial := by intro i hi; exact hseeds i (by lia)
  recurrence := by
    intro n
    simpa [rows, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      operator_eq_starC (n + 1) (rows (n + 0))

/-- All rows are PF once the explicit factor and seed hypotheses are discharged. -/
theorem rows_isPFPolynomial
    (hfactor : ∀ n : ℕ, IsPFPolynomial (poissonFactor (n + 1)))
    (hseeds : ∀ i : ℕ, i < 1 → IsPFPolynomial (rows i)) (n : ℕ) :
    IsPFPolynomial (rows n) :=
  (certificate hfactor hseeds).isPFPolynomial n

end RealRooted.Tactic.Examples.PoissonReplayGenerated
end
