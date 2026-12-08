module

public import RealRooted.Transforms.TouchardTransport

/-! Generated Poisson recurrence certificate; Lean replay has not been attempted by polytool.
Poisson API source revision: 12c92de88e88aa2b8aa497dc8fc456d92f145d4c.
This pin identifies the imported API; it is not replay evidence.
Coefficient identities hold symbolically in the absolute target index and X.
Factor PF, every seed PF, and any external-family identification remain separate obligations. -/

@[expose] public section
noncomputable section
open Polynomial RealRooted
open scoped BigOperators
namespace RealRooted.Tactic.Examples.TouchardReplayGenerated.Target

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
    run_tac do
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        norm_num [coefficients, poissonFactor, parameter, Function.iterate_succ_apply,
          derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
          eval_add, eval_mul, eval_pow, eval_C, eval_X]))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do
        Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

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

end RealRooted.Tactic.Examples.TouchardReplayGenerated.Target
end

/-! Touchard product transport; exporting source does not invoke Lean.
Touchard API source revision: f85a6b5623d18fbcd9bb0f833c3bd9f7bad91000.
PF assumptions remain on the target factors and seeds. -/

noncomputable section
open Polynomial RealRooted
namespace RealRooted.Tactic.Examples.TouchardReplayGenerated

/-- Source factor in the absolute target index; its own roots are unrestricted. -/
def sourceFactor : ℕ → ℝ[X] := fun _ =>
  C ((9 : ℝ) / 8) * X ^ 0 + C ((9 : ℝ) / 4) * X ^ 1 + C ((1 : ℝ) / 2) * X ^ 2 + C ((1 : ℝ)) * X ^ 3

/-- Independent product recurrence with every supplied source seed. -/
def source : ℕ → ℝ[X]
  | 0 => C ((1 : ℝ)) * X ^ 0
  | n + 1 => sourceFactor (n + 1) * source n

/-- Exact Touchard basis row, proved from its predecessor. -/
private theorem touchard_row_0 : touchard 0 = C ((1 : ℝ)) * X ^ 0 := by
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [touchard_zero]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Polynomial.funext))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        norm_num [derivative_add, derivative_mul, derivative_C, derivative_X,
          derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-- Exact Touchard basis row, proved from its predecessor. -/
private theorem touchard_row_1 : touchard 1 = C ((1 : ℝ)) * X ^ 1 := by
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [touchard_succ 0, touchard_row_0]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Polynomial.funext))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        norm_num [derivative_add, derivative_mul, derivative_C, derivative_X,
          derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-- Exact Touchard basis row, proved from its predecessor. -/
private theorem touchard_row_2 : touchard 2 = C ((1 : ℝ)) * X ^ 1 + C ((1 : ℝ)) * X ^ 2 := by
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [touchard_succ 1, touchard_row_1]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Polynomial.funext))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        norm_num [derivative_add, derivative_mul, derivative_C, derivative_X,
          derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-- Exact Touchard basis row, proved from its predecessor. -/
private theorem touchard_row_3 : touchard 3 = C ((1 : ℝ)) * X ^ 1 + C ((3 : ℝ)) * X ^ 2 + C ((1 :
    ℝ)) * X ^ 3 := by
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [touchard_succ 2, touchard_row_2]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Polynomial.funext))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        norm_num [derivative_add, derivative_mul, derivative_C, derivative_X,
          derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-- The full factor identity holds symbolically in the absolute target index. -/
theorem factor_eq_touchard (n : ℕ) :
    Target.poissonFactor n = basisTransform touchard (sourceFactor n) := by
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [sourceFactor, Target.poissonFactor, basisTransform_add, basisTransform_C_mul_X_pow,
        touchard_row_0, touchard_row_1, touchard_row_2, touchard_row_3]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Polynomial.funext))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        norm_num [derivative_add, derivative_mul, derivative_C, derivative_X,
          derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]))
    unless (← Lean.Elab.Tactic.getGoals).isEmpty do
      Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-- Every exceptional prefix row and the recurrence seed have the stated image. -/
theorem seed_identity (i : ℕ) (hi : i < 1) :
    Target.rows i = basisTransform touchard (source i) := by
  interval_cases i
  · run_tac do
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        simp only [source, Target.rows, basisTransform_C_mul_X_pow, touchard_row_0]))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do
        Lean.Elab.Tactic.evalTactic (← `(tactic| apply Polynomial.funext))
        Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          norm_num [derivative_add, derivative_mul, derivative_C, derivative_X,
            derivative_pow, eval_add, eval_mul, eval_pow, eval_C, eval_X]))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do
        Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-- The independently recursive target is the Touchard image at every row. -/
theorem target_eq_touchard (n : ℕ) :
    Target.rows n = basisTransform touchard (source n) := by
  apply RealRooted.eq_basisTransform_touchard_of_factor_recurrence
    0 (fun m => sourceFactor (m + 1))
    (fun m => Target.poissonFactor (m + 1))
    (fun m => factor_eq_touchard (m + 1))
    (fun i hi => seed_identity i (by lia)) ?_ ?_ n
  · intro m
    simp only [source, Nat.add_comm, Nat.add_assoc]
  · intro m
    simpa [Target.rows, Target.parameter, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using
      Target.operator_eq_starC (m + 1) (Target.rows (m + 0))

end RealRooted.Tactic.Examples.TouchardReplayGenerated
end
