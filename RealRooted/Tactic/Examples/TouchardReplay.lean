module

public import RealRooted.Tactic.Examples.TouchardReplayGenerated
public import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
import RealRooted.Transforms.FallingFactorialTransport
import RealRooted.Transforms.StirlingRootRegions
import RealRooted.QuadraticRoot
import RealRooted.Tactic.Row.Frontend
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Generated Touchard product recurrence replay

The generated source is a sequence of powers of a cubic with two nonreal
roots. Its independently defined target recurrence has PF rows because
the transformed cubic factors into linear factors with nonpositive roots.
The generated all-index identity identifies those rows as Touchard images,
and the falling-factorial transform recovers every source row.
-/

@[expose] public section

open Polynomial RealRooted

noncomputable section

namespace RealRooted.Tactic.Examples.TouchardReplay

open TouchardReplayGenerated

private theorem generated_factorization (n : ℕ) :
    Target.poissonFactor n =
      (X + C (1 / 2 : ℝ)) * (X + C (3 / 2 : ℝ)) ^ 2 := by
  apply Polynomial.funext
  intro x
  norm_num [Target.poissonFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring

private theorem generated_factor_isPFPolynomial (n : ℕ) :
    IsPFPolynomial (Target.poissonFactor (n + 1)) := by
  rw [generated_factorization]
  exact (isPFPolynomial_X_add_C (by norm_num : (0 : ℝ) ≤ 1 / 2)).mul
    ((isPFPolynomial_X_add_C (by norm_num : (0 : ℝ) ≤ 3 / 2)).pow 2)

private theorem generated_seeds_isPFPolynomial (i : ℕ) (hi : i < 1) :
    IsPFPolynomial (Target.rows i) := by
  have hi0 : i = 0 := by lia
  subst i
  simpa [Target.rows] using IsPFPolynomial.one

private def generatedCertificate : Poisson.RecurrenceCertificate Target.rows :=
  Target.certificate generated_factor_isPFPolynomial generated_seeds_isPFPolynomial

/-- Every target row is PF, including the repeated-root boundary factor. -/
theorem isPFPolynomial_target_rows (n : ℕ) : IsPFPolynomial (Target.rows n) :=
  generatedCertificate.isPFPolynomial n

/-- The generated recurrence identity transfers PF to every transformed
source row without any splitting assumption on the source. -/
theorem isPFPolynomial_touchard_source (n : ℕ) :
    IsPFPolynomial (basisTransform touchard (source n)) := by
  rw [← target_eq_touchard n]
  exact isPFPolynomial_target_rows n

example (n : ℕ) : (Target.rows n).Splits := by
  rr_row_splits (certificate := generatedCertificate)

example (n : ℕ) : (basisTransform touchard (source n)).Splits := by
  rw [← target_eq_touchard n]
  rr_row_splits (certificate := generatedCertificate)

/-- The inverse transform recovers the independently generated source. -/
theorem fallingFactorialTransform_target_rows (n : ℕ) :
    Poisson.fallingFactorialTransform 1 (Target.rows n) = source n := by
  rw [target_eq_touchard, Poisson.fallingFactorialTransform_touchard]

private theorem generated_source_factorization (n : ℕ) :
    sourceFactor n = (X + C (1 / 2 : ℝ)) * (X ^ 2 + C (9 / 4 : ℝ)) := by
  apply Polynomial.funext
  intro x
  norm_num [sourceFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring

/-- The source recurrence is the sequence of powers of a fixed cubic. -/
theorem source_eq_pow (n : ℕ) :
    source n = ((X + C (1 / 2 : ℝ)) * (X ^ 2 + C (9 / 4 : ℝ))) ^ n := by
  induction n with
  | zero => simp [source]
  | succ n ih =>
    rw [source, ih, generated_source_factorization]
    exact (pow_succ' _ _).symm

/-- The first source row does not split, although its Touchard image is PF. -/
theorem not_splits_source_one : ¬ (source 1).Splits := by
  rw [source_eq_pow, pow_one]
  intro hs
  have hlinear : (X + C (1 / 2 : ℝ)).Splits :=
    (isPFPolynomial_X_add_C (by norm_num : (0 : ℝ) ≤ 1 / 2)).splits
  have hquadratic : (X ^ 2 + C (9 / 4 : ℝ)).Splits :=
    (splits_mul_iff_right
      (by simpa [sub_eq_add_neg] using X_sub_C_ne_zero (-(1 / 2 : ℝ))) hlinear).mp hs
  have hbad : ¬ ((X ^ 2 + C 0 * X + C (9 / 4 : ℝ)) : ℝ[X]).Splits :=
    monicQuadraticPoly_not_splits_iff_discrim_neg.mpr (by norm_num)
  exact hbad (by simpa using hquadratic)

example : ¬ IsPFPolynomial (source 1) := fun h => not_splits_source_one h.splits

end RealRooted.Tactic.Examples.TouchardReplay

-- Fail compilation if a selected proof acquires any nonstandard transitive axiom.
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let names : Array Lean.Name := #[
    ``RealRooted.eq_basisTransform_touchard_of_factor_recurrence,
    ``RealRooted.Poisson.eq_fallingFactorialTransform_of_starC_recurrence,
    ``RealRooted.Tactic.Examples.TouchardReplayGenerated.target_eq_touchard,
    ``RealRooted.Tactic.Examples.TouchardReplay.isPFPolynomial_touchard_source,
    ``RealRooted.Tactic.Examples.TouchardReplay.fallingFactorialTransform_target_rows,
    ``RealRooted.Tactic.Examples.TouchardReplay.not_splits_source_one
  ]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    unless (env.find? name).isSome do
      throwError "Touchard replay axiom audit: missing declaration {name}"
    let axioms ← Lean.Elab.Command.liftCoreM <| Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Touchard replay axiom audit: {name} depends on {axiomName}"
