module

public import RealRooted.DerivativeRecurrence.LagParameterFamily
public import RealRooted.OperatorMatrix.EulerDerivativeLag
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate
public import RealRooted.Tactic.InterlacesExplicit

/-!
# Row tactics: recurrences of order two with a derivative of the earlier row

* `derivativeLag`: `P 0 = 1`, `P 1 = X + a` and
  `P (n + 2) = (X + a + 2 n + 2) P (n + 1) + β X P (n + 1)' - (n + 1) ((a + n) P n + β X P n')`
  with `0 ≤ a` and `0 ≤ β` (`RealRooted.splits_of_derivativeLag_recurrence`).  The route reads `a`
  from the linear seed and `β` from a derivative multiplier.
* `eulerDerivativeLag`: `P (n + 2) = X P (n + 1)' + X ^ 2 P n'` with `P 0 = r w` and
  `P 1 = r (v X + u)`, where `0 ≤ u, v, w` and `r` splits with nonnegative coefficients
  (`RealRooted.OperatorMatrix.EulerDerivativeLag.splits_of_recurrence_of_common_factor`).  The
  route takes the greatest common divisor of the first two rows for `r`.

Ported from `RowDifferentialLag` and `RowOrderedLag` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace DifferentialLagRoute

/-- Read the parameters `β` and `a` of a derivative-lag recurrence. -/
private def inferDerivativeLag (s : RowSource) : MetaM (Rat × Rat) := do
  unless s.recurrence.offset == 2 do throwError "expected a recurrence of order two"
  let rows ← s.rows 1
  let some slope ← s.recurrence.coeffAt? 1 1 0
    | throwError "could not compute the recurrence coefficients"
  let β := slope.coeff 1
  let a := rows[1]!.coeff 0
  unless 0 ≤ β && 0 ≤ a do throwError "expected nonnegative parameters"
  unless rows[0]! == QPoly.const 1 && rows[1]! == QPoly.norm #[a, 1] do
    throwError "expected the first rows 1 and X + a"
  unless ← s.hasOperator fun n =>
      [(1, 0, QPoly.norm #[a + 2 * n + 2, 1]), (1, 1, QPoly.norm #[0, β]),
        (0, 0, QPoly.const (-((n + 1) * (a + n)))), (0, 1, QPoly.norm #[0, -((n + 1) * β)])] do
    throwError "the recurrence is not that of the derivative-lag family"
  return (β, a)

/-- Prove `(P t).Splits` for a derivative-lag recurrence. -/
def proveDerivativeLag : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let (β, a) ← inferDerivativeLag s
    evalTactic (← `(tactic|
      refine RealRooted.splits_of_derivativeLag_recurrence (P := $s.source)
        (beta := $(← ratTerm β)) (a := $(← ratTerm a)) (by norm_num) (by norm_num)
        ?_ ?_ ?_ $s.index))
    let [zero, one, recurrence] ← getGoals | throwError "unexpected side goals"
    for goal in [zero, one] do s.proveSeed goal
    s.proveRecurrence recurrence

/-- The common factor of two seeds with the quotients `w` and `v X + u`. -/
private structure Seeds where
  factor : QPoly
  w : Rat
  u : Rat
  v : Rat

/-- Check the Euler derivative-lag operator and split off the common factor of the seeds. -/
private def inferEulerDerivativeLag (s : RowSource) : MetaM Seeds := do
  unless s.recurrence.offset == 2 do throwError "expected a recurrence of order two"
  unless ← s.hasOperator fun _ => [(1, 1, QPoly.X), (0, 1, QPoly.X.pow 2)] do
    throwError "the recurrence is not the Euler derivative-lag recurrence"
  let rows ← s.rows 1
  let divisor := rows[0]!.gcd rows[1]!
  let factor := QPoly.smul divisor.lead⁻¹ divisor
  let (some p, some q) := (rows[0]!.divExact? factor, rows[1]!.divExact? factor)
    | throwError "could not split off the common factor of the first rows"
  unless p.natDegree == 0 && q.natDegree ≤ 1 do
    throwError "expected a constant and a linear row up to a common factor"
  let (w, u, v) := (p.coeff 0, q.coeff 0, q.coeff 1)
  unless 0 ≤ w && 0 ≤ u && 0 ≤ v && factor.coeffs.all (0 ≤ ·) do
    throwError "expected first rows with nonnegative coefficients"
  unless factor.realRooted do throwError "the common factor of the first rows does not split"
  return { factor, w, u, v }

/-- Prove `(P t).Splits` for an Euler derivative-lag recurrence. -/
def proveEulerDerivativeLag : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let d ← inferEulerDerivativeLag s
    evalTactic (← `(tactic|
      refine RealRooted.OperatorMatrix.EulerDerivativeLag.splits_of_recurrence_of_common_factor
        (P := $s.source) (r := $(← qpolyTerm d.factor)) (w := $(← ratTerm d.w))
        (u := $(← ratTerm d.u)) (v := $(← ratTerm d.v)) ?_ ?_
        (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ $s.index))
    let [splits, nonneg, zero, one, recurrence] ← getGoals | throwError "unexpected side goals"
    setGoals [splits]
    evalTactic (← `(tactic| rr_splits_explicit))
    setGoals [nonneg]
    explicitNonnegCoeffs
    for goal in [zero, one] do s.proveSeed goal
    s.proveRecurrence recurrence #[``theta]

end DifferentialLagRoute

/-- The `derivativeLag` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl derivativeLag]
def derivativeLagRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (derivativeLag): only splitting goals"
  DifferentialLagRoute.proveDerivativeLag

/-- The `eulerDerivativeLag` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl eulerDerivativeLag]
def eulerDerivativeLagRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (eulerDerivativeLag): only splitting goals"
  DifferentialLagRoute.proveEulerDerivativeLag

end RealRooted.Tactic
