module

public import RealRooted.EulerOperator.OrbitPerturbationRecurrence
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate

/-!
# Row tactics: combinations of Eulerian and binomial rows

The rows `c * generalizedEulerian s n + (1 - c) * (1 + X) ^ n` satisfy a recurrence of order three
that depends on `s` only.  The route reads `s` from the derivative multiplier of the latest row and
`c` from the third seed, and applies `splits_of_eulerianBinomial_recurrence` for `1 ≤ s` and
`1 / 2 ≤ c`.

Ported from `RowEulerPerturbation` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace EulerPerturbationRoute

/-- The summands of the third-order recurrence at the index `n`. -/
private def operator (s n : Rat) : List (Nat × Nat × QPoly) :=
  let step (k : Rat) := QPoly.norm #[1, s * k + 1]
  let slope := QPoly.norm #[0, s, -s]
  let defect := QPoly.norm #[(n + 2) / (n + 1), (n + 2) / (n + 1)]
  [(2, 0, step (n + 2) + defect), (2, 1, slope),
    (1, 0, -(defect * step (n + 1))), (1, 1, -(defect * slope))]

/-- Read the dilation `s` and the blend `c`. -/
private def infer (source : RowSource) : MetaM (Rat × Rat) := do
  unless source.recurrence.offset == 3 do throwError "expected a recurrence of order three"
  let rows ← source.rows 2
  let some slope ← source.recurrence.coeffAt? 2 1 0
    | throwError "could not compute the recurrence coefficients"
  let s := slope.coeff 1
  unless 1 ≤ s do throwError "expected a dilation of at least one"
  let c := (rows[2]!.coeff 1 - 2) / (2 * s)
  unless 1 / 2 ≤ c do throwError "expected an Eulerian weight of at least one half"
  unless rows[0]! == QPoly.const 1 && rows[1]! == QPoly.norm #[1, 1] &&
      rows[2]! == QPoly.norm #[1, rows[2]!.coeff 1, 1] do
    throwError "expected the first rows of an Eulerian and binomial combination"
  unless ← source.hasOperator fun n => operator s n do
    throwError "the recurrence is not that of an Eulerian and binomial combination"
  return (s, c)

/-- Prove `(P t).Splits` for a combination of Eulerian and binomial rows. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let source ← rowSource
    let (s, c) ← infer source
    evalTactic (← `(tactic|
      refine RealRooted.splits_of_eulerianBinomial_recurrence (P := $source.source)
        (s := $(← ratTerm s)) (c := $(← ratTerm c)) (by norm_num) (by norm_num)
        ?_ ?_ ?_ ?_ $source.index))
    let [zero, one, two, recurrence] ← getGoals | throwError "unexpected side goals"
    for goal in [zero, one, two] do source.proveSeed goal
    source.proveRecurrence recurrence #[``generalizedEulerianStep]

end EulerPerturbationRoute

/-- The `eulerPerturbation` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl eulerPerturbation]
def eulerPerturbationRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (eulerPerturbation): only splitting goals"
  EulerPerturbationRoute.prove

end RealRooted.Tactic
