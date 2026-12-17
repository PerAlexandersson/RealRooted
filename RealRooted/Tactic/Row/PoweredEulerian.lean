module

public import RealRooted.PoweredEulerian
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate

/-!
# Row tactics: Eulerian rows times powers of `1 + X`

The rows `(1 + X) ^ (n + e) * A n`, with `A n` the `n`-th Eulerian polynomial, satisfy a
differential recurrence of order one and grow by two degrees at each step, so consecutive rows do
not interlace.  The route reads `e` as the degree of the first row and applies
`RealRooted.splits_of_poweredEulerian_recurrence`.

Ported from `RowPoweredEulerian` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace PoweredEulerianRoute

/-- Read the exponent `e` of the first row and check the recurrence. -/
private def infer (s : RowSource) : MetaM Nat := do
  unless s.recurrence.offset == 1 do throwError "expected a recurrence of order one"
  let seed := (← s.rows 0)[0]!
  let e := seed.natDegree
  unless seed == (QPoly.norm #[1, 1]).pow e do throwError "the first row is not a power of 1 + X"
  unless ← s.hasOperator fun n =>
      [(0, 1, QPoly.norm #[0, 1, 0, -1]), (0, 0, QPoly.norm #[1, 2 - e, 2 * n + e + 1])] do
    throwError "the recurrence is not that of a powered Eulerian family"
  return e

/-- Prove `(P t).Splits` for Eulerian rows times powers of `1 + X`. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let e ← infer s
    evalTactic (← `(tactic|
      refine RealRooted.splits_of_poweredEulerian_recurrence (P := $s.source) $(rowNumLit e)
        ?_ ?_ $s.index))
    let [zero, recurrence] ← getGoals | throwError "unexpected side goals"
    s.proveSeed zero
    s.proveRecurrence recurrence

end PoweredEulerianRoute

/-- The `poweredEulerian` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl poweredEulerian]
def poweredEulerianRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (poweredEulerian): only splitting goals"
  PoweredEulerianRoute.prove

end RealRooted.Tactic
