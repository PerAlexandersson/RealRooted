module

public import RealRooted.Interlacing.WeightedLadder
public import RealRooted.Graph.IndependencePolynomial.PathSquareMatching
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate

/-!
# Row tactics: weighted ladders and path squares

The matching polynomials of weighted ladders and of weighted squares of paths satisfy recurrences
of order three and four with two edge weights `u` and `v`.  Both routes read `u` from a linear seed
and `v` from the multiplier of `P (n + 1)`, and check all first rows and the operator:

* `ladder` applies `RealRooted.LadderScalarRecurrence.splits` for `0 < u` and `0 < v`;
* `pathSquare` applies `RealRooted.PathSquareEdge.splits_of_satisfiesRecurrence` for `0 ≤ u` and
  `0 ≤ v`.

Ported from `RowGraph` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace WeightedGraphRoute

/-- The seeds and the operator of one of the two families, for given edge weights. -/
private structure Model where
  /-- The index of the linear seed whose slope is `u`. -/
  linearSeed : Nat
  seeds : Rat → Rat → List QPoly
  operator : Rat → Rat → List (Nat × Nat × QPoly)

private def ladderModel : Model where
  linearSeed := 1
  seeds u v := [QPoly.const 1, QPoly.norm #[1, u],
    QPoly.norm #[1, 2 * (u + v), u ^ 2 + v ^ 2]]
  operator u v := [(2, 0, QPoly.norm #[1, u + v]), (1, 0, QPoly.norm #[0, v, v * (v - u)]),
    (0, 0, QPoly.norm #[0, 0, 0, -v ^ 3])]

private def pathSquareModel : Model where
  linearSeed := 2
  seeds u v := [QPoly.const 1, QPoly.const 1, QPoly.norm #[1, u], QPoly.norm #[1, 2 * u + v]]
  operator u v := [(3, 0, QPoly.const 1), (2, 0, QPoly.norm #[0, u]),
    (1, 0, QPoly.norm #[0, v]), (0, 0, QPoly.norm #[0, 0, v ^ 2])]

/-- Read the edge weights of a recurrence that matches the model. -/
private def infer (s : RowSource) (model : Model) : MetaM (Rat × Rat) := do
  let order := (model.seeds 1 1).length
  unless s.recurrence.offset == order do throwError "expected a recurrence of order {order}"
  let rows ← s.rows (order - 1)
  let some multiplier ← s.recurrence.coeffAt? 1 0 0
    | throwError "could not compute the recurrence coefficients"
  let u := rows[model.linearSeed]!.coeff 1
  let v := multiplier.coeff 1
  unless 0 ≤ u && 0 ≤ v do throwError "expected nonnegative edge weights"
  unless rows.toList == model.seeds u v do throwError "the first rows do not fit the edge weights"
  unless ← s.hasOperator fun _ => model.operator u v do
    throwError "the recurrence does not fit the edge weights"
  return (u, v)

/-- Prove `(P t).Splits` for a weighted ladder recurrence. -/
def proveLadder : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let (u, v) ← infer s ladderModel
    unless 0 < u && 0 < v do throwError "expected positive edge weights"
    evalTactic (← `(tactic|
      refine RealRooted.LadderScalarRecurrence.splits (u := $(← ratTerm u)) (v := $(← ratTerm v))
        (F := $s.source) ⟨?_, ?_, ?_, ?_⟩ (by norm_num) (by norm_num) $s.index))
    let [zero, one, two, recurrence] ← getGoals | throwError "unexpected side goals"
    for goal in [zero, one, two] do s.proveSeed goal
    s.proveRecurrence recurrence

/-- Prove `(P t).Splits` for a weighted path-square recurrence. -/
def provePathSquare : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let (u, v) ← infer s pathSquareModel
    evalTactic (← `(tactic|
      refine RealRooted.PathSquareEdge.splits_of_satisfiesRecurrence (u := $(← ratTerm u))
        (v := $(← ratTerm v)) (P := $s.source) (by norm_num) (by norm_num)
        ⟨?_, ?_, ?_, ?_, ?_⟩ $s.index))
    let [zero, one, two, three, recurrence] ← getGoals | throwError "unexpected side goals"
    for goal in [zero, one, two, three] do s.proveSeed goal
    s.proveRecurrence recurrence

end WeightedGraphRoute

/-- The `ladder` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl ladder]
def ladderRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (ladder): only splitting goals"
  WeightedGraphRoute.proveLadder

/-- The `pathSquare` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl pathSquare]
def pathSquareRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (pathSquare): only splitting goals"
  WeightedGraphRoute.provePathSquare

end RealRooted.Tactic
