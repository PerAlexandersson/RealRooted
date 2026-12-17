module

public import RealRooted.DerivativeRecurrence.HalfStepLag
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate

/-!
# Row tactics: Euler steps with a positive lag

The rows `P 0 = ⋯ = P (k - 1) = 1` and `P (n + k) = (X * P (n + k - 1))' + c n * X * P n` with
`2 ≤ k` and `0 < c n`, such as the associated Bell polynomials, split by
`RealRooted.HalfStepRows.ne_zero_and_splits`.  The route reads `c` as a polynomial in `n` and checks
the first rows and the operator.

Ported from `RowPreservation` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace HalfStepRoute

/-- Read the lag weight `c`, listed by powers of the index. -/
private def infer (s : RowSource) : MetaM (Array Rat) := do
  let k := s.recurrence.offset
  unless 2 ≤ k do throwError "expected a recurrence of order at least two"
  unless (← s.rows (k - 1)).all (· == QPoly.const 1) do throwError "expected unit first rows"
  let c ← s.fitCoeff 0 0 1
  let c' (n : Nat) : Rat := (QPoly.norm c).eval n
  unless (List.range 12).all fun n => 0 < c' n do
    throwError "the lag weight is not positive at a small index"
  unless ← s.hasOperator fun n =>
      [(k - 1, 0, QPoly.const 1), (k - 1, 1, QPoly.X), (0, 0, QPoly.norm #[0, c' n])] do
    throwError "the recurrence is not an Euler step with a positive lag"
  return c

/-- Prove `(P t).Splits` for an Euler step with a positive lag. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let c ← indexFunction (← infer s)
    let k := rowNumLit s.recurrence.offset
    let previous := rowNumLit (s.recurrence.offset - 1)
    let P := s.source
    evalTactic (← `(tactic|
      refine (RealRooted.HalfStepRows.ne_zero_and_splits (A := $P) (k := $k) (c := $c)
        ⟨by norm_num, ?_, (?_ : ∀ q : ℕ, $P (q + $k) =
          RealRooted.thetaPlusOne ($P (q + $previous)) + C ($c q) * X * $P q), ?_⟩ $s.index).2))
    let [seeds, recurrence, sign] ← getGoals | throwError "unexpected side goals"
    setGoals [seeds]
    evalTactic (← `(tactic| (intro m hm; interval_cases m)))
    for goal in ← getGoals do s.proveSeed goal
    s.proveRecurrence recurrence #[``thetaPlusOne, ``theta]
    proveRowSign sign

end HalfStepRoute

/-- The `halfStep` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl halfStep]
def halfStepRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (halfStep): only splitting goals"
  HalfStepRoute.prove

end RealRooted.Tactic
