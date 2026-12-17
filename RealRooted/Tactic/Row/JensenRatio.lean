module

public import RealRooted.MultiplierSequence.JensenRatioRecurrence
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate

/-!
# Row tactics: normalized Jensen rows

Rows of degree `n` with `(k + 1) q(k) [X ^ (k + 1)] P n = (n - k) q(n - k - 1) [X ^ k] P n`, where
`q x = (a₁ + x) ⋯ (aᵣ + x)` with `0 < aᵢ`, are normalized Jensen polynomials of a multiplier
sequence.  Examples are the rows with coefficients `(n choose k) ^ 2` and `(n choose k) ^ 3`.  The
route fits `q` with at most two factors to the first rows, reads the six coefficient functions of a
recurrence of order two from the definition, proves the scalar compatibility identity, and applies
`RealRooted.JensenRatio.splits_of_recurrence`.

Ported from `RowJensen` and `RowJensenParameters` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace JensenRatioRoute

/-- Whether the coefficient ratios of the rows `n`, of degree `n` with first and last coefficient
one, are given by the monic polynomial `q`; returns the negated roots of `q`, if they are rational
and positive. -/
private def positiveParameters? (rows : Array QPoly) (q : QPoly) : Option (Array Rat) := Id.run do
  let roots := q.rationalRoots
  unless roots.length == q.natDegree && roots.all (· < 0) do return none
  let product := roots.foldl (fun p r => p * QPoly.norm #[-r, 1]) (QPoly.const 1)
  unless product == q do return none
  for n in [:rows.size] do
    let row := rows[n]!
    unless row.natDegree == n && row.coeff 0 == 1 && row.lead == 1 do return none
    for k in [:n] do
      unless ((k : Rat) + 1) * row.coeff (k + 1) * q.eval k ==
          ((n : Rat) - k) * row.coeff k * q.eval ((n : Rat) - k - 1) do return none
  return some (roots.toArray.map (- ·))

/-- Fit a monic ratio polynomial of degree at most two to the rows.  The ratio equations are linear
in its coefficients. -/
private def ratioParameters? (rows : Array QPoly) : Option (Array Rat) := Id.run do
  if let some parameters := positiveParameters? rows (QPoly.const 1) then return some parameters
  -- `a q(x) = b q(y)` for `x = k` and `y = n - k - 1`
  let mut equations : Array (Rat × Rat × Rat × Rat) := #[]
  for n in [:rows.size] do
    for k in [:n] do
      equations := equations.push (((k : Rat) + 1) * rows[n]!.coeff (k + 1),
        ((n : Rat) - k) * rows[n]!.coeff k, k, (n : Rat) - k - 1)
  -- `q = X + v`
  if let some (a, b, x, y) := equations.find? fun (a, b, _, _) => a != b then
    let v := (b * y - a * x) / (a - b)
    if let some parameters := positiveParameters? rows (QPoly.norm #[v, 1]) then
      return some parameters
  -- `q = X ^ 2 + u X + v`
  for (a, b, x, y) in equations do
    for (a', b', x', y') in equations do
      let (p, r, s) := (a * x - b * y, a - b, b * y ^ 2 - a * x ^ 2)
      let (p', r', s') := (a' * x' - b' * y', a' - b', b' * y' ^ 2 - a' * x' ^ 2)
      let determinant := p * r' - r * p'
      if determinant == 0 then continue
      return positiveParameters? rows
        (QPoly.norm #[(p * s' - s * p') / determinant, (s * r' - r * s') / determinant, 1])
  return none

/-- Read the positive parameters and reject recurrences of another shape. -/
private def infer (s : RowSource) : MetaM (Array Rat) := do
  unless s.recurrence.offset == 2 do throwError "expected a recurrence of order two"
  let some parameters := ratioParameters? (← s.rows 7)
    | throwError "no positive parameters fit the coefficient ratios of the first rows"
  let slopes ← s.multipliers 1 1
  let later ← s.multipliers 1 0
  let earlier ← s.multipliers 0 0
  unless later.all (·.natDegree ≤ 1) && earlier.all (·.natDegree ≤ 2) &&
      (← s.hasOperator fun n =>
        [(1, 1, QPoly.norm #[0, slopes[n]!.coeff 1, -slopes[n]!.coeff 1]), (1, 0, later[n]!),
          (0, 0, earlier[n]!)]) do
    throwError "the recurrence does not have the form of a Jensen recurrence"
  return parameters

/-- Prove `(P t).Splits` for normalized Jensen rows. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let parameters ← infer s
    let values ← parameters.mapM ratTerm
    let coefficient := s.coefficientFunction
    evalTactic (← `(tactic|
      refine RealRooted.JensenRatio.splits_of_recurrence (P := $s.source) ([$values,*] : List ℝ)
        ?_ $(← coefficient 1 1 1) $(← coefficient 1 0 0) $(← coefficient 1 0 1)
        $(← coefficient 0 0 0) $(← coefficient 0 0 1) $(← coefficient 0 0 2)
        ?_ ?_ ?_ ?_ $s.index))
    let [positive, compatible, zero, one, recurrence] ← getGoals
      | throwError "unexpected side goals"
    setGoals [compatible]
    evalTactic (← `(tactic| (
      intro n k
      dsimp only [RealRooted.JensenRatio.stepFactor, RealRooted.JensenRatio.parameterPolynomial]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      push_cast
      first | ring1 | rr_cf_field)))
    unless (← getGoals).isEmpty do throwError "unproved compatibility identity"
    setGoals [positive]
    evalTactic (← `(tactic| norm_num))
    unless (← getGoals).isEmpty do throwError "unproved positivity of the parameters"
    for goal in [zero, one] do s.proveSeed goal
    s.proveRecurrence recurrence #[``RealRooted.JensenRatio.rowOperator]

end JensenRatioRoute

/-- The `jensenRatio` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl jensenRatio]
def jensenRatioRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (jensenRatio): only splitting goals"
  JensenRatioRoute.prove

end RealRooted.Tactic
