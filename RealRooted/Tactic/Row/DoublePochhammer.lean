module

public import RealRooted.Hypergeometric.DoublePochhammerRows
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
public import RealRooted.Tactic.Row.Support
public meta import RealRooted.Tactic.Row.Support
public import RealRooted.Tactic.Row.SideGoals

/-!
# Row tactics: double-step Pochhammer rows

The rows `RealRooted.Hypergeometric.doublePochhammer a b n` and their degree
reversals satisfy a lag-two recurrence with a first derivative of the later row.  The route reads
the parameters `a` and `b` from the derivative multiplier and the linear seed, checks the
operator exactly at three indices, and then proves both seeds and the whole recurrence.  The
transfer theorems `interlaces_of_direct_recurrence` and `interlaces_of_reversed_recurrence` need
`1 ≤ a ≤ b ≤ a + 1`.

Ported from `RowDoublePochhammer` and `RowCertificateIdentity` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace DoublePochhammerRoute

open RealRooted.Hypergeometric RealRooted.DoublePochhammer

/-- Fail with a message naming the route. -/
private def fail (message : String) : MetaM α :=
  throwError "rr_row (doublePochhammer): {message}"

/-- The parameters read from a recurrence, and whether the rows are reversed. -/
private structure Candidate where
  a : Rat
  b : Rat
  reversed : Bool

/-- Infer the symmetric parameters from the derivative operator and linear seed. -/
private def infer (recurrence : LinRecData) : MetaM Candidate := do
  unless recurrence.offset == 2 && recurrence.terms.all (fun (lag, order, _) =>
      (lag == 0 && order == 0) || (lag == 1 && order ≤ 1)) do
    fail "Expected a two-lag recurrence with a first derivative of the later row"
  let some rows ← linRecRows? recurrence 1 | fail "Could not compute the seeds"
  unless rows[0]! == QPoly.const 1 && rows[1]!.natDegree == 1 do
    fail "Expected a unit seed followed by a linear seed"
  let (some d, some m) := (← recurrence.coeffAt? 1 1 0, ← recurrence.coeffAt? 1 0 0)
    | fail "Could not compute the recurrence operator"
  unless d.natDegree == 2 && d.coeff 0 == 0 && d.coeff 1 != 0 && m.natDegree ≤ 1 do
    fail "Expected a quadratic derivative multiplier"
  let reversed := d.coeff 1 == 4 * d.coeff 2 && rows[1]!.coeff 1 == 1
  unless reversed || (d.coeff 2 == 4 * d.coeff 1 && rows[1]!.coeff 0 == 1) do
    fail "No direct or reversed double-step operator shape"
  let sum := if reversed then -2 * m.coeff 0 / d.coeff 1 - 2 else
    m.coeff 1 / (2 * d.coeff 1)
  let seed := rows[1]!.coeff (if reversed then 0 else 1)
  unless seed != 0 do fail "The parameter product is undetermined"
  let product := sum * (sum + 1) / seed
  let some (_, factors) := cfFactor? (QPoly.norm #[product, -sum, 1])
    | fail "No rational parameters inferred"
  let mut roots := #[]
  for (p, multiplicity) in factors do
    unless p.natDegree == 1 do fail "Expected rational parameter roots"
    for _ in [:multiplicity] do roots := roots.push (-p.coeff 0 / p.coeff 1)
  unless roots.size == 2 do fail "Expected two parameter roots"
  roots := roots.qsort (· < ·)
  let a := roots[0]!
  let b := roots[1]!
  unless 1 ≤ a && a ≤ b && b ≤ a + 1 do fail "Parameters lie outside the certified strip"
  -- These exact samples only reject candidates; the complete identity is proved below.
  for rank in [:3] do
    let n : Rat := rank
    let B := 3 * (3 * (n + 2) + a + b - 3)
    let D := 6 * (n + a + b) * (n + a + 1) * (n + b + 1) /
      (3 * (n + 2) + a + b - 2)
    let E := 3 * (n + 1) * ((n + 1) ^ 2 - (b - a) ^ 2) /
      (3 * (n + 2) + a + b - 5)
    let multiplication := if reversed then
      QPoly.norm #[(2 * B * (n + a + b) + 4 * B * (n + 1)) / D,
        (D - E + B * (n + 1)) / D]
      else QPoly.norm #[(D - E) / D, 2 * B * (n + a + b) / D]
    let derivative := if reversed then QPoly.norm #[0, -4 * B / D, -B / D]
      else QPoly.norm #[0, B / D, 4 * B / D]
    let earlier := if reversed then QPoly.norm #[0, 0, E / D] else QPoly.const (E / D)
    let (some actualM, some actualD, some actualE) :=
      (← recurrence.coeffAt? 1 0 rank, ← recurrence.coeffAt? 1 1 rank,
        ← recurrence.coeffAt? 0 0 rank)
      | fail "Could not check the inferred operator"
    unless actualM == multiplication && actualD == derivative && actualE == earlier do
      fail "The recurrence does not match the inferred operator"
  return { a := a, b := b, reversed := reversed }

/-- Prove both seeds and the complete inferred recurrence before using the general theorem. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let splits := target.isAppOf ``Polynomial.Splits
    let interlaces := target.isAppOf ``RealRooted.Interlaces
    if interlaces then
      let #[left, right] := target.getAppArgs
        | fail "Expected consecutive polynomial rows"
      unless left.isApp && right.isApp && (← isDefEq left.appFn! right.appFn!) do
        fail "Expected two rows of the same family"
      let next ← mkAppM ``Nat.succ #[left.appArg!]
      unless ← isDefEq right.appArg! next do fail "Expected consecutive row indices"
    unless splits || interlaces do
      let (``Ne, #[type, _, zero]) := target.getAppFnArgs
        | fail "Expected splitting, interlacing or nonzeroness"
      unless type.isAppOf ``Polynomial && (← isDefEq zero (← mkNumeral type 0)) do
        fail "Expected polynomial nonzeroness"
    let some family ← findPolySeqApp? target | fail "Expected a polynomial row family"
    let some recurrence ← linRec? family.name family.params
      | fail "Expected a linear recurrence"
    let recurrence :=
      { recurrence with samples := recurrence.params, sampleTerms := recurrence.terms }
    let candidate ← infer recurrence
    let source ← Term.exprToSyntax
      (mkAppN (← mkConstWithFreshMVarLevels family.name) family.params)
    let definition := mkIdent family.name
    let equation ← Term.exprToSyntax
      (mkAppN (← mkConstWithFreshMVarLevels recurrence.eqn) recurrence.params)
    let index ← Term.exprToSyntax (← mainRowIndex definition)
    let a ← ratTerm candidate.a
    let b ← ratTerm candidate.b
    if splits then
      evalTactic (← `(tactic|
        refine (show RealRooted.Interlaces ($source:term $index:term)
          ($source:term ($index:term + 1)) from ?_).2.1.2))
    else if !interlaces then
      evalTactic (← `(tactic|
        refine (show RealRooted.Interlaces ($source:term $index:term)
          ($source:term ($index:term + 1)) from ?_).2.1.1))
    let theoremName := mkIdent (if candidate.reversed then
      ``interlaces_of_reversed_recurrence else ``interlaces_of_direct_recurrence)
    evalTactic (← `(tactic| (
      refine $theoremName:ident (a := $a:term) (b := $b:term)
        (P := $source:term) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ $index:term
      · simp only [$definition:ident] <;> rr_cf_identity
      · simp only [$definition:ident] <;> rr_cf_identity
      · intro n
        rw [$equation:term n]
        simp only [reversedStep, doublePochhammerStep, doublePochhammerB, doublePochhammerD,
          doublePochhammerE] <;> rr_cf_identity)))
    unless (← getGoals).isEmpty do fail "Incomplete double-step Pochhammer certificate"

end DoublePochhammerRoute

/-- The `doublePochhammer` row route, registered for the row front ends (`runRowRoute`). -/
@[rr_row_route_impl doublePochhammer]
def doublePochhammerRoute : RowRouteImpl := fun goal => do
  unless goal == .splits || goal == .interlaces do
    throwError "rr_row (doublePochhammer): only splitting and interlacing goals"
  DoublePochhammerRoute.prove

end RealRooted.Tactic
