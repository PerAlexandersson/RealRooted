module

public import RealRooted.Interlacing.Euclid
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
public import RealRooted.Tactic.Row.Structural.Coefficients
public meta import RealRooted.Tactic.Row.Structural.Coefficients
public import RealRooted.Tactic.Row.Structural.Families
public meta import RealRooted.Tactic.Row.Structural.Families

/-!
# Row tactics: the `structural` route of `rr_row_splits`

For a row that is not itself a recursive family, such as `C c * P (n + 2)`, `(Q n).derivative`,
`X ^ n * q`, a finite product or a definition by cases on the index, the route follows the
structure of the polynomial (`Structural.close`).  A part that is no structural combination is a
leaf:

* a splitting fact in the context, or a side of an interlacing fact;
* a named family, a combination of adjacent Chebyshev rows, or a polynomial of visible degree at
  most two (`Row.Structural.Families`);
* a row given by a coefficient formula (`Row.Structural.Coefficients`);
* a row `P t` of a recursive family: an index `t` that is neither a variable plus a constant nor a
  literal is generalized; a product recurrence `P (n + 1) = q n * P n` is proved by
  `RealRooted.productSequence_splits`, its factors and first row again structurally; any other
  family goes to the remaining routes of `rr_row_splits`.

The front end tries this route only when the polynomial is not a row of a recursive family, so
such rows keep their routes.  Every case distinction counts against a budget of two.

Ported from `ProofsOeis/Tactic/RowSplits.lean` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace Structural

/-- A proof of `p.Splits` from the hypothesis `h : ty`: the fact itself, a component of a
conjunction, or a side of `StrictInterl f g` / `Interlaces g f`. -/
private partial def splitsOfHyp? (p h ty : Expr) : MetaM (Option Expr) := do
  match ty.consumeMData.getAppFnArgs with
  | (``Polynomial.Splits, #[_, _, q]) =>
      return if ← withReducible (isDefEq q p) then some h else none
  | (``And, #[l, r]) =>
      if let some pf ← splitsOfHyp? p (← mkAppM ``And.left #[h]) l then return some pf
      splitsOfHyp? p (← mkAppM ``And.right #[h]) r
  | (``RealRooted.StrictInterl, #[f, g]) | (``RealRooted.Interlaces, #[g, f]) =>
      let some ty' ← unfoldDefinition? ty | return none
      if !(← withReducible (isDefEq f p)) && !(← withReducible (isDefEq g p)) then return none
      splitsOfHyp? p h ty'
  | _ => return none

/-- Close the main goal `p.Splits` from a hypothesis. -/
def closeFromContext : TacticM Bool := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | return false
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some pf ← splitsOfHyp? p decl.toExpr (← instantiateMVars decl.type) then
      if ← isDefEq (← inferType pf) target then
        closeMainGoal `structural pf
        return true
  return false

/-- The row `P params t` of a family `P : … → ℕ → ℝ[X]` that the goal polynomial is, if any. -/
def rowApp? (p : Expr) : MetaM (Option PolySeqApp) := do
  let some app ← findPolySeqApp? p | return none
  unless p.getAppFn.isConstOf app.name && p.getAppNumArgs == app.params.size + 1 do
    return none
  return some app

/-- Replace a row index `t + c` whose base `t` is a compound natural-number term, such as `n / 2`,
by a fresh variable.  The goal becomes stronger, so this is sound; it lets the recurrence routes
read the row. -/
def generalizeRowIndex : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | return
  let some index := p.getAppArgs.back? | return
  let indexType ← instantiateMVars (← inferType index)
  unless indexType.isConstOf ``Nat do return
  let (t, _) ← natOffsetParts index
  if t.isFVar || (← (evalNat t).run).isSome || t.hasExprMVar then return
  let (_, g) ← (← getMainGoal).generalize #[{ expr := t, xName? := `m }]
  replaceMainGoal [g]

/-- A product recurrence `P (n + 1) = q n * P n`: apply `RealRooted.productSequence_splits` and
close the first row and every factor with `recurse`. -/
def productRows (recurse : TacticM Unit) : TacticM Unit := withMainContext do
  let r ← rowRecSetup "rr_row_splits (structural)"
  unless r.shape == .product do throwError "structural: not a product recurrence"
  let P := mkIdent r.P
  let (_, t) ← alignRow r.P r.shift (smallRow P)
  evalTactic (← `(tactic|
    refine RealRooted.productSequence_splits (P := $(← r.seq 0))
      (q := $(← certTerm r.coeffs[0]!)) $(← r.hrecTerm 0) ?_ ?_ $t))
  let [hq, h0] ← getGoals | throwError "structural: unexpected product obligations"
  setGoals [h0]
  evalTactic (← `(tactic| (beta_reduce; try simp only [$P:ident])))
  recurse
  setGoals [hq]
  evalTactic (← `(tactic| (intro n; beta_reduce)))
  recurse

/-- The remaining routes of `rr_row_splits`, without this one. -/
def otherRowRoutes : TacticM Unit :=
  withOptions (fun o => o.set `rr.row.disable (rr.row.disable.get o ++ ",structural")) do
    evalTactic (← `(tactic| rr_row_splits))

/-- Close a leaf: from the context, or as a row of a recursive family. -/
def rowLeaf (recurse : Nat → TacticM Unit) (fuel : Nat) : TacticM Unit := withMainContext do
  if ← closeFromContext then return
  let mut failures : MessageData := m!""
  for rule in [familySplits, chebyshevCombinationSplits, quadraticSplits] ++
      coefficientRules recurse fuel do
    match ← rowAttempt rule with
    | .ok _ => return
    | .error message => failures := m!"{failures}\n{message}"
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
  let some app ← rowApp? p
    | throwError "structural: no rule applies to{indentExpr p}{failures}"
  unless ← isRecursiveFamily app.name do
    throwError "structural: {app.name} is neither structural nor recursive"
  generalizeRowIndex
  if (← rowAttempt (productRows (recurse fuel))) matches .ok _ then return
  otherRowRoutes

/-- The engine configuration of the `structural` route. -/
def rowConfig : Config where
  preserve := (preservedHeads.contains ·)
  leaf := rowLeaf

end Structural

/-- The `structural` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl structural]
def structuralRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (structural): only splitting goals"
  discard introIfForall
  withMainContext (Structural.close Structural.rowConfig 2)

end RealRooted.Tactic
