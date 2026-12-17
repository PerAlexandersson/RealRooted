module

public import RealRooted.Tactic.Row.Support
public meta import RealRooted.Tactic.Row.Support

/-!
# Row tactics: recurrence certificates

Support for the routes that recognize the operator of a recurrence and then apply a theorem about
a named family (`Row.LagTwoEuler`, `Row.EulerPerturbation`, `Row.HalfStep`, …).  Such a route

1. reads the goal with `rowSource`,
2. infers parameters from the first rows and from the multipliers at small indices, and rejects the
   recurrence unless `RowSource.hasOperator` confirms the inferred operator at twelve indices,
3. applies the theorem and proves the seeds, the recurrence for every index and the signs with
   `RowSource.proveSeed`, `RowSource.proveRecurrence` and `proveRowSign`.

The samples in step 2 only reject; every statement used by the theorem is proved in step 3.
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

/-- A goal `(P t).Splits` about a row family with a linear recurrence. -/
structure RowSource where
  /-- The recurrence, whose numeric probes use the actual parameters of the family. -/
  recurrence : LinRecData
  /-- The constant defining the rows. -/
  definition : Ident
  /-- The family applied to its parameters, of type `ℕ → ℝ[X]`. -/
  source : Term
  /-- The equation lemma of the recurrence, applied to the parameters. -/
  equation : Term
  /-- The row index `t`. -/
  index : Term

/-- Read a goal `(P t).Splits` whose rows satisfy a linear recurrence. -/
def rowSource : TacticM RowSource := do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``Polynomial.Splits do throwError "expected a splitting goal"
  let some family ← findPolySeqApp? target | throwError "expected a polynomial row family"
  let some recurrence ← linRec? family.name family.params
    | throwError "expected a linear recurrence"
  let definition := mkIdent family.name
  return {
    recurrence :=
      { recurrence with samples := recurrence.params, sampleTerms := recurrence.terms }
    definition
    source := ← Term.exprToSyntax
      (mkAppN (← mkConstWithFreshMVarLevels family.name) family.params)
    equation := ← Term.exprToSyntax
      (mkAppN (← mkConstWithFreshMVarLevels recurrence.eqn) recurrence.params)
    index := ← Term.exprToSyntax (← mainRowIndex definition) }

namespace RowSource

/-- The rows `P 0, …, P N`. -/
def rows (s : RowSource) (N : Nat) : MetaM (Array QPoly) := do
  let some rows ← linRecRows? s.recurrence N | throwError "could not compute the first rows"
  return rows

/-- The multipliers of the `i`-th derivative of `P (n + j)` for `n ≤ 11`. -/
def multipliers (s : RowSource) (j i : Nat) : MetaM (Array QPoly) :=
  (Array.range 12).mapM fun n => do
    let some a ← s.recurrence.coeffAt? j i n
      | throwError "could not compute the recurrence coefficients"
    return a

/-- The coefficient of `X ^ k` in the multipliers of the `i`-th derivative of `P (n + j)`, as a
polynomial in `n` listed by powers of `n`. -/
def fitCoeff (s : RowSource) (j i k : Nat) : MetaM (Array Rat) := do
  let some c := fitNPoly6? ((← s.multipliers j i).map (·.coeff k))
    | throwError "the recurrence coefficients are not polynomial in the index"
  return c

/-- The coefficient of `X ^ k` in the multiplier of the `i`-th derivative of `P (n + j)`, as a
function of `n` written with the expressions of the definition.  Unlike `fitCoeff` it does not
require a polynomial in `n`. -/
def coefficientFunction (s : RowSource) (j i k : Nat) : TacticM Term :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let zero ← mkNumeral (mkConst ``Real) 0
    let mut total := zero
    for (j', i', A) in s.recurrence.terms do
      if j' != j || i' != i then continue
      let some coefficients ← cfSymPoly? (mkApp A n).headBeta
        | throwError "could not read a coefficient of the recurrence"
      total ← mkAppM ``HAdd.hAdd #[total, coefficients.getD k zero]
    Term.exprToSyntax (← mkLambdaFVars #[n] total)

/-- Whether the multipliers of the recurrence for `n ≤ 11` are exactly the summands
`(j, i, A)` of `expected n`, which stand for `A * D^[i] (P (n + j))`.  This only rejects
candidates. -/
def hasOperator (s : RowSource) (expected : Nat → List (Nat × Nat × QPoly)) : MetaM Bool := do
  for n in [:12] do
    let summands := expected n
    for (j, i, A) in summands do
      unless (← s.recurrence.coeffAt? j i n) == some A do return false
    for (j, i, _) in s.recurrence.terms do
      unless summands.any fun (j', i', _) => j' == j && i' == i do
        let some A ← s.recurrence.coeffAt? j i n | return false
        unless A.isZero do return false
  return true

/-- Prove `P k = p` for an explicit polynomial `p` by unfolding the row. -/
def proveSeed (s : RowSource) (goal : MVarId) : TacticM Unit := do
  setGoals [goal]
  evalTactic (← `(tactic| simp only [$s.definition:ident] <;> rr_cf_identity))
  unless (← getGoals).isEmpty do throwError "unproved initial row"

/-- Prove the recurrence `∀ n, P (n + k) = …` of a theorem from the definition of the rows, after
unfolding the operators `operators` on the right-hand side. -/
def proveRecurrence (s : RowSource) (goal : MVarId) (operators : Array Name := #[]) :
    TacticM Unit := do
  setGoals [goal]
  let expandDerivatives ← if s.recurrence.expandedDerivatives then
      `(tactic| simp only [derivative_add, derivative_sub, derivative_mul, derivative_neg,
        derivative_C, derivative_X, derivative_one, derivative_zero, derivative_X_pow,
        derivative_ofNat, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one])
    else `(tactic| skip)
  let lemmas ← operators.mapM fun name =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent name):ident)
  let unfoldOperators ← if operators.isEmpty then `(tactic| skip)
    else `(tactic| simp only [$lemmas,*])
  -- `rw` closes the goal by itself when the definition has the form of the theorem
  evalTactic (← `(tactic| (
    intro n
    first | beta_reduce | skip
    rw [$s.equation:term] <;> $expandDerivatives:tactic <;> $unfoldOperators:tactic <;>
      rr_cf_identity)))
  unless (← getGoals).isEmpty do throwError "unproved recurrence"

end RowSource

/-- The function `fun n => c₀ + c₁ * n + …` of type `ℕ → ℝ`. -/
def indexFunction (coefficients : Array Rat) : TacticM Term := do
  let n := mkIdent `n
  `(fun $n:ident : ℕ => $(← nPolyTerm coefficients (← `(($n : ℝ)))))

/-- Prove an inequality, possibly for every natural index, between explicit real numbers that are
polynomial in the index. -/
def proveRowSign (goal : MVarId) : TacticM Unit := do
  setGoals [goal]
  if (← instantiateMVars (← goal.getType)).consumeMData.isForall then
    evalTactic (← `(tactic| (
      intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      beta_reduce
      first
        | positivity
        | (norm_num; done)
        | nlinarith [sq_nonneg ((n : ℝ) - 1)])))
  else
    evalTactic (← `(tactic| norm_num))
  unless (← getGoals).isEmpty do throwError "unproved sign condition"

end RealRooted.Tactic
