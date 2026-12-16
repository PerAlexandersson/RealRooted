module

public import RealRooted.GammaTransform.ReflectedChebyshev
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Support
public meta import RealRooted.Tactic.Row.Support
public import RealRooted.Tactic.Row.SideGoals
import RealRooted.Tactic.Row.Subseq
public meta import RealRooted.Tactic.Row.Subseq

/-!
# Row tactics: gamma transforms of Chebyshev rows

For a linear polynomial `z`, a scale `s` and parameters `-1 ≤ c` and `0 < t`, the rows with
`P 0 = s`, `P 1 = s * ((z + 1) ^ 2 + (2 + c) * t * z)` and

`P (n + 2) = ((z + 1) ^ 2 + 2 * t * z) * P (n + 1) - t ^ 2 * z ^ 2 * P n`

are affine copies of gamma transforms of reflected Chebyshev rows, so they split.  The route reads
`z`, `t` and `c` from the recurrence and the seeds, possibly after a few initial rows, and proves
the recurrence and both seeds before it applies `splits_of_gamma_recurrence`.

Ported from `RowGammaChebyshev` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace GammaChebyshevRoute

open RealRooted.GammaChebyshev

/-- Fail with a message naming the route. -/
private def fail (message : String) : MetaM α :=
  throwError "rr_row (gammaChebyshev): {message}"

/-- The nonnegative rational square root of a rational square. -/
private def rationalSqrt? (q : Rat) : Option Rat :=
  if q < 0 then none else
    let n := q.num.natAbs
    let d := q.den
    if n.sqrt * n.sqrt == n && d.sqrt * d.sqrt == d then
      some ((n.sqrt : Rat) / d.sqrt)
    else none

/-- A square root of degree at most one. -/
private def linearSquareRoot? (q : QPoly) : Option QPoly := do
  if q.natDegree > 2 then none
  let result ← if q.coeff 2 == 0 then do
    if q.coeff 1 != 0 then none
    let c ← rationalSqrt? (q.coeff 0)
    pure (QPoly.const c)
  else do
    let a ← rationalSqrt? (q.coeff 2)
    pure (QPoly.norm #[q.coeff 1 / (2 * a), a])
  if result.pow 2 == q then some result else none

/-- The data of `splits_of_gamma_recurrence`, for the rows from index `shift` on. -/
private structure Candidate where
  shift : Nat
  c : Rat
  t : Rat
  scale : Rat
  z : QPoly

/-- Read the possible parameters from the recurrence and the seeds. -/
private def infer (recurrence : LinRecData) : MetaM (Array Candidate) := do
  unless 2 ≤ recurrence.offset && recurrence.offset ≤ 10 do fail "Expected two ordinary lags"
  let shift := recurrence.offset - 2
  unless recurrence.terms.all (fun (lag, order, _) =>
      shift ≤ lag && lag < recurrence.offset && order == 0) do
    fail "Expected two ordinary lags"
  let (some a, some b) :=
    (← recurrence.coeffAt? (shift + 1) 0 0, ← recurrence.coeffAt? shift 0 0)
    | fail "Could not compute recurrence coefficients"
  unless a.natDegree ≤ 2 do fail "Expected a quadratic gamma multiplier"
  let some root := linearSquareRoot? (-b) | fail "Expected a negative square lag"
  let some rows ← linRecRows? recurrence recurrence.offset
    | fail "Could not compute the seed window"
  let seed := rows[shift]!
  unless seed.natDegree == 0 do fail "Expected a constant first row"
  let scale := seed.coeff 0
  let mut result := #[]
  for l in #[root, -root] do
    if l.isZero then continue
    let some square := linearSquareRoot? (a - QPoly.smul 2 l) | continue
    for q in #[square, -square] do
      let z := q - QPoly.const 1
      if z.isZero then continue
      let some ratio := l.divExact? z | continue
      unless ratio.natDegree == 0 && ratio.coeff 0 > 0 do continue
      let mut c : Rat := 0
      if scale != 0 then
        let some perturbation := (QPoly.smul scale⁻¹ rows[shift + 1]! - a).divExact? l | continue
        unless perturbation.natDegree == 0 do continue
        c := perturbation.coeff 0
      unless c ≥ -1 do continue
      result := result.push { shift := shift, c := c, t := ratio.coeff 0, scale := scale, z := z }
  return result

/-- Prove both seeds and the whole recurrence for one candidate. -/
private def certify (recurrence : LinRecData) (candidate : Candidate) : TacticM Unit := do
  let P := mkIdent recurrence.P
  let (_, index) ← alignRow recurrence.P candidate.shift (smallRowSplits P)
  withMainContext do
    let c ← ratTerm candidate.c
    let t ← ratTerm candidate.t
    let scale ← ratTerm candidate.scale
    let z ← qpolyTerm candidate.z
    let source ← shiftedSeq
      (← Term.exprToSyntax
        (mkAppN (← mkConstWithFreshMVarLevels recurrence.P) recurrence.params)) candidate.shift
    let equation ← Term.exprToSyntax
      (mkAppN (← mkConstWithFreshMVarLevels recurrence.eqn) recurrence.params)
    evalTactic (← `(tactic|
      refine splits_of_gamma_recurrence (P := $source) $c $t $scale $z
        (by norm_num) (by norm_num) (by compute_degree!) ?_ ?_ ?_ $index))
    let [seed0, seed1, identity] ← getGoals | fail "Unexpected gamma certificate obligations"
    setGoals [identity]
    evalTactic (← `(tactic| (
      intro n
      try beta_reduce
      rw [$equation:term] <;> rr_cf_identity)))
    unless (← getGoals).isEmpty do fail "Unproved complete gamma recurrence"
    for goal in [seed0, seed1] do
      setGoals [goal]
      evalTactic (← `(tactic| simp only [$P:ident] <;> rr_cf_identity))
      unless (← getGoals).isEmpty do fail "Unproved gamma seed"

/-- Try the candidates in order and keep the first complete certificate. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    unless target.isAppOf ``Polynomial.Splits do fail "Expected polynomial splitting"
    let some family ← findPolySeqApp? target | fail "Expected a row family"
    let some recurrence ← linRec? family.name family.params
      | fail "Expected a recurrence"
    let recurrence :=
      { recurrence with samples := recurrence.params, sampleTerms := recurrence.terms }
    let candidates ← infer recurrence
    let mut failures := #[]
    for candidate in candidates do
      match ← rowAttempt (certify recurrence candidate) with
      | .ok _ => return
      | .error message =>
        failures := failures.push
          (m!"gamma parameters {candidate.c}, {candidate.t}", message)
    throwRowFailures "No certified gamma-Chebyshev recurrence" failures

end GammaChebyshevRoute

/-- The `gammaChebyshev` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl gammaChebyshev]
def gammaChebyshevRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do
    throwError "rr_row (gammaChebyshev): only splitting goals"
  GammaChebyshevRoute.prove

end RealRooted.Tactic
