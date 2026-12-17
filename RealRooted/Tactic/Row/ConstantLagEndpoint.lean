module

public import RealRooted.MaWang.EndpointReflection
public import RealRooted.Recurrence.ConstantLagDifferential
public import RealRooted.Tactic.Row.AffineEndpoint
public meta import RealRooted.Tactic.Row.AffineEndpoint

/-!
# Row tactics: endpoint sequences given by a recurrence with constant coefficients

Let the rows satisfy `P (n + k) = ∑ j < k, A j * P (n + j)` with polynomials `A j` that do not
depend on `n`.  The route solves linear equations over `ℚ` for an identity

`(n + σ) P (n + 1) = (μ n + β X + u) P n + d X (X + c) (P n)'`,

proves it for all `n` (`RealRooted.differential_identity_of_constant_recurrence`), and applies the
endpoint criterion: directly for `0 < μ`, and after the reflection `X ↦ -c - X` for `μ < 0`
(`RealRooted.MaWang.splits_endpointRows_of_affine`, `splits_endpointRows_of_reflected`).  If the
first row does not satisfy the hypotheses on the seed, the sequence is continued to at most eight
earlier rows.

Ported from `RowConstantLagEndpoint` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs); the induction is a theorem here instead of
a tactic proof for each recurrence, and the continuation to earlier rows is new.
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace ConstantLagEndpointRoute

/-- The differential identity of the module docstring. -/
private structure Lift where
  multipliers : Array QPoly
  mu : Rat
  beta : Rat
  u : Rat
  sigma : Rat
  d : Rat
  c : Rat

/-- The data of the endpoint theorem; `early` lists the rows from the seed to `P 0`. -/
private structure Candidate extends Lift where
  a : Rat
  L : Nat
  r : Nat
  early : Array QPoly

/-- The linear equations expressing that the combination of the columns vanishes. -/
private def coefficientEquations (columns : Array QPoly) : Array (Array Rat) :=
  (Array.range (columns.foldl (fun size p => max size p.coeffs.size) 0)).map fun i =>
    columns.map (·.coeff i)

/-- A solution of the equations with last entry one. -/
private def solve? (equations : Array (Array Rat)) (size : Nat) : Option (Array Rat) :=
  (ratNullspace equations size).findSome? fun v =>
    if v.back! == 0 then none else some (v.map (· / v.back!))

/-- Solve for the differential identity. -/
private def lift? (A rows : Array QPoly) : Option Lift := do
  let k := A.size
  let mut equations := #[]
  for j in [:k] do
    let previous :=
      if j == 0 then QPoly.const 0 else QPoly.smul (k - j + 1 : Nat) A[j - 1]!
    equations := equations ++ coefficientEquations #[QPoly.smul (k - j : Nat) A[j]!,
      QPoly.X * A[j]!.derivative, QPoly.X * QPoly.X * A[j]!.derivative,
      -(previous + A[k - 1]! * A[j]!)]
  let operator ← solve? equations 4
  let (mu, linear, d) := (operator[0]!, operator[1]!, operator[2]!)
  guard (mu != 0 && 0 < d && 0 < linear)
  equations := #[]
  for j in [:k] do
    let (p, q) := (rows[j]!, rows[j + 1]!)
    equations := equations ++ coefficientEquations #[q, -p, -(QPoly.X * p),
      QPoly.smul j q - QPoly.smul (j * mu) p - QPoly.norm #[0, linear, d] * p.derivative]
  let seeds ← solve? equations 4
  return { multipliers := A, mu, beta := seeds[2]!, u := seeds[1]!, sigma := seeds[0]!, d,
           c := linear / d }

/-- The row before `rows[0]`. -/
private def previousRow? (A rows : Array QPoly) : Option QPoly := do
  let mut rest := rows[A.size - 1]!
  for j in [1:A.size] do rest := rest - A[j]! * rows[j - 1]!
  rest.divExact? A[0]!

/-- The schedule of the endpoint theorem for the sequence that starts with the first of the rows
`early` and reaches `P 0` with the last one. -/
private def schedule? (l : Lift) (early : Array QPoly) : Option Candidate := do
  let s := early.size - 1
  let a := l.beta / l.d
  let L := l.d * l.c / (if 0 < l.mu then l.mu else -l.mu)
  let start := (l.u - l.mu * s) / (l.d * l.c)
  let r := if 0 < l.mu then L * (a - start) else L * start
  guard (L.den == 1 && r.den == 1 && 0 ≤ r && r < L * a && 0 < l.sigma - s)
  let seed := early[0]!
  guard (endpointSeedPlausible l.c seed)
  for i in [:s] do
    let t : Rat := (i : Rat) - s
    guard (QPoly.smul (t + l.sigma) early[i + 1]! ==
      QPoly.norm #[l.mu * t + l.u, l.beta] * early[i]! +
        QPoly.norm #[0, l.d * l.c, l.d] * early[i]!.derivative)
  return { l with a, L := L.num.toNat, r := r.num.toNat, early }

/-- Read the identity and the schedule, and reject other recurrences. -/
private def infer (s : RowSource) : MetaM Candidate := do
  let k := s.recurrence.offset
  unless 2 ≤ k && k ≤ 8 && s.recurrence.terms.all fun (_, i, _) => i == 0 do
    throwError "expected a recurrence of order between two and eight without derivatives"
  let mut A := #[]
  for j in [:k] do
    let values ← s.multipliers j 0
    unless values.all (· == values[0]!) do
      throwError "the recurrence coefficients depend on the index"
    A := A.push values[0]!
  let some lift := lift? A (← s.rows k)
    | throwError "no first-order differential identity with endpoint operator"
  let mut window := (← s.rows (k - 1)).extract 0 k
  let mut early := #[window[0]!]
  for _ in [:9] do
    if let some candidate := schedule? lift early then return candidate
    let some p := previousRow? A window | break
    window := #[p] ++ window.pop
    early := #[p] ++ early
  throwError "no integral endpoint schedule with an admissible first row"

/-- Expand derivatives of explicit polynomials and prove the identity. -/
private def explicitIdentity : TacticM (TSyntax `tactic) :=
  `(tactic| (
    first
      | simp only [derivative_add, derivative_sub, derivative_mul, derivative_neg, derivative_C,
          derivative_X, derivative_one, derivative_zero, derivative_X_pow, derivative_ofNat,
          zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
      | skip
    rr_cf_identity))

/-- Prove the differential identity for all `n` and add it to the context. -/
private def addLift (s : RowSource) (l : Lift) (name : Ident) : TacticM Unit := do
  let k := l.multipliers.size
  let multipliers ← l.multipliers.mapM fun p => qpolyTerm p
  let identity ← explicitIdentity
  let (mu, beta, u, sigma) := (← ratTerm l.mu, ← ratTerm l.beta, ← ratTerm l.u, ← ratTerm l.sigma)
  let (linear, d) := (← ratTerm (l.d * l.c), ← ratTerm l.d)
  let n := mkIdent `n
  evalTactic (← `(tactic|
    have $name:ident : ∀ $n:ident : ℕ, C (($n : ℝ) + $sigma) * $s.source ($n + 1) =
        (C ($n : ℝ) * C ($mu) + (C ($beta) * X + C ($u))) * $s.source $n +
          (C ($linear) * X + C ($d) * X ^ 2) * derivative ($s.source $n) := by
      refine RealRooted.differential_identity_of_constant_recurrence (k := $(rowNumLit (k - 1)))
        (A := fun j : ℕ => ([$multipliers,*] : List ℝ[X]).getD j 0) ?_ ?_ ?_ ?_
      · intro n
        change $s.source (n + $(rowNumLit k)) = _
        rw [$s.equation:term]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
          List.getD_cons_succ, zero_add, add_zero]
        rr_cf_identity
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        $identity:tactic
      · intro j hj
        interval_cases j <;>
          simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, zero_add] <;>
          $identity:tactic
      · intro j hj
        interval_cases j <;> simp only [$s.definition:ident, Nat.reduceAdd, zero_add] <;>
          $identity:tactic))

/-- Prove `(P t).Splits` for an endpoint sequence given by a recurrence with constant
coefficients. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let l ← infer s
    let seed := l.early[0]!
    let start := l.early.size - 1
    let lift := mkIdent (← mkFreshUserName `lift)
    addLift s l.toLift lift
    let identity ← explicitIdentity
    let (c, a, d, sigma) :=
      (← ratTerm l.c, ← ratTerm l.a, ← ratTerm l.d, ← ratTerm (l.sigma - start))
    let (L, r, shift) := (rowNumLit l.L, rowNumLit l.r, rowNumLit start)
    let schedule ← if 0 < l.mu then
        `(fun n : ℕ => $c * ($a + (n : ℝ) / ($L : ℕ) - (($r : ℕ) : ℝ) / ($L : ℕ)))
      else `(fun n : ℕ => $c * ((($r : ℕ) : ℝ) / ($L : ℕ) - (n : ℝ) / ($L : ℕ)))
    let mut explicit := #[← endpointSeedTerm seed]
    for p in l.early.extract 1 l.early.size do explicit := explicit.push (← qpolyTerm p)
    let rows ← `(RealRooted.MaWang.endpointRows $c $a $schedule
      (fun n : ℕ => $d / ((n : ℝ) + $sigma)) $(explicit[0]!))
    -- the explicit rows from the seed to `P 0`
    let mut reached := mkIdent (← mkFreshUserName `row)
    evalTactic (← `(tactic| have $reached:ident : $rows 0 = $(explicit[0]!) := rfl))
    for i in [:start] do
      let next := mkIdent (← mkFreshUserName `row)
      evalTactic (← `(tactic|
        have $next:ident : $rows $(rowNumLit (i + 1)) = $(explicit[i + 1]!) := by
          rw [RealRooted.MaWang.endpointRows, $reached:ident]
          simp only [RealRooted.MaWang.endpointStep]
          $identity:tactic))
      reached := next
    evalTactic (← `(tactic|
      rw [RealRooted.MaWang.eq_endpointRows_add (P := $s.source) (c := $c) (a := $a) (d := $d)
        (σ := $sigma) (b := $schedule) (seed := $(explicit[0]!)) $shift (by norm_num)
        (by
          rw [$reached:ident]
          -- `simp` closes the goal by itself when the row is written in the same form
          simp only [$s.definition:ident] <;> rr_cf_identity)
        (by
          intro n
          have h := $lift n
          simp only [RealRooted.MaWang.endpointStep]
          linear_combination (norm := rr_cf_identity) h) $s.index]))
    let theoremName := mkIdent (if 0 < l.mu then ``MaWang.splits_endpointRows_of_affine
      else ``MaWang.splits_endpointRows_of_reflected)
    evalTactic (← `(tactic|
      refine $theoremName $L $r (by norm_num) (by norm_num) (by norm_num)
        (fun n => by positivity) ?_ ?_ ?_ _))
    let [leading, splits, roots] ← getGoals | throwError "unexpected side goals"
    proveEndpointSeed seed leading splits roots

end ConstantLagEndpointRoute

/-- The `constantLagEndpoint` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl constantLagEndpoint]
def constantLagEndpointRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (constantLagEndpoint): only splitting goals"
  ConstantLagEndpointRoute.prove

end RealRooted.Tactic
