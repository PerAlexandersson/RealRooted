module

public import RealRooted.EulerianTriangles.LagTwoRecurrence
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate

/-!
# Row tactics: positive lag-two Euler recurrences

The rows `P 0 = w`, `P 1 = u + v * X` and

`P (n + 2) = lagTwoEulerStep (n + 1) (a n) (b n) (P (n + 1)) + c n * X * lagTwoEulerCore n (P n)`

with `0 < w, u, v`, `0 < a n ≤ b n` and `0 ≤ c n` have simple negative roots.  The route reads
`a`, `b` and `c` as polynomials in `n` from three coefficients of the recurrence, compares the
whole operator at small indices, and proves the recurrence before it applies
`splits_of_lagTwoEuler_recurrence`.

Ported from `RowDifferentialLag` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace LagTwoEulerRoute

/-- The seeds and the coefficient functions, listed by powers of the index. -/
private structure Candidate where
  w : Rat
  u : Rat
  v : Rat
  a : Array Rat
  b : Array Rat
  c : Array Rat

/-- The summands of the lag-two Euler operator at the index `n`. -/
private def operator (a b c n : Rat) : List (Nat × Nat × QPoly) :=
  [(1, 0, QPoly.norm #[a, a + b * (n + 1)]), (1, 1, QPoly.norm #[0, b, -b]),
    (0, 0, QPoly.norm #[0, c * (n + 1)]), (0, 1, QPoly.norm #[0, 0, c * (n - 1)]),
    (0, 2, QPoly.norm #[0, 0, 0, -c])]

/-- Read the candidate and reject operators and signs that do not fit at small indices. -/
private def infer (s : RowSource) : MetaM Candidate := do
  unless s.recurrence.offset == 2 do throwError "expected a recurrence of order two"
  let rows ← s.rows 1
  let w := rows[0]!.coeff 0
  let u := rows[1]!.coeff 0
  let v := rows[1]!.coeff 1
  unless rows[0]! == QPoly.const w && rows[1]! == QPoly.norm #[u, v] && 0 < w && 0 < u && 0 < v do
    throwError "expected a positive constant row and a positive linear row"
  let a ← s.fitCoeff 1 0 0
  let b ← s.fitCoeff 1 1 1
  let c := (← s.fitCoeff 0 2 3).map (- ·)
  let at' (f : Array Rat) (n : Nat) : Rat := (QPoly.norm f).eval n
  unless (List.range 12).all fun n => 0 < at' a n && at' a n ≤ at' b n && 0 ≤ at' c n do
    throwError "the coefficient signs fail at a small index"
  unless ← s.hasOperator fun n => operator (at' a n) (at' b n) (at' c n) n do
    throwError "the recurrence is not a lag-two Euler recurrence"
  return { w, u, v, a, b, c }

/-- Prove `(P t).Splits` for a positive lag-two Euler recurrence. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let d ← infer s
    evalTactic (← `(tactic|
      refine RealRooted.splits_of_lagTwoEuler_recurrence (P := $s.source)
        (a := $(← indexFunction d.a)) (b := $(← indexFunction d.b))
        (c := $(← indexFunction d.c)) (w := $(← ratTerm d.w)) (u := $(← ratTerm d.u))
        (v := $(← ratTerm d.v)) (by norm_num) (by norm_num) (by norm_num)
        ?_ ?_ ?_ ?_ ?_ ?_ $s.index))
    let [zero, one, ha, hab, hc, recurrence] ← getGoals | throwError "unexpected side goals"
    for goal in [zero, one] do s.proveSeed goal
    for goal in [ha, hab, hc] do proveRowSign goal
    s.proveRecurrence recurrence #[``lagTwoEulerStep, ``lagTwoEulerCore_eq, ``theta]

end LagTwoEulerRoute

/-- The `lagTwoEuler` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl lagTwoEuler]
def lagTwoEulerRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (lagTwoEuler): only splitting goals"
  LagTwoEulerRoute.prove

end RealRooted.Tactic
