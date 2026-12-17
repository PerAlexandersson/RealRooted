module

public import RealRooted.Recurrence.Reflection
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
public import RealRooted.Tactic.Row.Reverse
public meta import RealRooted.Tactic.Row.Reverse

/-!
# Row tactics: reflected rows `P n (-X)`

A linear recurrence `P (n + k) = ∑ j < k, a j n * P (n + j)` whose leading multiplier
`a (k - 1) n` has odd degree and a negative leading coefficient, such as
`P (n + 2) = -X * P (n + 1) - P n`, does not fit the sign conditions of the row theorems.  The
reflected rows `R n = c * P n (-X)`, with a fixed sign `c = ±1` chosen so that the rows `R n`
have positive leading coefficients, satisfy the recurrence with multipliers `a j n (-X)`, whose
leading multiplier has a positive leading coefficient.

`reflection?` checks the signs on the computed rows and multipliers and fits the reflected
multipliers exactly as polynomials in `n`; `reflectionLink` defines the reflected rows as an
auxiliary recursive definition under the current declaration and proves
`∀ n, P n = C c * (R n).comp (-X)` (`RealRooted.eq_C_mul_comp_neg_X_of_linearRecurrence`).
The rows `R n` then go to `rr_row_splits`, and splitting transfers back
(`RealRooted.splits_of_eq_C_mul_comp_neg_X`).  The route never reflects an auxiliary reflected
sequence again.

The front end calls the route only after every other route of `rr_row_splits` has failed, and a
failure leaves the goal and the error message of those routes unchanged.

Ported from the treatment of recurrences with negative leading multipliers in
`real-rooted-oeis-proofs` (https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial
open Lean.Parser.Term

namespace RealRooted.Tactic

/-- `p (-X)`. -/
def QPoly.compNegX (p : QPoly) : QPoly :=
  QPoly.norm (p.coeffs.mapIdx fun i a => if i % 2 == 0 then a else -a)

/-- The reflected recurrence of a sequence: the sign `c`, the first rows `c * P m (-X)`, and
the reflected multipliers `(lag j, coefficients)`, listed by powers of `X`, each by powers
of `n`. -/
structure Reflection where
  /-- The linear recurrence data of the original sequence. -/
  L : LinRecData
  /-- The sign `c = ±1` of the reflected rows. -/
  sign : Rat
  /-- The reflected first rows, `c * P m (-X)`. -/
  base : Array QPoly
  /-- The reflected multipliers `a j n (-X)`, as `(lag j, coefficients)`. -/
  terms : Array (Nat × Array (Array Rat))

/-- The reflected recurrence of `P`, for an ordinary linear recurrence of any finite order
without fixed parameters whose leading multiplier has odd degree and a negative leading
coefficient at every sampled index, and whose computed reflected rows are real-rooted with
leading coefficients of one sign.  The multipliers must be polynomials in `n` of degree at most
six. -/
def reflection? (P : Name) : MetaM (Option Reflection) := do
  let some L ← linRec? P | return none
  let k := L.offset
  unless k ≥ 1 && L.params.isEmpty && L.terms.all (fun (j, i, _) => j < k && i == 0) do
    return none
  -- the leading multiplier has the wrong sign, and the reflection repairs it
  for n in [0:12] do
    let some a ← L.coeffAt? (k - 1) 0 n | return none
    if a.isZero || a.natDegree % 2 == 0 || 0 ≤ a.lead then return none
  let sampleCount := max 12 (k + 1)
  let some rows ← linRecRows? L sampleCount | return none
  let reflected := rows.map QPoly.compNegX
  let some first := reflected.find? (!·.isZero) | return none
  let sign : Rat := if 0 < first.lead then 1 else -1
  for p in reflected do
    if p.isZero then continue
    if sign * p.lead ≤ 0 || !p.realRooted then return none
  let base := (reflected.extract 0 k).map (QPoly.smul sign)
  let mut terms := #[]
  for j in [0:k] do
    let mut values : Array QPoly := #[]
    for n in [0:12] do
      let some a ← L.coeffAt? j 0 n | return none
      values := values.push a.compNegX
    let some cs := fitXPoly? values | return none
    terms := terms.push (j, cs)
  return some { L, sign, base, terms }

/-- Is `P` an auxiliary reflected sequence of this route? -/
def isNegAux (P : Name) : Bool :=
  match P with
  | .str _ s => s.startsWith "negAux"
  | _ => false

/-- Close `p = q` for explicit polynomials, possibly composed with `-X`, by evaluation. -/
def compNegXIdentity : TacticM (TSyntax `tactic) :=
  `(tactic| (
    apply Polynomial.funext
    intro x
    simp only [RealRooted.div_ofNat_eq_C_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_zero, Polynomial.eval_natCast]
    first | done | ring1 | (push_cast; ring1) | rr_cf_field))

/-- The `simp only` call expanding the sums over `Finset.range k` of the recurrence theorem. -/
def reflectionExpand : TacticM (TSyntax `tactic) :=
  `(tactic| simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero])

/-- Define the reflected sequence and prove the link `∀ n, P n = C c * (R n).comp (-X)`;
returns the name of the link. -/
def reflectionLink (P : Name) (rf : Reflection) : TacticM Ident := do
  let nm ← freshAuxName "negAux"
  -- a private sequence (under an `example` in a module, say) is referred to by its user name
  let R := mkIdent ((privateToUserName? nm).getD nm)
  let n := mkIdent `n
  let N ← `(($n : ℝ))
  let k := rf.L.offset
  let row (j : Nat) : TacticM Term :=
    if j == 0 then `($R $n:ident) else `($R ($n + $(rowNumLit j)))
  let mut summands : Array Term := #[]
  for (j, cs) in rf.terms do
    if cs.all (·.all (· == 0)) then continue
    summands := summands.push (← `($(← xPolyTerm cs N) * $(← row j)))
  let some first := summands[0]? | throwError "rr_row: the reflected recurrence vanishes"
  let mut body := first
  for t in summands.extract 1 summands.size do
    body ← `($body + $t)
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for m in [0:k] do
    alts := alts.push (← `(matchAltExpr| | $(rowNumLit m) => $(← qpolyTerm rf.base[m]!)))
  alts := alts.push (← `(matchAltExpr| | $n:ident + $(rowNumLit k) => $body))
  -- under a private declaration (an `example` in a module, say) the sequence is private too
  let defStx ← match privateToUserName? nm with
    | some user => `(command|
        private noncomputable def $(mkIdent (`_root_ ++ user)) : ℕ → ℝ[X] :=
          fun $alts:matchAlt*)
    | none => `(command|
        noncomputable def $(mkIdent (`_root_ ++ nm)) : ℕ → ℝ[X] := fun $alts:matchAlt*)
  elabAuxCommand defStx
  let Pi := mkIdent P
  let eqn := mkIdent rf.L.eqn
  let i := mkIdent `i
  -- the multipliers of `P` and of `R` as functions of `n` and the lag `i`
  let mut a ← `((0 : ℝ[X]))
  for j in (List.range k).reverse do
    let f ← lrCoeffFun rf.L j 0
    a ← `(if $i:ident = $(rowNumLit j) then $f $n:ident else $a)
  let mut b ← `((0 : ℝ[X]))
  for j in (List.range k).reverse do
    let cs := (rf.terms.find? (·.1 == j)).map (·.2) |>.getD #[]
    let f ← xPolyTerm cs N
    b ← `(if $i:ident = $(rowNumLit j) then $f else $b)
  let expand ← reflectionExpand
  let identity ← compNegXIdentity
  let c ← ratTerm rf.sign
  let link := mkIdent `hlink_neg
  evalTactic (← `(tactic|
    have $link:ident := RealRooted.eq_C_mul_comp_neg_X_of_linearRecurrence
      (P := $Pi) (R := $R) (k := $(rowNumLit k)) (c := $c)
      (a := fun $n:ident $i:ident : ℕ => $a) (b := fun $n:ident $i:ident : ℕ => $b)
      (fun $n:ident => by
        rw [$eqn:ident $n:ident]
        first | done | (beta_reduce; $expand:tactic <;> rr_ring))
      (fun $n:ident => by
        rw [$R:ident]
        first | done | ($expand:tactic <;> rr_ring))
      (fun $n:ident $i:ident hi => by
        interval_cases $i:ident <;> (
          beta_reduce
          $expand:tactic
          $identity:tactic))
      (fun $i:ident hi => by
        interval_cases $i:ident <;> (
          simp only [$Pi:ident, $R:ident]
          $identity:tactic))))
  return link

/-- `rr_row_splits` through the reflected rows `c * P n (-X)`. -/
def reflectedRowGoal : TacticM Unit := do
  discard introIfForall
  withMainContext do
  let some P ← findPolySeqConst? (← instantiateMVars (← getMainTarget))
    | throwError "rr_row: no sequence"
  if isNegAux P || isRevAux P then throwError "rr_row: no reflection of an auxiliary sequence"
  let some rf ← reflection? P
    | throwError "rr_row: the leading multiplier does not have the sign that the reflected \
        route repairs"
  let t ← Term.exprToSyntax (← mainRowIndex (mkIdent P))
  let link ← reflectionLink P rf
  withMainContext do
  evalTactic (← `(tactic|
    exact RealRooted.splits_of_eq_C_mul_comp_neg_X $link (fun n => by rr_row_splits) $t))

/-- The `reflected` row route, registered for the row front ends (`runRowRoute`). -/
@[rr_row_route_impl reflected]
def reflectedRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row: the reflected route proves splitting only"
  reflectedRowGoal

end RealRooted.Tactic
