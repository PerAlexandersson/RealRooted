module

public import RealRooted.Tactic.Row.Routes
public import RealRooted.Tactic.Product.Interlacing
public import RealRooted.ThreeTermRecurrence.Degree
public meta import RealRooted.Tactic.Row.Routes
public meta import RealRooted.Tactic.Product.Interlacing
public meta import RealRooted.ThreeTermRecurrence.Degree

/-!
# Reading a recurrence off a definition

Shared front end of the recurrence tactics (`RealRooted.Tactic.Recurrence.*`) and of the
real-rootedness and interlacing tactics built on them.  For a sequence defined by one of

```lean
def P : ℕ → ℝ[X]
  | 0 => base
  | n + 1 => L n * P n                                        -- product
  | n + 1 => A n * (P n).derivative + B n * P n                -- first order
  | n + 1 => A n * (P n).derivative.derivative
      + B n * (P n).derivative + C n * P n                    -- second order
  | n + 2 => a n * P (n + 1) + b n * P n                       -- three-term
```

`rowRec?` reads the recurrence off the equation lemmas, `rowRecSetup` finds the sequence
in the goal, and `RowRec.hrecTerm` is the recurrence argument for the theorems.

The right side is read up to the order of the summands and of the factors, signs
(`a * P (n + 1) - b * P n`), bare rows (`P (n + 1) + X * P n`), repeated rows, and
distribution of row-independent factors over sums (`c * (s + t)` and `(s + t) * c`, also
nested).  The left side may be `P (n + k)` with explicit base rows `P 0, …, P (k - 1)`:
the theorems are then applied to the shifted sequence `m ↦ P (m + k - 1)` (or
`m ↦ P (m + k - 2)` for three-term recurrences).  If the definition already has the
shape of the theorems, the recurrence argument is `fun _ => rfl`; otherwise it is
`show ∀ n, P (n + k) = … from fun n => (P.eq_i n).trans (by ring)`.

Unrecognized recurrences are reported with the summands that were read, and the
row tactics trace their failed strategies under `trace.rr.row`.

`rr_row_side` closes the side goals of the row theorems; the `?` variants of the row
tactics print an `apply … <;> rr_row_side` certificate.

## One session per call

A row-tactic call, including the row tactics that its routes run for side goals, shares one
`RowSession` (`withRowSession`, entered by `withRowAttemptLog`):

* a heartbeat allowance `rr.row.totalHeartbeats` for the whole call.  Every route attempt
  still gets a fresh local clock of `maxHeartbeats`, but capped by what the call has left, so
  nested retries cannot refill the allowance (`withRowHeartbeats`);
* the routes that used their whole local clock on a goal, which are not run again on the same
  goal (`rowRoute`).

The session follows `ProofsOeis/Tactic/RowSession.lean` and `ProofsOeis/Tactic/Heartbeat.lean`
of the real-rooted-oeis-proofs repository (`withBudget`, `withCap` and the `exhausted` memo).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

initialize registerTraceClass `rr.row

/-- Whether row-tactic front ends print their route attempt log. -/
register_option rr.row.explain : Bool := {
  defValue := false
  descr := "print the route attempt log of each row tactic call"
}

/-- Whether row-tactic explain tables include heartbeat counts. -/
register_option rr.row.explain.heartbeats : Bool := {
  defValue := true
  descr := "include heartbeat counts in row tactic explain tables"
}

/-- The heartbeat allowance of one row-tactic call, shared by all its route attempts. -/
register_option rr.row.totalHeartbeats : Nat := {
  defValue := 0
  descr := "heartbeats (in thousands) that one row tactic call may use in total, including \
    its nested route attempts and nested row tactics; 0 means four times maxHeartbeats"
}

/-- Comma-separated stable route names that row-tactic front ends must skip. -/
register_option rr.row.disable : String := {
  defValue := ""
  descr := "comma-separated row route names to skip"
}

/-- The outcome of one named row-tactic route. -/
inductive RowRouteOutcome where
  /-- The route closed its goal. -/
  | ok
  /-- The route ran and failed. -/
  | failed
  /-- The route exhausted its heartbeat budget. -/
  | timedOut
  /-- A cheap probe rejected the route. -/
  | vetoed
  /-- Hints prevented the route from running. -/
  | skipped

/-- One entry of a row-tactic route attempt log. -/
structure RowAttemptEntry where
  /-- The stable route name. -/
  route : Name
  /-- The number of enclosing routes using the same attempt log. -/
  depth : Nat
  /-- Whether this route is still running inside this attempt log. -/
  running : Bool
  /-- How the route finished. -/
  outcome : RowRouteOutcome
  /-- The internal heartbeat-counter delta. -/
  heartbeats : Nat
  /-- The first line of the failure, veto, or skip reason. -/
  reason : String

/-- The call-local mutable route attempt log of a row tactic front end. -/
abbrev RowAttemptLog := IO.Ref (Array RowAttemptEntry)

private inductive RowAttemptError where
  | failed (message : MessageData)
  | timedOut (message : MessageData)

/-- Recurrence shapes supported by the recurrence tactics. -/
inductive RecShape where
  /-- `P (n + 1) = L n * P n` -/
  | product
  /-- `P (n + 1) = A n * (P n)' + B n * P n` -/
  | deriv₁
  /-- `P (n + 1) = A n * (P n)'' + B n * (P n)' + C n * P n` -/
  | deriv₂
  /-- `P (n + 2) = a n * P (n + 1) + b n * P n` -/
  | lag
  /-- `P (n + 2) = a n * P (n + 1)` -/
  | lagLeft
  /-- `P (n + 2) = b n * P n` -/
  | lagRight
  deriving BEq, Inhabited

namespace RecShape

/-- The summands `(lag, derivatives)` of the shape, in the order of the theorems. -/
def slots : RecShape → List (Nat × Nat)
  | product => [(1, 0)]
  | deriv₁ => [(1, 1), (1, 0)]
  | deriv₂ => [(1, 2), (1, 1), (1, 0)]
  | lag => [(1, 0), (2, 0)]
  | lagLeft => [(1, 0)]
  | lagRight => [(2, 0)]

/-- The offset `k` of the left side `P (n + k)` in the theorems. -/
def base : RecShape → Nat
  | lag | lagLeft | lagRight => 2
  | _ => 1

/-- Three-term shapes. -/
def isLag (s : RecShape) : Bool := s.base == 2

/-- A description for messages. -/
def describe : RecShape → String
  | product => "product `P (n + 1) = L n * P n`"
  | deriv₁ => "first order `P (n + 1) = A n * (P n)' + B n * P n`"
  | deriv₂ => "second order `P (n + 1) = A n * (P n)'' + B n * (P n)' + C n * P n`"
  | lag => "three-term `P (n + 2) = a n * P (n + 1) + b n * P n`"
  | lagLeft => "two-step `P (n + 2) = a n * P (n + 1)`"
  | lagRight => "two-step `P (n + 2) = b n * P n`"

end RecShape

/-- Recover a natural index, also from a definitionally nonnegative integer cast. -/
def naturalRowIndex? (e : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType e)
  if ty.isConstOf ``Nat then return some e
  unless ty.isConstOf ``Int do return none
  let e ← withTransparency .default (whnf e)
  if e.isAppOfArity ``Int.ofNat 1 then return some e.appArg!
  return none

/-- Apply a row family to a natural index, inserting its integer cast when required. -/
private def applyNaturalRow (family index : Expr) : MetaM Expr := do
  let .forallE _ dom _ _ ← whnfR (← inferType family)
    | throwError "expected a row family"
  if dom.isConstOf ``Int then return mkApp family (mkApp (mkConst ``Int.ofNat) index)
  unless dom.isConstOf ``Nat do throwError "expected a natural or integer row index"
  return mkApp family index

/-- `j` if `e` is `n + j`, `n.succ` or a nesting of these. -/
partial def natOffsetOf? (n e : Expr) : MetaM (Option Nat) := do
  let some e ← naturalRowIndex? e.consumeMData | return none
  if e == n then return some 0
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let some k ← evalNat e.appArg! | return none
    return (← natOffsetOf? n e.appFn!.appArg!).map (· + k)
  if e.isAppOfArity ``Nat.succ 1 then
    return (← natOffsetOf? n e.appArg!).map (· + 1)
  return none

/-- `(t, j)` with `e` of the form `t + j`, `t` not of that form. -/
partial def natOffsetParts (e : Expr) : MetaM (Expr × Nat) := do
  let some e ← naturalRowIndex? e.consumeMData
    | throwError "row index is not a natural number or its integer cast"
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if let some k ← evalNat e.appArg! then
      let (t, j) ← natOffsetParts e.appFn!.appArg!
      return (t, j + k)
  if e.isAppOfArity ``Nat.succ 1 then
    let (t, j) ← natOffsetParts e.appArg!
    return (t, j + 1)
  return (e, 0)

/-- Is `e` an application of `Polynomial.derivative`? -/
def isDerivApp (e : Expr) : Bool :=
  e.isAppOfArity ``DFunLike.coe 6 &&
    e.appFn!.appArg!.getAppFn.isConstOf ``Polynomial.derivative

/-- `(j, d)` if `e` is the `d`-th derivative of `P (n + j)`. -/
partial def rowOf? (P : Name) (params : Array Expr) (n e : Expr) :
    MetaM (Option (Nat × Nat)) := do
  let e := e.consumeMData
  if isDerivApp e then
    return (← rowOf? P params n e.appArg!).map fun (j, d) => (j, d + 1)
  let args := e.getAppArgs
  if e.isApp && e.getAppFn.isConstOf P && args.size == params.size + 1 &&
      (List.range params.size).all (fun i => args[i]! == params[i]!) then
    return (← natOffsetOf? n args.back!).map fun j => (j, 0)
  return none

/-- A summand `c * D^d (P (n + j))` of the right side of a recurrence. -/
structure RowSummand where
  /-- the shift `j` of the row `P (n + j)` -/
  index : Nat
  /-- the number of derivatives -/
  derivs : Nat
  /-- the coefficient, `none` for `1` -/
  coeff : Option Expr
  /-- the row `D^d (P (n + j))` -/
  row : Expr
  /-- written `c * row` with a `+` sign -/
  plain : Bool
  deriving Inhabited

private def mentions (P : Name) (e : Expr) : Bool := (e.find? (·.isConstOf P)).isSome

/-- Use Lean's structural and well-founded recursion metadata before inspecting the body.
The body fallback also recognizes recursion compiled through `Nat.brecOn`. -/
private def isRecursiveDef (name : Name) (value : Expr) : CoreM Bool := do
  if ← isRecursiveDefinition name then return true
  return (value.find? fun e => e.isConstOf name || e.isConstOf ``Nat.brecOn).isSome

/-- Internal recurrence encodings are proof infrastructure, not coefficient blocks. -/
private def isInternalRowDef (name : Name) : Bool :=
  name.toString == "RealRooted.LinRec.rhs"

/-- Whether `name` comes from the core libraries or Mathlib, whose definitions (`Real.sqrt`,
`Real.exp`, …) are never coefficient blocks of a row family. -/
private def isLibraryDef (name : Name) : MetaM Bool := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? name | return false
  let mod := env.header.moduleNames[idx.toNat]!
  return [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible].any
    (·.isPrefixOf mod)

/-- Whether `name` is a non-recursive, universe-monomorphic definition outside the libraries
with values in `ℝ` or `ℝ[X]`: a named coefficient block of a row recurrence. -/
private def isRowCoeffDef (name : Name) : MetaM Bool := do
  let some (.defnInfo info) := (← getEnv).find? name | return false
  if !info.levelParams.isEmpty || isInternalRowDef name then return false
  if ← isRecursiveDef name info.value then return false
  if ← isLibraryDef name then return false
  forallTelescopeReducing info.type fun _ result => do
    let result ← whnf result
    if result.isConstOf ``Real then return true
    isDefEq result (← mkAppOptM ``Polynomial #[some (mkConst ``Real), none])

/-- Unfold one non-recursive definition at the head of `e`.  Row-coefficient evaluators use
this only after their explicit arithmetic grammar fails, and validate the unfolded body by
recursing through that grammar. -/
def unfoldRowCoeff? (e : Expr) : MetaM (Option Expr) := do
  let .const name _ := e.getAppFn | return none
  unless ← isRowCoeffDef name do return none
  unfoldDefinition? e (ignoreTransparency := true)

/-- The coefficient blocks (see `isRowCoeffDef`) occurring in a side goal or recurrence
identity. -/
def rowCoeffDefs (ty : Expr) : MetaM (Array Name) :=
  ty.getUsedConstants.filterM isRowCoeffDef

/-- Expose small named scalar and polynomial coefficient blocks in the main goal. -/
def unfoldRowCoeffDefs : TacticM Unit := withMainContext do
  let defs ← rowCoeffDefs (← instantiateMVars (← getMainTarget))
  if defs.isEmpty then return
  let args : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    defs.mapM fun name => do
      let id := mkIdent name
      `(Lean.Parser.Tactic.simpLemma| $id:ident)
  evalTactic (← `(tactic| simp only [$args,*]))

/-- Unfold non-recursive scalar and polynomial definitions used as recurrence coefficients. -/
elab (name := rrRowUnfold) "rr_row_unfold" : tactic => unfoldRowCoeffDefs

private def isSumLike (e : Expr) : Bool :=
  e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Neg.neg 3

/-- Signed summands of `e`; row-independent factors are distributed over sums.  The flag
records that `e` is a left-nested sum without subtraction, negation or distribution. -/
private partial def signedSummands (P : Name) (e : Expr) (pos : Bool) :
    StateT Bool MetaM (List (Bool × Expr)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      if isSumLike b.consumeMData then set false
      return (← signedSummands P a pos) ++ (← signedSummands P b pos)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      set false
      return (← signedSummands P a pos) ++ (← signedSummands P b !pos)
  | (``Neg.neg, #[_, _, a]) =>
      set false
      signedSummands P a !pos
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if !mentions P a && mentions P b then
        let terms ← signedSummands P b pos
        if terms.length > 1 then
          set false
          return ← terms.mapM fun (sgn, t) => return (sgn, ← mkAppM ``HMul.hMul #[a, t])
      if mentions P a && !mentions P b then
        let terms ← signedSummands P a pos
        if terms.length > 1 then
          set false
          return ← terms.mapM fun (sgn, t) => return (sgn, ← mkAppM ``HMul.hMul #[t, b])
      return [(pos, e)]
  | _ => return [(pos, e)]

/-- Split a summand into its coefficient and its row. -/
private partial def factorRow? (P : Name) (params : Array Expr) (n e : Expr) :
    MetaM (Option (Option Expr × Expr × Bool)) := do
  let e := e.consumeMData
  if (← rowOf? P params n e).isSome then return some (none, e, false)
  let some (a, b) := (if e.isAppOfArity ``HMul.hMul 6 then some (e.appFn!.appArg!, e.appArg!)
    else none) | return none
  if !mentions P a then
    if (← rowOf? P params n b).isSome then return some (some a, b, true)
    if let some (c, r, _) ← factorRow? P params n b then
      let c' ← match c with
        | some c => mkAppM ``HMul.hMul #[a, c]
        | none => pure a
      return some (some c', r, false)
  if !mentions P b then
    if (← rowOf? P params n a).isSome then return some (some b, a, false)
    if let some (c, r, _) ← factorRow? P params n a then
      let c' ← match c with
        | some c => mkAppM ``HMul.hMul #[c, b]
        | none => pure b
      return some (some c', r, false)
  return none

/-- A recurrence read off the definition of `P`. -/
structure RowRec where
  /-- the sequence -/
  P : Name
  /-- the fixed arguments before the row index -/
  params : Array Expr := #[]
  /-- the shape of the recurrence -/
  shape : RecShape
  /-- the offset `k` of the left side `P (n + k)` -/
  offset : Nat
  /-- the offset of the left side of `stmt`; it differs from `offset` only for a product
  viewed as a two-step recurrence (`RowRec.asLagLeft`) -/
  stmtOffset : Nat
  /-- the equation lemma of the recurrence -/
  eqn : Name
  /-- `fun _ => rfl` proves the recurrence hypothesis of the theorems -/
  canonical : Bool
  /-- the recurrence `∀ n, P (n + k) = c₁ n * row₁ + …` in the summand order of the
  theorems -/
  stmt : Expr
  /-- the coefficient functions `fun n => cᵢ n`, in the summand order of the theorems -/
  coeffs : Array Expr

/-- The row shift `s`: the theorems apply to `m ↦ P (m + s)`. -/
def RowRec.shift (r : RowRec) : Nat := r.offset - r.shape.base

/-- A product `P (n + 1) = L n * P n` as the two-step recurrence
`P (n + 2) = L (n + 1) * P (n + 1)`. -/
def RowRec.asLagLeft (r : RowRec) : RowRec :=
  if r.shape == .product then { r with shape := .lagLeft, offset := r.offset + 1 } else r

/-- Combine coefficients of repeated rows at the same derivative order. -/
private def addRowSummand (summands : Array RowSummand) (term : RowSummand) :
    MetaM (Array RowSummand) := do
  match summands.findIdx? (fun s => s.index == term.index && s.derivs == term.derivs) with
  | some i =>
      let s := summands[i]!
      let one ← mkNumeral (← inferType term.row) 1
      let c ← mkAppM ``HAdd.hAdd #[s.coeff.getD one, term.coeff.getD one]
      return summands.set! i { s with coeff := some c, plain := false }
  | none => return summands.push term

/-- Read the shape of `rhs` in `P (n + k) = rhs`; on failure, explain why. -/
private def readRec (P : Name) (params : Array Expr) (eqn : Name) (n lhs rhs : Expr) (k : Nat) :
    MetaM (Except MessageData RowRec) := do
  let rhs ← whnfR ((← unfoldRowCoeff? rhs).getD rhs)
  let (terms, nested) ← (signedSummands P rhs true).run true
  let mut summands : Array RowSummand := #[]
  let mut plain := nested
  for (pos, t) in terms do
    let some (c, r, pl) ← factorRow? P params n t
      | return .error (← addMessageContext m!"the summand{indentExpr t}\nis not a coefficient \
          times a row `P (n + j)` or a derivative of one")
    let some (j, d) ← rowOf? P params n r | return .error m!"unexpected row{indentExpr r}"
    if j ≥ k then
      return .error (← addMessageContext
        m!"the row{indentExpr r}\nis not below the left side `{P} (n + {k})`")
    let c ← if pos then pure c else
      match c with
      | some c => pure (some (← mkAppM ``Neg.neg #[c]))
      | none => pure (some (← mkAppM ``Neg.neg #[← mkNumeral (← inferType r) 1]))
    let c ← c.mapM fun c => do
      let some c' ← unfoldRowCoeff? c | return c
      return c'
    let grouped ← addRowSummand summands
      { index := j, derivs := d, coeff := c, row := r, plain := pl }
    if grouped.size == summands.size then plain := false
    summands := grouped
    unless pos && pl do plain := false
  let kinds := summands.toList.map fun s => (k - s.index, s.derivs)
  let describe : MessageData := MessageData.joinSep (summands.toList.map fun s =>
    m!"{s.row} (lag {k - s.index})") ", "
  let has (x : Nat × Nat) : Bool := kinds.contains x
  let shape? : Option RecShape :=
    if kinds.all fun x => x.1 == 1 then
      if has (1, 2) && kinds.all (·.2 ≤ 2) then some .deriv₂
      else if has (1, 1) && kinds.all (·.2 ≤ 1) then some .deriv₁
      else if kinds.all (·.2 == 0) then
        if k == 1 then some .product else some .lagLeft
      else none
    else if kinds.all fun x => x.2 == 0 && (x.1 == 1 || x.1 == 2) then
      if has (1, 0) then some .lag else some .lagRight
    else none
  let some shape := shape?
    | return .error (← addMessageContext m!"the recurrence `{P} (n + {k}) = …` has the \
        summands\n  {describe}\nwhich is none of the supported shapes: products, first- and \
        second-order derivative recurrences, and three-term recurrences")
  if k < shape.base then
    return .error m!"the recurrence of {P} has offset {k}, below the offset {shape.base} \
      of the {shape.describe} shape"
  -- the summands in the order of the theorems
  let ty ← inferType lhs
  let mut coeffs := #[]
  let mut rhs' : Option Expr := none
  let mut order : List Nat := []
  let deriv1? := summands.find? (·.derivs == 2) |>.map (·.row.appArg!)
  for (l, d) in shape.slots do
    let j := k - l
    let (c, row) ← match summands.findIdx? (fun s => s.index == j && s.derivs == d) with
      | some i =>
          order := order ++ [i]
          let s := summands[i]!
          pure (← s.coeff.getDM (mkNumeral ty 1), s.row)
      | none =>
          plain := false
          let row ← match d with
            | 0 =>
                applyNaturalRow (mkAppN lhs.getAppFn params)
                  (if j == 0 then n else mkNatAdd n (mkNatLit j))
            | _ => match deriv1? with
              | some r => pure r
              | none => throwError "rr_row: missing derivative row"
          pure (← mkNumeral ty 0, row)
    coeffs := coeffs.push (← mkLambdaFVars #[n] c)
    let term ← mkAppM ``HMul.hMul #[c, row]
    rhs' := some (← match rhs' with
      | some acc => mkAppM ``HAdd.hAdd #[acc, term]
      | none => pure term)
  unless order == List.range summands.size do plain := false
  let lhs' ← applyNaturalRow (mkAppN lhs.getAppFn params) (mkNatAdd n (mkNatLit k))
  let stmt ← mkForallFVars #[n] (← mkEq lhs' rhs'.get!)
  return .ok ⟨P, params, shape, k, k, eqn, plain, stmt, coeffs⟩

/-- Read the recurrence of `P` off its equation lemmas. -/
def specializeRowEqn (xs params : Array Expr) (body : Expr) : Expr :=
  (List.range params.size).foldl
    (fun out i => out.replace fun e => if e == xs[i]! then some params[i]! else none) body

/-- Read the recurrence of `P params` off its equation lemmas. -/
def rowRec? (P : Name) (params : Array Expr := #[]) : MetaM (Except MessageData RowRec) := do
  let some eqns ← getEqnsFor? P | return .error m!"{P} has no equation lemmas"
  let mut err : MessageData := m!"{P} has no equation `{P} (n + k) = …` with a variable `n`"
  for eqn in eqns do
    let ty ← inferType (← mkConstWithFreshMVarLevels eqn)
    let r ← forallTelescopeReducing ty fun xs body => do
      if xs.size != params.size + 1 then return none
      let body := specializeRowEqn xs params body
      let n := xs.back!
      let some (_, lhs, rhs) := body.eq? | return none
      unless lhs.isApp && lhs.getAppFn.isConstOf P do return none
      let some k ← natOffsetOf? n lhs.getAppArgs.back! | return none
      if k == 0 then return none
      return some (← readRec P params eqn n lhs rhs k)
    match r with
    | some (.ok r) => return .ok r
    | some (.error e) => err := e
    | none => pure ()
  return .error err

/-- A linear recurrence `P (n + k) = ∑ₜ Aₜ n * D^[iₜ] (P (n + jₜ))` of any order, read off
the definition of `P` for the theorems of `RealRooted.LinRec`. -/
structure LinRecData where
  /-- the sequence -/
  P : Name
  /-- the fixed arguments before the row index -/
  params : Array Expr := #[]
  /-- rational sample values used only by the numeric route-selection probe -/
  samples : Array Expr := #[]
  /-- the offset `k` of the left side `P (n + k)` -/
  offset : Nat
  /-- the equation lemma of the recurrence -/
  eqn : Name
  /-- the summands `(jₜ, iₜ, fun n => Aₜ n)`, in the order of the definition -/
  terms : Array (Nat × Nat × Expr)
  /-- the recurrence terms specialized at `samples`, used only by numeric probes -/
  sampleTerms : Array (Nat × Nat × Expr) := #[]
  /-- Whether nested derivatives were expanded and their coefficients should be normalized. -/
  expandedDerivatives : Bool := false

/-- Replace fixed family arguments by their probe values. -/
def specializeRowParams (params samples : Array Expr) (e : Expr) : Expr :=
  (List.range params.size).foldl
    (fun out i => out.replace fun x => if x == params[i]! then some samples[i]! else none) e

/-- Whether an expression is a typed zero literal. -/
private def isZeroLiteral (e : Expr) : MetaM Bool := do
  if e.getAppFn.isConstOf ``Zero.zero then return true
  return (← evalNat e) == some 0

/-- A rational probe point for each fixed parameter.  Real parameters use `1` by default,
or `-1`/`0` when a direct local sign/equality hypothesis requires it; natural parameters use
`2`.  These values select routes only, and never occur in generated proof terms. -/
def rowProbeSamples (params : Array Expr) : MetaM (Array Expr) :=
  params.mapM fun p => do
    let ty ← whnfR (← inferType p)
    if ty.isConstOf ``Real then
      let mut value : Int := 1
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let h ← instantiateMVars d.type
        match h.getAppFnArgs with
        | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) =>
            if a == p && (← isZeroLiteral b) then value := -1
            else if (← isZeroLiteral a) && b == p then value := 1
        | (``Eq, #[_, a, b]) =>
            if (a == p && (← isZeroLiteral b)) || ((← isZeroLiteral a) && b == p) then
              value := 0
        | _ => pure ()
      if value < 0 then return ← mkAppM ``Neg.neg #[← mkNumeral ty value.natAbs]
      else return ← mkNumeral ty value.toNat
    else if ty.isConstOf ``Nat then return mkNatLit 2
    else return p

/-- Read the summands of `rhs` in `P (n + k) = rhs` as a general linear recurrence. -/
private def readLinRec (P : Name) (params samples : Array Expr) (eqn : Name) (n rhs : Expr)
    (k : Nat) (combine : Bool := false) :
    MetaM (Option LinRecData) := do
  let rhs ← whnfR ((← unfoldRowCoeff? rhs).getD rhs)
  let (terms, _) ← (signedSummands P rhs true).run true
  let mut out : Array (Nat × Nat × Expr) := #[]
  let mut sampleOut : Array (Nat × Nat × Expr) := #[]
  let mut grouped : Array RowSummand := #[]
  for (pos, t) in terms do
    let some (c, r, _) ← factorRow? P params n t | return none
    let some (j, i) ← rowOf? P params n r | return none
    if j ≥ k then return none
    let c ← c.getDM (mkNumeral (← inferType r) 1)
    let c := (← unfoldRowCoeff? c).getD c
    let c ← if pos then pure c else mkAppM ``Neg.neg #[c]
    if combine then
      grouped ← addRowSummand grouped
        { index := j, derivs := i, coeff := some c, row := r, plain := false }
    else
      out := out.push (j, i, ← mkLambdaFVars #[n] c)
      sampleOut := sampleOut.push
        (j, i, ← mkLambdaFVars #[n] (specializeRowParams params samples c))
  for term in grouped do
    let some c := term.coeff | return none
    out := out.push (term.index, term.derivs, ← mkLambdaFVars #[n] c)
    sampleOut := sampleOut.push (term.index, term.derivs,
      ← mkLambdaFVars #[n] (specializeRowParams params samples c))
  return some ⟨P, params, samples, k, eqn, out, sampleOut, combine⟩

/-- Expand nested differential steps using the existing sum and product rules.
This is a parser fallback; recurrence certificates still prove the original equation. -/
private def normalizeDifferentialRhs (rhs : Expr) : MetaM Expr := do
  let mut thms : SimpTheorems := {}
  for name in ← rowCoeffDefs rhs do
    thms ← thms.addDeclToUnfold name
  for name in #[``Polynomial.derivative_add, ``Polynomial.derivative_sub,
      ``Polynomial.derivative_mul, ``Polynomial.derivative_neg,
      ``Polynomial.derivative_C, ``Polynomial.derivative_X,
      ``Polynomial.derivative_one, ``Polynomial.derivative_zero,
      ``Polynomial.derivative_X_pow, ``Polynomial.derivative_ofNat,
      ``zero_mul, ``mul_zero, ``zero_add, ``add_zero, ``one_mul, ``mul_one] do
    thms ← thms.addConst name
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  return (← Meta.simp rhs ctx).1.expr

/-- Read the recurrence of `P` off its equation lemmas as a general linear recurrence. -/
def linRec? (P : Name) (params : Array Expr := #[]) : MetaM (Option LinRecData) := do
  let some eqns ← getEqnsFor? P | return none
  let samples ← rowProbeSamples params
  for eqn in eqns do
    let ty ← inferType (← mkConstWithFreshMVarLevels eqn)
    let r ← forallTelescopeReducing ty fun xs body => do
      if xs.size != params.size + 1 then return none
      let body := specializeRowEqn xs params body
      let n := xs.back!
      let some (_, lhs, rhs) := body.eq? | return none
      unless lhs.isApp && lhs.getAppFn.isConstOf P do return none
      let some k ← natOffsetOf? n lhs.getAppArgs.back! | return none
      if k == 0 then return none
      if let some r ← readLinRec P params samples eqn n rhs k then return some r
      let normalized ← normalizeDifferentialRhs rhs
      if normalized == rhs then return none
      readLinRec P params samples eqn n normalized k true
    if let some r := r then return some r
  return none

/-- The shape of the recurrence of `P`, if it is read with offset `RecShape.base` and in
the summand order of the theorems. -/
def recShape? (P : Name) (params : Array Expr := #[]) : MetaM (Option RecShape) := do
  match ← rowRec? P params with
  | .ok r => return if r.canonical && r.shift == 0 then some r.shape else none
  | .error _ => return none

/-! ### The session of a row-tactic call -/

/-- The state shared by all route attempts of one row-tactic call, including the row tactics
that its routes run for side goals.  The references survive the backtracking of failed
attempts. -/
structure RowSession where
  /-- the heartbeat counter when the call started -/
  startHeartbeats : Nat
  /-- the heartbeats the whole call may use (raw units), `0` for no limit -/
  limit : Nat
  /-- whether an attempt ran out of the allowance of the call -/
  exhausted : IO.Ref Bool
  /-- routes that used their whole local clock, with the goal abstracted over its local
  variables and the disabled routes -/
  timedOut : IO.Ref (Array (Name × String × Expr))

/-- The session of the current row-tactic call.  It lives in the environment of the
elaboration branch, so that parallel declarations do not share it. -/
initialize rowSessionExt : EnvExtension (Option RowSession) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- The session of the current row-tactic call, if any. -/
def rowSession? : CoreM (Option RowSession) :=
  return rowSessionExt.getState (← getEnv)

/-- The raw heartbeats the call has left, if it has an allowance. -/
def RowSession.left? (session : RowSession) : BaseIO (Option Nat) := do
  if session.limit == 0 then return none
  return some (session.limit - ((← IO.getNumHeartbeats) - session.startHeartbeats))

/-- Run a row-tactic call in a session: the outermost call opens one, with the allowance
`rr.row.totalHeartbeats` (by default four times `maxHeartbeats`), and nested row tactics join
it.  If the call fails after using up its allowance, the error says so; it stays an ordinary
error, which combinators such as `first` can catch. -/
def withRowSession (tac : TacticM α) : TacticM α := do
  if (← rowSession?).isSome then return ← tac
  let total := rr.row.totalHeartbeats.get (← getOptions) * 1000
  let clock := (← readThe Core.Context).maxHeartbeats
  let limit := if total != 0 then total else 4 * clock
  let session : RowSession := {
    startHeartbeats := ← IO.getNumHeartbeats, limit, exhausted := ← IO.mkRef false
    timedOut := ← IO.mkRef #[] }
  modifyEnv (rowSessionExt.setState · (some session))
  try
    tryCatchRuntimeEx tac fun error => do
      if (← session.exhausted.get) && !error.isInterrupt && !error.isRuntime then
        throwError "{error.toMessageData}\n\nThe call used up its allowance of {limit / 1000} \
          heartbeats; use `set_option rr.row.totalHeartbeats <num>` to raise it."
      throw error
  finally
    modifyEnv (rowSessionExt.setState · none)

/-- Run `tac` with a fresh local heartbeat clock of `maxHeartbeats` (at most `cap` if it is
nonzero), capped by what the row-tactic call has left: a nested clock restart never refills
the allowance of the call. -/
def withRowHeartbeats (tac : TacticM α) (cap : Nat := 0) : TacticM α := do
  let clock := (← readThe Core.Context).maxHeartbeats
  let localMax := if cap == 0 then clock else if clock == 0 then cap else min cap clock
  let session? ← rowSession?
  let left? ← match session? with
    | some session => session.left?
    | none => pure none
  let limit := match left? with
    | some left => if localMax == 0 then left else min localMax left
    | none => localMax
  if let (some session, some 0) := (session?, left?) then
    session.exhausted.set true
    Core.throwMaxHeartbeat `rowTacticCall `rr.row.totalHeartbeats session.limit
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := limit })
      (withCurrHeartbeats tac))
    fun error => do
      if let (some session, some _) := (session?, left?) then
        if Exception.isMaxHeartbeat error && (localMax == 0 || limit < localMax) then
          session.exhausted.set true
      throw error

/-- Whether an attempt started now would get its whole local clock of `maxHeartbeats`. -/
private def rowFullClock : TacticM Bool := do
  let clock := (← readThe Core.Context).maxHeartbeats
  let some session ← rowSession? | return true
  let some left ← session.left? | return true
  return clock != 0 && clock ≤ left

/-- Run `tac` with a fresh heartbeat budget (`withRowHeartbeats`), distinguishing a heartbeat
timeout from other failures before converting its exception to a message. -/
private def rowAttemptClassified (tac : TacticM α) :
    TacticM (Except RowAttemptError α) := do
  let s ← saveState
  let log ← Core.getMessageLog
  Core.resetMessageLog
  tryCatchRuntimeEx
    (do
      let a ← withRowHeartbeats (withoutRecover (Term.withoutErrToSorry tac))
      let new ← Core.getMessageLog
      if let some m := new.toList.find? (·.severity == .error) then
        s.restore (restoreInfo := true)
        Core.setMessageLog log
        return .error (.failed m.data)
      Core.setMessageLog (log ++ new)
      return .ok a)
    (fun e => do
      s.restore (restoreInfo := true)
      Core.setMessageLog log
      let err := if Exception.isMaxHeartbeat e then RowAttemptError.timedOut else .failed
      return .error (err e.toMessageData))

/-- Run `tac` with a fresh heartbeat budget, capped by the allowance of the row-tactic call,
and without error recovery.  An error that
`tac` only logs (for instance from a nested `by` block) counts as a failure.  On failure
restore the state, including the info trees, and return the error: the info trees of the
failed attempts would otherwise stay alive until the end of the declaration. -/
def rowAttempt (tac : TacticM α) : TacticM (Except MessageData α) := do
  match ← rowAttemptClassified tac with
  | .ok a => return .ok a
  | .error (.failed message) | .error (.timedOut message) => return .error message

/-- Like `rowAttempt`, returning whether `tac` succeeded. -/
def rowSucceeds (tac : TacticM Unit) : TacticM Bool := do
  return (← rowAttempt tac) matches .ok _

private def firstMessageLine (message : MessageData) : TacticM String := do
  return (← message.toString).splitOn "\n" |>.headD ""

private def activeRowAttemptDepth (entries : Array RowAttemptEntry) : Nat :=
  entries.foldl (init := 0) fun depth entry =>
    if entry.running then depth + 1 else depth

private def reserveRowAttempt (log : RowAttemptLog) (name : Name) : IO (Nat × Nat) :=
  log.modifyGet fun entries =>
    let depth := activeRowAttemptDepth entries
    ((entries.size, depth), entries.push ⟨name, depth, true, .failed, 0, ""⟩)

private def finishRowAttempt (log : RowAttemptLog) (index : Nat)
    (entry : RowAttemptEntry) : IO Unit :=
  log.modify fun entries => entries.set! index entry

private def rowRouteDisabled (name : Name) : TacticM Bool := do
  let disabled := rr.row.disable.get (← getOptions)
  return (disabled.splitOn ",").any fun route => route.trimAscii.toString == name.toString

private def recordRowSkip (name : Name) (reason : String)
    (log? : Option RowAttemptLog) : TacticM Unit := do
  if let some log := log? then
    log.modify fun entries =>
      entries.push ⟨name, activeRowAttemptDepth entries, false, .skipped, 0, reason⟩

/-- The goal of a route, for the memo of routes that used their whole clock: the route, the
disabled routes, and the main target abstracted over its local variables. -/
private def rowRouteKey (name : Name) : TacticM (Option (Name × String × Expr)) := do
  let some goal := (← getUnsolvedGoals).head? | return none
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar then return none
  let locals := (collectFVars {} target).fvarIds.map mkFVar
  return some (name, rr.row.disable.get (← getOptions), target.abstract locals)

/-- Run a named row route and append its outcome, reason, and heartbeat cost to the call-local
attempt log.  With no log this is `rowAttempt`.  A route that used its whole local clock on a
goal is not run on the same goal again in the same call; it fails at once. -/
def rowRoute (name : Name) (tac : TacticM α) (log? : Option RowAttemptLog := none) :
    TacticM (Except MessageData α) := do
  if ← rowRouteDisabled name then
    let reason := m!"disabled by rr.row.disable"
    recordRowSkip name "disabled by rr.row.disable" log?
    return .error reason
  let session? ← rowSession?
  let key? ← if session?.isSome then rowRouteKey name else pure none
  if let (some session, some key) := (session?, key?) then
    if (← session.timedOut.get).contains key then
      let reason := "the route already used its whole heartbeat clock on this goal"
      if let some log := log? then
        log.modify fun entries =>
          entries.push ⟨name, activeRowAttemptDepth entries, false, .timedOut, 0, reason⟩
      return .error m!"{reason}"
  let full ← rowFullClock
  let remember (result : Except RowAttemptError α) : TacticM Unit := do
    if let (some session, some key, .error (.timedOut _)) := (session?, key?, result) then
      if full then session.timedOut.modify (·.push key)
  let some log := log? | do
    let result ← rowAttemptClassified tac
    remember result
    return match result with
      | .ok a => .ok a
      | .error (.failed message) | .error (.timedOut message) => .error message
  let (index, depth) ← reserveRowAttempt log name
  let start ← IO.getNumHeartbeats
  let result ← rowAttemptClassified tac
  let heartbeats := (← IO.getNumHeartbeats) - start
  remember result
  match result with
  | .ok a =>
      finishRowAttempt log index ⟨name, depth, false, .ok, heartbeats, "-"⟩
      return .ok a
  | .error (.failed message) =>
      finishRowAttempt log index
        ⟨name, depth, false, .failed, heartbeats, ← firstMessageLine message⟩
      return .error message
  | .error (.timedOut message) =>
      finishRowAttempt log index
        ⟨name, depth, false, .timedOut, heartbeats, ← firstMessageLine message⟩
      return .error message

/-- Record that a cheap probe vetoed a named route without running it. -/
def rowVeto (name : Name) (reason : MessageData) (log? : Option RowAttemptLog := none) :
    TacticM Unit := do
  if let some log := log? then
    let reason ← firstMessageLine reason
    log.modify fun entries =>
      entries.push ⟨name, activeRowAttemptDepth entries, false, .vetoed, 0, reason⟩

/-- Record that hints skipped a named route without running it. -/
def rowSkip (name : Name) (reason : MessageData) (log? : Option RowAttemptLog := none) :
    TacticM Unit := do
  recordRowSkip name (← firstMessageLine reason) log?

private def RowRouteOutcome.toString : RowRouteOutcome → String
  | .ok => "ok"
  | .failed => "failed"
  | .timedOut => "timedOut"
  | .vetoed => "vetoed"
  | .skipped => "skipped"

private def padRowExplain (width : Nat) (value : String) : String :=
  value ++ String.ofList (List.replicate (width - value.length) ' ')

private def rowAttemptRouteString (entry : RowAttemptEntry) : String :=
  if entry.route == `otherRoutes then "(other routes)" else entry.route.toString

/-- Print a row-tactic attempt log as an aligned table when `rr.row.explain` is enabled. -/
def explainRowAttempts (log : RowAttemptLog) : TacticM Unit := do
  unless (← getOptions).getBool `rr.row.explain false do return
  let entries ← log.get
  let mut shown : Array RowAttemptEntry := #[]
  let mut collapsedViaSkips := false
  for entry in entries do
    if entry.outcome matches .skipped && entry.reason == "not selected by the via hint" then
      unless collapsedViaSkips do
        shown := shown.push {
          entry with
          route := `otherRoutes
          depth := 0
        }
        collapsedViaSkips := true
    else
      shown := shown.push entry
  let routeWidth := shown.foldl (init := "route".length) fun width entry =>
    max width ((rowAttemptRouteString entry).length + 2 * entry.depth)
  let outcomeWidth := shown.foldl (init := "outcome".length) fun width entry =>
    max width entry.outcome.toString.length
  let showHeartbeats := (← getOptions).getBool `rr.row.explain.heartbeats true
  let mut lines :=
    if showHeartbeats then
      [s!"{padRowExplain routeWidth "route"}  \
          {padRowExplain outcomeWidth "outcome"}  heartbeats(k)  reason"]
    else
      [s!"{padRowExplain routeWidth "route"}  {padRowExplain outcomeWidth "outcome"}  reason"]
  for entry in shown do
    let indentation := String.ofList (List.replicate (2 * entry.depth) ' ')
    let route := padRowExplain routeWidth (indentation ++ rowAttemptRouteString entry)
    let outcome := padRowExplain outcomeWidth entry.outcome.toString
    let heartbeats := padRowExplain "heartbeats(k)".length
      (toString (entry.heartbeats / 1000000))
    lines := lines ++ [if showHeartbeats then
        s!"{route}  {outcome}  {heartbeats}  {entry.reason}"
      else s!"{route}  {outcome}  {entry.reason}"]
  logInfo m!"rr.row explain:\n{String.intercalate "\n" lines}"

/-- Run a row front end in the session of the call (`withRowSession`) with a fresh call-local
attempt log, and explain it on success or failure.  Row tactics called inside it (for side
goals or fallbacks) do not print their own tables: only the outermost call explains. -/
def withRowAttemptLog (tac : RowAttemptLog → TacticM α) : TacticM α := withRowSession do
  let log ← IO.mkRef #[]
  tryCatchRuntimeEx
    (do
      let result ← withOptions (·.set `rr.row.explain false) (tac log)
      explainRowAttempts log
      return result)
    (fun error => do
      explainRowAttempts log
      throw error)

/-- A numeral. -/
def rowNumLit (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

/-- Remove macro scopes from identifiers, and the type ascriptions `(f : α → β)` of
bundled maps such as `C` and `derivative` that `pp.coercions.types` adds, so that
printed syntax can be pasted back. -/
def cleanSyntax (stx : Syntax) : TacticM Syntax :=
  stx.replaceM fun s => do
    if s.isIdent then return some (mkIdent s.getId.eraseMacroScopes)
    if s.isOfKind ``Lean.Parser.Term.typeAscription then
      let inner := s[1]
      let ty := s[3][0]
      if inner.isIdent && ty.isOfKind ``Lean.Parser.Term.arrow then
        return some (mkIdent inner.getId)
    return none

/-- A term for `e` that can be printed and pasted back, if its free variables are
accessible; otherwise an opaque term. -/
def certTerm (e : Expr) : TacticM Term := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let hidden := e.hasAnyFVar fun fv => match lctx.find? fv with
    | some d => d.userName.hasMacroScopes || d.userName.isInaccessibleUserName
    | none => true
  if hidden then return ← Term.exprToSyntax e
  let stx ← withOptions (fun o => o.setBool `pp.coercions.types true) <| PrettyPrinter.delab e
  return ⟨← cleanSyntax stx⟩

/-- The fixed-parameter sequence represented by a recurrence. -/
def RowRec.seqTerm (r : RowRec) : TacticM Term := do
  let e := mkAppN (← mkConstWithFreshMVarLevels r.P) r.params
  let .forallE _ dom _ _ ← whnfR (← inferType e) | throwError "expected a row family"
  if dom.isConstOf ``Int then
    let slice ← withLocalDeclD `m (mkConst ``Nat) fun m => do
      mkLambdaFVars #[m] (← applyNaturalRow e m)
    return ← certTerm slice
  certTerm e

/-- The shifted sequence `m ↦ P (m + k)`. -/
def shiftedSeq (P : Term) (k : Nat) : TacticM Term :=
  if k == 0 then return P else `(fun m => $P (m + $(rowNumLit k)))

/-- The sequence `m ↦ P (m + s + k)` the theorems apply to, after `k` further rows have
been split off. -/
def RowRec.seq (r : RowRec) (k : Nat) : TacticM Term := do
  shiftedSeq (← r.seqTerm) (r.shift + k)

/-- The recurrence hypothesis of the theorems for `RowRec.seq r k`. -/
def RowRec.hrecTerm (r : RowRec) (k : Nat) : TacticM Term := do
  let Q ← r.seq k
  if r.canonical then
    match r.shape with
    | .lagLeft => `(RealRooted.threeTerm_rec_of_left (P := $Q) (fun _ => rfl))
    | .lagRight => `(RealRooted.threeTerm_rec_of_right (P := $Q) (fun _ => rfl))
    | _ => `(fun _ => rfl)
  else
    let n := mkIdent `n
    let eqn ← certTerm (mkAppN (← mkConstWithFreshMVarLevels r.eqn) r.params)
    let h₀ ← `((show $(← certTerm r.stmt) from
      fun $n:ident => ($eqn $n).trans (by rr_row_unfold; rr_ring)))
    let extra := r.offset - r.stmtOffset + k
    let h ← if extra == 0 then pure h₀ else `(fun $n:ident => $h₀ ($n + $(rowNumLit extra)))
    match r.shape with
    | .lagLeft => `(RealRooted.threeTerm_rec_of_left (P := $Q) $h)
    | .lagRight => `(RealRooted.threeTerm_rec_of_right (P := $Q) $h)
    | _ => pure h

/-- A sequence `P : ℕ → ℝ[X]` in `e`, also under binders. -/
def findSeqConstDeep? (e : Expr) : MetaM (Option Name) := do
  if let some P ← findPolySeqConst? e then return some P
  for c in e.getUsedConstants do
    let some info := (← getEnv).find? c | continue
    unless info.levelParams.isEmpty do continue
    if ← isPolySeqConst c [] then return some c
  return none

/-- A constant family applied to fixed arguments, leaving type `ℕ → ℝ[X]`. -/
structure PolySeqApp where
  /-- the family constant -/
  name : Name
  /-- the fixed arguments before the row index -/
  params : Array Expr

/-- The first application `F c₁ … cₖ n` in `e` whose prefix `F c₁ … cₖ` has type
`ℕ → ℝ[X]`. -/
partial def findPolySeqApp? (e : Expr) : MetaM (Option PolySeqApp) := do
  let e := e.consumeMData
  if e.isApp then
    let f := e.appFn!
    let ty ← whnfR (← inferType f)
    if let .forallE _ dom body _ := ty then
      let natural := dom.isConstOf ``Nat ||
        (dom.isConstOf ``Int && (← naturalRowIndex? e.appArg!).isSome)
      if natural && !body.hasLooseBVars then
        if ← isDefEq body (← mkAppOptM ``Polynomial #[some (mkConst ``Real), none]) then
          if let .const name _ := f.getAppFn then
            return some { name, params := f.getAppArgs }
    if let some r ← findPolySeqApp? f then return some r
    return ← findPolySeqApp? e.appArg!
  return none

/-- Replace the goal by its beta-normal form. -/
def betaReduceGoal : TacticM Unit := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let tgt' ← Core.betaReduce tgt
  unless tgt' == tgt do
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq tgt']

/-- The sequence in the goal and its recurrence; reports why the recurrence is not
supported. -/
def rowRecSetup (who : String) : TacticM RowRec := do
  betaReduceGoal
  let tgt ← instantiateMVars (← getMainTarget)
  let some seq ← findPolySeqApp? tgt
    | throwError "{who}: no sequence `P : ℕ → ℝ[X]` found in the goal"
  match ← rowRec? seq.name seq.params with
  | .ok r =>
      trace[rr.row] "{who}: {seq.name} is a {r.shape.describe} recurrence with offset {r.offset}\
        {if r.canonical then "" else " (normalized by `ring`)"}"
      return r
  | .error e => throwError "{who}: the recurrence of {seq.name} is not supported: {e}"

/-- The sequence in the goal and the shape of its recurrence, which must have the summand
order and the offset of the theorems. -/
def rowSetup (who : String) : TacticM (Ident × RecShape) := do
  let r ← rowRecSetup who
  unless r.canonical && r.shift == 0 do
    throwError "{who}: the recurrence of {r.P} has offset {r.offset} or differs from the \
      {r.shape.describe} form; this tactic needs that form literally"
  return (mkIdent r.P, r.shape)

/-- The row index `t` of a goal whose first `P`-application is `P t`. -/
private partial def rowIndex? (P : Name) (e : Expr) : Option Expr :=
  match e with
  | .app f a =>
      if e.getAppFn.isConstOf P then some e.getAppArgs.back!
      else (rowIndex? P f).orElse fun _ => rowIndex? P a
  | .mdata _ b => rowIndex? P b
  | _ => none

/-- The row index `t` of the first application `P t` in the main goal, or an error if there is
none. -/
def mainRowIndex (P : Ident) : TacticM Expr := do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := rowIndex? P.getId tgt | throwError "rr_row: no row `{P} t` in the goal"
  let some t ← naturalRowIndex? t | throwError "row index is not a natural slice"
  return t

/-- A certificate: tactics that replay a successful search. -/
abbrev Cert := Array (TSyntax `tactic)

/-- The certificate as a tactic sequence, ready to be printed. -/
def Cert.toSeq (c : Cert) : TacticM (TSyntax ``Lean.Parser.Tactic.tacticSeq) := do
  let mut ts : Cert := #[]
  for t in c do ts := ts.push ⟨← cleanSyntax t⟩
  `(tacticSeq| $ts*)

/-- Split off the rows `t < k` of a goal about `P t`, closing each with `small`.  Returns
the certificate lines, or `none` if `t` is not a variable.  The remaining main goal is
about `P (t + k)`, with `t` renamed in place. -/
def splitRows (t : Expr) (k : Nat) (small : TacticM (TSyntax `tactic)) :
    TacticM (Option Cert) := do
  if k == 0 then return some #[]
  let .fvar fv := t | return none
  let mut name ← fv.getUserName
  let mut cert : Cert := #[]
  if name.hasMacroScopes || name.isInaccessibleUserName then
    -- Splitting an opaque term does not substitute the index in dependent hypotheses.
    let expose ← `(tactic| expose_names)
    evalTactic expose
    cert := cert.push expose
    name ← withMainContext do fv.getUserName
  let tId := mkIdent name
  for _ in [0:k] do
    let split ← `(tactic| rcases $tId:ident with _ | $tId:ident)
    evalTactic split
    cert := cert.push split
    let gs ← getGoals
    let some main := gs.getLast? | throwError "rr_row: no goals"
    for g in gs.dropLast do
      setGoals [g]
      let tac ← small
      cert := cert.push (← `(tactic| · $tac:tactic))
    setGoals [main]
  return some cert

/-- The main row `P (t + c)` of the goal as `(t, c)`; at most `k` further rows of `t`
are split off (by `splitRows`) so that `c ≥ k` afterwards. -/
def rowIndexParts (P : Name) : TacticM (Expr × Nat) := do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := rowIndex? P tgt | throwError "rr_row: no row `{P} t` in the goal"
  natOffsetParts e

/-- The term `t + c`, printed without `+ 0`. -/
def indexTerm (t : Expr) (c : Nat) : TacticM Term := do
  let ts ← certTerm t
  if c == 0 then return ts else `($ts + $(rowNumLit c))

/-- Bring the goal row to `P (t + c)` with `c ≥ k` by splitting off rows; returns the
certificate lines and the index `t + (c - k)` of the shifted sequence. -/
def alignRow (P : Name) (k : Nat) (small : TacticM (TSyntax `tactic)) :
    TacticM (Cert × Term) := do
  let (t, c) ← withMainContext <| rowIndexParts P
  if c ≥ k then return (#[], ← withMainContext <| indexTerm t (c - k))
  let some cert ← splitRows t (k - c) small
    | throwError "rr_row: the row index{indentExpr t}\nis not a variable, so the first \
        {k - c} rows cannot be split off"
  withMainContext do
    let (t', c') ← rowIndexParts P
    return (cert, ← indexTerm t' (c' - k))

/-- Hints for the row tactics: `(key := value)`. -/
syntax rrRowHint := "(" ident " := " term ")"

/-- Hints that restrict the search of the row tactics. -/
structure RowHints where
  /-- the theorem to apply -/
  thm : Option Name := none
  /-- an explicit recurrence certificate, accepted only by the splitting front end -/
  certificate : Option Term := none
  /-- the degree `D₀` of the base row of the shifted sequence -/
  degree : Option Nat := none
  /-- the growth `d` of the degrees -/
  growth : Option Nat := none
  /-- the number of rows split off because the top-coefficient multiplier vanishes -/
  drop : Option Nat := none
  /-- the growth ratio `ρ` of the top coefficients (three-term recurrences) -/
  ratio : Option Term := none
  /-- the parity offset `e` of half growth `D₀ + d ⌊(n + e) / 2⌋` -/
  half : Option Nat := none
  /-- the root window `[L, U]` -/
  window : Option (Term × Term) := none
  /-- the root window `(-∞, U]` -/
  upper : Option Term := none
  /-- the route (a name from the route table) that all row tactics restrict themselves to, skipping
  the other routes -/
  via : Option Name := none

/-- Parse the hints. Only front ends with a certificate consumer enable that hint. -/
def parseRowHints (hs : Array (TSyntax ``rrRowHint)) (allowCertificate := false) :
    TacticM RowHints := do
  let mut h : RowHints := {}
  for hint in hs do
    let `(rrRowHint| ($key:ident := $v)) := hint | throwUnsupportedSyntax
    let nat? : TacticM Nat := do
      let some k := v.raw.isNatLit? | throwErrorAt v "rr_row: expected a numeral"
      return k
    match key.getId with
    | `certificate =>
        unless allowCertificate do
          throwErrorAt key "rr_row: certificate is supported only by rr_row_splits"
        if h.certificate.isSome then
          throwErrorAt key "rr_row: supply exactly one certificate"
        h := { h with certificate := some v }
    | `thm =>
        let some id := (if v.raw.isIdent then some v.raw else none)
          | throwErrorAt v "rr_row: expected a theorem name"
        h := { h with thm := some (← realizeGlobalConstNoOverloadWithInfo id) }
    | `degree => h := { h with degree := some (← nat?) }
    | `growth => h := { h with growth := some (← nat?) }
    | `drop => h := { h with drop := some (← nat?) }
    | `ratio => h := { h with ratio := some v }
    | `half => h := { h with half := some (← nat?) }
    | `upper => h := { h with upper := some v }
    | `via =>
        unless v.raw.isIdent do throwErrorAt v "rr_row: expected a route name"
        h := { h with via := some v.raw.getId }
    | `window =>
        match v with
        | `([$l, $u]) => h := { h with window := some (l, u) }
        | _ => throwErrorAt v "rr_row: expected a window `[L, U]`"
    | k => throwErrorAt key "rr_row: unknown hint {k}; the hints are thm, certificate, \
        degree, growth, drop, ratio, half, window, upper and via"
  if let some cert := h.certificate then
    if h.thm.isSome || h.degree.isSome || h.growth.isSome || h.drop.isSome ||
        h.ratio.isSome || h.half.isSome || h.window.isSome || h.upper.isSome then
      throwErrorAt cert "rr_row_splits: certificate cannot be combined with recurrence hints"
    if h.via.isSome && h.via != some `poisson then
      throwErrorAt cert "rr_row_splits: certificate requires the poisson route"
  return h

/-- The hints as syntax, for printed certificates. -/
def RowHints.toSyntax (h : RowHints) : TacticM (Array (TSyntax ``rrRowHint)) := do
  let mut out := #[]
  if let some v := h.via then out := out.push (← `(rrRowHint| (via := $(mkIdent v))))
  if let some c := h.certificate then out := out.push (← `(rrRowHint| (certificate := $c)))
  if let some t := h.thm then out := out.push (← `(rrRowHint| (thm := $(mkIdent t))))
  if let some d := h.degree then out := out.push (← `(rrRowHint| (degree := $(rowNumLit d))))
  if let some d := h.growth then out := out.push (← `(rrRowHint| (growth := $(rowNumLit d))))
  if let some d := h.drop then out := out.push (← `(rrRowHint| (drop := $(rowNumLit d))))
  if let some r := h.ratio then out := out.push (← `(rrRowHint| (ratio := $r)))
  if let some e := h.half then out := out.push (← `(rrRowHint| (half := $(rowNumLit e))))
  if let some (l, u) := h.window then out := out.push (← `(rrRowHint| (window := [$l, $u])))
  if let some u := h.upper then out := out.push (← `(rrRowHint| (upper := $u)))
  return out

/-- Report failed strategies under `trace.rr.row` and as an error; at most `limit` strategies
are shown, each with its first four lines. -/
def throwRowFailures (header : MessageData) (failures : Array (MessageData × MessageData))
    (limit : Nat := 6) : TacticM α := do
  for (what, why) in failures do
    trace[rr.row] "{what} failed: {why}"
  let shown := failures.toList.take limit
  let lines ← shown.mapM fun (what, why) => do
    let text := "\n  ".intercalate (((← why.toString).splitOn "\n").take 4)
    return m!"\n• {what}: {text}"
  let more := if failures.size > limit then m!"\n(and {failures.size - limit} more; see \
    `set_option trace.rr.row true`)" else m!""
  throwError "{header}{MessageData.joinSep lines ""}{more}"

/-- The state of one route search of a row front end: the route selected by the `via` hint, the
call-local attempt log, and the reasons why the routes tried so far failed. -/
structure RouteSearch where
  /-- the route that the `via` hint restricts the search to -/
  via : Option Name
  /-- the call-local attempt log -/
  log : RowAttemptLog
  /-- the routes that failed, with their reasons, in the order of the attempts -/
  failures : IO.Ref (Array (MessageData × MessageData))

/-- A fresh route search, restricted to the route `via` if given. -/
def RouteSearch.new (log : RowAttemptLog) (via : Option Name := none) : BaseIO RouteSearch :=
  return { via, log, failures := ← IO.mkRef #[] }

/-- Record that the strategy `what` failed for the reason `why`. -/
def RouteSearch.record (s : RouteSearch) (what why : MessageData) : BaseIO Unit :=
  s.failures.modify (·.push (what, why))

/-- Try the route `name` (described as `what` in failure reports): skipped when the `via` hint
selects another route; otherwise run as a logged route.  Returns `none` on failure and records
the reason, except when `via` selects this route, whose error is then thrown as it is. -/
def RouteSearch.attempt (s : RouteSearch) (name : Name) (tac : TacticM α)
    (what : MessageData := toMessageData name) : TacticM (Option α) := do
  if let some v := s.via then
    if v != name then
      rowSkip name m!"not selected by the via hint" (some s.log)
      return none
  match ← rowRoute name tac (some s.log) with
  | .ok a => return some a
  | .error e =>
    if s.via == some name then throwError e
    s.record what e
    return none

/-- Fail with `header` followed by the reasons why the routes that were tried failed. -/
def RouteSearch.fail (s : RouteSearch) (header : MessageData) : TacticM α := do
  throwRowFailures header (← s.failures.get) (limit := 12)

/-- Fail with the error `e` of the main strategy; if other routes failed too, list their
reasons after it. -/
def RouteSearch.failWith (s : RouteSearch) (e : MessageData) : TacticM α := do
  let failures ← s.failures.get
  if failures.isEmpty then throwError e
  throwRowFailures m!"{e}\n\nThe other routes failed as well:" failures (limit := 12)

end RealRooted.Tactic
