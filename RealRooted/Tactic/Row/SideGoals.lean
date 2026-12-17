module

public import RealRooted.DerivativeRecurrence.QuadraticLagStrict
public import RealRooted.DerivativeRecurrence.RootWindow
public import RealRooted.ThreeTermRecurrence.Interlacing
public import RealRooted.ThreeTermRecurrence.HalfGrowth
public import RealRooted.Tactic.Recurrence
public import RealRooted.Tactic.Recurrence.Cancel
import RealRooted.Tactic.InterlacesExplicit
public import RealRooted.Tactic.RowClosedForm
public meta import RealRooted.DerivativeRecurrence.QuadraticLagStrict
public meta import RealRooted.DerivativeRecurrence.RootWindow
public meta import RealRooted.ThreeTermRecurrence.Interlacing
public meta import RealRooted.ThreeTermRecurrence.HalfGrowth
public meta import RealRooted.Tactic.Recurrence
public meta import RealRooted.Tactic.Recurrence.Cancel
public meta import RealRooted.Tactic.InterlacesExplicit
public meta import RealRooted.Tactic.RowClosedForm
import RealRooted.Tactic.Recurrence.Degree
public import RealRooted.Tactic.Recurrence.RowSide
import RealRooted.Basic.Coefficients
import RealRooted.Basic.ProperPosition

/-!
# Row tactics: syntax and side goals

The syntax of `rr_row_interlaces`, `rr_row_strictInterl`, `rr_row_nonneg_coeffs`, their `?`
variants, the
`∀ n` term forms of the degree tactics, and the side-goal engine shared by the row tactics:
sign conditions on the multipliers, nonnegative coefficients of explicit rows, and the
`rr_row_side` closer for the side goals of the interlacing theorems.  The front ends are in
`RealRooted.Tactic.RowInterlacing`.
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

/-- `rr_row_interlaces` closes `Interlaces (P t) (P (t + 1))` for a sequence `P` defined by
a recurrence.  See `RealRooted/Tactic/ROUTES.md` for the routes.  The hints `(thm := name)`,
`(degree := D₀)`, `(window := [L, U])` and `(upper := U)` restrict the search. -/
syntax (name := rrRowInterlaces) "rr_row_interlaces" (ppSpace rrRowHint)* : tactic

/-- `rr_row_interlaces?` runs `rr_row_interlaces` and prints the hinted call and the
certificate `apply thm (P := …) … <;> rr_row_side`. -/
syntax (name := rrRowInterlacesQ) "rr_row_interlaces?" (ppSpace rrRowHint)* : tactic

/-- `rr_row_strictInterl` closes `StrictInterl (P t) (P (t + 1))` for supported row
recurrences.  See `RealRooted/Tactic/ROUTES.md` for the routes.  The hints `(via := route)`,
`(drop := k)` and `(half := e)` restrict the search. -/
syntax (name := rrRowStrictInterl) "rr_row_strictInterl" (ppSpace rrRowHint)* : tactic

/-- `rr_row_strictInterl?` runs `rr_row_strictInterl` and prints the successful hinted call. -/
syntax (name := rrRowStrictInterlQ) "rr_row_strictInterl?" (ppSpace rrRowHint)* : tactic

/-- `rr_row_window` closes `StrictInterl (P A) (P B)` from a fixed-delay recurrence when
`A ≤ B ≤ A + L`.  It also accepts an explicit path-power model with an additive step. -/
syntax (name := rrRowWindow) "rr_row_window" : tactic

/-- `rr_row_splits` closes `(P t).Splits` for a supported row recurrence.  See
`RealRooted/Tactic/ROUTES.md` for the routes.  The hint `(via := route)` selects one route and
`(drop := k)` the number of rows split off; interlacing hints pass to interlacing routes.
`(certificate := cert)` uses a typed Poisson recurrence certificate, with its PF factor and
seed proofs, and cannot be combined with other recurrence hints. -/
syntax (name := rrRowSplits) "rr_row_splits" (ppSpace rrRowHint)* : tactic

/-- `rr_row_splits?` runs `rr_row_splits` and prints the hinted call, which replays only the
successful route. -/
syntax (name := rrRowSplitsQ) "rr_row_splits?" (ppSpace rrRowHint)* : tactic

/-- `rr_row_nonneg_coeffs` closes `HasNonnegCoeffs (P t)` (or `∀ n, HasNonnegCoeffs (P n)`)
for a product, first-order derivative or three-term recurrence. -/
syntax (name := rrRowNonnegCoeffs) "rr_row_nonneg_coeffs" : tactic

/-- `rr_row_nonneg_coeffs?` runs `rr_row_nonneg_coeffs` and prints the replaying call. -/
syntax (name := rrRowNonnegCoeffsQ) "rr_row_nonneg_coeffs?" : tactic

/-- `rr_row_natDegree` under the `∀ n` binder of a goal `∀ n, (P n).natDegree = …`, as a
term, for the shared hypotheses of `rr_row_interlaces` certificates. -/
syntax (name := rrRowNatDegreeAll) "rr_row_natDegree_all" : term

/-- `rr_row_leadingCoeff_pos` under the `∀ n` binder, as a term; see `rr_row_natDegree_all`. -/
syntax (name := rrRowLeadingCoeffPosAll) "rr_row_leadingCoeff_pos_all" : term

/-- `rr_row_natDegree_leadingCoeff_pos` under the `∀ n` binder, as a term; see
`rr_row_natDegree_all`. -/
syntax (name := rrRowNatDegreeLeadingCoeffPosAll) "rr_row_natDegree_leadingCoeff_pos_all" : term

macro_rules
  | `(rr_row_natDegree_all) => `(by intro n; beta_reduce; rr_row_natDegree)
  | `(rr_row_leadingCoeff_pos_all) => `(by intro n; beta_reduce; rr_row_leadingCoeff_pos)
  | `(rr_row_natDegree_leadingCoeff_pos_all) =>
      `(by intro n; beta_reduce; rr_row_natDegree_leadingCoeff_pos)

/-- Add the products of a natural parameter with each signed real variable whose
nonnegativity follows from the local bounds. -/
private def addNatRealSignProducts : TacticM Unit := withMainContext do
  let mut nats : Array Expr := #[]
  let mut reals : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isConstOf ``Nat then nats := nats.push decl.toExpr
    if ty.isConstOf ``Real then reals := reals.push decl.toExpr
  for n in nats do
    let ns ← Term.exprToSyntax n
    for x in reals do
      let xs ← Term.exprToSyntax x
      let negXs ← `(-$xs)
      for factor in #[xs, negXs] do
        discard <| rowSucceeds do
          evalTactic (← `(tactic|
            have : 0 ≤ (($ns : ℝ) * $factor) :=
              mul_nonneg (Nat.cast_nonneg $ns) (by first | positivity | nlinarith)))

/-- Close a polynomial sign goal such as `∀ n x, L ≤ x → x ≤ U → (A n).eval x ≤ 0`:
evaluate and try the direct sign machinery, with the available products of parameter and
variable signs needed by rational-coefficient goals added first when the goal has both a natural
number and a real variable, and only after a failure otherwise. -/
elab "rr_row_eval_sign" : tactic => withMainContext do
  evalTactic (← `(tactic| (
    intros
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat] at *
    push_cast at *)))
  let close : TacticM Unit := do
    evalTactic (← `(tactic| first | rr_row_close | fail))
    unless (← getGoals).isEmpty do throwError "rr_row_eval_sign: goals remain"
  -- a goal in a natural number and a real variable usually needs their sign products, and the
  -- attempt without them is a slow failure
  let mut hasNat := false
  let mut hasReal := false
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isConstOf ``Nat then hasNat := true
    if ty.isConstOf ``Real then hasReal := true
  if hasNat && hasReal then
    let s ← saveState
    addNatRealSignProducts
    if ← rowSucceeds close then return
    s.restore
    close
  else
    if ← rowSucceeds close then return
    addNatRealSignProducts
    close

/-- The multiplier goal `∀ n i j, j ≤ D → 0 ≤ (A n).coeff (i + 1) * j + (B n).coeff i`
of `RealRooted.derivativeRecurrence_hasNonnegCoeffs_of_mult`, for `A n`, `B n` of degree at most
two: split off `i = 0, 1, 2`, where the coefficients beyond the degree vanish. -/
private def multiplierGoal : TacticM Unit := do
  let coeffs ← `(tactic| simp only [
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_mul_ofNat,
    Polynomial.coeff_ofNat_zero, Polynomial.coeff_ofNat_succ, Polynomial.coeff_zero,
    neg_mul, one_mul])
  let finish ← `(tactic| (
    rcases i with _ | _ | _ | i <;> (
      $coeffs:tactic
      push_cast
      try norm_num
      first | done | rr_row_close | (ring_nf; rr_row_field))))
  let sharedNegativeDenominator ← `(tactic| (
    rcases i with _ | _ | _ | i
    · apply add_nonneg
      · apply mul_nonneg
        · $coeffs:tactic
          push_cast
          rr_row_field
        · exact Nat.cast_nonneg j
      · $coeffs:tactic
        push_cast
        first | positivity | rr_row_field
    · $coeffs:tactic
      push_cast
      try norm_num
      have hjn : (j : ℝ) ≤ (n : ℝ) := by nlinarith [hj']
      have hnj : 0 ≤ (n : ℝ) * ((n : ℝ) - (j : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hjn)
      nth_rewrite 1 [mul_assoc]
      rw [← mul_add]
      apply mul_nonneg_of_nonpos_of_nonpos
      · rr_row_field
      · nlinarith
    · $coeffs:tactic
      norm_num
    · $coeffs:tactic
      norm_num))
  evalTactic (← `(tactic| (
    intro n i j hj
    have hj' : ((j : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hj
    push_cast at hj'
    -- `finish` first: the `ring_nf` variant costs a full normalization and, when it fails, is
    -- as slow as the plain attempt it was meant to improve on
    first
    | $finish:tactic
    | (ring_nf; $finish:tactic)
    | $sharedNegativeDenominator:tactic)))

/-- Close `A.coeff 0 ≥ 0` after a product in the coefficient has been normalized. -/
private def constantCoeffGoal : TacticM Unit := do
  evalTactic (← `(tactic| (
    intro n
    ring_nf
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_mul_ofNat, Polynomial.coeff_ofNat_zero,
      Polynomial.coeff_ofNat_succ, Polynomial.coeff_zero, neg_mul, one_mul]
    push_cast
    try norm_num
    first | done | rr_row_close)))

/-- The multiplier goal of
`RealRooted.derivativeRecurrence_hasNonnegCoeffs_of_mult_le` for the half-growth
bound `D₀ + (n + e) / 2`: the bound becomes `2 j ≤ 2 D₀ + n + e` over `ℝ`, then as
`multiplierGoal`. -/
def halfMultiplierGoal (D₀ e : Nat) : TacticM Unit := do
  evalTactic (← `(tactic| (
    intro n i j hj
    have hj2 : 2 * j ≤ 2 * $(rowNumLit D₀) + n + $(rowNumLit e) := by lia
    have hj' :
        ((2 * j : ℕ) : ℝ) ≤ ((2 * $(rowNumLit D₀) + n + $(rowNumLit e) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hj2
    push_cast at hj'
    rcases i with _ | _ | _ | i <;> (
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_mul_ofNat, Polynomial.coeff_ofNat_zero,
        Polynomial.coeff_ofNat_succ, Polynomial.coeff_zero, neg_mul, one_mul]
      push_cast
      try norm_num
      first | done | rr_row_close))))

/-- Close `HasNonnegCoeffs p` for an explicit `p`, whose coefficients may depend on a
natural number: bound the degree by `compute_degree!` and check each coefficient. -/
def explicitNonnegCoeffs : TacticM Unit := do
  let s ← saveState
  -- the least degree bound `compute_degree!` proves; a larger one only adds zero coefficients
  let bound ← `(tactic| exact (Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (by compute_degree!) hi)).symm.le)
  let mut D? := none
  for D in [2, 3, 4, 5, 6, 8] do
    let ok ← rowSucceeds do
      evalTactic (← `(tactic| (intro i; rcases Nat.lt_or_ge $(rowNumLit D) i with hi | hi)))
      evalTactic bound
    s.restore
    if ok then
      D? := some D
      break
  if let some D := D? then
    let ok ← rowSucceeds do
      evalTactic (← `(tactic| (
        intro i
        rcases Nat.lt_or_ge $(rowNumLit D) i with hi | hi
        · $bound:tactic
        · interval_cases i <;> (
            simp only [RealRooted.div_ofNat_eq_C_mul, Polynomial.coeff_add,
              Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
              Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, Polynomial.coeff_X,
              Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
              Polynomial.coeff_mul_ofNat, Polynomial.coeff_ofNat_zero,
              Polynomial.coeff_ofNat_succ, Polynomial.coeff_zero, neg_mul, one_mul]
            push_cast
            try norm_num
            first | done | rr_row_close))))
      unless (← getGoals).isEmpty do throwError "goals remain"
    if ok then return
  s.restore
  throwError "rr_row: could not show that the coefficients are nonnegative"

/-- Does the goal belong to the interlacing side-goal engine (`interlaceSideGoal`) rather
than to the degree one (`rowSideGoal`)? -/
private def isInterlaceGoal (P? : Option Ident) (ty : Expr) : MetaM Bool := do
  let has (n : Name) : Bool := (ty.find? fun e => e.isConstOf n).isSome
  let rowBinder ← if ty.isForall then do
      pure !(← isProp ty.bindingDomain!)
    else pure false
  let mentionsP := match P? with
    | some P => (ty.find? fun e => e.isConstOf P.getId).isSome
    | none => false
  return has ``RealRooted.Interlaces || has ``Polynomial.roots || has ``Polynomial.eval ||
    has ``RealRooted.HasNonnegCoeffs || (!ty.isForall && mentionsP && has ``Polynomial.Splits) ||
    (rowBinder && mentionsP && (has ``Polynomial.natDegree || has ``Polynomial.leadingCoeff)) ||
    (ty.isForall && !mentionsP && has ``LE.le && has ``AddMonoidAlgebra.coeff) ||
    (ty.isForall && ty.bindingBody!.isForall && !mentionsP && has ``LE.le && has ``HMul.hMul &&
      has ``AddMonoidAlgebra.coeff)

/-- The local hypotheses `h : ∀ n, … (P n) …` whose statement mentions the constant `c`, such as
the shared `hdeg_row` and `hpos_row` of `rr_row_interlaces`.  A degree or leading-coefficient
side goal is tried against them first: proving it again costs a full degree search. -/
private def reusableRowHyps (P : Name) (c : Name) : TacticM (Array Ident) := withMainContext do
  let mut out : Array Ident := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.userName.hasMacroScopes then continue
    let ty ← instantiateMVars decl.type
    if ty.isForall && (ty.find? fun e => e.isConstOf P).isSome &&
        (ty.find? fun e => e.isConstOf c).isSome then
      out := out.push (mkIdent decl.userName)
  return out

/-- Close one side goal of the interlacing theorems, without case distinctions. -/
private def interlaceSideGoalCore (P? : Option Ident) : TacticM Unit := do
  let ty ← instantiateMVars (← getMainTarget)
  let has (n : Name) : Bool := (ty.find? fun e => e.isConstOf n).isSome
  let rowBinder ← if ty.isForall then do
      pure !(← isProp ty.bindingDomain!)
    else pure false
  let mentionsP := match P? with
    | some P => (ty.find? fun e => e.isConstOf P.getId).isSome
    | none => false
  let side : TacticM Unit := do
    for g in ← getGoals do
      if ← g.isAssigned then continue
      setGoals [g]
      rowSideGoal P?
    setGoals []
  let withP (f : Ident → List (TacticM Unit)) : List (TacticM Unit) :=
    match P? with
    | some P => f P
    | none => []
  let reusable (c : Name) : TacticM (Array Ident) :=
    match P? with
    | some P => if rowBinder && mentionsP && has c then reusableRowHyps P.getId c else pure #[]
    | none => pure #[]
  let degreeHyps ← reusable ``Polynomial.natDegree
  let leadingHyps ← reusable ``Polynomial.leadingCoeff
  let reuseDegree : List (TacticM Unit) := degreeHyps.toList.map fun h => do
    if ty.getForallBody.isAppOf ``LE.le then
      evalTactic (← `(tactic| (intro n; first
        | exact le_of_eq ($h _) | exact (($h _).le.trans (by lia)))))
    else
      evalTactic (← `(tactic| (intro n; first | exact $h _ | exact (($h _).trans (by lia)))))
  let reuseLeading : List (TacticM Unit) := leadingHyps.toList.map fun h => do
    evalTactic (← `(tactic| (intro n; exact $h _)))
  let strategies : List (TacticM Unit) :=
    if rowBinder && mentionsP && has ``Polynomial.natDegree then
      reuseDegree ++ (
      let eq := do evalTactic (← `(tactic| (intro n; rr_row_natDegree)))
      let le := do evalTactic (← `(tactic| (intro n; apply le_of_eq; rr_row_natDegree)))
      -- a bound `D₀ + d * n` for rows of degree `D₀ + d * n - 1`, which occur when the first
      -- two rows have the same degree
      let leSub := do
        evalTactic (← `(tactic| (
          intro n
          refine le_trans (?_ : _ ≤ _ - 1) (Nat.sub_le _ _)
          apply le_of_eq
          rr_row_natDegree)))
      -- a failed search for an equality is slow, so try the bound first on `≤` goals
      if ty.getForallBody.isAppOf ``LE.le then [le, leSub, eq] else [eq, le])
    else if rowBinder && mentionsP && has ``Polynomial.leadingCoeff &&
        ty.getForallBody.isAppOf ``LE.le then
      [do evalTactic (← `(tactic| (intro n; beta_reduce; rr_row_leadingCoeff_ratio)))]
    else if rowBinder && mentionsP && has ``Polynomial.leadingCoeff then
      reuseLeading ++ [do evalTactic (← `(tactic| (intro n; rr_row_leadingCoeff_pos)))]
    else if has ``RealRooted.Interlaces then
      [do
        evalTactic (← `(tactic|
          apply RealRooted.interlaces_of_natDegree_eq_zero_of_natDegree_eq_one))
        side,
       -- `D₀ = 0 → Interlaces (P 0) (P 1)`
       do evalTactic (← `(tactic| (intro h; simp at h))),
       do
        evalTactic (← `(tactic| intro _))
        evalTactic (← `(tactic|
          apply RealRooted.interlaces_of_natDegree_eq_zero_of_natDegree_eq_one))
        side] ++
      -- explicit base rows of higher degree: a Euclidean certificate
      withP fun P =>
        [do evalTactic (← `(tactic| (simp only [$P:ident]; rr_interlaces_explicit))),
         do evalTactic (← `(tactic| (intro _; simp only [$P:ident]; rr_interlaces_explicit)))]
    else if has ``Polynomial.Splits && !ty.isForall && mentionsP then
      -- an explicit row of any degree: the rational-root certificate of `rr_splits_explicit`
      [rowSideGoal P?] ++ withP fun P =>
        [do evalTactic (← `(tactic| (
          beta_reduce
          simp only [Nat.zero_add, $P:ident]
          rr_splits_explicit)))]
    else if has ``Polynomial.roots then
      withP fun P =>
        [do evalTactic (← `(tactic| (intro t ht; simp [$P:ident] at ht))),
         -- an explicit low-degree row: evaluate at the root
         do evalTactic (← `(tactic| (
            intro t ht
            have h := Polynomial.isRoot_of_mem_roots ht
            simp only [$P:ident, Polynomial.IsRoot.def, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
              Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_neg] at h
            first | (constructor <;> nlinarith) | nlinarith))),
         -- an explicit row of higher degree with rational roots: check each root
         do evalTactic (← `(tactic| (
            beta_reduce
            simp only [Nat.zero_add, $P:ident]
            rr_roots_explicit)))]
    else if has ``Min.min && has ``Polynomial.eval then
      -- `0 < B (x - U) + min A 0 * N` of the degree-bounded root windows
      [do evalTactic (← `(tactic| (
          intro k x hx
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
            Polynomial.eval_one, Polynomial.eval_ofNat, min_def]
          push_cast
          split_ifs with h <;>
            nlinarith [sub_pos.mpr hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
              mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_pos.mpr hx).le,
              mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx), sq_nonneg x])))]
    else if has ``Polynomial.eval then
      (if mentionsP && !ty.isForall then
        withP fun P => [do evalTactic (← `(tactic| (norm_num [$P:ident]; done)))]
      else []) ++
      -- explicit rows beyond a window edge, `∀ x, U < x → ρ (P 0).eval x ≤ (P 1).eval x`
      (if mentionsP && ty.isForall then
        withP fun P => [do evalTactic (← `(tactic| (
          intro x hx
          simp only [$P:ident, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
            Polynomial.eval_one, Polynomial.eval_ofNat]
          nlinarith [sub_pos.mpr hx, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx), sq_nonneg x])))]
      else []) ++
      [do evalTactic (← `(tactic| rr_row_eval_sign)),
       -- signs beyond a window edge `U < x`
       do evalTactic (← `(tactic| (
          intro k x hx
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
            Polynomial.eval_one, Polynomial.eval_ofNat]
          push_cast
          nlinarith [sub_pos.mpr hx, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx), sq_nonneg x,
            (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
            mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_pos.mpr hx).le]))),
       do evalTactic (← `(tactic| apply RealRooted.eval_nonpos_seq)); side,
       do evalTactic (← `(tactic| apply RealRooted.eval_nonpos_of_nonpos_seq)); side]
    else if has ``RealRooted.HasNonnegCoeffs then
      if ty.isForall && mentionsP then
        [do evalTactic (← `(tactic| (intro n; rr_row_nonneg_coeffs)))]
      else if mentionsP then
        withP fun P =>
          [do
            evalTactic (← `(tactic| (
              beta_reduce
              simp only [Nat.zero_add, $P:ident]
              apply RealRooted.hasNonnegCoeffs_of_natDegree_le_two)))
            side,
           do
            evalTactic (← `(tactic| (beta_reduce; simp only [Nat.zero_add, $P:ident])))
            explicitNonnegCoeffs,
           do
            evalTactic (← `(tactic| (simp only [$P:ident])))
            explicitNonnegCoeffs]
      else if ty.isForall then
        [do evalTactic (← `(tactic| apply RealRooted.hasNonnegCoeffs_seq)); side,
         do evalTactic (← `(tactic| (intro n; beta_reduce))); explicitNonnegCoeffs,
         do evalTactic (← `(tactic| intro n)); explicitNonnegCoeffs]
      else
        [do evalTactic (← `(tactic| apply RealRooted.hasNonnegCoeffs_of_natDegree_le_two)); side,
         explicitNonnegCoeffs]
    else if ty.isForall && ty.bindingBody!.isForall then
      [multiplierGoal]
    else if ty.isForall && !mentionsP && has ``LE.le && has ``AddMonoidAlgebra.coeff then
      -- `ring_nf` in `constantCoeffGoal` can miss literal coefficients such as
      -- `(2 + 2 * X).coeff 1` (#2366), which the general closer handles
      [constantCoeffGoal, rowSideGoal P?]
    else [rowSideGoal P?]
  for strategy in strategies do
    if ← rowSucceeds (do
        strategy
        unless (← getGoals).isEmpty do throwError "goals remain") then
      return
  throwError "rr_row: could not discharge the side goal{indentExpr ty}"

/-- The definitions in `ty` outside the core libraries and Mathlib, other than the sequence,
that are not recursive and whose value is a case distinction (`match`, `if`), such as a lag
coefficient defined by cases on small indices. -/
private def caseDefinitions (P? : Option Ident) (ty : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  for c in ty.getUsedConstants do
    if out.contains c || P?.any (·.getId == c) then continue
    if let some idx := env.getModuleIdxFor? c then
      if [`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf env.header.moduleNames[idx.toNat]!) then
        continue
    let some (.defnInfo info) := env.find? c | continue
    if (info.value.find? fun e => e.isConstOf c || e.isConstOf ``Nat.brecOn).isSome then
      continue
    let cases := info.value.find? fun e => match e.getAppFn with
      | .const n _ => n == ``ite || n == ``dite || isMatcherCore env n
      | _ => false
    if cases.isSome then out := out.push c
  return out

/-- Close one side goal of the interlacing theorems.  When the direct strategies fail and the
goal mentions coefficients defined by cases on small indices (`caseDefinitions`), unfold them,
split every case and close each case directly; a failure keeps the first error. -/
private def interlaceSideGoal (P? : Option Ident) : TacticM Unit := do
  let ty ← instantiateMVars (← getMainTarget)
  match ← rowAttempt (interlaceSideGoalCore P?) with
  | .ok _ => return
  | .error err =>
    let defs ← caseDefinitions P? ty
    if defs.isEmpty then throwError err
    let ids := defs.map mkIdent
    let cases : TacticM Unit := do
      evalTactic (← `(tactic| (intros; unfold $ids*)))
      evalTactic (← `(tactic| repeat' split))
      for g in ← getGoals do
        if ← g.isAssigned then continue
        setGoals [g]
        interlaceSideGoalCore P?
        unless (← getGoals).isEmpty do throwError "rr_row: goals remain"
      setGoals []
    if ← rowSucceeds cases then return
    throwError err

/-- Close the main goal, a side goal of the row theorems. -/
def rowSideFull (P? : Option Ident) : TacticM Unit := withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  if ← isInterlaceGoal P? ty then interlaceSideGoal P? else rowSideGoal P?

elab_rules : tactic
  | `(tactic| rr_row_side) => withMainContext do
    betaReduceGoal
    withMainContext do
    let ty ← instantiateMVars (← getMainTarget)
    let P? := (← findSeqConstDeep? ty).map mkIdent
    unless ← isInterlaceGoal P? ty do throwUnsupportedSyntax
    interlaceSideGoal P?

/-- Run `main`, then close every remaining goal with `rr_row_side`. -/
def applyThenSideFull (P : Ident) (main : TSyntax `tactic) :
    TacticM (TSyntax `tactic) := do
  evalTactic main
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    rowSideFull (some P)
  setGoals []
  `(tactic| $main <;> rr_row_side)

/-- Introduce the variable of a goal `∀ n, …`. -/
def introIfForall : TacticM Cert := do
  let tgt ← instantiateMVars (← getMainTarget)
  let .forallE n _ _ _ := tgt | return #[]
  let tac ← `(tactic| intro $(mkIdent n):ident)
  evalTactic tac
  return #[tac]

/-- Close the explicit first rows. -/
def smallRow (P : Ident) : TacticM (TSyntax `tactic) := do
  rowSideFull (some P)
  `(tactic| rr_row_side)

end RealRooted.Tactic
