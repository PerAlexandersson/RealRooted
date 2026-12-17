module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic.ComputeDegree
public import RealRooted.Mathlib.Algebra.Polynomial.Reverse
public import RealRooted.Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import RealRooted.Tactic.Row.SideGoals
public meta import RealRooted.Tactic.Row.SideGoals

/-!
# Row tactics: structural splitting

`Structural.close` proves `p.Splits` by following the structure of `p`: constants, linear
polynomials, monomials, scalar multiples, negations, products, powers, finite products,
compositions with a polynomial of degree at most one, derivatives, reversals and case
distinctions (`if`, `match`) are reduced to their parts.  Up to eight nonrecursive definitions are
unfolded at each head; library definitions, recursive definitions, projections, matchers and the
heads that the caller preserves (named families, polynomial transforms) are never unfolded.  A
part that is none of these is passed to the caller's leaf tactic, which may call back into the
engine.

Ported from `ProofsOeis/Tactic/Splits.lean` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace Structural

/-- Whether `name` is defined by recursion: Lean's recursion metadata, or a body that mentions
`name` or `Nat.brecOn`. -/
def isRecursiveFamily (name : Name) : MetaM Bool := do
  if ← isRecursiveDefinition name then return true
  let some (.defnInfo info) := (← getEnv).find? name | return false
  return (info.value.find? fun e => e.isConstOf name || e.isConstOf ``Nat.brecOn).isSome

/-- Whether `name` comes from the core libraries or Mathlib, whose definitions are never
unfolded. -/
def isLibraryConst (name : Name) : MetaM Bool := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? name | return false
  return [`Init, `Std, `Lean, `Mathlib, `Batteries].any
    (·.isPrefixOf env.header.moduleNames[idx.toNat]!)

/-- Is `e` the constant polynomial `C a`? `C` is a bundled hom applied through `DFunLike.coe`. -/
def isC (e : Expr) : Bool :=
  e.isAppOf ``Polynomial.C ||
    (e.isAppOf ``DFunLike.coe && e.getAppArgs.any (·.isAppOf ``Polynomial.C))

/-- Is `e` visibly a constant polynomial: `C a`, a numeral, `0` or `1`? -/
def isConstPoly (e : Expr) : Bool :=
  isC e || e.isAppOf ``OfNat.ofNat || e.isAppOf ``Zero.zero || e.isAppOf ``One.one

/-- Is `p` visibly of degree at most one: built from constants and `X` by `+`, `-`, negation and
multiplication by constants?  Purely syntactic, so that `compute_degree!` decides the bound. -/
partial def obviouslyDegLeOne (p : Expr) : Bool :=
  match p.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      obviouslyDegLeOne a && obviouslyDegLeOne b
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      (isConstPoly a && obviouslyDegLeOne b) || (obviouslyDegLeOne a && isConstPoly b)
  | (``Neg.neg, #[_, _, a]) => obviouslyDegLeOne a
  | (``Polynomial.X, _) => true
  | _ => isConstPoly p

/-- The structural rule selected by the head of a polynomial. -/
inductive Head where
  /-- `0`, `1`, a numeral or `C a` -/
  | constant
  /-- a polynomial of visible degree at most one -/
  | linear
  /-- `X ^ n`, `C a * X ^ n` or `monomial n a` -/
  | monomial
  /-- `C a * p` -/
  | scalar
  /-- `p * q` -/
  | mul
  /-- `p ^ n` -/
  | pow
  /-- `-p` -/
  | neg
  /-- `∏ i ∈ s, f i` -/
  | prod
  /-- `p.comp q` with `q` of visible degree at most one -/
  | comp
  /-- `derivative p` -/
  | derivative
  /-- `p.reverse` -/
  | reverse
  /-- `if`, `dite` or a `match` -/
  | conditional
  /-- anything else: passed to the leaf tactic -/
  | leaf
  deriving Inhabited, BEq

private def isXPow (p : Expr) : Bool :=
  p.isAppOfArity ``HPow.hPow 6 && p.getAppArgs[4]!.isAppOf ``Polynomial.X

/-- The structural rule for `p`. -/
def headOf (p : Expr) : MetaM Head := do
  if obviouslyDegLeOne p then
    return if isConstPoly p then .constant else .linear
  match p.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if isC a then return if isXPow b then .monomial else .scalar
      return .mul
  | (``HPow.hPow, #[_, _, _, _, _, _]) => return if isXPow p then .monomial else .pow
  | (``Neg.neg, #[_, _, _]) => return .neg
  | (``ite, _) | (``dite, _) => return .conditional
  | (``Finset.prod, _) => return .prod
  | (``Polynomial.reverse, _) => return .reverse
  | (``Polynomial.monomial, _) => return .monomial
  | (``Polynomial.comp, #[_, _, _, q]) => return if obviouslyDegLeOne q then .comp else .leaf
  | _ =>
      if isDerivApp p then return .derivative
      if let .const name _ := p.getAppFn then
        if (← getMatcherInfo? name).isSome then return .conditional
      return .leaf

/-- Expose the structure of `p` through at most `fuel` nonrecursive definitions.  Stop at a
structural head, a preserved head, a library definition, a recursive definition, a projection or
a matcher. -/
partial def exposeHead (p : Expr) (preserve : Name → Bool) (fuel : Nat := 8) : MetaM Expr := do
  let p := (← Core.betaReduce p).consumeMData
  if (← headOf p) != .leaf then return p
  let fuel + 1 := fuel | return p
  let .const name _ := p.getAppFn | return p
  if preserve name || (← isLibraryConst name) then return p
  let some (.defnInfo _) := (← getEnv).find? name | return p
  if (← isRecursiveFamily name) || (← getProjectionFnInfo? name).isSome ||
      (← getMatcherInfo? name).isSome then return p
  let some q ← unfoldDefinition? p | return p
  if q == p then return p
  exposeHead q preserve fuel

/-- The polynomial `p` of a goal `p.Splits`. -/
def splitsPolynomial? (target : Expr) : Option Expr :=
  match target.consumeMData.getAppFnArgs with
  | (``Polynomial.Splits, #[_, _, p]) => some p
  | _ => none

/-- The engine's parameters: the heads that are never unfolded, and the tactic for the parts that
are no structural combination.  The leaf receives the engine itself and the remaining fuel for
case distinctions; it must close the main goal or fail. -/
structure Config where
  /-- heads that `exposeHead` keeps -/
  preserve : Name → Bool := fun _ => false
  /-- closes a leaf goal `p.Splits`, given the engine and the remaining fuel -/
  leaf : (Nat → TacticM Unit) → Nat → TacticM Unit

/-- Close a side goal of a structural rule: a degree bound or a nonvanishing statement. -/
def sideGoal : TacticM Unit := do
  evalTactic (← `(tactic| first | assumption | compute_degree! | lia | positivity))

mutual

/-- Close the main goal `p.Splits` structurally, or fail. -/
partial def close (cfg : Config) (fuel : Nat) : TacticM Unit := focus <| withMainContext do
  betaReduceGoal
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
  let q ← exposeHead p cfg.preserve
  unless q == p do
    replaceMainGoal [← (← getMainGoal).change (mkApp target.appFn! q)]
  let apply (tac : TSyntax `tactic) : TacticM Unit := andThen cfg fuel tac
  match ← headOf q with
  | .constant => apply (← `(tactic|
      first
        | exact Polynomial.Splits.zero
        | exact Polynomial.Splits.one
        | exact Polynomial.Splits.C _
        | refine Polynomial.Splits.of_natDegree_le_one ?_))
  | .linear => apply (← `(tactic| refine Polynomial.Splits.of_natDegree_le_one ?_))
  | .monomial => apply (← `(tactic|
      first
        | exact Polynomial.Splits.X_pow _
        | exact Polynomial.Splits.C_mul_X_pow _ _
        | exact Polynomial.Splits.monomial _ _))
  | .scalar => apply (← `(tactic| refine Polynomial.Splits.C_mul ?_ _))
  | .mul => apply (← `(tactic| refine Polynomial.Splits.mul ?_ ?_))
  | .pow => apply (← `(tactic| refine Polynomial.Splits.pow ?_ _))
  | .neg => apply (← `(tactic| refine Polynomial.Splits.neg ?_))
  | .prod => apply (← `(tactic| refine Polynomial.Splits.prod fun _ _ => ?_))
  | .comp => apply (← `(tactic| refine Polynomial.Splits.comp_of_natDegree_le_one ?_ ?_))
  | .derivative => apply (← `(tactic| refine Polynomial.Splits.derivative ?_))
  | .reverse => apply (← `(tactic| refine Polynomial.Splits.reverse ?_))
  | .conditional =>
      if fuel == 0 then throwError "structural: case budget exhausted"
      evalTactic (← `(tactic| split))
      closeAll cfg (fuel - 1)
  | .leaf => cfg.leaf (fun k => close cfg k) fuel

/-- Run `tac`, then close every new goal: splitting goals by the engine, others as side goals. -/
partial def andThen (cfg : Config) (fuel : Nat) (tac : TSyntax `tactic) : TacticM Unit := do
  evalTactic tac
  closeAll cfg fuel

/-- Close every open goal: splitting goals by the engine, others as side goals. -/
partial def closeAll (cfg : Config) (fuel : Nat) : TacticM Unit := do
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    let ty ← instantiateMVars (← g.getType)
    if (splitsPolynomial? ty).isSome then close cfg fuel else sideGoal
  setGoals []

end

end Structural

end RealRooted.Tactic
