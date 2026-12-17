module

public import RealRooted.QuadraticRoot
public import RealRooted.Tactic.Row.Structural.Engine
public meta import RealRooted.Tactic.Row.Structural.Engine

/-!
# Row tactics: named families and small degrees in the `structural` route

Leaves of the structural engine (`Row.Structural.Engine`) that are closed by a general theorem:

* a row of a named family (Chebyshev `T`, `U`, `C`, `S` at any integer index, generalized
  Narayana, Touchard, Eulerian, ordered Bell and generalized Laguerre polynomials);
* a real combination `a * S n + b * S (n - 1)` of adjacent Chebyshev rows
  (`RealRooted.Chebyshev.splits_C_mul_S_add_C_mul_S_sub_one`), the indices being proved adjacent;
* a polynomial of visible degree at most two with a nonnegative discriminant
  (`RealRooted.splits_of_natDegree_le_two_of_discrim_nonneg`).

The theorems about the named families and the Chebyshev combinations
(`RealRooted.Chebyshev.Combination`) are resolved by name in the caller's environment, so this
module does not import their theory.

Ported from `ProofsOeis/Tactic/RowSplits.lean`, `SplitsChebyshev.lean` and `SplitsQuadratic.lean`
in `real-rooted-oeis-proofs` (https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace Structural

/-- The named families, kept intact by the engine. -/
def familyHeads : List Name :=
  [``Polynomial.Chebyshev.T, ``Polynomial.Chebyshev.U, ``Polynomial.Chebyshev.C,
    ``Polynomial.Chebyshev.S, `RealRooted.narayanaPolynomial, `RealRooted.touchard,
    `RealRooted.eulerianTilde, `RealRooted.orderedBellPolynomial,
    `Polynomial.generalizedLaguerre]

/-- The heads that the engine keeps: the named families and the polynomial transforms whose
definitions are no structural combination. -/
def preservedHeads : List Name :=
  familyHeads ++ [`RealRooted.hadamardProduct, `Polynomial.basisTransform,
    `RealRooted.schurSzegoComp, `RealRooted.narayanaTransform, `RealRooted.reciprocalShift,
    `RealRooted.polarTheta, `RealRooted.scaledCoefficientModel,
    `RealRooted.risingFactorialPolynomial]

/-- Close `p.Splits` for a row `p` of a named family. -/
def familySplits : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
  let .const name _ := p.getAppFn | throwError "structural: no named family"
  let tac ← match name with
    | ``Polynomial.Chebyshev.T => `(tactic| exact $(mkIdent `RealRooted.Chebyshev.splits_T) _)
    | ``Polynomial.Chebyshev.U => `(tactic| exact $(mkIdent `RealRooted.Chebyshev.splits_U) _)
    | ``Polynomial.Chebyshev.C => `(tactic| exact $(mkIdent `RealRooted.Chebyshev.splits_C) _)
    | ``Polynomial.Chebyshev.S => `(tactic| exact $(mkIdent `RealRooted.Chebyshev.splits_S) _)
    | `RealRooted.narayanaPolynomial =>
        `(tactic| exact $(mkIdent `RealRooted.splits_narayanaPolynomial) _ _)
    | `RealRooted.orderedBellPolynomial =>
        `(tactic| exact $(mkIdent `RealRooted.orderedBellPolynomial_splits) _)
    | `RealRooted.touchard =>
        `(tactic| exact ($(mkIdent `RealRooted.isRealRooted_touchard) _).2)
    | `RealRooted.eulerianTilde =>
        `(tactic| exact ($(mkIdent `RealRooted.isRealRooted_eulerianTilde) _).2)
    | `Polynomial.generalizedLaguerre =>
        `(tactic| exact $(mkIdent `RealRooted.generalizedLaguerre_splits) _
          (by first | assumption | norm_num | positivity | linarith))
    | _ => throwError "structural: {name} is no named family"
  evalTactic tac

/-- The scalar `a` of a polynomial constant `C a`, numeral, `0` or `1`. -/
private def scalar? (p : Expr) : MetaM (Option Expr) := do
  if isC p then return some p.appArg!
  if p.isAppOfArity ``OfNat.ofNat 3 then
    let some n := p.getAppArgs[1]!.rawNatLit? | return none
    return some (← mkNumeral (mkConst ``Real) n)
  if p.isAppOf ``Zero.zero then return some (← mkNumeral (mkConst ``Real) 0)
  if p.isAppOf ``One.one then return some (← mkNumeral (mkConst ``Real) 1)
  return none

/-- A term `a * S i`, `S i * a` or `-(a * S i)` as `(a, i)`. -/
private partial def chebyshevTerm? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let p ← exposeHead p (· == ``Polynomial.Chebyshev.S)
  if p.isAppOfArity ``Polynomial.Chebyshev.S 3 then
    return some (← mkNumeral (mkConst ``Real) 1, p.appArg!)
  if p.isAppOfArity ``Neg.neg 3 then
    let some (a, i) ← chebyshevTerm? p.appArg! | return none
    return some (← mkAppM ``Neg.neg #[a], i)
  if p.isAppOfArity ``HMul.hMul 6 then
    let left := p.getAppArgs[4]!
    let right := p.getAppArgs[5]!
    if let some a ← scalar? left then
      let some (b, i) ← chebyshevTerm? right | return none
      return some (← mkAppM ``HMul.hMul #[a, b], i)
    if let some b ← scalar? right then
      let some (a, i) ← chebyshevTerm? left | return none
      return some (← mkAppM ``HMul.hMul #[a, b], i)
  return none

/-- Close `(a * S i + b * S j).Splits` (or a difference) when `j = i - 1` or `i = j - 1`. -/
def chebyshevCombinationSplits : TacticM Unit := focus <| withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
  unless p.isAppOfArity ``HAdd.hAdd 6 || p.isAppOfArity ``HSub.hSub 6 do
    throwError "structural: not a sum of Chebyshev rows"
  let some (a, i) ← chebyshevTerm? p.getAppArgs[4]! | throwError "structural: no Chebyshev row"
  let some (b, j) ← chebyshevTerm? p.getAppArgs[5]! | throwError "structural: no Chebyshev row"
  let b ← if p.isAppOf ``HSub.hSub then mkAppM ``Neg.neg #[b] else pure b
  for ((a, i), (b, j)) in [((a, i), (b, j)), ((b, j), (a, i))] do
    let result ← rowAttempt do
      let a ← Term.exprToSyntax a
      let b ← Term.exprToSyntax b
      let i ← Term.exprToSyntax i
      let j ← Term.exprToSyntax j
      evalTactic (← `(tactic| (
        have hindex : Polynomial.Chebyshev.S ℝ $j = Polynomial.Chebyshev.S ℝ ($i - 1) := by
          first
            | rfl
            | (congr 1; lia)
        have hs := $(mkIdent `RealRooted.Chebyshev.splits_C_mul_S_add_C_mul_S_sub_one) $a $b $i
        rw [← hindex] at hs
        convert hs using 1
        simp only [map_neg, map_one, map_ofNat, mul_one, one_mul, neg_mul, mul_neg,
          sub_eq_add_neg]
        try ring)))
    if result matches .ok _ then return
  throwError "structural: the Chebyshev indices are not adjacent"

/-- A bound on the degree of `p` read off its syntax, if `p` is built from constants and `X` by
`+`, `-`, `*` and literal powers. -/
private partial def degreeBound? (p : Expr) : Option Nat := do
  match p.getAppFnArgs with
  | (``Polynomial.X, _) => return 1
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return max (← degreeBound? a) (← degreeBound? b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← degreeBound? a) + (← degreeBound? b)
  | (``Neg.neg, #[_, _, a]) => degreeBound? a
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      let k ← k.rawNatLit?.orElse fun _ =>
        if k.isAppOfArity ``OfNat.ofNat 3 then k.getAppArgs[1]!.rawNatLit? else none
      return (← degreeBound? a) * k
  | _ => if isConstPoly p then return 0 else none

/-- Close `p.Splits` for a polynomial of visible degree at most two by its discriminant. -/
def quadraticSplits : TacticM Unit := focus <| withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
  let some bound := degreeBound? p | throwError "structural: no visible degree bound"
  unless bound ≤ 2 do throwError "structural: the visible degree exceeds two"
  evalTactic (← `(tactic| (
    refine RealRooted.splits_of_natDegree_le_two_of_discrim_nonneg ?_ ?_
    · compute_degree!
    · simp only [discrim, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C,
        coeff_one, coeff_zero, coeff_neg, coeff_ofNat_mul, coeff_mul_ofNat, coeff_ofNat_zero,
        coeff_ofNat_succ, coeff_mul_C, coeff_X_mul, coeff_C_zero, coeff_C_succ]
      first
        | (norm_num; done)
        | (norm_num; first | positivity | nlinarith)
        | positivity
        | nlinarith)))

end Structural

end RealRooted.Tactic
