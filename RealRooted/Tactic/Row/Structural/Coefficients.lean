module

public import RealRooted.Tactic.Row.Structural.Engine
public meta import RealRooted.Tactic.Row.Structural.Engine

/-!
# Row tactics: coefficient formulas in the `structural` route

Leaves `(∑ k ∈ Finset.range N, monomial k (a k)).Splits` (or with `C (a k) * X ^ k`) whose
coefficient `a k` is a formula in binomial coefficients, factorials, Stirling numbers and powers.
Nonrecursive scalar definitions in `a k` are unfolded and matches on literals reduced.  Each rule
infers a model from the formula and then proves the identity of all coefficients:

* `literalRow`: a row with a literal number of terms is expanded;
* `indexCases`: a coefficient defined by cases on a variable of the goal splits the goal;
* `binomialModel`: `c * (X + 1) ^ n`, `c * narayanaPolynomial m n`, or a Hadamard product of
  two of them, the parameters read off the binomial coefficients;
* `stirlingModel`: a scaled Touchard, ordered Bell or rising-factorial row
  (`RealRooted.scaledCoefficientModel`);
* `stirlingConvolution`: a convolution with Stirling numbers is a Touchard or rising-factorial
  basis transform of a coefficient row, which preserves PF polynomials;
* `hadamardFactors`: a product of coefficient formulas (also a literal power) is a Hadamard
  product of PF rows (`RealRooted.IsPFPolynomial.hadamardProduct`), each proved again;
* `polarWeight`: a weight `D - k` is a polar derivative of the row without it;
* `zeroHead`, `columnShift`: a vanishing constant coefficient is factored out, or a row of
  coefficients `a (k + 1)` is extended by `a 0 = 0`; together at most eight times.

Sample values of the coefficients never enter a proof.  The theorems are resolved by name in the
caller's environment (`RealRooted.CoefficientRow.*` and the theory of the named families), so this
module does not import them: its quotations name them through `mkIdent`.

Ported from `ProofsOeis/Tactic/SplitsCoefficient*.lean`, `SplitsCoefficients.lean`,
`SplitsStirling.lean` and `SplitsPolar.lean` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

namespace Structural

/-! ### Reading a coefficient row -/

private def natLiteral? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[0]!.isConstOf ``Nat then
    e.getAppArgs[1]!.rawNatLit?
  else e.rawNatLit?

/-- Unfold a scalar definition outside the libraries at the head of `e`: a nonrecursive one, or
a recursive one at literal arguments at most `16`; reduce a match on literals. -/
private def unfoldScalar? (e : Expr) : MetaM (Option Expr) := do
  if let .reduced e' ← reduceMatcher? e then return some e'
  let .const name _ := e.getAppFn | return none
  let some (.defnInfo info) := (← getEnv).find? name | return none
  unless info.levelParams.isEmpty do return none
  if ← isLibraryConst name then return none
  let scalar ← forallTelescopeReducing info.type fun _ result => do
    let result ← whnf result
    return result.isConstOf ``Real || result.isConstOf ``Nat
  unless scalar do return none
  if ← isRecursiveFamily name then
    let literals := e.getAppArgs.filterMap natLiteral?
    if literals.isEmpty || literals.any (· > 16) then return none
    let some q ← unfoldDefinition? e | return none
    let q ← withReducible (whnf q)
    if (natLiteral? q).isSome || q.isAppOf ``HAdd.hAdd || q.isAppOf ``HMul.hMul then
      return some q
    return none
  unfoldDefinition? e

/-- Expand the scalar definitions in a coefficient formula, at most `fuel` deep. -/
private partial def expandScalars (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  let e ← Core.betaReduce e
  if fuel == 0 then return e
  if let some q ← unfoldScalar? e then return ← expandScalars q (fuel - 1)
  match e with
  | .app f a => return mkApp (← expandScalars f fuel) (← expandScalars a fuel)
  | .lam n t b bi => return .lam n t (← expandScalars b fuel) bi
  | .mdata _ b => expandScalars b fuel
  | _ => return e

/-- A coefficient row `∑ k ∈ Finset.range N, monomial k (f k)` in normal form. -/
structure CoefficientRow where
  /-- the row -/
  row : Expr
  /-- the number `N` of terms -/
  bound : Expr
  /-- the coefficient function `f` -/
  coeff : Expr

/-- The arithmetic normalization of the coefficients of a row. -/
private def normalizeCoefficients : TacticM Unit := do
  evalTactic (← `(tactic| (
    try beta_reduce
    try simp only [apply_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true]
    try push_cast
    try simp only [← Finset.sum_mul]
    try simp only [Nat.cast_one, one_mul, mul_one])))

/-- The row of the main goal `p.Splits`, after unfolding definitions at its head and scalar
definitions in its coefficients, and after normalizing them. -/
def coefficientRow : TacticM CoefficientRow := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
  let p ← exposeHead p (· == ``Finset.sum)
  unless p.isAppOf ``Finset.sum do throwError "structural: not a coefficient row"
  replaceMainGoal [← (← getMainGoal).change (mkApp target.appFn! p)]
  evalTactic (← `(tactic| try simp only [Polynomial.C_mul_X_pow_eq_monomial]))
  let read : TacticM CoefficientRow := withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some p := splitsPolynomial? target | throwError "structural: not a splitting goal"
    unless p.isAppOf ``Finset.sum do throwError "structural: not a coefficient row"
    let args := p.getAppArgs
    let range := args[args.size - 2]!
    unless range.isAppOf ``Finset.range do throwError "structural: not a range sum"
    let f ← withLocalDeclD `k (mkConst ``Nat) fun k => do
      let body ← Core.betaReduce (mkApp args.back! k)
      unless body.isAppOfArity ``DFunLike.coe 6 &&
          body.appFn!.appArg!.isAppOf ``Polynomial.monomial do
        throwError "structural: the summands are not monomials"
      unless ← isDefEq body.appFn!.appArg!.appArg! k do
        throwError "structural: the monomials are not indexed by the summation variable"
      mkLambdaFVars #[k] body.appArg!
    return { row := p, bound := range.appArg!, coeff := f }
  let r ← read
  let f ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (← expandScalars (← Core.betaReduce (mkApp r.coeff k)))
  let ns ← Term.exprToSyntax r.bound
  let fs ← Term.exprToSyntax f
  let normalized ← Term.elabTerm (← `((∑ k ∈ Finset.range $ns, monomial k ($fs k) : ℝ[X])))
    none
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  replaceMainGoal [← (← getMainGoal).change (mkApp target.appFn! normalized)]
  normalizeCoefficients
  read

/-- `n` for a bound `N = n + 1`. -/
private def predecessor (N : Expr) : MetaM Expr := do
  if N.isAppOfArity ``Nat.succ 1 then return N.appArg!
  if N.isAppOfArity ``HAdd.hAdd 6 then
    if (natLiteral? N.getAppArgs[5]!) == some 1 then return N.getAppArgs[4]!
  if let some (n + 1) := natLiteral? N then return mkNatLit n
  mkAppM ``HSub.hSub #[N, mkNatLit 1]

/-! ### Rules -/

/-- A row with a literal number of at most sixteen terms: expand it. -/
def literalRow (recurse : TacticM Unit) : TacticM Unit := withMainContext do
  let r ← coefficientRow
  let some n ← (evalNat r.bound).run | throwError "structural: no literal row length"
  if n > 16 then throwError "structural: the literal row is too long"
  evalTactic (← `(tactic| (
    try norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.monomial_zero_left,
      zero_add, Nat.reduceAdd, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero,
      pow_one, mul_one])))
  if (← getGoals).isEmpty then return
  recurse

/-- The free variables, other than `k`, that a match in `e` inspects. -/
private partial def matchedVariables (e : Expr) (k : FVarId) : MetaM (Array FVarId) := do
  let mut found := #[]
  if let .const name _ := e.getAppFn then
    if let some info ← getMatcherInfo? name then
      let args := e.getAppArgs
      for i in [info.numParams + 1 : info.numParams + 1 + info.numDiscrs] do
        let some d := args[i]? | continue
        if let .fvar fv := d.consumeMData then
          if fv != k then found := found.push fv
  match e with
  | .app f a => return found ++ (← matchedVariables f k) ++ (← matchedVariables a k)
  | .lam _ _ b _ => return found ++ (← matchedVariables b k)
  | .mdata _ b => return found ++ (← matchedVariables b k)
  | _ => return found

/-- The first free natural-number variable of the goal that a match in a coefficient formula
inspects. -/
private def matchedVariable? (f : Expr) : MetaM (Option FVarId) :=
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let body ← expandScalars (← Core.betaReduce (mkApp f k))
    return (← matchedVariables body k.fvarId!)[0]?

/-- A coefficient defined by cases on a variable `n` of the goal: split `n` into `0` and
`n + 1`. -/
def indexCases (recurse : Nat → TacticM Unit) (fuel : Nat) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "structural: case budget exhausted"
  let r ← coefficientRow
  let some fv ← matchedVariable? r.coeff | throwError "structural: no case distinction"
  let cases ← (← getMainGoal).cases fv
  for c in cases do
    setGoals [c.mvarId]
    recurse (fuel - 1)

/-- The tops `t` of the binomial coefficients `choose t k` in `e`, `k` not occurring in `t`. -/
private partial def chooseTops (e k : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  if e.isAppOfArity ``Nat.choose 2 then
    let top := e.getAppArgs[0]!
    if !(top.containsFVar k.fvarId!) && (← isDefEq e.getAppArgs[1]! k) then
      out := out.push top
  for a in e.getAppArgs do out := out ++ (← chooseTops a k)
  return out

/-- `top - n` as a natural number, syntactically when `top = n + m`. -/
private def offsetFrom (top n : Expr) : MetaM Expr := do
  if ← isDefEq top n then return mkNatLit 0
  if top.isAppOfArity ``HAdd.hAdd 6 then
    let a := top.getAppArgs[4]!
    let b := top.getAppArgs[5]!
    if ← isDefEq a n then return b
    if ← isDefEq b n then return a
  mkAppM ``HSub.hSub #[top, n]

/-- A candidate model: polynomial, degree bound proof, PF proof, binomial tops it covers. -/
private abbrev Model := Term × Term × Term × Array Expr

private def binomialAtoms (n : Expr) (tops : Array Expr) : TacticM (Array Model) := do
  let ns ← Term.exprToSyntax n
  let binomial ← `(((X + 1 : ℝ[X]) ^ $ns))
  let mut atoms := #[(binomial, ← `(show ($binomial).natDegree ≤ $ns by simp),
    ← `($(mkIdent `RealRooted.isPFPolynomial_X_add_one.pow):term $ns), #[n])]
  let mut seen : Array Expr := #[]
  for top in tops do
    let m ← offsetFrom top n
    if ← seen.anyM (isDefEq m ·) then continue
    seen := seen.push m
    let ms ← Term.exprToSyntax m
    atoms := atoms.push (← `($(mkIdent `RealRooted.narayanaPolynomial):term $ms $ns),
      ← `($(mkIdent `RealRooted.natDegree_narayanaPolynomial_le):term $ms $ns),
      ← `($(mkIdent `RealRooted.narayanaPolynomialRootLocation):term $ms $ns), #[n, top])
  return atoms

private def binomialProducts (atoms : Array Model) (start : Nat := 0) :
    TacticM (Array Model) := do
  let mut models := #[]
  for i in [:atoms.size] do
    for j in [i:atoms.size] do
      if i < start && j < start then continue
      let (a, da, pa, ka) := atoms[i]!
      let (b, _, pb, kb) := atoms[j]!
      models := models.push (← `($(mkIdent `RealRooted.hadamardProduct):term $a $b),
        ← `(($(mkIdent `RealRooted.natDegree_hadamardProduct_le_left):term $a $b).trans $da),
        ← `($(mkIdent `RealRooted.IsPFPolynomial.hadamardProduct):term $pa $pb), ka ++ kb)
  return models

/-- A scalar multiple of `(X + 1) ^ n`, of a generalized Narayana row, or of a Hadamard product
of two of them, the parameters read off the binomial coefficients of the formula. -/
def binomialModel : TacticM Unit := focus <| withMainContext do
  discard coefficientRow
  evalTactic (← `(tactic| (
    try simp only [pow_two, ← mul_assoc, $(mkIdent `RealRooted.cast_sub_mul_cast_choose):term,
      Nat.add_sub_cancel, Nat.succ_sub_one]
    try push_cast)))
  let r ← coefficientRow
  let n ← predecessor r.bound
  let tops ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    chooseTops (← Core.betaReduce (mkApp r.coeff k)) k
  if tops.isEmpty then throwError "structural: no binomial coefficient"
  let initial ← binomialAtoms n tops
  let mut atoms := initial
  let mut degrees := #[n]
  for top in tops do
    if ← degrees.anyM (isDefEq top ·) then continue
    degrees := degrees.push top
    atoms := atoms ++ (← binomialAtoms top tops)
  let models := initial ++ (← binomialProducts initial) ++
    atoms.extract initial.size atoms.size ++ (← binomialProducts atoms initial.size)
  let p ← Term.exprToSyntax r.row
  let ns ← Term.exprToSyntax n
  let c ← Term.exprToSyntax (← Core.betaReduce (mkApp r.coeff (mkNatLit 0)))
  let f ← Term.exprToSyntax r.coeff
  let mut errors : MessageData := m!""
  for (q, hd, hp, keys) in models do
    unless ← tops.allM (fun top => keys.anyM (isDefEq top ·)) do continue
    let result ← rowAttempt do
      evalTactic (← `(tactic| (
        have heq : $p = C ($c) * $q := by
          apply $(mkIdent `RealRooted.sum_range_monomial_eq_of_coeff):term $ns $f _
            ((natDegree_C_mul_le _ _).trans (($hd).trans (by lia)))
          intro k hk
          try beta_reduce
          try simp only [coeff_C_mul, $(mkIdent `RealRooted.coeff_hadamardProduct):term,
            $(mkIdent `RealRooted.coeff_narayanaPolynomial):term,
            $(mkIdent `RealRooted.coeff_X_add_one_pow_real):term,
            $(mkIdent `RealRooted.narayanaTransformCoeff):term, Nat.choose_zero_right,
            Nat.choose_self,
            Nat.cast_one, zero_add, add_zero, one_mul, mul_one, div_one, pow_zero]
          first
            | done
            | ring1
            | (try simp only [$(mkIdent `RealRooted.cast_choose_add_left_eq_ascPochhammer):term]
               norm_num [ascPochhammer_succ_right, ascPochhammer_zero]
               first | done | ring1 | (field_simp; first | done | ring1))
        rw [heq]
        exact ($(mkIdent `RealRooted.IsPFPolynomial.splits):term $hp).C_mul $c)))
    match result with
    | .ok _ => return
    | .error message => errors := m!"{errors}\n{message}"
  throwError "structural: no binomial or Narayana model matches the coefficients{errors}"

/-- The Stirling numbers `S(t, k)` or `s(t, k)` in `e`, `k` not occurring in `t`. -/
private partial def stirlingEntries (e k : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  if e.isAppOfArity ``Nat.stirlingFirst 2 || e.isAppOfArity ``Nat.stirlingSecond 2 then
    if (← isDefEq e.appArg! k) && !e.getAppArgs[0]!.containsFVar k.fvarId! then
      out := out.push e
  for a in e.getAppArgs do out := out ++ (← stirlingEntries a k)
  return out

/-- The real powers `x ^ (n - k)` and `x ^ k` in `e`, `x` not depending on `k`. -/
private partial def indexedPowers (e k n : Expr) : MetaM (Array Expr × Array Expr) := do
  let mut left := #[]
  let mut right := #[]
  if e.isAppOfArity ``HPow.hPow 6 then
    let args := e.getAppArgs
    if !args[4]!.containsFVar k.fvarId! && args[0]!.isConstOf ``Real then
      if ← isDefEq args[5]! k then right := right.push e
      else if ← isDefEq args[5]! (← mkAppM ``HSub.hSub #[n, k]) then left := left.push e
  for arg in e.getAppArgs do
    let (a, b) ← indexedPowers arg k n
    left := left ++ a
    right := right ++ b
  return (left, right)

private def replaceByOne (e : Expr) (items : Array Expr) : MetaM Expr :=
  Meta.transform e (pre := fun q => do
    if items.contains q then return .done (← mkNumeral (← inferType q) 1)
    return .continue q)

private def powerBaseProduct (powers : Array Expr) : MetaM Expr := do
  let mut result ← mkNumeral (mkConst ``Real) 1
  for p in powers do result ← mkAppM ``HMul.hMul #[result, p.getAppArgs[4]!]
  return result

/-- A scaled Touchard, ordered Bell (with `k!`) or rising-factorial row
(`RealRooted.scaledCoefficientModel`). -/
def stirlingModel : TacticM Unit := focus <| withMainContext do
  let r ← coefficientRow
  let bound ← predecessor r.bound
  let candidates ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    let coeff ← Core.betaReduce (mkApp r.coeff k)
    let mut candidates := #[]
    for entry in ← stirlingEntries coeff k do
      let n := entry.getAppArgs[0]!
      let firstKind := entry.isAppOf ``Nat.stirlingFirst
      let factorial ← mkAppM ``Nat.factorial #[k]
      let factorialCast := coeff.find? fun e =>
        e.isAppOfArity ``Nat.cast 3 && e.appArg! == factorial
      let bell := !firstKind && factorialCast.isSome
      let (left, right) ← indexedPowers coeff k n
      let removed := #[entry] ++ left ++ right ++ (if bell then #[factorial] else #[])
      let c ← replaceByOne coeff removed
      if c.containsFVar k.fvarId! then continue
      candidates := candidates.push
        (n, c, ← powerBaseProduct left, ← powerBaseProduct right, firstKind, bell)
    return candidates
  if candidates.isEmpty then throwError "structural: no Stirling coefficient"
  let p ← Term.exprToSyntax r.row
  let bs ← Term.exprToSyntax bound
  let f ← Term.exprToSyntax r.coeff
  let mut errors : MessageData := m!""
  for (n, c, a, b, firstKind, bell) in candidates do
    let n ← Term.exprToSyntax n
    let c ← Term.exprToSyntax c
    let a ← Term.exprToSyntax a
    let b ← Term.exprToSyntax b
    let (q, hd, hp) ← if firstKind then
        pure (← `($(mkIdent `RealRooted.risingFactorialPolynomial):term 1 $n),
          ← `($(mkIdent `RealRooted.natDegree_risingFactorialPolynomial_one):term $n),
          ← `(by
            unfold $(mkIdent `RealRooted.risingFactorialPolynomial):ident
            exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_add_C _))
      else if bell then
        pure (← `($(mkIdent `RealRooted.orderedBellPolynomial):term (R := ℝ) $n),
          ← `($(mkIdent `RealRooted.orderedBellPolynomial_natDegree):term (R := ℝ) $n),
          ← `($(mkIdent `RealRooted.orderedBellPolynomial_splits):term $n))
      else
        pure (← `($(mkIdent `RealRooted.touchard):term $n),
          ← `($(mkIdent `RealRooted.natDegree_touchard):term $n),
          ← `(($(mkIdent `RealRooted.isRealRooted_touchard):term $n).2))
    let result ← rowAttempt do
      evalTactic (← `(tactic| (
        have heq : $p = $(mkIdent `RealRooted.scaledCoefficientModel):term $q $c $a $b := by
          apply $(mkIdent `RealRooted.sum_range_monomial_eq_of_coeff):term $bs $f _
          · exact ($(mkIdent `RealRooted.natDegree_scaledCoefficientModel_le):term _ _ _ _).trans
              ((le_of_eq $hd).trans (by lia))
          · intro k _
            try beta_reduce
            simp only [$(mkIdent `RealRooted.coeff_scaledCoefficientModel):term, $hd:term,
              $(mkIdent `RealRooted.coeff_touchard_eq_stirlingSecond):term,
              $(mkIdent `RealRooted.coeff_risingFactorialPolynomial_one):term,
              $(mkIdent `RealRooted.coeff_orderedBellPolynomial):term, Nat.cast_one, one_mul,
              mul_one,
              one_pow,
              mul_pow]
            first | done | ring
        rw [heq]
        exact $(mkIdent `RealRooted.splits_scaledCoefficientModel):term $hp $c $a $b)))
    match result with
    | .ok _ => return
    | .error message => errors := m!"{errors}\n{message}"
  throwError "structural: no Stirling model matches the coefficients{errors}"

/-- Close `HasNonnegCoeffs` of a coefficient row whose coefficients are visibly nonnegative. -/
private def nonnegRow : TacticM Unit := do
  evalTactic (← `(tactic| (
    refine $(mkIdent `RealRooted.hasNonnegCoeffs_sum_range_monomial):term _ _ fun k => ?_
    try beta_reduce
    positivity)))

/-- Close `IsPFPolynomial q` for a coefficient row `q` by its coefficients and `recurse`. -/
private def pfRow (recurse : TacticM Unit) : TacticM Unit := do
  evalTactic (← `(tactic| (try beta_reduce; try simp only [one_mul, mul_one])))
  evalTactic (← `(tactic|
    refine $(mkIdent `RealRooted.IsPFPolynomial.of_realRooted_nonneg):term ?_ ?_))
  let [hnn, hs] ← getGoals | throwError "structural: unexpected PF obligations"
  setGoals [hnn]
  nonnegRow
  setGoals [hs]
  recurse

/-- The source row of a Stirling convolution, the kind of the kernel, and whether the inner sum
runs over `Finset.Icc k n`. -/
private def convolutionSource (f n : Expr) : MetaM (Expr × Bool × Bool) :=
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let coeff ← Core.betaReduce (mkApp f k)
    unless coeff.isAppOf ``Finset.sum do throwError "structural: no convolution"
    let args := coeff.getAppArgs
    let range := args[args.size - 2]!
    let triangular := range.isAppOf ``Finset.Icc
    if triangular then
      let rargs := range.getAppArgs
      unless (← isDefEq rargs[rargs.size - 2]! k) && (← isDefEq rargs.back! n) do
        throwError "structural: unexpected triangular convolution range"
    else
      unless range.isAppOf ``Finset.range && (← isDefEq (← predecessor range.appArg!) n) do
        throwError "structural: unexpected convolution range"
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      let term ← Core.betaReduce (mkApp args.back! j)
      let entries ← stirlingEntries term k
      let some entry ← entries.findM? (fun entry => isDefEq entry.getAppArgs[0]! j)
        | throwError "structural: no Stirling kernel"
      let a ← replaceByOne term #[entry]
      if a.containsFVar k.fvarId! then throwError "structural: the source depends on the column"
      return (← mkLambdaFVars #[j] a, entry.isAppOf ``Nat.stirlingFirst, triangular)

/-- A convolution `∑ j, a j * S(j, k)` (or with `s(j, k)`) is the Touchard (or rising-factorial)
basis transform of the row of `a`, which preserves PF rows; the source row is proved by
`recurse`. -/
def stirlingConvolution (recurse : TacticM Unit) : TacticM Unit := focus <| withMainContext do
  evalTactic (← `(tactic| try simp only [← mul_assoc]))
  let r ← coefficientRow
  let n ← predecessor r.bound
  let (a, firstKind, triangular) ← convolutionSource r.coeff n
  let p ← Term.exprToSyntax r.row
  let n ← Term.exprToSyntax n
  let a ← Term.exprToSyntax a
  let f ← Term.exprToSyntax r.coeff
  let B ← if firstKind then `($(mkIdent `RealRooted.risingFactorialPolynomial):term 1)
    else `($(mkIdent `RealRooted.touchard):term)
  let degree ← if firstKind then
      `(fun j => ($(mkIdent `RealRooted.natDegree_risingFactorialPolynomial_one):term j).le)
    else `(fun j => ($(mkIdent `RealRooted.natDegree_touchard):term j).le)
  let source ← `(∑ j ∈ Finset.range ($n + 1), monomial j ($a j))
  let coeffSum ← if triangular then
      `(∑ k ∈ Finset.range ($n + 1), monomial k (∑ j ∈ Finset.Icc k $n, $a j * ($B j).coeff k))
    else `(∑ k ∈ Finset.range ($n + 1), monomial k
        (∑ j ∈ Finset.range ($n + 1), $a j * ($B j).coeff k))
  let identity ← if triangular then
      `($(mkIdent `RealRooted.sum_range_monomial_basisTransform_Icc):term $B $a $n $degree)
    else `($(mkIdent `RealRooted.sum_range_monomial_basisTransform):term $B $a $n
        (fun j hj => ($degree j).trans hj))
  evalTactic (← `(tactic| (
    have heq : $p = Polynomial.basisTransform $B $source := by
      trans $coeffSum
      · apply Finset.sum_congr rfl
        intro k _
        apply congrArg (monomial k)
        change $f k = _
        try beta_reduce
        try simp only [$(mkIdent `RealRooted.coeff_touchard_eq_stirlingSecond):term,
          $(mkIdent `RealRooted.coeff_risingFactorialPolynomial_one):term]
        first
          | done
          | (apply Finset.sum_congr rfl
             intro j _
             ring)
      · exact $identity
    rw [heq]
    refine $(mkIdent `RealRooted.IsPFPolynomial.splits):term ?_)))
  if firstKind then
    evalTactic (← `(tactic|
      refine $(mkIdent `RealRooted.generalizedRisingFactorialPreservesPF):term (by norm_num) ?_))
  else evalTactic (← `(tactic| refine $(mkIdent `RealRooted.touchardTransformPreservesPF):term ?_))
  pfRow recurse
  unless (← getGoals).isEmpty do throwError "structural: unproved convolution source"

/-- The factors of a real product, a literal power `x ^ m` counting `m` times. -/
private partial def realFactors (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HMul.hMul 6 && e.getAppArgs[0]!.isConstOf ``Real then
    realFactors e.getAppArgs[4]! ++ realFactors e.getAppArgs[5]!
  else if e.isAppOfArity ``HPow.hPow 6 && e.getAppArgs[0]!.isConstOf ``Real then
    match natLiteral? e.getAppArgs[5]! with
    | some m => if 2 ≤ m && m ≤ 8 then
        (List.replicate m e.getAppArgs[4]!).toArray.flatMap realFactors
      else #[e]
    | none => #[e]
  else #[e]

private def realProduct (factors : Array Expr) : MetaM Expr := do
  let mut result ← mkNumeral (mkConst ``Real) 1
  for factor in factors do result ← mkAppM ``HMul.hMul #[result, factor]
  return result

/-- A product of coefficient formulas: the Hadamard product of the PF rows of one factor and of
the others, each proved by `recurse`. -/
def hadamardFactors (recurse : TacticM Unit) : TacticM Unit := focus <| withMainContext do
  let r ← coefficientRow
  let (scalar, candidates) ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    let coeff ← Core.betaReduce (mkApp r.coeff k)
    let factors := realFactors coeff
    let dependent := factors.filter (·.containsFVar k.fvarId!)
    unless dependent.size ≥ 2 do throwError "structural: not a product of coefficient formulas"
    let scalar ← realProduct (factors.filter (! ·.containsFVar k.fvarId!))
    let mut candidates := #[]
    let mut seen : Array Expr := #[]
    for i in [:dependent.size] do
      if seen.contains dependent[i]! then continue
      seen := seen.push dependent[i]!
      let a ← mkLambdaFVars #[k] dependent[i]!
      let b ← mkLambdaFVars #[k] (← realProduct (dependent.toList.eraseIdx i).toArray)
      candidates := candidates.push (a, b)
    return (scalar, candidates)
  let p ← Term.exprToSyntax r.row
  let N ← Term.exprToSyntax r.bound
  let f ← Term.exprToSyntax r.coeff
  let c ← Term.exprToSyntax scalar
  let mut errors : MessageData := m!""
  for (a, b) in candidates do
    let a ← Term.exprToSyntax a
    let b ← Term.exprToSyntax b
    let result ← rowAttempt do
      evalTactic (← `(tactic| (
        have heq : $p = C ($c) * $(mkIdent `RealRooted.hadamardProduct):term
            (∑ k ∈ Finset.range $N, monomial k ($a k))
            (∑ k ∈ Finset.range $N, monomial k ($b k)) := by
          rw [← $(mkIdent `RealRooted.sum_range_monomial_mul_eq_hadamardProduct):term,
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          change monomial k ($f k) = C ($c) * monomial k ($a k * $b k)
          rw [Polynomial.C_mul_monomial]
          congr 1
          try beta_reduce
          first | done | ring
        rw [heq]
        refine Polynomial.Splits.C_mul ?_ _
        refine $(mkIdent `RealRooted.IsPFPolynomial.splits):term ?_
        refine $(mkIdent `RealRooted.IsPFPolynomial.hadamardProduct):term ?_ ?_)))
      for goal in ← getGoals do
        setGoals [goal]
        pfRow recurse
      unless (← getGoals).isEmpty do throwError "structural: unproved Hadamard factor"
    match result with
    | .ok _ => return
    | .error message => errors := m!"{errors}\n{message}"
  throwError "structural: no Hadamard factorization was proved{errors}"

/-- The weights `((d - k : ℕ) : ℝ)` in `e`, with `d` not depending on `k`. -/
private partial def polarWeights (e k : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  if e.isAppOfArity ``Nat.cast 3 then
    let q := e.appArg!
    if q.isAppOfArity ``HSub.hSub 6 && q.getAppArgs[0]!.isConstOf ``Nat then
      let d := q.getAppArgs[4]!
      if !(d.containsFVar k.fvarId!) && (← isDefEq q.getAppArgs[5]! k) then
        out := out.push (e, d)
  for arg in e.getAppArgs do out := out ++ (← polarWeights arg k)
  return out

/-- A descending weight `D - k`: the row is the polar derivative `polarTheta D` of the row
without it, proved by `recurse`. -/
def polarWeight (recurse : TacticM Unit) : TacticM Unit := focus <| withMainContext do
  discard coefficientRow
  evalTactic (← `(tactic| (
    try simp only [Nat.add_sub_cancel, Nat.succ_sub_one,
      $(mkIdent `RealRooted.cast_choose_succ_right_eq_div):term]
    try push_cast)))
  let r ← coefficientRow
  let candidates ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    let coeff ← Core.betaReduce (mkApp r.coeff k)
    (← polarWeights coeff k).mapM fun (weight, d) => do
      let one ← mkNumeral (mkConst ``Real) 1
      let a := coeff.replace fun e => if e == weight then some one else none
      return (d, ← mkLambdaFVars #[k] a)
  if candidates.isEmpty then throwError "structural: no descending weight"
  let p ← Term.exprToSyntax r.row
  let N ← Term.exprToSyntax r.bound
  let f ← Term.exprToSyntax r.coeff
  let mut errors : MessageData := m!""
  for (d, a) in candidates do
    let d ← Term.exprToSyntax d
    let a ← Term.exprToSyntax a
    let result ← rowAttempt do
      evalTactic (← `(tactic| (
        have heq : $p = ∑ k ∈ Finset.range $N, monomial k ((($d - k : ℕ) : ℝ) * $a k) := by
          apply Finset.sum_congr rfl
          intro k _
          apply congrArg (monomial k)
          change $f k = _
          try beta_reduce
          first | done | ring
        rw [heq]
        refine $(mkIdent `RealRooted.splits_sum_range_monomial_polar):term $a $N $d (by lia) ?_)))
      recurse
      unless (← getGoals).isEmpty do throwError "structural: unproved polar source"
    match result with
    | .ok _ => return
    | .error message => errors := m!"{errors}\n{message}"
  throwError "structural: no polar certificate{errors}"

/-- Prove that a coefficient vanishes: by computation, by cases on a Stirling number's top
index, or by `split_ifs`. -/
private partial def coefficientZero (fuel : Nat) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "structural: zero-coefficient budget exhausted"
  evalTactic (← `(tactic| (
    first | beta_reduce | skip
    first | push_cast | skip
    first
      | simp only [Nat.stirlingFirst_zero, Nat.stirlingSecond_zero, Nat.stirlingFirst_succ_zero,
          Nat.stirlingSecond_succ_zero, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, one_mul,
          mul_one, zero_add, add_zero, pow_zero, Nat.choose_zero_succ, zero_div]
      | skip)))
  if (← getGoals).isEmpty then return
  if ← rowSucceeds (evalTactic (← `(tactic| first | assumption | rfl | lia | (norm_num; done))))
  then return
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let (``Eq, #[_, _, _]) := target.getAppFnArgs | throwError "structural: not a zero coefficient"
  let entry := target.find? fun e =>
    (e.isAppOfArity ``Nat.stirlingFirst 2 || e.isAppOfArity ``Nat.stirlingSecond 2) &&
      e.getAppArgs[0]!.isFVar
  if let some entry := entry then
    let cases ← (← getMainGoal).cases entry.getAppArgs[0]!.fvarId!
    setGoals (cases.toList.map (·.mvarId))
  else
    evalTactic (← `(tactic| split_ifs))
  for goal in ← getGoals do
    setGoals [goal]
    coefficientZero (fuel - 1)
    unless (← getGoals).isEmpty do throwError "structural: unproved zero coefficient"

/-- The option counting the remaining zero-head and column-shift steps. -/
private def shiftDepthOption : Name := `rr.row.structural.shiftDepth

private def withShiftStep (tac : TacticM Unit → TacticM Unit) (recurse : TacticM Unit) :
    TacticM Unit := do
  let depth := (← getOptions).get shiftDepthOption (8 : Nat)
  if depth == 0 then throwError "structural: column-shift budget exhausted"
  tac (withOptions (fun o => o.set shiftDepthOption (depth - 1)) recurse)

/-- A coefficient `f k = a (k + 1)` of a uniformly shifted column: extend the row by `a 0 = 0`
and prove the extended row by `recurse`. -/
def columnShift (recurse : TacticM Unit) : TacticM Unit := withShiftStep (recurse := recurse)
    fun recurse => focus <| withMainContext do
  let r ← coefficientRow
  let a ← withLocalDeclD `k (mkConst ``Nat) fun k =>
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      let coeff ← Core.betaReduce (mkApp r.coeff k)
      let shift ← mkAppM ``HAdd.hAdd #[k, mkNatLit 1]
      let source ← Meta.transform coeff (pre := fun q => do
        if (q.isAppOf ``Nat.succ || q.isAppOfArity ``HAdd.hAdd 6 || q.isAppOf ``Nat.add) &&
            (← isDefEq q shift) then return .done j
        return .continue q)
      if source.containsFVar k.fvarId! then
        throwError "structural: the coefficients are not a uniform column shift"
      unless source.containsFVar j.fvarId! do throwError "structural: no shifted column"
      mkLambdaFVars #[j] source
  let p ← Term.exprToSyntax r.row
  let N ← Term.exprToSyntax r.bound
  let f ← Term.exprToSyntax r.coeff
  let a ← Term.exprToSyntax a
  evalTactic (← `(tactic| (
    have heq : $p = ∑ k ∈ Finset.range $N, monomial k ($a (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      apply congrArg (monomial k)
      change $f k = _
      rfl
    rw [heq]
    refine $(mkIdent `RealRooted.splits_sum_range_monomial_succ):term $a $N ?_ ?_)))
  let [hzero, hsource] ← getGoals | throwError "structural: unexpected column-shift obligations"
  setGoals [hzero]
  coefficientZero 12
  setGoals [hsource]
  recurse
  unless (← getGoals).isEmpty do throwError "structural: unproved extended row"

/-- A vanishing constant coefficient: factor out `X` and prove the row of `f (k + 1)` by
`recurse`. -/
def zeroHead (recurse : TacticM Unit) : TacticM Unit := withShiftStep (recurse := recurse)
    fun recurse => focus <| withMainContext do
  let r ← coefficientRow
  let n ← predecessor r.bound
  let ns ← Term.exprToSyntax n
  let ps ← Term.exprToSyntax r.row
  let fs ← Term.exprToSyntax r.coeff
  evalTactic (← `(tactic| (
    have heq : $ps = ∑ k ∈ Finset.range ($ns + 1), monomial k ($fs k) := by
      apply congrArg (fun M => ∑ k ∈ Finset.range M, monomial k ($fs k))
      lia
    rw [heq]
    refine $(mkIdent `RealRooted.splits_sum_range_monomial_of_apply_zero):term $fs $ns ?_ ?_)))
  let [hzero, hsource] ← getGoals | throwError "structural: unexpected zero-head obligations"
  setGoals [hzero]
  coefficientZero 12
  setGoals [hsource]
  evalTactic (← `(tactic| (try beta_reduce; try dsimp only)))
  recurse
  unless (← getGoals).isEmpty do throwError "structural: unproved shifted row"

/-- The coefficient rules, in the order of the attempts; each receives the engine and the fuel. -/
def coefficientRules (recurse : Nat → TacticM Unit) (fuel : Nat) : List (TacticM Unit) :=
  [literalRow (recurse fuel), indexCases recurse fuel, binomialModel, stirlingModel,
    stirlingConvolution (recurse fuel), hadamardFactors (recurse fuel), polarWeight (recurse fuel),
    zeroHead (recurse fuel), columnShift (recurse fuel)]

end Structural

end RealRooted.Tactic
