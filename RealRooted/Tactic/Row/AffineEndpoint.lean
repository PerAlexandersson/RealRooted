module

public import RealRooted.MaWang.EndpointMultiplicity
public import RealRooted.MaWang.EndpointSeed
public import RealRooted.Tactic.Row.Registry
public meta import RealRooted.Tactic.Row.Registry
import RealRooted.Tactic.Row.Certificate
public meta import RealRooted.Tactic.Row.Certificate
public import RealRooted.Tactic.InterlacesExplicit

/-!
# Row tactics: endpoint recurrences with an affine multiplicity schedule

Rows with `P (n + 1) = ρ n * ((a X + b n) P n + X (X + c) P n')`, where `0 < c`, `0 < ρ n` and
`b n = c (a + n / L - r / L)` for natural numbers `L` and `r` with `0 < L` and `r / L < a`, keep
their roots in `[-c, 0)` if the roots of the first row lie in `(-c, 0)`
(`RealRooted.MaWang.affineEndpointSequence`).  The route reads `c`, `a`, `L` and `r` from the
recurrence at the first two indices, checks the operator, and proves the root window of a first
row of degree at most two.

Ported from `RowAffineEndpoint` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public meta section

open Lean Elab Tactic Meta Polynomial

namespace RealRooted.Tactic

/-- Whether `seed` has degree at most two, positive leading coefficient and only real roots, all in
the open interval `(-c, 0)`. -/
def endpointSeedPlausible (c : Rat) (seed : QPoly) : Bool :=
  seed.natDegree ≤ 2 && 0 < seed.lead && seed.realRooted && seed.eval (-c) != 0 &&
    seed.rootsGe (-c) && seed.coeff 0 != 0 && seed.rootsLe 0

/-- A polynomial of degree at most two in the form of the lemmas of `RealRooted.MaWang` on
endpoint seeds. -/
def endpointSeedTerm (seed : QPoly) : TacticM Term := do
  let (d, b, a) := (← ratTerm (seed.coeff 0), ← ratTerm (seed.coeff 1), ← ratTerm (seed.coeff 2))
  match seed.natDegree with
  | 0 => `((C ($d) : ℝ[X]))
  | 1 => `((C ($d) + C ($b) * X : ℝ[X]))
  | _ => `((C ($d) + C ($b) * X + C ($a) * X ^ 2 : ℝ[X]))

/-- Prove the hypotheses of the endpoint theorems on the seed: the sign of its leading coefficient,
its splitting, and the position of its roots. -/
def proveEndpointSeed (seed : QPoly) (leading splits roots : MVarId) : TacticM Unit := do
  let explicit ← endpointSeedTerm seed
  setGoals [leading]
  evalTactic (← `(tactic| (
    have hdegree : ($explicit).natDegree = $(rowNumLit seed.natDegree) := by compute_degree!
    rw [HasPosLeadingCoeff, leadingCoeff, hdegree]
    norm_num [coeff_X, coeff_C])))
  unless (← getGoals).isEmpty do throwError "unproved leading coefficient of the first row"
  setGoals [splits]
  evalTactic (← `(tactic| rr_splits_explicit))
  setGoals [roots]
  evalTactic (← match seed.natDegree with
    | 0 => `(tactic| simp)
    | 1 => `(tactic| exact RealRooted.MaWang.roots_linear_mem_Ioo
        (by norm_num) (by norm_num) (by norm_num))
    | _ => `(tactic| exact RealRooted.MaWang.roots_quadratic_mem_Ioo
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  unless (← getGoals).isEmpty do throwError "unproved root window of the first row"

namespace AffineEndpointRoute

/-- The endpoint, the linear coefficient, the schedule and the first row. -/
private structure Candidate where
  c : Rat
  a : Rat
  L : Nat
  r : Nat
  seed : QPoly

/-- Read the parameters and reject recurrences with another operator. -/
private def infer (s : RowSource) : MetaM Candidate := do
  unless s.recurrence.offset == 1 do throwError "expected a recurrence of order one"
  let slopes ← s.multipliers 0 1
  let values ← s.multipliers 0 0
  unless slopes.all (0 < ·.coeff 2) do throwError "expected a positive quadratic multiplier"
  let scale (n : Nat) : Rat := slopes[n]!.coeff 2
  let c := slopes[0]!.coeff 1 / scale 0
  let a := values[0]!.coeff 1 / scale 0
  let b (n : Nat) : Rat := values[n]!.coeff 0 / scale n
  unless 0 < c && b 0 < b 1 do throwError "expected a positive endpoint and an increasing schedule"
  let L := c / (b 1 - b 0)
  let r := L * (a - b 0 / c)
  unless L.den == 1 && r.den == 1 && 0 ≤ r && r < L * a do
    throwError "the multiplicity schedule is not integral"
  unless ← s.hasOperator fun n =>
      [(0, 1, QPoly.smul (slopes[n]!.coeff 2) (QPoly.norm #[0, c, 1])),
        (0, 0, QPoly.smul (slopes[n]!.coeff 2) (QPoly.norm #[c * (a + n / L - r / L), a]))] do
    throwError "the recurrence does not have an affine endpoint schedule"
  let seed := (← s.rows 0)[0]!
  unless endpointSeedPlausible c seed do
    throwError "expected a first row of degree at most two with roots between the endpoints"
  return { c, a, L := L.num.toNat, r := r.num.toNat, seed }

/-- Prove `(P t).Splits` for an affine endpoint recurrence. -/
def prove : TacticM Unit := focus do
  discard introIfForall
  withMainContext do
    let s ← rowSource
    let d ← infer s
    let seed := d.seed
    let explicit ← endpointSeedTerm seed
    let zero := mkIdent (← mkFreshUserName `seed)
    evalTactic (← `(tactic| have $zero:ident : $s.source 0 = $explicit := ?_))
    let [main, seedGoal] ← getGoals | throwError "unexpected side goals"
    s.proveSeed seedGoal
    setGoals [main]
    withMainContext do
    evalTactic (← `(tactic|
      refine (RealRooted.MaWang.affineEndpointSequence (P := $s.source) (c := $(← ratTerm d.c))
        (a := $(← ratTerm d.a)) (rho := $(← s.coefficientFunction 0 1 2)) $(rowNumLit d.L)
        $(rowNumLit d.r) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ $s.index).2.1))
    let [recurrence, scale, leading, splits, roots] ← getGoals | throwError "unexpected side goals"
    s.proveRecurrence recurrence #[``MaWang.endpointStep]
    proveRowSign scale
    let mut seedGoals := #[]
    for goal in [leading, splits, roots] do
      setGoals [goal]
      evalTactic (← `(tactic| rw [$zero:ident]))
      seedGoals := seedGoals ++ (← getGoals).toArray
    let #[leading, splits, roots] := seedGoals | throwError "unexpected side goals"
    proveEndpointSeed seed leading splits roots

end AffineEndpointRoute

/-- The `affineEndpoint` row route, registered for `rr_row_splits` (`runRowRoute`). -/
@[rr_row_route_impl affineEndpoint]
def affineEndpointRoute : RowRouteImpl := fun goal => do
  unless goal == .splits do throwError "rr_row (affineEndpoint): only splitting goals"
  AffineEndpointRoute.prove

end RealRooted.Tactic
