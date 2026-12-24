module

public import RealRooted.SimpleRoots
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients

/-!
# Ma's two-operator interlacing problem: definitions

For `a b : ℝ` let `L_{a,b} h = (X² - 1) h' + (a (X + 1) + b (X - 1)) h`
(Shi-Mei Ma, arXiv:2611.37621, Theorem B; RealRooted issue #2972).

An *admissible pair* `F ≺ G` has positive leading coefficients, consecutive degrees,
strict interlacing with simple and disjoint roots, and all roots of `G` in `(-1, 1)`.
Theorem B says that `L_{α,β} F ≺ L_{a,b} G` for every admissible pair if and only if
`0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.MaTwoOperator

/-- Ma's operator `L_{a,b} h = (X² - 1) h' + (a (X + 1) + b (X - 1)) h`. -/
def op (a b : ℝ) (h : ℝ[X]) : ℝ[X] :=
  (X ^ 2 - 1) * derivative h + (C a * (X + 1) + C b * (X - 1)) * h

/-- The input pairs of Theorem B: `F ≺ G` strictly, with positive leading coefficients,
consecutive degrees, simple roots of `G` that are not roots of `F`, and all roots of `G`
in the open interval `(-1, 1)`. -/
structure Admissible (F G : ℝ[X]) : Prop where
  posF : HasPosLeadingCoeff F
  posG : HasPosLeadingCoeff G
  natDegree_eq : G.natDegree = F.natDegree + 1
  strictInterl : StrictInterl F G
  nodup : G.roots.Nodup
  disjoint : ∀ x, G.IsRoot x → ¬F.IsRoot x
  interior : ∀ x ∈ G.roots, -1 < x ∧ x < 1

/-- The parameter range of Theorem B: `0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1`. -/
def ParamOK (α β a b : ℝ) : Prop := a ≤ α ∧ α ≤ a + 1 ∧ b ≤ β ∧ β ≤ b + 1

end RealRooted.MaTwoOperator
