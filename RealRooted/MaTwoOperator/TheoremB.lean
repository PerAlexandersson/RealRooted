module

public import RealRooted.MaTwoOperator.Defs
import RealRooted.MaTwoOperator.Necessity
import RealRooted.MaTwoOperator.Sufficiency

/-!
# Ma's Theorem B: sharp two-operator interlacing on `(-1, 1)`

For positive `α β a b`, the operators `L_{α,β}` and `L_{a,b}` send every admissible pair
`F ≪ G` (positive leading coefficients, consecutive degrees, simple disjoint roots, roots of
`G` in `(-1, 1)`) to a strictly interlacing pair `L_{α,β} F ≪ L_{a,b} G` if and only if
`0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1` (Shi-Mei Ma, arXiv:2611.37621, Theorem B; RealRooted
issue #2972). In that range the output pair is again admissible (`admissible_op_op`);
outside it a quadratic-cubic pair fails (`exists_admissible_not_strictInterl`).
-/

public section

open Polynomial

namespace RealRooted.MaTwoOperator

/-- **Ma's Theorem B.** For positive `α β a b`, `L_{α,β} F ≪ L_{a,b} G` holds for every
admissible pair `F ≪ G` if and only if `0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1`. -/
theorem strictInterl_op_op_iff {α β a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : 0 < β) :
    (∀ F G : ℝ[X], Admissible F G → StrictInterl (op α β F) (op a b G)) ↔
      ParamOK α β a b := by
  refine ⟨fun h ↦ ?_, fun hp F G hFG ↦ strictInterl_op_op ha hb hp hFG⟩
  by_contra hbad
  obtain ⟨F, G, hFG, hnot⟩ := exists_admissible_not_strictInterl ha hb hα hβ hbad
  exact hnot (h F G hFG)

end RealRooted.MaTwoOperator
