module

import RealRooted.MaWang.Weak.Endpoint
import RealRooted.Linear
public import RealRooted.Basic.ProperPosition

/-!
# Quadratic-seed derivative recurrences

Strict interlacing of the first two rows `1 + X`, `1 + u X + X ^ 2` of a recurrence with a
quadratic seed.  The later rows are covered by the first-order derivative recurrence theorems
applied to the shifted sequence `fun m => P (m + 2)`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

lemma strictInterl_one_add_X_quadratic_of_two_le (u : ℝ) (hu : 2 ≤ u) :
    StrictInterl (1 + X : ℝ[X]) (1 + X * C u + X ^ 2) := by
  have hF : (1 + X) * (1 + X) + (C (u - 2) * X) * (1 : ℝ[X]) = 1 + X * C u + X ^ 2 := by
    simp only [C_sub, C_ofNat]
    ring
  have h1 : (1 + X : ℝ[X]).natDegree = 1 := by compute_degree!
  have h2 : (1 + X * C u + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hlc : (1 + X * C u + X ^ 2 : ℝ[X]).leadingCoeff = 1 := by
    rw [leadingCoeff, h2]
    simp [coeff_X_pow, coeff_one]
  rw [← hF]
  refine strictInterl_of_interlaces_evalCoeff_nonpos (interlaces_one_linear (by lia))
    (by simp [HasPosLeadingCoeff]) (by rw [HasPosLeadingCoeff, hF, hlc]; exact one_pos)
    (by rw [hF]; lia) (by rw [hF]; lia) fun r hr => ?_
  have : r = -1 := by
    simp only [IsRoot, eval_add, eval_one, eval_X] at hr
    linarith
  simp [this]
  linarith

end RealRooted
