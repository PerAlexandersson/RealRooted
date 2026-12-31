module

public import RealRooted.IntervalPreservers.RealInputs
import RealRooted.RootVieta.Newton

/-!
# The first two root moments

We import the Newton identities from RealRooted for the affine quadratic
construction in `t:sharp`, equation `e:separator`, rather than reproving
the standard identities. The roots retain their multiplicities.
-/

open Polynomial RealRooted.RootVieta

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The input product has exactly the specified multiset of roots (`e:bern`). -/
theorem input_roots {K : Type*} [Field K] (u : List K) :
    (input u).roots = (u : Multiset K) := by
  change (((u : Multiset K).map fun x => X - C x).prod).roots = _
  exact roots_multiset_prod_X_sub_C _

/-- The first input moment is minus the next coefficient (`e:separator`). -/
theorem input_first_moment (u : List ℝ) (hu : 1 ≤ u.length) :
    u.sum = -(input u).coeff (u.length - 1) := by
  have h := newtonSum_one_eq_neg_nextCoeff (input_monic u) (by simpa using hu)
  rw [newtonSum_eq_roots_powerSum (input_rooted Set.univ u (by simp)).splits,
    input_roots] at h
  simpa [Multiset.powerSum] using h

/-- The second input moment is a quadratic expression in two coefficients
(`e:separator`). -/
theorem input_second_moment (u : List ℝ) (hu : 2 ≤ u.length) :
    (u.map fun x => x ^ 2).sum = (input u).coeff (u.length - 1) ^ 2 -
      2 * (input u).coeff (u.length - 2) := by
  have h := newtonSum_two_eq_sq_sub_two_mul_nextCoeff (input_monic u) (by simpa using hu)
  rw [newtonSum_eq_roots_powerSum (input_rooted Set.univ u (by simp)).splits,
    input_roots] at h
  simpa [Multiset.powerSum] using h

/-- The squared-distance sum vanishes exactly for a repeated input root
(`t:sharp`). -/
theorem input_eq_power_of_sum_sq_zero (u : List ℝ) (t : ℝ)
    (h : (u.map fun x => (x - t) ^ 2).sum = 0) :
    input u = (X - C t) ^ u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.sum_cons] at h
    have hs : 0 ≤ (u.map fun x => (x - t) ^ 2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        positivity
    have h0 : (a - t) ^ 2 = 0 := by linarith [sq_nonneg (a - t)]
    rw [input_cons, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0), ih (by linarith),
      List.length_cons, pow_succ]
    ring

end

end

end RealRooted.IntervalPreservers
