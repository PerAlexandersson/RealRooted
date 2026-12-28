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
  have hall : ∀ x ∈ u, x = t := by
    intro x hx
    have hle : (x - t) ^ 2 ≤ (u.map fun x => (x - t) ^ 2).sum := by
      apply List.single_le_sum (fun y hy => ?_) ((x - t) ^ 2)
        (List.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact sq_nonneg _
    rw [h] at hle
    nlinarith [sq_nonneg (x - t)]
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := hall a (by simp)
    have hu : ∀ x ∈ u, x = t := fun x hx => hall x (by simp [hx])
    have hz : (u.map fun x => (x - t) ^ 2).sum = 0 := by
      simp only [List.map_cons, List.sum_cons, ha, sub_self, zero_pow (by decide : 2 ≠ 0),
        zero_add] at h
      exact h
    rw [input_cons, ha, ih hz hu, List.length_cons, pow_succ]
    ring

end

end

end RealRooted.IntervalPreservers
