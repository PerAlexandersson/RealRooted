module

public import RealRooted.RootLocation.Basic
import RealRooted.ObreschkoffConverse.DegreeGap
import RealRooted.SameDegreeDerivative
import Mathlib.Tactic

/-!
# Root intervals under iterated differentiation

Rolle's theorem keeps every derivative in the same closed root interval,
provided differentiation does not pass the polynomial's degree. Constants
are included, and the conclusion retains nonvanishing.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Iterated differentiation preserves a closed root interval as long as the derivative is not
taken past the degree. -/
theorem IsRealRootedIn.iterate_derivative_Icc {p : ℝ[X]} {u v : ℝ}
    (hp : IsRealRootedIn (Icc u v) p) {r : ℕ} (hr : r ≤ p.natDegree) :
    IsRealRootedIn (Icc u v) ((derivative^[r]) p) := by
  induction r generalizing p with
  | zero => simpa using hp
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      have hq := ih hp (by lia)
      have hqdeg := natDegree_iterate_derivative_eq_sub hp.ne_zero (by lia : r ≤ p.natDegree)
      refine ⟨derivative_ne_zero.mpr (by lia), hq.splits.derivative, ?_⟩
      by_cases h2 : 2 ≤ (derivative^[r] p).natDegree
      · exact roots_derivative_mem_Icc_of_roots_mem_Icc hq.splits h2
          fun x hx => hq.mem_of_mem_roots hx
      · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
          ((natDegree_derivative_le _).trans (by lia)))]
        simp

end RealRooted
