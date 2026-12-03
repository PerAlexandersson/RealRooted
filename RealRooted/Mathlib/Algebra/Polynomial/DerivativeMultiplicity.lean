/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# Root multiplicities from the first nonzero derivative

The endpoint order arguments use the exact derivative characterization of root multiplicity.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [CharZero R]

/-- The derivative at the root multiplicity of a nonzero polynomial is nonzero. -/
theorem eval_iterate_derivative_rootMultiplicity_ne_zero {p : R[X]} (hp : p ≠ 0) (e : R) :
    ((derivative^[p.rootMultiplicity e]) p).eval e ≠ 0 := by
  intro h
  have hlt : p.rootMultiplicity e < p.rootMultiplicity e :=
    lt_rootMultiplicity_of_isRoot_iterate_derivative hp (fun k hk ↦ by
      rcases lt_or_eq_of_le hk with hk | rfl
      · exact isRoot_iterate_derivative_of_lt_rootMultiplicity hk
      · exact h)
  exact lt_irrefl _ hlt

/-- Vanishing below `m` and nonvanishing at `m` characterize exact root multiplicity. -/
theorem rootMultiplicity_eq_of_eval_iterate_derivative {p : R[X]} {e : R} {m : ℕ}
    (hz : ∀ k < m, ((derivative^[k]) p).eval e = 0)
    (hm : ((derivative^[m]) p).eval e ≠ 0) : p.rootMultiplicity e = m := by
  have hp : p ≠ 0 := by intro h; simp [h] at hm
  apply le_antisymm
  · by_contra h
    exact hm (isRoot_iterate_derivative_of_lt_rootMultiplicity (by lia))
  · by_contra h
    exact eval_iterate_derivative_rootMultiplicity_ne_zero hp e (hz _ (by lia))

/-- Subtracting the value at `e` gives a positive endpoint order bounded by the degree.
Its positive derivatives agree with those of the original polynomial. -/
theorem rootMultiplicity_sub_C_eval_data {g : R[X]} (hg : g.natDegree ≠ 0) (e : R) :
    let m := (g - C (g.eval e)).rootMultiplicity e
    0 < m ∧ m ≤ g.natDegree ∧
      (∀ k, 0 < k → k < m → ((derivative^[k]) g).eval e = 0) ∧
      ((derivative^[m]) g).eval e ≠ 0 := by
  let u := g - C (g.eval e)
  have hu : u ≠ 0 := by
    intro h
    apply hg
    simpa only [u, natDegree_sub_C, natDegree_zero] using congrArg natDegree h
  have hm : 0 < u.rootMultiplicity e := (rootMultiplicity_pos hu).mpr (by simp [u])
  have hd (k : ℕ) (hk : 0 < k) : (derivative^[k]) u = (derivative^[k]) g := by
    simp only [u, iterate_derivative_sub, iterate_derivative_C hk, sub_zero]
  have htop : ((derivative^[u.rootMultiplicity e]) g).eval e ≠ 0 := by
    rw [← hd _ hm]
    exact eval_iterate_derivative_rootMultiplicity_ne_zero hu e
  refine ⟨hm, ?_, ?_, htop⟩
  · by_contra h
    exact htop (by rw [iterate_derivative_eq_zero (by lia), eval_zero])
  · intro k hk hkm
    rw [← hd k hk]
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity hkm

end Polynomial
