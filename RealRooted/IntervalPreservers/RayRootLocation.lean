module

public import RealRooted.IntervalPreservers.RayCompactification
import Mathlib.Tactic.NormNum

/-!
# The two root-location directions of compactification

We retain the exact degree on the compact side, so a root at the
exceptional endpoint cannot create an unnoticed nonreal root.
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The nonpositive half-line maps into the compact unit interval
under `r ↦ r/(r-1)` (`eq:compactify`). -/
theorem rayFraction_nonpositive (r : ℝ) (hr : r ≤ 0) :
    r / (r - 1) ∈ Icc (0 : ℝ) 1 := by
  have hd : r - 1 < 0 := by linarith
  exact ⟨div_nonneg_of_nonpos hr hd.le, (div_le_iff_of_neg hd).mpr (by linarith)⟩

/-- The compact interval away from its exceptional endpoint maps into
the nonpositive half-line (`eq:compactify`). -/
theorem rayFraction_unit (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hr1 : r ≠ 1) :
    r / (r - 1) ≤ 0 := by
  have hd : r - 1 < 0 := sub_neg.mpr (lt_of_le_of_ne hr.2 hr1)
  exact div_nonpos_of_nonneg_of_nonpos hr.1 hd.le

/-- A real value of the complex fractional map identifies its inverse
point exactly (`eq:compactify`). -/
theorem rayFraction_real_inverse (z : ℂ) (hz : z ≠ 1) (r : ℝ)
    (hr : (r : ℂ) = z / (z - 1)) :
    r ≠ 1 ∧ ((r / (r - 1) : ℝ) : ℂ) = z := by
  have hi := rayFraction_involutive z hz
  have hc : (r : ℂ) ≠ 1 := by rw [hr]; exact hi.1
  refine ⟨by exact_mod_cast hc, ?_⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hr] using hi.2

/-- Exact-degree compact inputs become bounded-degree negative-ray
inputs; arbitrary nonzero complex scalars are allowed (`eq:compactify`). -/
theorem rayCompactification_unit_to_ray (N : ℕ) (p : ℂ[X]) (hp0 : p ≠ 0)
    (hpN : p.natDegree = N) (hp : Admissible (Icc (0 : ℝ) 1) p) :
    Admissible (Iic (0 : ℝ)) (rayCompactification N p) := by
  have htop : p.coeff N ≠ 0 := by rw [← hpN]; exact leadingCoeff_ne_zero.mpr hp0
  refine Or.inr fun z hz => ?_
  have hz1 : z ≠ 1 := by
    intro h
    have he := hz
    rw [IsRoot.def, h, rayCompactification_eval_one N p hpN.le] at he
    exact htop he
  have hr := (rayCompactification_root_iff N p hpN.le z hz1).mp hz
  obtain ⟨r, hr, he⟩ := hp.resolve_left hp0 _ hr
  obtain ⟨hr1, heq⟩ := rayFraction_real_inverse z hz1 r he
  exact ⟨r / (r - 1), rayFraction_unit r hr hr1, heq⟩

/-- Every nonzero negative-ray input of degree at most `N` becomes an
exact-degree-`N` compact input. Padding records the missing degree at
`1` (`eq:compactify`). -/
theorem rayCompactification_ray_to_unit (N : ℕ) (p : ℂ[X]) (hp0 : p ≠ 0)
    (hpN : p.natDegree ≤ N) (hp : Admissible (Iic (0 : ℝ)) p) :
    (rayCompactification N p).natDegree = N ∧
      Admissible (Icc (0 : ℝ) 1) (rayCompactification N p) := by
  have he1 : p.eval 1 ≠ 0 := by
    intro he
    obtain ⟨r, hr, heq⟩ := hp.resolve_left hp0 1 he
    have hr1 : r = 1 := by exact_mod_cast heq
    subst r
    norm_num at hr
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (rayCompactification_degree N p hpN)
    (by rwa [rayCompactification_coeff_top N p hpN]), Or.inr ?_⟩
  intro z hz
  by_cases hz1 : z = 1
  · subst z
    exact ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  · have hr := (rayCompactification_root_iff N p hpN z hz1).mp hz
    obtain ⟨r, hr, he⟩ := hp.resolve_left hp0 _ hr
    obtain ⟨_, heq⟩ := rayFraction_real_inverse z hz1 r he
    exact ⟨r / (r - 1), rayFraction_nonpositive r hr, heq⟩

end

end

end RealRooted.IntervalPreservers
