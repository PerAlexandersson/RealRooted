module

public import RealRooted.IntervalPreservers.RayTheorem

/-!
# Real-linear half-line preservers

We retain the explicit zero alternative required by `MapsRealRootedIn`
(`thm:ray`, Alexandersson–Brändén–Shapiro Problem 1.1).

## Main results

* `mapsRealRootedIn_ray_iff_tests_proper`: for a proper target `J ≠ Set.univ`, a
  real-linear map preserves rootedness from `(-∞, 0]` into `J` (or gives zero) through
  degree `N` if and only if this holds for `X ^ k * (X + t) ^ m` with `k + m ≤ N`, `t ≥ 0`.
* `complex_ray_through_iff_exact_closed` (in `RayPadding`): for closed `J`, the exact
  degree-`N` input class already controls all degrees through `N`.

## Source

The labels `thm:interval` and `thm:ray` refer to the manuscript
`docs/IntervalPreservers/IntervalAndHalfLinePreservers.tex` in the
AlexanderssonFormalizations repository, where these files were first proved.
Problem 1.1 is from Alexandersson, Brändén and Shapiro, Rev. Mat. Iberoam.,
<https://doi.org/10.4171/RMI/1563>.
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The degree of each real ray test (`thm:ray`). -/
theorem real_rayTest_degree (k m : ℕ) (t : ℝ) :
    (X ^ k * (X + C t) ^ m).natDegree = k + m := by
  rw [(monic_X.pow k).natDegree_mul ((monic_X_add_C t).pow m)]
  simp

/-- The real-linear half-line theorem for every proper real target,
with killed outputs allowed explicitly (`thm:ray`). -/
theorem mapsRealRootedIn_ray_iff_tests_proper (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (N : ℕ)
    (J : Set ℝ) (hJ : J ≠ Set.univ) :
    MapsRealRootedIn T N (Iic 0) J ↔
      ∀ k m : ℕ, k + m ≤ N → ∀ t : ℝ, 0 ≤ t →
        T (X ^ k * (X + C t) ^ m) = 0 ∨ IsRealRootedIn J (T (X ^ k * (X + C t) ^ m)) := by
  refine ⟨fun h k m hkm t ht => h _ (by rw [real_rayTest_degree]; exact hkm)
    (real_rayTest_rooted k m t ht), fun h => mapsRealRootedIn_of_complexOperator T N _ J
      ((complex_ray_iff_tests_proper N J hJ _).mpr fun k m hkm t ht => ?_)⟩
  convert (admissible_extend_complexOperator_iff N T J _
    (by rw [real_rayTest_degree]; exact hkm)).mpr (h k m hkm t ht)
  simp [complexify]

/-- The real whole-ring half-line criterion (`thm:ray`). -/
theorem real_ray_all_iff_tests_proper (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (J : Set ℝ)
    (hJ : J ≠ Set.univ) :
    (∀ p : ℝ[X], IsRealRootedIn (Iic 0) p → T p = 0 ∨ IsRealRootedIn J (T p)) ↔
      ∀ k m : ℕ, ∀ t : ℝ, 0 ≤ t →
        T (X ^ k * (X + C t) ^ m) = 0 ∨ IsRealRootedIn J (T (X ^ k * (X + C t) ^ m)) := by
  constructor
  · intro h k m t ht
    exact h _ (real_rayTest_rooted k m t ht)
  · intro h p hp
    exact (mapsRealRootedIn_ray_iff_tests_proper T p.natDegree J hJ).mpr
      (fun k m _ t ht => h k m t ht) p le_rfl hp

end

end

end RealRooted.IntervalPreservers
