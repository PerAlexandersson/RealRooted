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

/-- The real ray tests are rooted in the source (`thm:ray`). -/
theorem real_rayTest_rooted (k m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    IsRealRootedIn (Iic (0 : ℝ)) (X ^ k * (X + C t) ^ m) := by
  have h0 := (IsRealRootedIn.X_sub_C (S := Iic (0 : ℝ)) (r := 0) (by simp)).pow k
  have ht' := (IsRealRootedIn.X_sub_C (S := Iic (0 : ℝ)) (r := -t) (by simpa)).pow m
  simpa only [C_0, sub_zero, C_neg, sub_neg_eq_add] using h0.mul ht'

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
  constructor
  · intro h k m hkm t ht
    exact h _ (by rw [real_rayTest_degree]; exact hkm) (real_rayTest_rooted k m t ht)
  · intro h p hpd hp
    let V := extend N (complexOperator N T)
    have htests : RayTests N J V := by
      intro k m hkm t ht
      have heq : complexify (X ^ k * (X + C t) ^ m) =
          X ^ k * (X + C (t : ℂ)) ^ m := by simp [complexify]
      change Admissible J (extend N (complexOperator N T) _)
      rw [← heq, extend_complexOperator N T _ (by rw [real_rayTest_degree]; exact hkm)]
      exact (admissible_complexify_iff J _).mpr (h k m hkm t ht)
    have hcdeg : (complexify p).natDegree ≤ N := by
      change (p.map Complex.ofRealHom).natDegree ≤ N
      rw [natDegree_map]
      exact hpd
    have hcroot := (admissible_complexify_iff (Iic (0 : ℝ)) p).mpr (Or.inr hp)
    have hout := (complex_ray_iff_tests_proper N J hJ V).mpr htests (complexify p) hcdeg hcroot
    change Admissible J (extend N (complexOperator N T) (complexify p)) at hout
    rw [extend_complexOperator N T p hpd] at hout
    exact (admissible_complexify_iff J (T p)).mp hout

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
