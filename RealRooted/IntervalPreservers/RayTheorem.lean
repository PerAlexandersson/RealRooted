module

public import RealRooted.IntervalPreservers.RayProducts
public import RealRooted.IntervalPreservers.ProperSegmentReal

/-!
# The proper-target half-line criterion

We apply `thm:interval` at the single exact degree `N` after compactifying
inputs. Degree drops on the ray side are included (`thm:ray`).
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The nonpositive-ray tests, through the given degree bound (`thm:ray`). -/
@[expose] def RayTests (N : ℕ) (J : Set ℝ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ k m : ℕ, k + m ≤ N → ∀ t : ℝ, 0 ≤ t →
    Admissible J (T (X ^ k * (X + C (t : ℂ)) ^ m))

/-- The real ray tests are rooted in the source (`thm:ray`). -/
theorem real_rayTest_rooted (k m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    IsRealRootedIn (Iic (0 : ℝ)) (X ^ k * (X + C t) ^ m) := by
  have h0 := (IsRealRootedIn.X_sub_C (S := Iic (0 : ℝ)) (r := 0) (by simp)).pow k
  have ht' := (IsRealRootedIn.X_sub_C (S := Iic (0 : ℝ)) (r := -t) (by simpa)).pow m
  simpa only [C_0, sub_zero, C_neg, sub_neg_eq_add] using h0.mul ht'

/-- Ray test inputs have the stated degree and root location (`thm:ray`). -/
theorem rayTest_data (k m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (X ^ k * (X + C (t : ℂ)) ^ m).natDegree = k + m ∧
      Admissible (Iic (0 : ℝ)) (X ^ k * (X + C (t : ℂ)) ^ m) := by
  refine ⟨?_, ?_⟩
  · rw [(monic_X.pow k).natDegree_mul ((monic_X_add_C (t : ℂ)).pow m)]
    simp
  · simpa [complexify] using (admissible_complexify_iff (Iic (0 : ℝ)) _).mpr
      (Or.inr (real_rayTest_rooted k m t ht))

/-- One compact test has a ray-test image, including `u=1`
(`eq:compactify`, `thm:ray`). -/
theorem rayTests_compactification (N : ℕ) (J : Set ℝ) (T : ℂ[X] →ₗ[ℂ] ℂ[X])
    (h : RayTests N J T) : PassesTests N J (T.comp (rayCompactification N)) := by
  intro i j m hsum u hu
  change Admissible J (T (rayCompactification N _))
  rw [← hsum]
  by_cases hu1 : u = 1
  · subst u
    rw [rayCompactification_test]
    simp only [Complex.ofReal_one, sub_self, C_0, zero_mul, C_1, zero_add,
      one_pow, mul_one]
    simpa only [pow_zero, mul_one] using h i 0 (by lia) 0 (by norm_num)
  · rw [rayCompactification_test_scalar i j m u hu1, map_smul]
    exact (h i m (by lia) (u / (1 - u)) (div_nonneg hu.1 (sub_nonneg.mpr hu.2))).smul _

/-- Theorem 1.2 for every proper real target, with actual complex roots,
all degrees through `N`, and arbitrary complex input scalars (`thm:ray`). -/
theorem complex_ray_iff_tests_proper (N : ℕ) (J : Set ℝ) (hJ : J ≠ Set.univ)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    (∀ p : ℂ[X], p.natDegree ≤ N → Admissible (Iic (0 : ℝ)) p → Admissible J (T p)) ↔
      RayTests N J T := by
  refine ⟨fun h k m hkm t ht => h _ ((rayTest_data k m t ht).1 ▸ hkm) (rayTest_data k m t ht).2,
    fun h p hpd hp => ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa only [map_zero] using admissible_zero J
  have hq := rayCompactification_ray_to_unit N p hp0 hpd hp
  have hout := complex_exact_degree_scalar_proper N J hJ (T.comp (rayCompactification N))
    (rayTests_compactification N J T h) (rayCompactification N p) hq.1 hq.2
  simpa only [LinearMap.comp_apply, rayCompactification_involutive N p hpd] using hout

/-- The whole-ring half-line criterion for every proper real target
(`thm:ray`). -/
theorem complex_ray_all_iff_tests_proper (J : Set ℝ) (hJ : J ≠ Set.univ)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    (∀ p : ℂ[X], Admissible (Iic (0 : ℝ)) p → Admissible J (T p)) ↔
      ∀ k m : ℕ, ∀ t : ℝ, 0 ≤ t → Admissible J (T (X ^ k * (X + C (t : ℂ)) ^ m)) := by
  constructor
  · intro h k m t ht
    exact h _ (rayTest_data k m t ht).2
  · intro h p hp
    exact (complex_ray_iff_tests_proper p.natDegree J hJ T).mpr (fun k m _ t ht => h k m t ht)
      p le_rfl hp

end

end

end RealRooted.IntervalPreservers
