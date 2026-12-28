module

public import RealRooted.IntervalPreservers.ConstantDegreeRealOperator
public import RealRooted.IntervalPreservers.PrescribedZero
import RealRooted.IntervalPreservers.NormalizedTheorem

/-!
# Fixed-degree tests suffice for any real target

This version of `thm:interval` precedes undoing `eq:pole`. The given
common degree replaces compactness of the target. Positive endpoint
weights retain that degree on every surviving interval input.
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- A rank-at-most-one operator's nonzero output is a nonzero scalar
multiple of a surviving endpoint output (`lem:normalize`). -/
theorem rank_one_output_eq_smul_endpoint (n : ℕ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (hrank : Module.rank ℂ T.range ≤ 1)
    (p : degreeLT ℂ (n + 1)) (hne : T p ≠ 0) :
    ∃ j : Fin (n + 1), ∃ c : ℂ, c ≠ 0 ∧ T (endpointBasis n j) ≠ 0 ∧
      T p = c • T (endpointBasis n j) := by
  classical
  have hex : ∃ j : Fin (n + 1), T (endpointBasis n j) ≠ 0 := by
    by_contra h
    push Not at h
    have hT := map_eq_zero_of_endpoint n T h
    exact hne (by rw [hT]; rfl)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨v, hv⟩ := rank_le_one_iff.mp hrank
  obtain ⟨a, ha⟩ := hv ⟨T (endpointBasis n j), LinearMap.mem_range_self T _⟩
  obtain ⟨b, hb⟩ := hv ⟨T p, LinearMap.mem_range_self T _⟩
  have ha0 : a ≠ 0 := by
    intro h
    have he := congrArg Subtype.val ha
    simp only [h, zero_smul, Submodule.coe_zero] at he
    exact hj he.symm
  have hb0 : b ≠ 0 := by
    intro h
    have he := congrArg Subtype.val hb
    simp only [h, zero_smul, Submodule.coe_zero] at he
    exact hne he.symm
  refine ⟨j, b / a, div_ne_zero hb0 ha0, hj, ?_⟩
  have ha' := congrArg Subtype.val ha
  have hb' := congrArg Subtype.val hb
  simp only [Submodule.coe_smul] at ha' hb'
  rw [← ha', smul_smul, div_mul_cancel₀ _ ha0]
  exact hb'.symm

/-- If all surviving tested images have exact degree `D`, testing one
interior value suffices for an arbitrary real target, and all surviving
outputs retain degree `D` (`lem:normalize`, `thm:interval`). -/
theorem fixed_degree_tests_suffice (n D : ℕ) (J : Set ℝ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (htest : PassesTests n J (extend n T))
    (hexact : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) ≠ 0 →
        (extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)).natDegree = D)
    (p : degreeLT ℂ (n + 1)) (hpm : p.val.Monic) (hpd : p.val.natDegree = n)
    (hpr : ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    T p = 0 ∨ (T p).natDegree = D ∧ Admissible J (T p) := by
  by_cases hp0 : T p = 0
  · exact Or.inl hp0
  right
  have hcols (j : Fin (n + 1)) : Admissible J (T (endpointBasis n j)) := by
    simpa only [← endpointBasis_val n j, extend_coe] using htest.endpoint j (by lia)
  by_cases hrank : Module.rank ℂ T.range ≤ 1
  · obtain ⟨j, c, hc, hj0, heq⟩ := rank_one_output_eq_smul_endpoint n T hrank p hp0
    have hjD : (T (endpointBasis n j)).natDegree = D := by
      have hjEq : extend n T (X ^ (n - j) * (X - 1) ^ (j : ℕ)) =
          T (endpointBasis n j) := by
        change extend n T (endpoint n j) = T (endpointBasis n j)
        rw [← endpointBasis_val n j, extend_coe]
      have he := hexact (n - j) j 0 (by lia) 0 (by simp)
      have hnz : extend n T (X ^ (n - j) * (X - 1) ^ (j : ℕ) *
          (X - C (0 : ℂ)) ^ 0) ≠ 0 := by
        simpa only [pow_zero, mul_one, hjEq] using hj0
      simpa only [pow_zero, mul_one, hjEq] using he hnz
    exact ⟨by rw [heq, natDegree_smul _ hc, hjD],
      admissible_of_rank_le_one n J T hrank hcols p⟩
  obtain ⟨s, hs, S, hcompat, hS⟩ := exists_fixed_degree_real_operator n D J T hrank htest hexact
  have hrealtests : PassesRealTests n J S := by
    intro i j m hsum t ht
    apply (admissible_complexify_iff J _).mp
    rw [hcompat]
    simpa [complexify] using (htest i j m hsum t ht).smul s
  obtain ⟨q, hqm, hqr, hpq, hqd⟩ := exists_real_source_input p.val hpm hpr
  have hcq : complexify (S q) = s • T p := by
    rw [hcompat, ← hpq, extend_coe]
  have hSq : S q ≠ 0 := by
    intro hz
    have h := hcq
    rw [hz, map_zero] at h
    exact smul_ne_zero hs hp0 h.symm
  have hqrD := hS.exact_degree J hrealtests q hqr hqm (hqd.trans hpd)
  have hadm : Admissible J (T p) := by
    have h : Admissible J (s • T p) := by
      rw [← hcq]
      exact (admissible_complexify_iff J (S q)).mpr hqrD
    have h' := h.smul s⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using h'
  obtain ⟨u, hu, huI⟩ := exists_tupleInput n q hqr hqm (hqd.trans hpd)
  have hqD : (S q).natDegree = D := by
    rw [← hu] at hSq ⊢
    exact (hS.tuple_output_degree u huI hSq).1
  have hd := congrArg Polynomial.natDegree hcq
  change ((S q).map Complex.ofRealHom).natDegree = (s • T p).natDegree at hd
  rw [natDegree_map, natDegree_smul _ hs, hqD] at hd
  exact ⟨hd.symm, hadm⟩

end

end

end RealRooted.IntervalPreservers
