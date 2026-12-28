module

public import RealRooted.IntervalPreservers.NormalizedTheorem

/-!
# Theorem 1.1: the complex exact-degree test

We prove `t:main` of the interval-preserver manuscript, answering arXiv/RMI Problem
1.1 for the unit interval and compact real targets. Admissibility uses
actual complex zeros; no reality, degree, or rank condition is imposed
on the operator.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The monic complex input condition in `t:main`. -/
@[expose] def PreservesExactDegree (n : ℕ) (J : Set ℝ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ p : degreeLT ℂ (n + 1), p.val.Monic → p.val.natDegree = n →
    (∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) →
    Admissible J (T p)

/-- A tested complex operator preserves all monic inputs of exact degree
`n` rooted in `[0,1]` (`t:main`, implication 2 → 1). -/
theorem preservesExactDegree_of_tests (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (htest : PassesTests n J (extend n T)) : PreservesExactDegree n J T := by
  intro p hpm hpdeg hproots
  by_cases hrank : Module.rank ℂ (LinearMap.range T) ≤ 1
  · apply admissible_of_rank_le_one n J T hrank
    intro j
    have h := htest.endpoint j (by lia)
    simpa only [← endpointBasis_val n j, extend_coe] using h
  obtain ⟨s, hs, d, S, hcompat, hnorm, hrealtests⟩ :=
    exists_normalized_real_operator_with_tests n J hJ T hrank htest
  obtain ⟨q, hqm, hqr, hpeq⟩ :=
    (show Admissible (Icc (0 : ℝ) 1) p.val from Or.inr hproots).exists_real_monic hpm.ne_zero
  have hpq : p.val = complexify q := by
    change p.val = q.map Complex.ofRealHom
    simpa only [hpm.leadingCoeff, one_smul] using hpeq
  have hqdeg : q.natDegree = n := by
    rw [hpq] at hpdeg
    change (q.map Complex.ofRealHom).natDegree = n at hpdeg
    simpa only [natDegree_map] using hpdeg
  have hSout := hnorm.exact_degree J hrealtests q hqr hqm hqdeg
  have hadm : Admissible J (s • T p) := by
    rw [← extend_coe n T p, hpq, ← hcompat]
    exact (admissible_complexify_iff J (S q)).mpr hSout
  have h := hadm.smul s⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using h

/-- Theorem 1.1 (`t:main`): for any complex-linear bounded-input operator,
the one-parameter exact-degree tests are equivalent to preservation on
all monic interval-rooted inputs. Zero outputs and constants are allowed. -/
theorem complex_theorem_1_1 (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) :
    PreservesExactDegree n J T ↔ PassesTests n J (extend n T) := by
  constructor
  · intro h i j m hsum t ht
    let p : degreeLT ℂ (n + 1) := ⟨X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m, by
      rw [mem_degreeLT]
      exact degree_le_natDegree.trans_lt (by rw [test_natDegree, hsum]; norm_cast; lia)⟩
    rw [← show p.val = X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m from rfl, extend_coe]
    apply h p (test_monic i j m (t : ℂ)) ((test_natDegree i j m (t : ℂ)).trans hsum)
    have hr : IsRealRootedIn (Icc (0 : ℝ) 1)
        (X ^ i * (X - 1) ^ j * (X - C t) ^ m) := by
      have h0 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 0) (by simp)).pow i
      have h1 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 1) (by simp)).pow j
      simpa using (h0.mul h1).mul ((IsRealRootedIn.X_sub_C ht).pow m)
    have hadm := (admissible_complexify_iff _ _).mpr (Or.inr hr)
    have hcomplex : complexify (X ^ i * (X - 1) ^ j * (X - C t) ^ m) = p.val := by
      simp [complexify, p]
    rw [hcomplex] at hadm
    exact hadm.resolve_left (test_monic i j m (t : ℂ)).ne_zero
  · exact preservesExactDegree_of_tests n J hJ T

end

end

end RealRooted.IntervalPreservers
