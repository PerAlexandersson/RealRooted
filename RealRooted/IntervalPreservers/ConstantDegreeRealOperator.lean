module

import RealRooted.IntervalPreservers.ConstantDegreeNormalization
public import RealRooted.IntervalPreservers.NormalizedInputs
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Real normalization with fixed-degree tests and any real target

This version of `lem:normalize` consumes the exact degree supplied by
`eq:pole`. The original compact-target theorems remain unchanged.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Fixed-degree tests supply one real operator with positive endpoint
columns at the prescribed degree (`lem:normalize`). -/
theorem exists_fixed_degree_real_operator (n D : ℕ) (J : Set ℝ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T))
    (hexact : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) ≠ 0 →
        (extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)).natDegree = D) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X],
      (∀ p : ℝ[X], complexify (S p) = s • extend n T (complexify p)) ∧
      NormalizedColumns n D S := by
  obtain ⟨s, hs, hA⟩ := normalize_endpoint_columns_fixed_degree n D J T hrank htest hexact
  choose A hA using hA
  let R : degreeLT ℝ (n + 1) →ₗ[ℝ] ℝ[X] := (endpointBasis n).constr ℝ A
  have hR (j : Fin (n + 1)) : R (endpointBasis n j) = A j := Module.Basis.constr_basis _ _ _ _
  have hmaps : complexify.comp R = ((s • T).restrictScalars ℝ).comp (complexifyBounded n) := by
    refine (endpointBasis (K := ℝ) n).ext fun j => ?_
    simp only [LinearMap.comp_apply, complexifyBounded_basis, hR,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply, complexify]
    exact (hA j).1
  refine ⟨s, hs, extend n R, fun p => ?_, fun j hj hj0 => ?_⟩
  · simpa only [extend, LinearMap.comp_apply, complexifyBounded_truncate,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply] using
      LinearMap.congr_fun hmaps (truncate n p)
  · let jj : Fin (n + 1) := ⟨j, by lia⟩
    have hval : extend n R (endpoint n j) = A jj := by
      rw [← endpointBasis_val n jj, extend_coe, hR]
    rw [hval]
    refine (hA jj).2 fun hzero => hj0 (hval.trans ((Polynomial.map_eq_zero Complex.ofRealHom).1 ?_))
    rw [(hA jj).1, hzero, smul_zero]

end

end

end RealRooted.IntervalPreservers
