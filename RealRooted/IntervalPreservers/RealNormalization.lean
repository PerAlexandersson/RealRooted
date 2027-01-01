module

public import RealRooted.IntervalPreservers.Segments
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# A real normalized operator

We transfer the common column normalization of `l:sign` to a real-linear
operator and use the exact zero-or-rooted convention from `t:main`.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Complexification of coefficients as a real-linear map (`t:main`). -/
@[expose] def complexify : ℝ[X] →ₗ[ℝ] ℂ[X] where
  toFun p := p.map Complex.ofRealHom
  map_add' p q := by simp
  map_smul' c p := by
    change (c • p).map Complex.ofRealHom = c • p.map Complex.ofRealHom
    rw [← IsScalarTower.algebraMap_smul ℂ c (p.map Complex.ofRealHom)]
    simp [smul_eq_C_mul]

/-- Complexification of bounded-degree inputs (`t:main`). -/
@[expose] def complexifyBounded (n : ℕ) :
    degreeLT ℝ (n + 1) →ₗ[ℝ] degreeLT ℂ (n + 1) where
  toFun p := ⟨complexify p, by
    rw [mem_degreeLT, complexify, LinearMap.coe_mk, AddHom.coe_mk, degree_map_eq_of_injective
      Complex.ofRealHom.injective]
    exact mem_degreeLT.mp p.property⟩
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

@[simp] theorem complexifyBounded_val (n : ℕ) (p : degreeLT ℝ (n + 1)) :
    (complexifyBounded n p : ℂ[X]) = complexify p := by rfl

@[simp] theorem complexifyBounded_basis (n : ℕ) (j : Fin (n + 1)) :
    complexifyBounded n (endpointBasis n j) = endpointBasis n j := by
  apply Subtype.ext
  simp [endpointBasis_val, complexify, endpoint]

/-- Complexification commutes with the bounded-degree truncation (`t:main`). -/
theorem complexifyBounded_truncate (n : ℕ) (p : ℝ[X]) :
    complexifyBounded n (truncate n p) = truncate n (complexify p) := by
  apply (degreeLTEquiv ℂ (n + 1)).injective
  funext i
  change ((complexifyBounded n (truncate n p) : ℂ[X]).coeff i) =
    (truncate n (complexify p) : ℂ[X]).coeff i
  simp [complexify, truncate_coeff]

/-- For a real polynomial, complex admissibility is exactly the explicit
zero-or-`IsRealRootedIn` disjunction required by `t:main`. -/
theorem admissible_complexify_iff (J : Set ℝ) (p : ℝ[X]) :
    Admissible J (complexify p) ↔ p = 0 ∨ IsRealRootedIn J p := by
  constructor
  · intro hp
    refine (eq_or_ne p 0).imp_right fun hp0 => ?_
    obtain ⟨q, _, hq, heq⟩ := hp.exists_real_monic (by simpa [complexify] using hp0)
    have hpq : p = p.leadingCoeff • q := by
      apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
      simpa [complexify, smul_eq_C_mul, leadingCoeff_map_of_injective
        Complex.ofRealHom.injective] using heq
    rw [hpq, smul_eq_C_mul]
    exact hq.C_mul (leadingCoeff_ne_zero.mpr hp0)
  · rintro (rfl | hp)
    · simpa using admissible_zero J
    · refine Or.inr fun z hz => ?_
      have hp0 : complexify p ≠ 0 := by simpa [complexify] using hp.ne_zero
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp
        ((hp.splits.roots_map Complex.ofRealHom).symm ▸ (mem_roots hp0).mpr hz)
      exact ⟨r, hp.mem_of_mem_roots hr, rfl⟩

/-- Real columns whose complexifications are `s` times the endpoint columns of `T` assemble
to a real-linear operator intertwined with `s • T` by complexification. Its nonzero endpoint
columns keep the common degree `d` and positive leading coefficients (`l:sign`, `t:main`). -/
theorem exists_real_operator_of_columns (n d : ℕ) (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (s : ℂ)
    (hcols : ∀ j : Fin (n + 1), ∃ q : ℝ[X],
      q.map Complex.ofRealHom = s • T (endpointBasis n j) ∧
      (T (endpointBasis n j) ≠ 0 → q.natDegree = d ∧ 0 < q.leadingCoeff)) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X],
      (∀ p : ℝ[X], complexify (S p) = s • extend n T (complexify p)) ∧
      (∀ j ≤ n, S (endpoint n j) ≠ 0 →
        (S (endpoint n j)).natDegree = d ∧ 0 < (S (endpoint n j)).leadingCoeff) := by
  classical
  choose A hA using hcols
  let R : degreeLT ℝ (n + 1) →ₗ[ℝ] ℝ[X] := (endpointBasis n).constr ℝ A
  have hR (j : Fin (n + 1)) : R (endpointBasis n j) = A j := Module.Basis.constr_basis _ _ _ _
  have hmaps : complexify.comp R =
      ((s • T).restrictScalars ℝ).comp (complexifyBounded n) := by
    refine (endpointBasis (K := ℝ) n).ext fun j => ?_
    simpa [hR, complexify] using (hA j).1
  refine ⟨extend n R, fun p => ?_, fun j hj hj0 => ?_⟩
  · simpa [extend, complexifyBounded_truncate] using
      LinearMap.congr_fun hmaps (truncate n p)
  · let jj : Fin (n + 1) := ⟨j, by lia⟩
    have hval : extend n R (endpoint n j) = A jj := by
      rw [← endpointBasis_val n jj, extend_coe, hR]
    rw [hval]
    refine (hA jj).2 fun hzero => hj0 (hval.trans ?_)
    simpa [hzero] using (hA jj).1

/-- The higher-rank complex operator has one real normalized operator, with
positive common-degree endpoint columns (`l:sign`, `t:main`). -/
theorem exists_normalized_real_operator (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ d : ℕ, ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X],
      (∀ p : ℝ[X], complexify (S p) = s • extend n T (complexify p)) ∧
      (∀ j ≤ n, S (endpoint n j) ≠ 0 →
        (S (endpoint n j)).natDegree = d ∧ 0 < (S (endpoint n j)).leadingCoeff) := by
  obtain ⟨s, hs, d, hA⟩ := normalize_endpoint_columns n J hJ T hrank htest
  exact ⟨s, hs, d, exists_real_operator_of_columns n d T s hA⟩

end

end

end RealRooted.IntervalPreservers
