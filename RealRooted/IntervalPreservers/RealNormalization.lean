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
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    have hmap0 : complexify p ≠ 0 := by simpa [complexify] using hp0
    obtain ⟨q, _, hq, heq⟩ := hp.exists_real_monic hmap0
    have hpq : p = p.leadingCoeff • q := by
      apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
      simpa [complexify, smul_eq_C_mul, leadingCoeff_map_of_injective
        Complex.ofRealHom.injective] using heq
    right
    rw [hpq, smul_eq_C_mul]
    exact hq.C_mul (leadingCoeff_ne_zero.mpr hp0)
  · rintro (rfl | hp)
    · simpa using admissible_zero J
    · right
      intro z hz
      have hmap0 : complexify p ≠ 0 := by simpa [complexify] using hp.ne_zero
      have hmem : z ∈ (p.map Complex.ofRealHom).roots :=
        (mem_roots hmap0).mpr hz
      rw [hp.splits.roots_map Complex.ofRealHom] at hmem
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hmem
      exact ⟨r, hp.mem_of_mem_roots hr, rfl⟩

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
  classical
  obtain ⟨s, hs, d, hA⟩ := normalize_endpoint_columns n J hJ T hrank htest
  choose A hA using hA
  let R : degreeLT ℝ (n + 1) →ₗ[ℝ] ℝ[X] := (endpointBasis n).constr ℝ A
  have hR (j : Fin (n + 1)) : R (endpointBasis n j) = A j := by
    exact Module.Basis.constr_basis _ _ _ _
  have hmaps : complexify.comp R =
      ((s • T).restrictScalars ℝ).comp (complexifyBounded n) := by
    apply (endpointBasis (K := ℝ) n).ext
    intro j
    simp only [LinearMap.comp_apply, complexifyBounded_basis, hR,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply, complexify]
    exact (hA j).1
  refine ⟨s, hs, d, extend n R, ?_, ?_⟩
  · intro p
    have h := LinearMap.congr_fun hmaps (truncate n p)
    simpa only [extend, LinearMap.comp_apply, complexifyBounded_truncate,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply] using h
  · intro j hj hj0
    let jj : Fin (n + 1) := ⟨j, by lia⟩
    have hval : extend n R (endpoint n j) = A jj := by
      rw [← endpointBasis_val n jj, extend_coe, hR]
    rw [hval]
    apply (hA jj).2
    intro hzero
    have hmapzero : (A jj).map Complex.ofRealHom = 0 := by rw [(hA jj).1, hzero, smul_zero]
    have hazero : A jj = 0 := by simpa using hmapzero
    exact hj0 (hval.trans hazero)

end

end

end RealRooted.IntervalPreservers
