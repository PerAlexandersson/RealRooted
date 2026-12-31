module

public import RealRooted.IntervalPreservers.ProperAllDegrees
import Mathlib.Tactic.FieldSimp

/-!
# Affine input transport for proper real targets

The substitutions in `thm:interval` preserve exact input degree and
remove no target exclusions. We work with complex coefficients.
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Affine substitution as a complex-linear input map (`thm:interval`). -/
@[expose] def complexAffineInput (c d : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := p.comp (C c * X + C d)
  map_add' _ _ := add_comp
  map_smul' t p := smul_comp t p _

/-- An invertible affine substitution preserves exact degree
(`thm:interval`). -/
theorem complexAffineInput_natDegree (c d : ℂ) (hc : c ≠ 0) (p : ℂ[X]) :
    (complexAffineInput c d p).natDegree = p.natDegree := by
  change (p.comp (C c * X + C d)).natDegree = _
  rw [natDegree_comp, natDegree_linear hc, Nat.mul_one]

/-- Forward and inverse source substitutions cancel exactly
(`thm:interval`). -/
theorem complexAffineInput_inverse (c d : ℂ) (hc : c ≠ 0) (p : ℂ[X]) :
    complexAffineInput c⁻¹ (-d / c) (complexAffineInput c d p) = p ∧
      complexAffineInput c d (complexAffineInput c⁻¹ (-d / c) p) = p := by
  constructor <;> apply Polynomial.funext <;> intro x <;>
    simp only [complexAffineInput, LinearMap.coe_mk, AddHom.coe_mk, eval_comp,
      eval_add, eval_mul, eval_C, eval_X] <;> congr 1 <;> field_simp <;> ring

/-- The inverse input substitution maps the four source factors to a
nonzero scalar times the corresponding source-segment test
(`thm:interval`). -/
theorem complexAffineInput_test (a b : ℝ) (hab : a < b) (i j m : ℕ) (t : ℝ) :
    complexAffineInput ((b - a : ℝ) : ℂ)⁻¹ (-(a : ℂ) / (b - a : ℝ))
      (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) =
      (((b - a : ℝ) : ℂ)⁻¹ ^ (i + j + m)) •
        ((X - C (a : ℂ)) ^ i * (X - C (b : ℂ)) ^ j *
          (X - C ((a + (b - a) * t : ℝ) : ℂ)) ^ m) := by
  have hL : (b : ℂ) - a ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  apply Polynomial.funext
  intro x
  have e (c : ℂ) : ((b : ℂ) - a)⁻¹ * x + -(a : ℂ) / ((b : ℂ) - a) - c =
      ((b : ℂ) - a)⁻¹ * (x - a - ((b : ℂ) - a) * c) := by
    field_simp
    ring
  have e0 := (sub_zero _).symm.trans (e 0)
  simp only [complexAffineInput, LinearMap.coe_mk, AddHom.coe_mk, eval_comp, eval_mul, eval_pow,
    eval_sub, eval_X, eval_C, eval_add, eval_one, eval_smul, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub]
  rw [e 1, e t, e0, mul_pow, mul_pow, mul_pow]
  ring

/-- The forward substitution sends complex inputs supported on `[a,b]`
to inputs supported on `[0,1]` (`thm:interval`). -/
theorem complexAffineInput_source_roots (a b : ℝ) (hab : a < b) (p : ℂ[X])
    (hp : ∀ z : ℂ, p.IsRoot z → z ∈ Complex.ofReal '' Icc a b) :
    ∀ z : ℂ, (complexAffineInput (b - a : ℝ) a p).IsRoot z →
      z ∈ Complex.ofReal '' Icc (0 : ℝ) 1 := by
  intro z hz
  have hL : 0 < b - a := sub_pos.mpr hab
  have hLC : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hroot : p.IsRoot (((b - a : ℝ) : ℂ) * z + (a : ℂ)) := by
    simpa only [complexAffineInput, LinearMap.coe_mk, AddHom.coe_mk, IsRoot.def,
      eval_comp, eval_add, eval_mul, eval_C, eval_X] using hz
  obtain ⟨r, hr, heq⟩ := hp _ hroot
  refine ⟨(r - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hr.1) hL.le,
    (div_le_one hL).mpr (by linarith [hr.2])⟩, ?_⟩
  simp only [Complex.ofReal_div, Complex.ofReal_sub]
  simp only [Complex.ofReal_sub] at hLC heq
  apply (div_eq_iff hLC).mpr
  linear_combination heq

/-- The unit-source theorem also removes arbitrary input scalars in one
exact degree (`thm:interval`). -/
theorem complex_exact_degree_scalar_proper (n : ℕ) (J : Set ℝ) (hJ : J ≠ Set.univ)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (htest : PassesTests n J T)
    (p : ℂ[X]) (hpd : p.natDegree = n) (hp : Admissible (Icc (0 : ℝ) 1) p) :
    Admissible J (T p) := by
  by_cases hp0 : p = 0
  · simpa only [hp0, map_zero] using admissible_zero J
  obtain ⟨q, hqm, hqr, heq⟩ := hp.exists_real_monic hp0
  have hqd : (complexify q).natDegree = n := by
    have hd := congrArg Polynomial.natDegree heq
    rw [natDegree_smul _ (leadingCoeff_ne_zero.mpr hp0), hpd] at hd
    exact hd.symm
  have hroot := (admissible_complexify_iff (Icc (0 : ℝ) 1) q).mpr (Or.inr hqr)
  have hne : complexify q ≠ 0 := by simpa [complexify] using hqm.ne_zero
  have hout := complex_exact_degree_of_tests_proper n J hJ T htest (complexify q)
    (hqm.map Complex.ofRealHom) hqd (hroot.resolve_left hne)
  rw [heq, map_smul]
  exact hout.smul _

end

end

end RealRooted.IntervalPreservers
