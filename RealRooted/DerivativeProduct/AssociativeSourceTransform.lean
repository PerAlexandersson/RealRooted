module

public import RealRooted.DerivativeProduct.AssociativeSourceQuadratics
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Real.Sqrt
import RealRooted.DerivativeProduct.AssociativeSourceDomains
import RealRooted.DerivativeProduct.ProductPower
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Tactic

/-!
# Sharp source sets of the generalized geometric transform

The change of source variable `t ↦ βt` identifies the generalized geometric transform
with its normalized sequence map. We obtain the exact source-set criterion of the
unpublished manuscript, RealRooted #2369, Theorem 4, for every `β > 0`.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Source dilation converts the generalized geometric transform into the normalized map. -/
theorem betaTransform_eq_normalizedBetaTransform_comp {β : ℝ} (hβ : 0 < β) (p : ℝ[X]) :
    betaTransform β p = normalizedBetaTransform β (p.comp (C β * X)) := by
  induction p using Polynomial.induction_on with
  | C a => rw [C_comp, betaTransform_C, normalizedBetaTransform_C]
  | add p q hp hq => rw [add_comp, map_add, betaTransform_add, hp, hq]
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring,
      betaTransform_X_mul_eq hβ.ne', mul_comp, X_comp, mul_assoc,
      linearMap_C_mul, ih]
    congr 1
    exact (derivProductPowMap_X_mul _).symm

/-- The normalized map is `T_β` after dividing the source variable by `β`. -/
theorem normalizedBetaTransform_eq_betaTransform_comp {β : ℝ} (hβ : 0 < β) (p : ℝ[X]) :
    normalizedBetaTransform β p = betaTransform β (p.comp (C β⁻¹ * X)) := by
  rw [betaTransform_eq_normalizedBetaTransform_comp hβ, comp_assoc]
  have he : (C β⁻¹ * X : ℝ[X]).comp (C β * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hβ.ne', C_1, one_mul]
  rw [he, comp_X]

/-- The unnormalized source interval is characterized by its quadratic inequality. -/
theorem mem_Icc_betaTransform_iff {β r : ℝ} (hβ : 0 < β) :
    r ∈ Icc ((-β - √(β ^ 2 + β)) / 2) ((-β + √(β ^ 2 + β)) / 2) ↔
      4 * r ^ 2 + 4 * β * r ≤ β := by
  have hs : √(β ^ 2 + β) ^ 2 = β ^ 2 + β := Real.sq_sqrt (by positivity)
  have h0 := Real.sqrt_nonneg (β ^ 2 + β)
  constructor
  · rintro ⟨hl, hu⟩
    nlinarith
  · intro h
    have habs : |2 * r + β| ≤ √(β ^ 2 + β) := Real.abs_le_sqrt (by nlinarith)
    rw [abs_le] at habs
    constructor <;> linarith [habs.1, habs.2]

/-- Dilation identifies the two sharp source intervals exactly. -/
theorem div_mem_normalizedBeta_domain_iff {β r : ℝ} (hβ : 0 < β) :
    r / β ∈ Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2) ↔
      r ∈ Icc ((-β - √(β ^ 2 + β)) / 2) ((-β + √(β ^ 2 + β)) / 2) := by
  rw [mem_Icc_normalizedBeta_iff hβ, mem_Icc_betaTransform_iff hβ]
  have he : 4 * (r / β) ^ 2 + 4 * (r / β) = (4 * r ^ 2 + 4 * β * r) / β ^ 2 := by
    field_simp
  have hi : β⁻¹ = β / β ^ 2 := by field_simp
  rw [he, hi, div_le_div_iff_of_pos_right (sq_pos_of_pos hβ)]

/-- Sharp source-set classification for `T_β`, including disconnected and nonclosed sets. -/
theorem forall_splits_betaTransform_iff {β : ℝ} (hβ : 0 < β) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p → (betaTransform β p).Splits) ↔
      J ⊆ Icc ((-β - √(β ^ 2 + β)) / 2) ((-β + √(β ^ 2 + β)) / 2) := by
  constructor
  · intro h r hr
    have hs := h _ ((IsRealRootedIn.X_sub_C hr).pow 2)
    have he : ((X - C r) ^ 2 : ℝ[X]).comp (C β * X) =
        C (β ^ 2) * (X - C (r / β)) ^ 2 := by
      have hrβ : β * (r / β) = r := by field_simp
      have hlin : C β * (X - C (r / β)) = C β * X - C r := by
        rw [mul_sub, ← C_mul, hrβ]
      rw [pow_comp, sub_comp, X_comp, C_comp, ← hlin, mul_pow, map_pow]
    rw [betaTransform_eq_normalizedBetaTransform_comp hβ, he, linearMap_C_mul] at hs
    have hs' := (splits_mul_iff_right
      (by simp [hβ.ne'] : (C (β ^ 2) : ℝ[X]) ≠ 0) (Splits.C (β ^ 2))).mp hs
    exact (div_mem_normalizedBeta_domain_iff hβ).mp
      ((splits_normalizedBetaTransform_sq_iff hβ (r / β)).mp hs')
  · intro h p hp
    rw [betaTransform_eq_normalizedBetaTransform_comp hβ]
    have hp' : IsRealRootedIn ((fun x ↦ β * x) ⁻¹' J) (p.comp (C β * X)) := by
      simpa only [C_0, add_zero] using hp.comp_C_mul_X_add_C 0 hβ.ne'
    apply (forall_splits_normalizedBetaTransform_iff hβ _).mpr ?_ _ hp'
    intro x hx
    change β * x ∈ J at hx
    have hm := (div_mem_normalizedBeta_domain_iff hβ).mpr (h hx)
    simpa only [mul_div_cancel_left₀ x hβ.ne'] using hm

/-- The generalized geometric transform does not annihilate a nonzero real-rooted input. -/
theorem betaTransform_ne_zero_of_isRealRootedIn {β : ℝ} (hβ : 0 < β) {J : Set ℝ}
    {p : ℝ[X]} (hp : IsRealRootedIn J p) : betaTransform β p ≠ 0 := by
  rw [betaTransform_eq_normalizedBetaTransform_comp hβ]
  apply normalizedBetaTransform_ne_zero hβ
  simpa only [C_0, add_zero] using hp.comp_C_mul_X_add_C 0 hβ.ne'

/-- The exact source-set criterion for `T_β` with nonzero real-rooted outputs. -/
theorem forall_isRealRootedIn_betaTransform_iff {β : ℝ} (hβ : 0 < β) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p → IsRealRootedIn univ (betaTransform β p)) ↔
      J ⊆ Icc ((-β - √(β ^ 2 + β)) / 2) ((-β + √(β ^ 2 + β)) / 2) := by
  refine ⟨fun h ↦ (forall_splits_betaTransform_iff hβ J).mp
    (fun p hp ↦ (h p hp).splits), fun h p hp ↦ ?_⟩
  exact ⟨betaTransform_ne_zero_of_isRealRootedIn hβ hp,
    (forall_splits_betaTransform_iff hβ J).mpr h p hp, fun _ _ ↦ trivial⟩

end RealRooted
