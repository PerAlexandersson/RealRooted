module

public import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.Basic
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Real.Sqrt
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.QuadraticRoot
import Mathlib.Tactic

/-!
# Quadratic tests for the normalized generalized geometric transform

The normalized sequence map sends `X^n` to the generalized diamond power of `X`.
Its square tests give the sharp source interval, including its boundary.
Source: unpublished manuscript, RealRooted #2369, Theorem 4 and equation (16).
-/

@[expose] public section

open Polynomial Set

namespace RealRooted

/-- The normalized generalized geometric transform `S_β`, sending `X^n` to `X^{*β n}`. -/
noncomputable def normalizedBetaTransform (β : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  derivProductPowMap (X * (X + 1)) (betaCoeff β) X

/-- The normalized transform fixes constants. -/
theorem normalizedBetaTransform_C (β c : ℝ) : normalizedBetaTransform β (C c) = C c :=
  derivProductPowMap_C c

/-- The normalized transform fixes each affine monic factor. -/
theorem normalizedBetaTransform_X_sub_C (β r : ℝ) :
    normalizedBetaTransform β (X - C r) = X - C r :=
  derivProductPowMap_X_sub_C (betaCoeff_zero β) r

/-- The normalized transform converts multiplication into the generalized diamond product. -/
theorem normalizedBetaTransform_mul {β : ℝ} (hβ : 0 < β) (p q : ℝ[X]) :
    normalizedBetaTransform β (p * q) =
      betaProduct β (normalizedBetaTransform β p) (normalizedBetaTransform β q) :=
  derivProductPowMap_mul (betaCoeff_zero β) (betaProduct_assoc hβ) p q

/-- The image of two affine factors, retaining repeated parameters. -/
theorem normalizedBetaTransform_pair (β r s : ℝ) :
    normalizedBetaTransform β ((X - C r) * (X - C s)) =
      C (1 + β⁻¹) * X ^ 2 + C (β⁻¹ - r - s) * X + C (r * s) := by
  change derivProductPowMap _ _ _ _ = _
  rw [derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
    show X - C r = X + C (-r) by simp only [map_neg, sub_eq_add_neg],
    derivProduct_add_left, derivProduct_C_left, betaCoeff_zero,
    one_mul, ← betaProduct, betaProduct_X_left,
    derivProductPowMap_X_sub_C (betaCoeff_zero β)]
  simp only [derivative_X, derivative_C, sub_zero, mul_one,
    map_add, map_sub, map_mul, map_neg, map_one]
  ring

/-- The normalized transform does not annihilate any nonzero real-rooted input. -/
theorem normalizedBetaTransform_ne_zero {β : ℝ} (hβ : 0 < β) {J : Set ℝ} {p : ℝ[X]}
    (hp : IsRealRootedIn J p) : normalizedBetaTransform β p ≠ 0 :=
  (natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) (by simp : (X : ℝ[X]).natDegree ≠ 0) hp).1

/-- Membership in the sharp normalized source interval is a quadratic inequality. -/
theorem mem_Icc_normalizedBeta_iff {β r : ℝ} (hβ : 0 < β) :
    r ∈ Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2) ↔
      4 * r ^ 2 + 4 * r ≤ β⁻¹ := by
  have hs : √(1 + β⁻¹) ^ 2 = 1 + β⁻¹ := Real.sq_sqrt (by positivity)
  have h0 := Real.sqrt_nonneg (1 + β⁻¹)
  constructor
  · rintro ⟨hl, hu⟩
    nlinarith
  · intro h
    have habs : |2 * r + 1| ≤ √(1 + β⁻¹) := Real.abs_le_sqrt (by nlinarith)
    rw [abs_le] at habs
    constructor <;> linarith [habs.1, habs.2]

/-- The square test characterizes the sharp normalized source interval. -/
theorem splits_normalizedBetaTransform_sq_iff {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    (normalizedBetaTransform β ((X - C r) ^ 2)).Splits ↔
      r ∈ Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2) := by
  rw [pow_two, normalizedBetaTransform_pair,
    quadraticPoly_splits_iff_le (by positivity : 0 < 1 + β⁻¹),
    mem_Icc_normalizedBeta_iff hβ]
  have hi := inv_pos.mpr hβ
  constructor <;> intro h <;> nlinarith

/-- Every mixed quadratic test passes on the sharp normalized source domain. -/
theorem splits_normalizedBetaTransform_pair {β r s : ℝ} (hβ : 0 < β)
    (hr : 4 * r ^ 2 + 4 * r ≤ β⁻¹) (hs : 4 * s ^ 2 + 4 * s ≤ β⁻¹) :
    (normalizedBetaTransform β ((X - C r) * (X - C s))).Splits := by
  rw [normalizedBetaTransform_pair, quadraticPoly_splits_iff_le (by positivity : 0 < 1 + β⁻¹)]
  have hi := inv_pos.mpr hβ
  nlinarith [mul_nonneg hi.le (sub_nonneg.mpr hr),
    mul_nonneg hi.le (sub_nonneg.mpr hs), mul_nonneg hi.le (sq_nonneg (r - s)),
    sq_nonneg (r - s)]

/-- The image of a same-side exceptional pair lies in the admissible kernel interval. -/
theorem isRealRootedIn_normalizedBetaTransform_pair {β r s : ℝ} (hβ : 0 < β)
    (hr : 4 * r ^ 2 + 4 * r ≤ β⁻¹) (hs : 4 * s ^ 2 + 4 * s ≤ β⁻¹)
    (hside : (0 < r ∧ 0 < s) ∨ (r < -1 ∧ s < -1)) :
    IsRealRootedIn (Icc (-1) 0)
      (normalizedBetaTransform β ((X - C r) * (X - C s))) := by
  have ha : 0 < 1 + β⁻¹ := by positivity
  have hn : (C (1 + β⁻¹) * X ^ 2 + C (β⁻¹ - r - s) * X + C (r * s) : ℝ[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 1) (by rw [natDegree_quadratic ha.ne']; norm_num)
  have hb : 0 ≤ β⁻¹ - r - s ∧ β⁻¹ - r - s ≤ 2 * (1 + β⁻¹) := by
    rcases hside with ⟨hr0, hs0⟩ | ⟨hr0, hs0⟩
    · constructor <;> nlinarith [sq_nonneg r, sq_nonneg s, inv_pos.mpr hβ]
    · have hrr : 0 ≤ r * (r + 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hss : 0 ≤ s * (s + 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      constructor <;> nlinarith [inv_pos.mpr hβ]
  have hc : 0 ≤ r * s := by rcases hside with h | h <;> nlinarith [h.1, h.2]
  have he : β⁻¹ - r - s ≤ 1 + β⁻¹ + r * s := by
    rcases hside with h | h
    · nlinarith [mul_pos h.1 h.2]
    · nlinarith [mul_pos_of_neg_of_neg (show r + 1 < 0 by linarith [h.1])
        (show s + 1 < 0 by linarith [h.2])]
  refine ⟨by rwa [normalizedBetaTransform_pair],
    splits_normalizedBetaTransform_pair hβ hr hs, ?_⟩
  intro x hx
  rw [normalizedBetaTransform_pair] at hx
  have hroot := (mem_roots hn).mp hx
  have hx0 : (1 + β⁻¹) * x ^ 2 + (β⁻¹ - r - s) * x + r * s = 0 := by
    simpa only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] using hroot
  constructor
  · by_contra h
    have hx1 : x < -1 := lt_of_not_ge h
    have hm : 0 < (x + 1) * ((1 + β⁻¹) * (x - 1) + (β⁻¹ - r - s)) :=
      mul_pos_of_neg_of_neg (by linarith) (by
        have ht := mul_neg_of_pos_of_neg ha (show x + 1 < 0 by linarith)
        linarith [hb.2])
    nlinarith
  · by_contra h
    have hx1 : 0 < x := lt_of_not_ge h
    nlinarith [mul_nonneg hb.1 hx1.le, mul_pos ha (sq_pos_of_pos hx1)]

end RealRooted
