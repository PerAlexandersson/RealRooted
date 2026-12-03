module

import RealRooted.BinomialConvolutionDomains
import RealRooted.BinomialConvolutionQuadraticDomains
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.Touchard
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.NarayanaTransformation.Basis
import RealRooted.Transforms.TouchardRootDomain

/-!
# Linear and constant derivative weights

An affine conjugacy identifies every nonconstant linear weight with the
Touchard transform. Together with the upward-quadratic classification this
gives the exact source domain for all quadratic weights with nonnegative
quadratic coefficient, with constant and zero weights included.

Source: unpublished manuscript, RealRooted #2360, exact source domains.
-/

public section

open Polynomial Set

namespace RealRooted.CanonicalDerivative

/-- Affine conjugacy of a linear derivative weight to the Touchard transform.
The dilation may have either sign or vanish. -/
theorem comp_affine_eq_touchard {θ : ℝ} (hθ : θ ≠ 0) (a r : ℝ) (p : ℝ[X]) :
    (derivProductPowMap (C (θ * a) * (X - C r)) (assocCoeff θ⁻¹ 0) X p).comp
      (C a * X + C r) = basisTransform touchard (p.comp (C a * X + C r)) := by
  have hscalar : C θ⁻¹ * C (θ * a) = (C a : ℝ[X]) := by
    rw [← C_mul, inv_mul_cancel_left₀ hθ]
  have hrow : ∀ n : ℕ,
      (derivProductPow (C (θ * a) * (X - C r)) (assocCoeff θ⁻¹ 0) X n).comp
        (C a * X + C r) = basisTransform touchard ((C a * X + C r) ^ n) := by
    intro n
    induction n with
    | zero =>
        simp only [derivProductPow_zero, one_comp, pow_zero]
        rw [show (1 : ℝ[X]) = X ^ 0 by simp, basisTransform_X_pow]
        rfl
    | succ n ih =>
        rw [derivProductPow_succ, derivProduct_X_left (assocCoeff_zero _ _),
          assocCoeff_one, add_comp, mul_comp, X_comp, mul_comp, mul_comp,
          C_comp, mul_comp, C_comp, sub_comp, X_comp, C_comp, ih]
        conv_rhs => rw [pow_succ', add_mul, basisTransform_add]
        rw [show C a * X * (C a * X + C r) ^ n =
          C a * (X * (C a * X + C r) ^ n) by ring,
          basisTransform_touchard_C_mul, basisTransform_touchard_X_mul,
          basisTransform_touchard_C_mul]
        have hder := congrArg derivative ih
        rw [derivative_comp, derivative_add, derivative_C_mul_X, derivative_C,
          add_zero] at hder
        rw [show C a * X + C r - C r = C a * X by ring]
        calc
          _ = (C a * X + C r) * basisTransform touchard ((C a * X + C r) ^ n) +
              C a * X * (C a *
                (derivProductPow (C (θ * a) * (X - C r)) (assocCoeff θ⁻¹ 0) X n).derivative.comp
                  (C a * X + C r)) := by
            rw [← mul_assoc (C θ⁻¹) (C (θ * a)), hscalar]
            ring
          _ = _ := by rw [hder]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_comp, add_comp, basisTransform_add, hp, hq]
  | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, linearMap_C_mul, mul_comp, C_comp,
        derivProductPowMap_X_pow, hrow, mul_comp, C_comp, pow_comp, X_comp,
        basisTransform_touchard_C_mul]

/-- Exact source-domain classification for every nonconstant linear weight. -/
theorem forall_splits_linear_iff {θ B D : ℝ} (hθ : 0 < θ) (hB : B ≠ 0) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (C B * X + C D) (assocCoeff θ⁻¹ 0) X p).Splits) ↔
      J ⊆ {r | 4 * θ * (B * r + D) ≤ B ^ 2} := by
  have hnec := source_subset_of_forall_splits (J := J) (A := 0) (B := B) (D := D) hθ le_rfl
  simp only [map_zero, zero_mul, zero_add, sub_zero, mul_zero] at hnec
  refine ⟨hnec, fun h p hp => ?_⟩
  let a := B / θ
  let r := -D / B
  have ha : a ≠ 0 := div_ne_zero hB hθ.ne'
  have hθa : θ * a = B := by dsimp [a]; field_simp
  have hBr : B * r + D = 0 := by dsimp [r]; field_simp; ring
  have hw : C (θ * a) * (X - C r) = C B * X + C D := by
    rw [hθa, mul_sub, ← C_mul]
    have hr : B * r = -D := by linarith
    rw [hr, map_neg]
    ring
  have hq := hp.comp_C_mul_X_add_C r ha
  have hq' : IsRealRootedIn (Iic (1 / 4)) (p.comp (C a * X + C r)) := by
    apply hq.mono
    intro u hu
    have hbound := h hu
    change 4 * θ * (B * (a * u + r) + D) ≤ B ^ 2 at hbound
    have he : 4 * θ * (B * (a * u + r) + D) = 4 * B ^ 2 * u := by
      calc
        _ = 4 * θ * (B * a * u + (B * r + D)) := by ring
        _ = _ := by rw [hBr]; linear_combination 4 * B * u * hθa
    rw [he] at hbound
    change u ≤ 1 / 4
    nlinarith [sq_pos_of_ne_zero hB]
  have hs := (forall_splits_basisTransform_touchard_iff (Iic (1 / 4))).mpr
    (subset_refl _) _ hq'
  rw [← comp_affine_eq_touchard hθ.ne' a r p, hw] at hs
  exact (splits_iff_comp_splits_of_natDegree_eq_one (natDegree_linear ha)).mpr hs

/-- Exact source-domain classification for constant weights, including zero. -/
theorem forall_splits_constant_iff {θ D : ℝ} (hθ : 0 < θ) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (C D) (assocCoeff θ⁻¹ 0) X p).Splits) ↔
      J ⊆ {_r : ℝ | 4 * θ * D ≤ 0} := by
  have hnec := source_subset_of_forall_splits (J := J) (A := 0) (B := 0) (D := D) hθ le_rfl
  simp only [map_zero, zero_mul, zero_add, add_zero, sub_zero, mul_zero,
    zero_pow two_ne_zero] at hnec
  refine ⟨hnec, fun h p hp => ?_⟩
  by_cases hD : D ≤ 0
  · have hloc : IsRealRootedIn {r | (0 : ℝ) * r ^ 2 + 0 * r + D ≤ 0} p :=
      hp.mono fun _ _ => by simpa only [mem_ofPred_eq, zero_mul, zero_add] using hD
    simpa only [map_zero, zero_mul, zero_add] using (isRealRootedIn_nonpos hθ le_rfl hloc).splits
  · have hJ : J = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hb := h hr
      change 4 * θ * D ≤ 0 at hb
      exact (not_le_of_gt (mul_pos (mul_pos (by norm_num) hθ) (lt_of_not_ge hD))) hb
    have hd : p.natDegree = 0 := by
      by_contra hn
      obtain ⟨r, hr⟩ := hp.splits.exists_eval_eq_zero (degree_ne_of_natDegree_ne hn)
      have := hp.mem_of_isRoot hr
      simp only [hJ, mem_empty_iff_false] at this
    rw [eq_C_of_natDegree_eq_zero hd, derivProductPowMap_C]
    exact Splits.C _

/-- The exact source domain for every weight of degree at most two with
nonnegative quadratic coefficient. Constants and the zero weight are included. -/
theorem forall_splits_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p).Splits) ↔
      J ⊆ {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} := by
  rcases hA.eq_or_lt with hA | hA
  · subst A
    by_cases hB : B = 0
    · subst B
      simpa only [map_zero, zero_mul, mul_zero, zero_add, sub_zero, zero_pow two_ne_zero] using
        forall_splits_constant_iff (D := D) hθ J
    · simpa only [map_zero, zero_mul, mul_zero, zero_add, sub_zero] using
        forall_splits_linear_iff (D := D) hθ hB J
  · exact forall_splits_quadratic_iff hθ hA J

/-- The exact general source domain with nonzero real-rooted outputs, written
as the sublevel set `w ≤ Δ / (4 θ)` from the issue. -/
theorem forall_isRealRootedIn_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p → IsRealRootedIn univ
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p)) ↔
      J ⊆ {r | A * r ^ 2 + B * r + D ≤ (B ^ 2 - 4 * A * D) / (4 * θ)} := by
  have hdomain : (J ⊆ {r | A * r ^ 2 + B * r + D ≤ (B ^ 2 - 4 * A * D) / (4 * θ)}) ↔
      J ⊆ {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} := by
    constructor
    · intro h r hr
      have hd := (le_div_iff₀ (by positivity : 0 < 4 * θ)).mp (h hr)
      change 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D
      nlinarith
    · intro h r hr
      apply (le_div_iff₀ (by positivity : 0 < 4 * θ)).mpr
      have hd := h hr
      change 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D at hd
      nlinarith
  rw [hdomain, ← forall_splits_iff hθ hA J]
  refine ⟨fun h p hp => (h p hp).splits, fun h p hp => ?_⟩
  have hc : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hn := natDegree_derivProductPowMap (g := X) (by compute_degree) (hc.symm ▸ hA)
    (assocCoeff_zero _ _) (assocCoeff_nonneg (inv_nonneg.mpr hθ.le) (hc.symm ▸ hA))
    (by simp) hp
  exact IsRealRootedIn.univ_iff.mpr ⟨by simpa only [hc] using hn.1, h p hp⟩

end RealRooted.CanonicalDerivative
