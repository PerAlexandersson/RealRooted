module

import RealRooted.BinomialConvolutionDomains
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerCriticalPoints
import RealRooted.DerivativeProduct.ProductPowerPairLocation
import RealRooted.QuadraticRoot
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact source domains for upward quadratic derivative weights

The middle-level criterion for associative product powers reduces arbitrary
source degrees to linear and mixed quadratic tests. This proves the source
classification for every upward quadratic, including double roots and weights
with no real roots. Source: unpublished manuscript, RealRooted #2360,
canonical derivative recurrences and exact domains.
-/

public section

open Polynomial Set

namespace RealRooted.CanonicalDerivative

private theorem mixed_splits {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    {r s : ℝ} (hr : 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D)
    (hs : 4 * θ * (A * s ^ 2 + B * s + D) ≤ B ^ 2 - 4 * A * D) :
    (assocProduct θ⁻¹ (C A * X ^ 2 + C B * X + C D) (X - C r) (X - C s)).Splits := by
  have hw : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hp := pair (C A * X ^ 2 + C B * X + C D) θ r s
  rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at hp
  change (derivProduct _ _ _ _).Splits
  rw [hp]
  have he : (X - C r) * (X - C s) + C θ⁻¹ * (C A * X ^ 2 + C B * X + C D) =
      C (1 + θ⁻¹ * A) * X ^ 2 + C (θ⁻¹ * B - r - s) * X + C (r * s + θ⁻¹ * D) := by
    simp only [map_add, map_sub, map_mul, map_one]
    ring
  rw [he, quadraticPoly_splits_iff_le (by positivity : 0 < 1 + θ⁻¹ * A)]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hid : θ ^ 2 * ((θ⁻¹ * B - r - s) ^ 2 -
      4 * (1 + θ⁻¹ * A) * (r * s + θ⁻¹ * D)) =
      (B ^ 2 - 4 * A * D - 4 * θ * (A * r ^ 2 + B * r + D)) / 2 +
      (B ^ 2 - 4 * A * D - 4 * θ * (A * s ^ 2 + B * s + D)) / 2 +
      θ * (θ + 2 * A) * (r - s) ^ 2 := by
    field_simp
    ring
  have hnonneg : 0 ≤ θ ^ 2 * ((θ⁻¹ * B - r - s) ^ 2 -
      4 * (1 + θ⁻¹ * A) * (r * s + θ⁻¹ * D)) := by
    rw [hid]
    exact add_nonneg (add_nonneg (div_nonneg (sub_nonneg.mpr hr) (by norm_num))
      (div_nonneg (sub_nonneg.mpr hs) (by norm_num)))
      (mul_nonneg (mul_nonneg hθ.le (by positivity)) (sq_nonneg _))
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_pos hθ)).mp hnonneg)

private theorem source_ordConnected {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) :
    ({r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} : Set ℝ).OrdConnected := by
  have he : {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} =
      {r | A * r ^ 2 + B * r + (D - (B ^ 2 - 4 * A * D) / (4 * θ)) ≤ 0} := by
    ext r
    simp only [mem_ofPred_eq]
    rw [show A * r ^ 2 + B * r + (D - (B ^ 2 - 4 * A * D) / (4 * θ)) =
      (A * r ^ 2 + B * r + D) - (B ^ 2 - 4 * A * D) / (4 * θ) by ring,
      sub_nonpos, le_div_iff₀ (by positivity : 0 < 4 * θ)]
    constructor <;> intro h <;> nlinarith
  rw [he]
  exact ordConnected_nonpos hA

private theorem compact_source_suffices {θ A B D u v : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (huv : u ≤ v)
    (hW : {r | (C A * X ^ 2 + C B * X + C D : ℝ[X]).eval r ≤ 0} = Icc u v)
    {p : ℝ[X]}
    (hp : IsRealRootedIn
      {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} p) :
    IsRealRootedIn univ
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p) := by
  have hw : (C A * X ^ 2 + C B * X + C D : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hc : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hpair := fun r hr s hs => mixed_splits (B := B) (D := D) hθ hA (r := r) (s := s) hr hs
  have htest : ∀ q : ℝ[X], IsRealRootedIn
      {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} q →
      q.natDegree ≤ 2 → IsRealRootedIn univ
        (derivProductPowMap (C A * X ^ 2 + C B * X + C D)
          (assocCoeff θ⁻¹ ((C A * X ^ 2 + C B * X + C D).coeff 2)) X q) := by
    intro q hq hqd
    have hd := natDegree_derivProductPowMap (g := X) hw (hc.symm ▸ hA) (assocCoeff_zero _ _)
      (assocCoeff_nonneg (inv_nonneg.mpr hθ.le) (hc.symm ▸ hA)) (by simp) hq
    refine IsRealRootedIn.univ_iff.mpr ⟨hd.1, ?_⟩
    rcases lt_or_eq_of_le hqd with hlt | heq
    · exact Splits.of_natDegree_le_one (by rw [hd.2]; simp only [natDegree_X, mul_one]; lia)
    · exact splits_derivProductPowMap_of_quadratic_tests hpair hq heq
  have h := (derivProductPowMap_realRooted_iff_middle_levels (inv_pos.mpr hθ) hw
    (hc.symm ▸ hA) (g := X) (by simp) (source_ordConnected hθ hA) huv hW
    (by simpa only [eval_X] using huv)
    (fun r _ hr => by
      have hr' : u < r ∧ r < v := by simpa only [eval_X, mem_Ioo] using hr
      exact IsRealRootedIn.X_sub_C (show r ∈ Icc u v from ⟨hr'.1.le, hr'.2.le⟩))).mpr htest p hp
  simpa only [hc] using h

/-- The source-set classification for every genuine upward quadratic weight.
Empty and singleton source sets, double roots and irreducible weights are included. -/
theorem forall_splits_quadratic_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p).Splits) ↔
      J ⊆ {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} := by
  refine ⟨source_subset_of_forall_splits hθ hA.le, fun h p hp => ?_⟩
  by_cases hdisc : 0 ≤ B ^ 2 - 4 * A * D
  · obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = B ^ 2 - 4 * A * D :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hdisc⟩
    have h2A : 0 < 2 * A := by positivity
    obtain ⟨u, v, huv, hW⟩ : ∃ u v : ℝ, u ≤ v ∧
        {r | (C A * X ^ 2 + C B * X + C D : ℝ[X]).eval r ≤ 0} = Icc u v := by
      refine ⟨(-B - t) / (2 * A), (-B + t) / (2 * A), div_le_div_of_nonneg_right (by linarith)
        h2A.le, Set.ext fun r => ?_⟩
      simp only [mem_ofPred_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X, mem_Icc,
        div_le_iff₀ h2A, le_div_iff₀ h2A]
      constructor
      · intro hr
        have hsq : (2 * A * r + B) ^ 2 ≤ t ^ 2 := by nlinarith
        constructor <;> nlinarith [abs_le_of_sq_le_sq' hsq ht]
      · intro hr
        nlinarith [mul_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hr.2)]
    exact (compact_source_suffices hθ hA.le huv hW (hp.mono h)).splits
  · have hp0 : p.natDegree = 0 := by
      by_contra hn
      obtain ⟨r, hr⟩ := hp.splits.exists_eval_eq_zero (degree_ne_of_natDegree_ne hn)
      have hsr : 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D := h (hp.mem_of_isRoot hr)
      have hw : 0 < A * r ^ 2 + B * r + D := by nlinarith [sq_nonneg (2 * A * r + B)]
      nlinarith [mul_pos hθ hw]
    rw [eq_C_of_natDegree_eq_zero hp0, derivProductPowMap_C]
    exact Splits.C _

end RealRooted.CanonicalDerivative
