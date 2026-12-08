module

import RealRooted.BinomialConvolutionDomains
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
public import RealRooted.RootLocation.Basic
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.BinomialConvolutionPreservation
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.KernelInterlacing
import RealRooted.GarloffWagner.KreinData
import RealRooted.GarloffWagner.KreinExpansion
import RealRooted.Linear
import RealRooted.WeightedSum
import RealRooted.Interlacing.Euclid
import RealRooted.Interlacing.OuterDifference

/-!
# Directed interlacing on the canonical admissible domain

The positive Krein expansion reduces a pair to the right polynomial and its
single-root deletions. The associative product functional calculus and the
admissible fixed-kernel theorem send each deletion before the right image.
This proof includes repeated roots, common roots and constant pairs.

Source: unpublished manuscript, RealRooted #2360, directed interlacing of
canonical derivative sequence maps.
-/

public section

open Polynomial Set

namespace RealRooted.CanonicalDerivative

/-- Canonical derivative rows have their prescribed degree and positive
leading coefficient for every quadratic weight with nonnegative quadratic coefficient. -/
theorem rows_degree_leadingCoeff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (n : ℕ) :
    (derivProductPow (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X n).natDegree = n ∧
      HasPosLeadingCoeff
        (derivProductPow (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X n) := by
  have hw : (C A * X ^ 2 + C B * X + C D : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hc : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hnonneg := assocCoeff_nonneg (inv_nonneg.mpr hθ.le) hA
  constructor
  · simpa only [natDegree_X, mul_one] using
      natDegree_derivProductPow hw (hc.symm ▸ hA) (assocCoeff_zero _ _) hnonneg X_ne_zero n
  · induction n with
    | zero => simp [HasPosLeadingCoeff]
    | succ n ih =>
        rw [derivProductPow_succ]
        exact leadingCoeff_derivProduct_pos hw (hc.symm ▸ hA) (assocCoeff_zero _ _) hnonneg
          X_ne_zero ih.ne_zero (by simp) ih

/-- Positive leading coefficients are retained by a canonical derivative map. -/
theorem hasPosLeadingCoeff_map {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    {p : ℝ[X]} (hp : HasPosLeadingCoeff p) : HasPosLeadingCoeff
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p) := by
  have hd := basisTransform_degree_leadingCoeff (N := p.natDegree)
    (fun k _ => rows_degree_leadingCoeff (B := B) (D := D) hθ hA k) hp.ne_zero le_rfl
  change 0 < (basisTransform _ p).leadingCoeff
  rw [hd.2.2]
  exact mul_pos hp (rows_degree_leadingCoeff hθ hA p.natDegree).2

/-- Admissible canonical derivative maps preserve directed weak interlacing.
Only the right polynomial needs to lie in the admissible root region. -/
theorem strictInterl {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hfpos : HasPosLeadingCoeff f) (hgpos : HasPosLeadingCoeff g)
    (hg : IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0} g) :
    StrictInterl
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X f)
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X g) := by
  let T := derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X
  have hw : (C A * X ^ 2 + C B * X + C D : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hc : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hpos : ∀ q : ℝ[X], HasPosLeadingCoeff q → HasPosLeadingCoeff (T q) := by
    intro q hq
    exact hasPosLeadingCoeff_map hθ hA hq
  have hsum : ∀ q : ℝ[X], IsKreinSummand g q → StrictInterl (T q) (T g) := by
    intro q hq
    rcases hq with rfl | ⟨u, hq⟩
    · have h := isRealRootedIn_nonpos hθ hA hg
      exact StrictInterl.refl h.ne_zero h.splits
    · have hqroot : IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0} q := by
        rw [hq] at hg
        exact (IsRealRootedIn.mul_iff.mp hg).2
      have hqimage := isRealRootedIn_nonpos hθ hA hqroot
      have hset : {r | (C A * X ^ 2 + C B * X + C D : ℝ[X]).eval r ≤ 0} =
          {r | A * r ^ 2 + B * r + D ≤ 0} := by
        ext r
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have hi := (interlaces_one_linear (p := X - C u) (by simp)).toStrictInterl.assocProduct
        (inv_pos.mpr hθ) hw (hc.symm ▸ hA) (hset.symm ▸ hqimage)
      change StrictInterl (T q) (T g)
      dsimp only [T]
      rw [hq, derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _)]
      rw [assocProduct, assocProduct, derivProduct_one_right_of_zero_eq_one (assocCoeff_zero _ _),
        derivProduct_comm] at hi
      simpa only [hc] using hi
  obtain ⟨l, hfl, hnonneg, hsummand, hex⟩ := hfg.exists_kreinSummandExpansion hfpos hgpos
  change StrictInterl (T f) (T g)
  rw [hfl, map_weightedSum]
  apply StrictInterl.weightedSum_right_of_nonneg
  · intro ap hap
    obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hap
    exact hnonneg bp hbp
  · intro ap hap
    obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hap
    exact hsum bp.2 (hsummand bp hbp)
  · intro ap hap
    obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hap
    exact hpos bp.2 ((hsummand bp hbp).hasPosLeadingCoeff hgpos)
  · obtain ⟨ap, hap, hapos⟩ := hex
    exact ⟨(ap.1, T ap.2), List.mem_map.mpr ⟨ap, hap, rfl⟩, hapos⟩

/-- Directed weak-interlacing preservation has exactly the source domain `w ≤ 0`,
for arbitrary source sets and positive-leading inputs. -/
theorem forall_strictInterl_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (J : Set ℝ) :
    (∀ f g : ℝ[X], IsRealRootedIn J f → IsRealRootedIn J g →
      HasPosLeadingCoeff f → HasPosLeadingCoeff g → StrictInterl f g →
      StrictInterl
        (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X f)
        (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X g)) ↔
      J ⊆ {r | A * r ^ 2 + B * r + D ≤ 0} := by
  constructor
  · intro h r hr
    have hp : IsRealRootedIn J (X - C r) := IsRealRootedIn.X_sub_C hr
    have hpos : HasPosLeadingCoeff (X - C r) := hasPosLeadingCoeff_X_sub_C r
    have hpos2 : HasPosLeadingCoeff ((X - C r) ^ 2) := by
      change 0 < ((X - C r) ^ 2).leadingCoeff
      rw [((monic_X_sub_C r).pow 2).leadingCoeff]
      exact zero_lt_one
    have hi : StrictInterl (X - C r) ((X - C r) ^ 2) := by
      simpa only [mul_one, pow_two] using
        (interlaces_one_linear (p := X - C r) (by simp)).toStrictInterl.mul_both_of_splits
          hp.splits hp.ne_zero
    have him := h _ _ hp (hp.pow 2) hpos hpos2 hi
    have hc : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
    have he := hasPosLeadingCoeff_map (B := B) (D := D) hθ hA hpos2
    rw [derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at him
    have hs := him.eval_mul_derivative_nonpos_of_left_root hpos he
      (r := r) (by simp [IsRoot.def])
    have hpair := pair (C A * X ^ 2 + C B * X + C D) θ r r
    rw [hc] at hpair
    rw [show (X - C r) ^ 2 = (X - C r) * (X - C r) by ring, hpair] at hs
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, mul_one,
      zero_add, eval_pow] at hs
    exact nonpos_of_mul_nonpos_right hs (inv_pos.mpr hθ)
  · intro h f g _ hg hfpos hgpos hfg
    exact strictInterl hθ hA hfg hfpos hgpos (hg.mono h)

end RealRooted.CanonicalDerivative
