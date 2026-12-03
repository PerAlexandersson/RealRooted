module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.PFPolynomial
public import RealRooted.SimpleRoots
public import RealRooted.Basic.ProperPosition
import RealRooted.DerivativeProduct.PoissonPowerTransforms
import RealRooted.DerivativeProduct.DiamondExamples
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Tactic

/-!
# Affine Bell families and the sharp quadratic Poisson source window

Positive affine kernels give simple negative roots and consecutive strict interlacing in every
degree. For `c X(X + 1)` the maximal source interval is `[-c/4, 0]`.
Source: RealRooted issue #2364, Bell-family and exact source-window examples.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted.Poisson

/-- Positive affine Poisson powers have simple negative roots, consecutive strict
interlacing, and no common roots between consecutive rows, in every degree. -/
theorem starCPow_affine_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let P := derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (C a + C b * X)
    IsPFPolynomial (P n) ∧ HasSimpleRoots (P n) ∧
      (∀ r, (P n).IsRoot r → r < 0) ∧ StrictInterl (P n) (P (n + 1)) ∧
        ∀ r, (P n).IsRoot r → ¬ (P (n + 1)).IsRoot r := by
  exact poisson_affine_recurrence_strict one_pos (fun _ => ha) (fun _ => hb)
    derivProductPow_zero (fun k => by simpa only [one_mul] using starCPow_affine_succ a b k) n

/-- The levels of `c X(X + 1)` have only nonpositive roots exactly for
`r ∈ [-c/4, 0]`. This is a general level criterion, with no bound on source degree. -/
theorem isRealRootedIn_Iic_scaling_level_iff {c r : ℝ} (hc : 0 < c) :
    IsRealRootedIn (Iic 0) (C c * (X * (X + 1)) - C r) ↔ r ∈ Icc (-c / 4) 0 := by
  constructor
  · intro hp
    have hd : (C c * (X * (X + 1)) - C r : ℝ[X]).natDegree = 2 := by
      rw [natDegree_sub_C, natDegree_C_mul hc.ne']
      compute_degree!
    obtain ⟨x, hx⟩ := hp.splits.exists_eval_eq_zero (by
      rw [degree_eq_natDegree hp.ne_zero, hd]
      norm_num)
    have he : c * (x * (x + 1)) = r := by
      simpa only [eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_one, sub_eq_zero] using hx
    have hlc : HasPosLeadingCoeff (C c * (X * (X + 1)) - C r) := by
      change 0 < _
      rw [leadingCoeff, hd]
      simpa only [mul_add, coeff_sub, coeff_C_mul, coeff_add, coeff_mul_X,
        coeff_X_one, coeff_X_of_ne_one (by norm_num : 2 ≠ 1),
        coeff_C_of_ne_zero (by norm_num : 2 ≠ 0),
        coeff_C_of_ne_zero (by norm_num : 1 ≠ 0), add_zero, mul_one, sub_zero] using hc
    have hnn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hp.splits).mpr
      ⟨hlc, fun x hx => hp.mem_of_mem_roots hx⟩).1 0
    simp only [coeff_sub, mul_coeff_zero, coeff_C_zero, coeff_X_zero, zero_mul] at hnn
    exact ⟨by nlinarith [mul_nonneg hc.le (sq_nonneg (x + 1 / 2))], by linarith⟩
  · intro hr
    exact ((RealRooted.isRealRootedIn_scaling_level_iff hc).mpr hr).mono
      (fun _ hx => hx.2)

/-- The exact maximal source interval for the quadratic Poisson sequence map is `[-c/4, 0]`. -/
theorem forall_isRealRootedIn_scaling_starCPowMap_iff {c a b : ℝ} (hc : 0 < c)
    (hab : a ≤ b) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc a b) p → IsRealRootedIn (Iic 0)
      (starCPowMap 1 (C c * (X * (X + 1))) p)) ↔ -c / 4 ≤ a ∧ b ≤ 0 := by
  have hd : (C c * (X * (X + 1)) : ℝ[X]).natDegree ≠ 0 := by
    rw [natDegree_C_mul hc.ne']
    have hw : (X * (X + 1) : ℝ[X]).natDegree = 2 := by compute_degree!
    rw [hw]
    norm_num
  rw [forall_isRealRootedIn_starCPowMap_Icc_iff zero_le_one hd hab,
    isRealRootedIn_Iic_scaling_level_iff hc, isRealRootedIn_Iic_scaling_level_iff hc]
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩,
    fun h => ⟨⟨h.1, hab.trans h.2⟩, ⟨h.1.trans hab, h.2⟩⟩⟩

end RealRooted.Poisson
