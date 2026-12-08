module

public import RealRooted.BinomialConvolutionMatching
import RealRooted.BinomialConvolutionMatchingComposition
public import RealRooted.ExponentialRows.SubstitutionKernel
public import RealRooted.PFPolynomial
public import RealRooted.Basic.ProperPosition
public import Mathlib.RingTheory.PowerSeries.Exp
import RealRooted.ExponentialRows.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Unequal-scale Bell preservers

We identify the two-jump kernel with a matching derivative map applied after
the scaled Bell map. Iterating two quadratic maps supplies the four-jump
kernel from RealRooted #2360. All preservation assertions quantify over
arbitrary input polynomials; no finite row checks are used.
-/

@[expose] public section

open Polynomial
open RealRooted.ExponentialRows

noncomputable section

namespace RealRooted

/-- The exponential jump `exp(s z) - 1`, used as a Bell substitution symbol. -/
def bellJump (s : ℝ) : PowerSeries ℝ := PowerSeries.rescale s (PowerSeries.exp ℝ) - 1

/-- An exponential jump has zero constant coefficient. -/
theorem constantCoeff_bellJump (s : ℝ) : PowerSeries.constantCoeff (bellJump s) = 0 := by
  rw [bellJump, map_sub, PowerSeries.constantCoeff_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp only [pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_exp, sub_self]

/-- The exponential jump solves the scaled Bell differential equation. -/
theorem derivative_bellJump (s : ℝ) :
    PowerSeries.derivative (bellJump s) =
      PowerSeries.C s + PowerSeries.C 0 * PowerSeries.X + PowerSeries.C s * bellJump s := by
  rw [bellJump, map_sub, PowerSeries.derivative_one, sub_zero,
    PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul,
    PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    PowerSeries.derivative_exp, PowerSeries.derivative_C_mul_X]
  simp only [map_zero, zero_mul, add_zero]
  ring

/-- Integer multiples of a jump scale are powers of its unshifted exponential. -/
theorem bellJump_nat_mul (s : ℝ) (m : ℕ) :
    bellJump ((m : ℝ) * s) = (bellJump s + 1) ^ m - 1 := by
  have h : PowerSeries.rescale ((m : ℝ) * s) (PowerSeries.exp ℝ) =
      (PowerSeries.rescale s (PowerSeries.exp ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← PowerSeries.exp_mul_exp_eq_exp_add,
          ih, pow_succ]
  simp only [bellJump, sub_add_cancel, h]

/-- The scaled Bell map preserves PF polynomials. -/
theorem IsPFPolynomial.exponentialSubstitution_bellJump {s : ℝ} (hs : 0 ≤ s)
    {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (bellJump s) p) :=
  isPFPolynomial_exponentialSubstitution (constantCoeff_bellJump s) (derivative_bellJump s)
    hs le_rfl hs hp

/-- The scaled Bell map preserves directed weak PF interlacing. -/
theorem Interl.exponentialSubstitution_bellJump {s : ℝ} (hs : 0 ≤ s)
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl (exponentialSubstitution (bellJump s) f) (exponentialSubstitution (bellJump s) g) :=
  interl_exponentialSubstitution (constantCoeff_bellJump s) (derivative_bellJump s)
    hs le_rfl hs hf hg hfg

/-- The two unequal exponential jumps factor through the matching derivative map. -/
theorem exponentialSubstitution_two_bellJumps {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (s : ℝ) :
    exponentialSubstitution (PowerSeries.C θ * bellJump s + PowerSeries.C η * bellJump (2 * s)) =
      (matchingDerivativeMap (θ + 2 * η) η).comp (exponentialSubstitution (bellJump s)) := by
  have ha : θ + 2 * η ≠ 0 := (by positivity : 0 < θ + 2 * η).ne'
  rw [matchingDerivativeMap_comp_exponentialSubstitution ha η (constantCoeff_bellJump s)]
  congr 1
  have h2 := bellJump_nat_mul s 2
  norm_num only [Nat.cast_ofNat] at h2
  rw [h2, map_add, map_mul, map_ofNat]
  ring

/-- Two unequal-scale Bell jumps preserve nonpositive roots in every degree. -/
theorem IsPFPolynomial.exponentialSubstitution_two_bellJumps
    {s θ η : ℝ} (hs : 0 ≤ s) (hθ : 0 < θ) (hη : 0 < η)
    {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution
      (PowerSeries.C θ * bellJump s + PowerSeries.C η * bellJump (2 * s)) p) := by
  rw [RealRooted.exponentialSubstitution_two_bellJumps hθ hη, LinearMap.comp_apply]
  exact (hp.exponentialSubstitution_bellJump hs).matchingDerivativeMap (by positivity) hη.le

/-- Two unequal-scale Bell jumps preserve directed weak interlacing. -/
theorem Interl.exponentialSubstitution_two_bellJumps
    {s θ η : ℝ} (hs : 0 ≤ s) (hθ : 0 < θ) (hη : 0 < η)
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl
      (exponentialSubstitution
        (PowerSeries.C θ * bellJump s + PowerSeries.C η * bellJump (2 * s)) f)
      (exponentialSubstitution
        (PowerSeries.C θ * bellJump s + PowerSeries.C η * bellJump (2 * s)) g) := by
  rw [RealRooted.exponentialSubstitution_two_bellJumps hθ hη,
    LinearMap.comp_apply, LinearMap.comp_apply]
  exact (hfg.exponentialSubstitution_bellJump hs hf hg).matchingDerivativeMap
    (by positivity) hη.le (hf.exponentialSubstitution_bellJump hs)
      (hg.exponentialSubstitution_bellJump hs)

/-- The four-jump symbol factors through the two quadratic maps from the issue. -/
theorem exponentialSubstitution_four_bellJumps (s : ℝ) :
    exponentialSubstitution (bellJump s + 2 * bellJump (2 * s) +
      2 * bellJump (3 * s) + bellJump (4 * s)) =
      (matchingDerivativeMap 5 1).comp
        ((matchingDerivativeMap 3 1).comp (exponentialSubstitution (bellJump s))) := by
  have h0 := constantCoeff_bellJump s
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.C 3 * bellJump s + PowerSeries.C 1 * bellJump s ^ 2) = 0 := by
    simp [h0]
  rw [matchingDerivativeMap_comp_exponentialSubstitution (by norm_num : (3 : ℝ) ≠ 0) 1 h0,
    matchingDerivativeMap_comp_exponentialSubstitution (by norm_num : (5 : ℝ) ≠ 0) 1 h1]
  congr 1
  have h2 := bellJump_nat_mul s 2
  have h3 := bellJump_nat_mul s 3
  have h4 := bellJump_nat_mul s 4
  norm_num only [Nat.cast_ofNat] at h2 h3 h4
  rw [h2, h3, h4]
  norm_num only [map_ofNat, map_one]
  ring

/-- The four unequal jump scales preserve PF polynomials in every degree. -/
theorem IsPFPolynomial.exponentialSubstitution_four_bellJumps
    {s : ℝ} (hs : 0 ≤ s) {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (bellJump s + 2 * bellJump (2 * s) +
      2 * bellJump (3 * s) + bellJump (4 * s)) p) := by
  rw [RealRooted.exponentialSubstitution_four_bellJumps, LinearMap.comp_apply, LinearMap.comp_apply]
  exact ((hp.exponentialSubstitution_bellJump hs).matchingDerivativeMap
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 1)).matchingDerivativeMap
      (by norm_num) (by norm_num)

/-- The four unequal jump scales preserve directed weak interlacing. -/
theorem Interl.exponentialSubstitution_four_bellJumps
    {s : ℝ} (hs : 0 ≤ s) {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g)
    (hfg : Interl f g) :
    Interl (exponentialSubstitution (bellJump s + 2 * bellJump (2 * s) +
      2 * bellJump (3 * s) + bellJump (4 * s)) f)
      (exponentialSubstitution (bellJump s + 2 * bellJump (2 * s) +
        2 * bellJump (3 * s) + bellJump (4 * s)) g) := by
  rw [RealRooted.exponentialSubstitution_four_bellJumps,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have hfB := hf.exponentialSubstitution_bellJump hs
  have hgB := hg.exponentialSubstitution_bellJump hs
  have hi := (hfg.exponentialSubstitution_bellJump hs hf hg).matchingDerivativeMap
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 1) hfB hgB
  exact hi.matchingDerivativeMap (by norm_num) (by norm_num)
    (hfB.matchingDerivativeMap (by norm_num : (0 : ℝ) < 3) (by norm_num))
    (hgB.matchingDerivativeMap (by norm_num : (0 : ℝ) < 3) (by norm_num))

end RealRooted
