module

public import RealRooted.BinomialConvolution
public import RealRooted.ExponentialRows.Insertion
public import RealRooted.ExponentialRows.SubstitutionKernel
import Mathlib.RingTheory.PowerSeries.Exp
import RealRooted.Mathlib.RingTheory.PowerSeries.ExponentialSubstitution

/-!
# Exponential generating functions of binomial convolutions

Multiplication of rescaled exponential generating functions realizes the
existing weighted row convolution. In particular exponential kernels add
their marked symbols. Source: RealRooted #2360, exponential generating
function identities for convolution and unequal-scale Bell maps.
-/

public section

open Polynomial Finset
open RealRooted.ExponentialRows

namespace RealRooted

/-- Rescaling an EGF multiplies its `n`th factorial coefficient by the
`n`th power of the scale. -/
theorem factorialCoeff_rescale (F : PowerSeries ℝ[X]) (a : ℝ) (n : ℕ) :
    factorialCoeff (PowerSeries.rescale (C a) F) n = C (a ^ n) * factorialCoeff F n := by
  rw [factorialCoeff, PowerSeries.coeff_rescale, factorialCoeff, map_pow]
  ring

/-- Weighted binomial convolution is multiplication of rescaled EGFs. -/
theorem binomialConvolution_factorialCoeff (F G : PowerSeries ℝ[X]) (a b : ℝ) (n : ℕ) :
    binomialConvolution (factorialCoeff F) (factorialCoeff G) a b n =
      factorialCoeff (PowerSeries.rescale (C a) F * PowerSeries.rescale (C b) G) n := by
  rw [factorialCoeff_mul, binomialConvolution]
  apply sum_congr rfl
  intro k _
  rw [factorialCoeff_rescale, factorialCoeff_rescale]
  simp only [map_mul]
  ring

/-- Unscaled binomial convolution of exponential kernel rows adds the two
marked series. Scales may already be incorporated in those series. -/
theorem binomialConvolution_exponentialKernelRow {F G : PowerSeries ℝ}
    (hF : PowerSeries.constantCoeff F = 0) (hG : PowerSeries.constantCoeff G = 0) (n : ℕ) :
    binomialConvolution (exponentialKernelRow F) (exponentialKernelRow G) 1 1 n =
      exponentialKernelRow (F + G) n := by
  change binomialConvolution (factorialCoeff (exponentialKernel F))
    (factorialCoeff (exponentialKernel G)) 1 1 n = factorialCoeff (exponentialKernel (F + G)) n
  have he : exponentialKernel F * exponentialKernel G = exponentialKernel (F + G) := by
    rw [exponentialKernel, exponentialKernel, exponentialKernel,
      ← PowerSeries.subst_exp_add (constantCoeff_kernelArgument hF)
        (constantCoeff_kernelArgument hG)]
    congr 1
    rw [map_add, mul_add]
  have h := binomialConvolution_factorialCoeff (exponentialKernel F) (exponentialKernel G) 1 1 n
  simpa only [map_one, PowerSeries.rescale_one, RingHom.id_apply, he] using h

end RealRooted
