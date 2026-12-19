module

public import RealRooted.PFPolynomial
public import RealRooted.PolynomialValueEulerNumerator
import RealRooted.PolyaFrequencyConvolution.Basic
public import RealRooted.PolyaFrequencyConvolution.InverseOneSubPow

/-!
# Pólya-frequency consequence of an Euler-numerator certificate

This file turns a PF certificate for the canonical Euler numerator of a
polynomial-value sequence into a PF certificate for the sequence itself.
-/

public section

open Polynomial

namespace RealRooted

/-- Polynomial values are the Cauchy convolution of the coefficients of their
canonical Euler numerator with the appropriate inverse-power kernel. -/
theorem polynomialValueSeq_eq_eulerNumeratorCoeff_convolution (p : ℝ[X]) :
    polynomialValueSeq p =
      natCauchyConvolution (fun n => (polynomialValueEulerNumerator p).coeff n)
        (invOneSubPowCoeff p.natDegree) := by
  funext n
  have h := congrArg (PowerSeries.coeff n)
    (polynomialValueSeries_eq_eulerNumerator_mul_invOneSubPow p)
  rw [PowerSeries.coeff_mk, coeff_mul_eq_natCauchyConvolution] at h
  simpa only [Polynomial.coeff_coe, coeff_invOneSubPow_val_succ] using h

/-- Evaluation of a polynomial in the nonnegative integers in the binomial
basis determined by the coefficients of its canonical Euler numerator. -/
theorem eval_nat_eq_sum_eulerNumerator_coeff_mul_choose (p : ℝ[X]) (t : ℕ) :
    p.eval (t : ℝ) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (polynomialValueEulerNumerator p).coeff i *
          (Nat.choose (t + p.natDegree - i) p.natDegree : ℝ) := by
  have hconv := congrFun
    (polynomialValueSeq_eq_eulerNumeratorCoeff_convolution p) t
  change p.eval (t : ℝ) = _ at hconv
  rw [hconv]
  unfold natCauchyConvolution invOneSubPowCoeff
  let f (i : ℕ) : ℝ :=
    (polynomialValueEulerNumerator p).coeff i * (Nat.choose (t + p.natDegree - i) p.natDegree : ℝ)
  have hz (i : ℕ) (h : p.natDegree < i ∨ t < i) : f i = 0 := by
    by_cases hD : p.natDegree < i
    · exact mul_eq_zero_of_left (coeff_eq_zero_of_natDegree_lt
        ((natDegree_polynomialValueEulerNumerator_le p).trans_lt hD)) _
    · have : t + p.natDegree - i < p.natDegree := by have := h.resolve_left hD; lia
      simp [f, Nat.choose_eq_zero_of_lt this]
  have hS (k : ℕ) (hk : k ≤ p.natDegree + t) (hk0 : ∀ i, k < i → f i = 0) :
      ∑ i ∈ Finset.range (k + 1), f i = ∑ i ∈ Finset.range (p.natDegree + t + 1), f i :=
    Finset.sum_subset (Finset.range_subset_range.2 (by lia)) fun i _ hi =>
      hk0 i (by simpa using hi)
  calc _ = ∑ i ∈ Finset.range (t + 1), f i := Finset.sum_congr rfl fun i hi => by
        rw [show p.natDegree + (t - i) = t + p.natDegree - i by
          have := Finset.mem_range.mp hi; lia]
    _ = ∑ i ∈ Finset.range (p.natDegree + t + 1), f i := hS t (by lia) fun i hi => hz i (.inr hi)
    _ = _ := (hS p.natDegree (by lia) fun i hi => hz i (.inl hi)).symm

/-- A PF canonical Euler numerator certifies that the associated
polynomial-value sequence is PF. -/
theorem isPolyaFreqSeq_polynomialValueSeq_of_eulerNumerator
    {p : ℝ[X]} (h : IsPFPolynomial (polynomialValueEulerNumerator p)) :
    IsPolyaFreqSeq (polynomialValueSeq p) := by
  rw [polynomialValueSeq_eq_eulerNumeratorCoeff_convolution]
  exact h.to_sequence.natCauchyConvolution
    (invOneSubPowCoeff_isPolyaFreqSeq p.natDegree)

end RealRooted
