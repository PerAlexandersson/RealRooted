module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.LeakeRyderPinchingBounds
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.Stability
import TauCeti.Topology.Algebra.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Continuous pinching deformations

We prove Leake--Ryder, *On the Further Structure of the Finite Free
Convolutions*, arXiv:1811.06382v1, Corollary 4.3: a pinching parameter
preserves the largest convolution root. We also obtain a greatest such
parameter, as used in Proposition 4.4. The argument includes repeated roots
and deficient degree of the pinched input.
-/

public section

open Polynomial Filter Topology Set

namespace RealRooted

/-- Coefficientwise continuous inputs give coefficientwise continuous finite
free additive convolution. No degree or splitting hypothesis is necessary. -/
theorem continuous_coeff_finiteFreeAdditiveConvolution
    {B : Type*} [TopologicalSpace B] (n : ℕ) {P Q : B → ℝ[X]}
    (hP : ∀ i ≤ n, Continuous (fun x => (P x).coeff i))
    (hQ : ∀ i ≤ n, Continuous (fun x => (Q x).coeff i)) (j : ℕ) :
    Continuous (fun x => (finiteFreeAdditiveConvolution n (P x) (Q x)).coeff j) := by
  simp only [coeff_finiteFreeAdditiveConvolution]
  split_ifs with hj
  · unfold finiteFreeAdditiveConvolutionCoeff
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (hP _ (Nat.sub_le _ _))).mul (hQ _ (Nat.sub_le _ _))
  · exact continuous_const

namespace LeakeRyder

/-- The coefficients of the polynomial obtained by moving two roots together
are continuous functions of the common root. -/
theorem continuous_coeff_pinching (h : ℝ[X]) (i : ℕ) :
    Continuous (fun μ : ℝ => ((X - C μ) ^ 2 * h).coeff i) := by
  have hlin (i : ℕ) : Continuous (fun μ : ℝ => (X - C μ : ℝ[X]).coeff i) := by
    simp only [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  apply continuous_iff_continuousAt.mpr
  intro μ
  simp only [pow_two]
  apply continuousAt_coeff_mul
  · intro j _
    exact continuousAt_coeff_mul (fun k _ => (hlin k).continuousAt)
      (fun k _ => (hlin k).continuousAt)
  · intro j _
    exact continuousAt_const

/-- Coefficients remain continuous after convolving a pinching deformation with
a fixed polynomial. No degree or splitting hypothesis is needed. -/
theorem continuous_coeff_convolution_pinching (n : ℕ) (h r : ℝ[X]) (i : ℕ) :
    Continuous (fun μ : ℝ =>
      (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r).coeff i) :=
  continuous_coeff_finiteFreeAdditiveConvolution n
    (P := fun μ : ℝ => (X - C μ) ^ 2 * h) (Q := fun _ => r)
    (fun j _ => continuous_coeff_pinching h j) (fun _ _ => continuous_const) i

/-- The largest convolution root varies continuously when the two selected
roots move together. The convolution kernel has full ambient degree. -/
theorem continuous_largestRoot_convolution_pinching
    {n : ℕ} {h r : ℝ[X]} (hh : h ≠ 0) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) :
    Continuous (fun μ : ℝ =>
      largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r)) := by
  have hcoeff := continuous_coeff_pinching h
  have hdeg (μ : ℝ) : ((X - C μ) ^ 2 * h).natDegree = h.natDegree + 2 := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hh,
      natDegree_pow, natDegree_X_sub_C]
    lia
  have hne (μ : ℝ) : (X - C μ) ^ 2 * h ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hh
  have houtdeg (μ : ℝ) :
      (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r).degree =
        (h.natDegree + 2 : ℕ) := by
    rw [degree_eq_natDegree (finiteFreeAdditiveConvolution_ne_zero_right
      (by rw [hdeg]; exact hhn) (hne μ) hr.ne_zero hrn),
      natDegree_finiteFreeAdditiveConvolution_right_eq
        (by rw [hdeg]; exact hhn) (hne μ) hr hrn, hdeg]
  have houts (μ : ℝ) := splits_finiteFreeAdditiveConvolution n
    (((Splits.X_sub_C μ).pow 2).mul hhs) hrs (by rw [hdeg]; exact hhn) hrn.le
  have houtcoeff := continuous_coeff_finiteFreeAdditiveConvolution n
    (P := fun μ : ℝ => (X - C μ) ^ 2 * h) (Q := fun _ => r)
    (fun i _ => hcoeff i) (fun _ _ => continuous_const)
  exact continuous_iff_continuousAt.mpr fun μ => continuousAt_largestRoot (by lia)
    (fun i _ => (houtcoeff i).continuousAt) (Eventually.of_forall houtdeg)
    (Eventually.of_forall houts)

/-- A pinching parameter preserves the largest convolution root
(Leake--Ryder, Corollary 4.3). -/
theorem exists_pinching_largestRoot_eq
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    ∃ μ ∈ Icc ((a + b) / 2) b,
      largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) =
        largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) := by
  exact intermediate_value_Icc (by linarith : (a + b) / 2 ≤ b)
    (continuous_largestRoot_convolution_pinching hh.ne_zero hhs hr hrs hrn hhn).continuousOn
    ⟨largestRoot_convolution_pinching_midpoint_le hh hhs hr hrs hrn hhn a b,
      largestRoot_convolution_le_pinching_right hh hhs hr hrs hrn hhn hab⟩

/-- There is a greatest pinching parameter preserving the largest convolution
root. This gives the parameter chosen before Leake--Ryder, Proposition 4.4. -/
theorem exists_isGreatest_pinching_largestRoot_eq
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    ∃ μ, IsGreatest
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r)} μ := by
  have hc := continuous_largestRoot_convolution_pinching hh.ne_zero hhs hr hrs hrn hhn
  have hcompact : IsCompact
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r)} :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  exact hcompact.exists_isGreatest (exists_pinching_largestRoot_eq hh hhs hr hrs hrn hhn hab)

end LeakeRyder

end RealRooted
