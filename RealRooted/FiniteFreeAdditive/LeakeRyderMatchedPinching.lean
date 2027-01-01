module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.LeakeRyderDeformation
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderPinchingBounds
import RealRooted.FiniteFreeAdditive.LeakeRyderPinchingKernel
import RealRooted.FiniteFreeAdditive.LeakeRyderRemainder
import RealRooted.FiniteFreeAdditive.LeakeRyderInterlacing
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# A pinching decomposition with matching largest roots

This module proves Leake--Ryder, *On the Further Structure of the Finite Free
Convolutions*, arXiv:1811.06382v1, Proposition 4.4. The maximal matching
parameter is strictly above the midpoint. Both summands then have the same
largest convolution root as the original polynomial. The argument is the
operator-independent kernel `midpoint_lt_and_largestRoot_eq_of_isGreatest`,
whose midpoint exclusion uses the second-coefficient bound at a degree drop
rather than an informal claim about an escaping root.
-/

public section

open Polynomial Filter Topology Set

namespace RealRooted.LeakeRyder

/-- The remainder coefficients vary continuously through the midpoint, even
though the remainder loses one degree there. -/
private theorem continuous_coeff_convolution_pinching_difference
    (n : ℕ) (h r : ℝ[X]) (a b : ℝ) (i : ℕ) :
    Continuous (fun μ : ℝ => (finiteFreeAdditiveConvolution n
      ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r).coeff i) := by
  simp only [finiteFreeAdditiveConvolution_sub_left, coeff_sub]
  exact continuous_const.sub (continuous_coeff_convolution_pinching n h r i)

/-- At the midpoint the convolution of the remainder loses one degree and
has negative leading coefficient when the selected roots are distinct. -/
private theorem convolution_pinching_midpoint_degree_leadingCoeff
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hr : r.Monic) (hrn : r.natDegree = n) (hhn : h.natDegree + 2 ≤ n)
    {a b : ℝ} (hab : a < b) :
    (finiteFreeAdditiveConvolution n
      ((X - C a) * (X - C b) * h - (X - C ((a + b) / 2)) ^ 2 * h) r).natDegree =
        h.natDegree ∧
      (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C ((a + b) / 2)) ^ 2 * h) r).leadingCoeff < 0 := by
  have hprops := pinching_difference_midpoint_natDegree hh hab
  have hdeg : ((X - C a) * (X - C b) * h -
      (X - C ((a + b) / 2)) ^ 2 * h).natDegree ≤ n := by rw [hprops.2.1]; lia
  constructor
  · rw [natDegree_finiteFreeAdditiveConvolution_right_eq hdeg hprops.1 hr hrn, hprops.2.1]
  · rw [leadingCoeff_finiteFreeAdditiveConvolution_right hdeg hprops.1 hr hrn]
    exact hprops.2.2

/-- At the upper endpoint the remainder's convolution roots are bounded by
those of the original convolution, by deletion of a selected root. -/
private theorem pinching_right_roots_le
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b : ℝ} (hab : a < b) :
    ∀ z ∈ (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C b) ^ 2 * h) r).roots,
      z ≤ largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) := by
  have heq : (X - C a) * (X - C b) * h - (X - C b) ^ 2 * h =
      C (b - a) * ((X - C b) * h) := by
    rw [map_sub]
    ring
  rw [heq, finiteFreeAdditiveConvolution_C_mul_left, roots_C_mul _ (sub_ne_zero.mpr hab.ne')]
  have hdeg : ((X - C b) * h).natDegree = h.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero b) hh.ne_zero, natDegree_X_sub_C, add_comm]
  have hinter := interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C
    (mul_ne_zero (X_sub_C_ne_zero b) hh.ne_zero) ((Splits.X_sub_C b).mul hhs)
    hr.ne_zero hrs (by rw [hdeg]; lia) hrn.le (by rw [hrn]; lia) a
  simpa only [mul_assoc] using hinter.toStrictInterl.roots_le_of_right
    (fun _ hz => le_largestRoot hz)

/-- A convolution of a pinching polynomial vanishes at its largest root. -/
private theorem eval_largestRoot_convolution_pinching
    {n : ℕ} {h r : ℝ[X]} (hh : h ≠ 0) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) (x y : ℝ) :
    (finiteFreeAdditiveConvolution n ((X - C x) * (X - C y) * h) r).eval
      (largestRoot (finiteFreeAdditiveConvolution n ((X - C x) * (X - C y) * h) r)) = 0 := by
  have hn := mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)
  have hd : ((X - C x) * (X - C y) * h).natDegree = h.natDegree + 2 := by
    rw [natDegree_mul hn hh, natDegree_mul (X_sub_C_ne_zero x) (X_sub_C_ne_zero y),
      natDegree_X_sub_C, natDegree_X_sub_C]
    lia
  have hs := splits_finiteFreeAdditiveConvolution n
    (((Splits.X_sub_C x).mul (Splits.X_sub_C y)).mul hhs) hrs (hd.le.trans hhn) hrn.le
  refine (isRoot_of_mem_roots (largestRoot_mem_roots hs ?_)).eq_zero
  rw [natDegree_finiteFreeAdditiveConvolution_right_eq (hd.le.trans hhn)
    (mul_ne_zero hn hh) hr hrn, hd]
  lia

/-- **Maximal matched pinching** (Leake--Ryder, Proposition 4.4).
Every greatest matching parameter is strictly above the midpoint, and the
original, pinched, and remainder convolutions have the same largest root. -/
theorem largestRoot_pinching_difference_eq_of_isGreatest
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b μ : ℝ} (hab : a < b)
    (hmax : IsGreatest
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r)} μ) :
    (a + b) / 2 < μ ∧
      largestRoot (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) ∧
      largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) =
        largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) := by
  obtain ⟨hμ, hR⟩ := midpoint_lt_and_largestRoot_eq_of_isGreatest (d := h.natDegree + 1) hab
    (by lia) (fun _ hν => convolution_pinching_difference_properties hh hhs hr hrs hrn hhn hν)
    (convolution_pinching_midpoint_degree_leadingCoeff hh hr hrn hhn hab)
    (continuous_coeff_convolution_pinching_difference n h r a b)
    (fun _ _ => by rw [finiteFreeAdditiveConvolution_sub_left, eval_sub])
    (pinching_right_roots_le hh hhs hr hrs hrn hhn hab)
    (fun _ hνb hν hlt => largestRoot_convolution_pinching_difference_lt hh hhs hr hrs hrn hhn
      (by linarith) hνb hν hlt)
    (fun _ _ hxy => largestRoot_convolution_pinching_mono hh hhs hr hrs hrn hhn hxy)
    (continuous_largestRoot_convolution_pinching hh.ne_zero hhs hr hrs hrn hhn)
    (eval_largestRoot_convolution_pinching hh.ne_zero hhs hr hrs hrn hhn a b)
    (fun ν => by
      simpa only [sq] using eval_largestRoot_convolution_pinching hh.ne_zero hhs hr hrs hrn hhn ν ν)
    hmax
  exact ⟨hμ, hR, hmax.1.2.symm⟩

/-- **Matched pinching decomposition** (Leake--Ryder, Proposition 4.4).
For two distinct selected roots, there is a pinching parameter strictly above
the midpoint for which both the pinched polynomial and its positive-leading
remainder have the original largest convolution root. The input may have
any degree from two through the ambient degree. -/
theorem exists_pinching_largestRoots_eq
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b : ℝ} (hab : a < b) :
    ∃ μ ∈ Ioc ((a + b) / 2) b,
      largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) =
        largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) ∧
      largestRoot (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) := by
  obtain ⟨μ, hmax⟩ := exists_isGreatest_pinching_largestRoot_eq hh hhs hr hrs hrn hhn hab.le
  have hmatched := largestRoot_pinching_difference_eq_of_isGreatest hh hhs hr hrs hrn hhn hab hmax
  exact ⟨μ, ⟨hmatched.1, hmax.1.1.2⟩, hmax.1.2, hmatched.2.1⟩

end RealRooted.LeakeRyder
