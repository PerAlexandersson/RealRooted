module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderRootSign
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.Stability
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# The convolution of a pinching remainder

We prove the strict upper bound used in Leake--Ryder, *On the Further
Structure of the Finite Free Convolutions*, arXiv:1811.06382v1,
Proposition 4.4. Whenever a pinching raises the largest convolution root,
the remainder's largest convolution root is strictly below that raised root.
The argument uses the common interlacer and the positive evaluation at the
raised root; it covers common and repeated roots.
-/

public section

open Polynomial

namespace RealRooted

/-- Finite free additive convolution is additive under subtraction in the
left input, without degree assumptions. -/
theorem finiteFreeAdditiveConvolution_sub_left (n : ℕ) (p q r : ℝ[X]) :
    finiteFreeAdditiveConvolution n (p - q) r =
      finiteFreeAdditiveConvolution n p r - finiteFreeAdditiveConvolution n q r := by
  have h := finiteFreeAdditiveConvolution_add_left n (p - q) q r
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

namespace LeakeRyder

/-- Above the midpoint, the convolution of the pinching remainder has positive
leading coefficient, splits, and has exactly one more degree than the common
root factor. -/
theorem convolution_pinching_difference_properties
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b μ : ℝ} (hμ : a + b < 2 * μ) :
    HasPosLeadingCoeff (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r) ∧
      (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r).Splits ∧
      (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r).natDegree =
          h.natDegree + 1 := by
  have hprops := pinching_difference_ne_zero_splits_natDegree hh.ne_zero hhs hμ
  have hpos := hasPosLeadingCoeff_pinching_difference hh hμ
  have hdeg : ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h).natDegree ≤ n := by
    rw [hprops.2.2]
    lia
  refine ⟨?_, splits_finiteFreeAdditiveConvolution n hprops.2.1 hrs hdeg hrn.le, ?_⟩
  · change 0 < _
    rw [leadingCoeff_finiteFreeAdditiveConvolution_right hdeg hprops.1 hr hrn]
    exact hpos
  · rw [natDegree_finiteFreeAdditiveConvolution_right_eq hdeg hprops.1 hr hrn, hprops.2.2]

/-- If pinching raises the largest convolution root, its positive-leading
remainder has largest convolution root strictly below the pinched root.
This is the strict comparison in Leake--Ryder, Proposition 4.4. -/
theorem largestRoot_convolution_pinching_difference_lt
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b μ : ℝ}
    (ha : a ≤ μ) (hb : μ ≤ b) (hμ : a + b < 2 * μ)
    (hlt : largestRoot
      (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) <
      largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r)) :
    largestRoot (finiteFreeAdditiveConvolution n
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) r) <
      largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) := by
  let p := (X - C a) * (X - C b) * h
  let q := (X - C μ) ^ 2 * h
  let k := (X - C μ) * h
  let d := p - q
  have hkpos : HasPosLeadingCoeff k := by
    simpa only [k, HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hqpos : HasPosLeadingCoeff q := by
    simpa only [q, HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_pow,
      leadingCoeff_X_sub_C, one_pow, one_mul] using hh
  have hppos : HasPosLeadingCoeff p := by
    simpa only [p, HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hpdeg : p.natDegree ≤ n := by
    dsimp [p]
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) hh.ne_zero,
      natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), natDegree_X_sub_C,
      natDegree_X_sub_C]
    lia
  have hqdeg : q.natDegree = h.natDegree + 2 := by
    dsimp [q]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hh.ne_zero,
      natDegree_pow, natDegree_X_sub_C]
    lia
  have hkdeg : k.natDegree ≤ n := by
    dsimp [k]
    rw [natDegree_mul (X_sub_C_ne_zero _) hh.ne_zero, natDegree_X_sub_C]
    lia
  have hdprops := pinching_difference_ne_zero_splits_natDegree hh.ne_zero hhs hμ
  have hdpos : HasPosLeadingCoeff d := hasPosLeadingCoeff_pinching_difference hh hμ
  have hddeg : d.natDegree ≤ n := by rw [hdprops.2.2]; lia
  have hcommon := pinching_common_interlacer hh.ne_zero hhs ha hb hμ
  have hKQ := strictInterl_finiteFreeAdditiveConvolution_right hr hrs hrn
    (by rw [hqdeg]; exact hhn) hkdeg hcommon.2.1 hqpos hkpos
  have hKD := strictInterl_finiteFreeAdditiveConvolution_right hr hrs hrn
    hddeg hkdeg hcommon.2.2 hdpos hkpos
  have hQposdeg : 0 < (finiteFreeAdditiveConvolution n q r).natDegree := by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq
      (by rw [hqdeg]; exact hhn) hqpos.ne_zero hr hrn, hqdeg]
    lia
  have hQroot := (isRoot_of_mem_roots (largestRoot_mem_roots hKQ.2.1.2 hQposdeg)).eq_zero
  have hPeval : 0 < (finiteFreeAdditiveConvolution n p r).eval
      (largestRoot (finiteFreeAdditiveConvolution n q r)) := by
    apply eval_pos_of_largestRoot_lt _ _ hlt
    · exact splits_finiteFreeAdditiveConvolution n
        (((Splits.X_sub_C a).mul (Splits.X_sub_C b)).mul hhs) hrs hpdeg hrn.le
    · change 0 < _
      rw [leadingCoeff_finiteFreeAdditiveConvolution_right hpdeg hppos.ne_zero hr hrn]
      exact hppos
  have hDprops := convolution_pinching_difference_properties hh hhs hr hrs hrn hhn hμ
  have hDsign : 0 < (finiteFreeAdditiveConvolution n d r).eval
      (largestRoot (finiteFreeAdditiveConvolution n q r)) := by
    dsimp only [d]
    rw [finiteFreeAdditiveConvolution_sub_left, eval_sub, hQroot, sub_zero]
    exact hPeval
  have hDroots := hKD.roots_lt_of_eval_pos hDprops.1
    (hKQ.roots_le_of_right fun _ ht => le_largestRoot ht) hDsign
  exact hDroots _ (largestRoot_mem_roots hDprops.2.1 (by rw [hDprops.2.2]; lia))

end LeakeRyder

end RealRooted
