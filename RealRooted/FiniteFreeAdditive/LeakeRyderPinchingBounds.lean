module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderInterlacing
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.Linear
import RealRooted.WagnerX.AffineFactors
import RealRooted.WagnerRightSum.Sign
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Largest-root bounds for pinching

We prove the comparisons in Leake--Ryder, *On the Further Structure of the
Finite Free Convolutions*, arXiv:1811.06382v1, Lemma 4.2. The midpoint
comparison follows directly from root deletion and positivity above the roots;
it does not require the majorization-preservation corollary.
-/

public section

open Polynomial

namespace RealRooted.LeakeRyder

/-- Increasing one root increases the largest convolution root. The remaining
factor may have repeated roots and deficient degree. -/
theorem largestRoot_convolution_mul_X_sub_C_mono
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * h) r) ≤
      largestRoot (finiteFreeAdditiveConvolution n ((X - C b) * h) r) := by
  have hinter : StrictInterl (X - C a) (X - C b) := by
    simpa only [map_neg, sub_eq_add_neg] using
      (StrictInterl.X_add_C_iff (a := -b) (b := -a)).mpr (neg_le_neg hab)
  have hdeg (c : ℝ) : ((X - C c) * h).natDegree = h.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero c) hh.ne_zero, natDegree_X_sub_C, add_comm]
  have hpos (c : ℝ) : HasPosLeadingCoeff ((X - C c) * h) := by
    simpa only [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hinter' : StrictInterl ((X - C a) * h) ((X - C b) * h) := by
    simpa only [mul_comm] using hinter.mul_common_factor hh.ne_zero hhs
  have himage := strictInterl_finiteFreeAdditiveConvolution_right hr hrs hrn
    (by rw [hdeg]; exact hhn) (by rw [hdeg]; exact hhn)
    hinter' (hpos b) (hpos a)
  exact himage.largestRoot_le (by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq
      (by rw [hdeg]; exact hhn) (hpos a).ne_zero hr hrn, hdeg]
    lia)

/-- Moving both pinched roots to the right increases the largest root of the
convolution. No restriction on the roots of the remaining factor is needed. -/
theorem largestRoot_convolution_pinching_mono
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {μ ν : ℝ} (hμν : μ ≤ ν) :
    largestRoot (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) ≤
      largestRoot (finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r) := by
  have hpos (c : ℝ) : HasPosLeadingCoeff ((X - C c) * h) := by
    simpa only [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hdeg (c : ℝ) : ((X - C c) * h).natDegree + 1 ≤ n := by
    rw [natDegree_mul (X_sub_C_ne_zero c) hh.ne_zero, natDegree_X_sub_C]
    lia
  have h₁ := largestRoot_convolution_mul_X_sub_C_mono (hpos μ)
    ((Splits.X_sub_C μ).mul hhs) hr hrs hrn (hdeg μ) hμν
  have h₂ := largestRoot_convolution_mul_X_sub_C_mono (hpos ν)
    ((Splits.X_sub_C ν).mul hhs) hr hrs hrn (hdeg ν) hμν
  have hcomm : (X - C ν) * ((X - C μ) * h) =
      (X - C μ) * ((X - C ν) * h) := by ring
  rw [hcomm] at h₁
  simpa only [pow_two, mul_assoc] using h₁.trans h₂

/-- Replacing the smaller selected root by the larger selected root bounds the
original convolution from above. -/
theorem largestRoot_convolution_le_pinching_right
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) ≤
      largestRoot (finiteFreeAdditiveConvolution n ((X - C b) ^ 2 * h) r) := by
  have hpos : HasPosLeadingCoeff ((X - C b) * h) := by
    simpa only [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hdeg : ((X - C b) * h).natDegree + 1 ≤ n := by
    rw [natDegree_mul (X_sub_C_ne_zero b) hh.ne_zero, natDegree_X_sub_C]
    lia
  simpa only [pow_two, mul_assoc] using largestRoot_convolution_mul_X_sub_C_mono hpos
    ((Splits.X_sub_C b).mul hhs) hr hrs hrn hdeg hab

/-- Midpoint pinching cannot increase the largest convolution root. This is
the first inequality of Lemma 4.2, proved by positivity and two root deletions. -/
theorem largestRoot_convolution_pinching_midpoint_le
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) (a b : ℝ) :
    largestRoot (finiteFreeAdditiveConvolution n ((X - C ((a + b) / 2)) ^ 2 * h) r) ≤
      largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r) := by
  let p (x y : ℝ) := (X - C x) * (X - C y) * h
  let m := (a + b) / 2
  have hp (x y : ℝ) : HasPosLeadingCoeff (p x y) := by
    simpa only [p, HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hdeg (x y : ℝ) : (p x y).natDegree = h.natDegree + 2 := by
    unfold p
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)) hh.ne_zero,
      natDegree_mul (X_sub_C_ne_zero x) (X_sub_C_ne_zero y), natDegree_X_sub_C,
      natDegree_X_sub_C, add_comm]
  have hle (x y : ℝ) : (p x y).natDegree ≤ n := (hdeg x y).trans_le hhn
  have hpos {f : ℝ[X]} (hf : HasPosLeadingCoeff f) (hn : f.natDegree ≤ n) :
      HasPosLeadingCoeff (finiteFreeAdditiveConvolution n f r) := by
    unfold HasPosLeadingCoeff
    rwa [leadingCoeff_finiteFreeAdditiveConvolution_right hn hf.ne_zero hr hrn]
  have h₁ := interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C hh.ne_zero hhs
    hr.ne_zero hrs (by lia) hrn.le (by lia) b
  have h₂ := interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C
    (mul_ne_zero (X_sub_C_ne_zero b) hh.ne_zero) ((Splits.X_sub_C b).mul hhs) hr.ne_zero hrs
    (by rw [natDegree_mul (X_sub_C_ne_zero b) hh.ne_zero, natDegree_X_sub_C]; lia)
    hrn.le (by lia) a
  rw [← mul_assoc] at h₂
  have heq : p m m = p a b + C ((b - a) ^ 2 / 4) * h := by
    have hd := pinching_difference_midpoint h a b
    rw [map_neg, pow_two (X - C _)] at hd
    unfold p m
    linear_combination -hd
  rw [pow_two]
  change largestRoot (finiteFreeAdditiveConvolution n (p m m) r) ≤ _
  have hQ : (finiteFreeAdditiveConvolution n (p m m) r).Splits :=
    splits_finiteFreeAdditiveConvolution n
      (((Splits.X_sub_C m).mul (Splits.X_sub_C m)).mul hhs) hrs (hle m m) hrn.le
  refine largestRoot_le hQ ?_ ?_
  · rw [natDegree_finiteFreeAdditiveConvolution_right_eq (hle m m) (hp m m).ne_zero hr hrn,
      hdeg]
    lia
  intro t ht
  by_contra! hlt
  have hP := eval_pos_of_largestRoot_lt h₂.1.2 (hpos (hp a b) (hle a b)) hlt
  have hbound := h₁.toStrictInterl.roots_le_of_right
    (h₂.toStrictInterl.roots_le_of_right (fun _ hs => le_largestRoot hs))
  have hH := eval_pos_of_all_roots_lt h₁.2.1.1 h₁.2.1.2 (hpos hh (by lia))
    (fun s hs => (hbound s hs).trans_lt hlt)
  have hz := (isRoot_of_mem_roots ht).eq_zero
  rw [heq, finiteFreeAdditiveConvolution_add_left, finiteFreeAdditiveConvolution_C_mul_left,
    eval_add, eval_mul, eval_C] at hz
  have hc : 0 ≤ (b - a) ^ 2 / 4 := by positivity
  exact (add_pos_of_pos_of_nonneg hP (mul_nonneg hc hH.le)).ne' hz

end RealRooted.LeakeRyder
