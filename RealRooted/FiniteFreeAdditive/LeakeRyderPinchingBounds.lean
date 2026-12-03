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
  let p := (X - C a) * (X - C b) * h
  let q := (X - C ((a + b) / 2)) ^ 2 * h
  let P := finiteFreeAdditiveConvolution n p r
  let Q := finiteFreeAdditiveConvolution n q r
  let H := finiteFreeAdditiveConvolution n h r
  have hp : HasPosLeadingCoeff p := by
    simpa only [p, HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh
  have hq : HasPosLeadingCoeff q := by
    simpa only [q, HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_pow,
      leadingCoeff_X_sub_C, one_pow, one_mul] using hh
  have hpdeg : p.natDegree = h.natDegree + 2 := by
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
  have hPs : P.Splits := splits_finiteFreeAdditiveConvolution n
    (((Splits.X_sub_C a).mul (Splits.X_sub_C b)).mul hhs) hrs (by rw [hpdeg]; lia) hrn.le
  have hQs : Q.Splits := splits_finiteFreeAdditiveConvolution n
    (((Splits.X_sub_C _).pow _).mul hhs) hrs (by rw [hqdeg]; lia) hrn.le
  have hPpos : HasPosLeadingCoeff P := by
    change 0 < P.leadingCoeff
    rw [leadingCoeff_finiteFreeAdditiveConvolution_right (by rw [hpdeg]; lia)
      hp.ne_zero hr hrn]
    exact hp
  have hHpos : HasPosLeadingCoeff H := by
    change 0 < H.leadingCoeff
    rw [leadingCoeff_finiteFreeAdditiveConvolution_right (by lia) hh.ne_zero hr hrn]
    exact hh
  have hHs : H.Splits := splits_finiteFreeAdditiveConvolution n hhs hrs (by lia) hrn.le
  have h₁ := interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C hh.ne_zero hhs
    hr.ne_zero hrs (by lia) hrn.le (by rw [hrn]; lia) b
  have hlin : (X - C b) * h ≠ 0 := mul_ne_zero (X_sub_C_ne_zero b) hh.ne_zero
  have hlindeg : ((X - C b) * h).natDegree = h.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero b) hh.ne_zero, natDegree_X_sub_C, add_comm]
  have h₂ := interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C hlin
    ((Splits.X_sub_C b).mul hhs) hr.ne_zero hrs (by rw [hlindeg]; lia)
    hrn.le (by rw [hrn]; lia) a
  have hHbound : ∀ t ∈ H.roots, t ≤ largestRoot P := by
    apply h₁.toStrictInterl.roots_le_of_right
    apply h₂.toStrictInterl.roots_le_of_right
    simpa only [P, p, mul_assoc] using fun t ht => le_largestRoot (p := P) ht
  have hidentity : Q = P + C ((b - a) ^ 2 / 4) * H := by
    have heq : q = p + C ((b - a) ^ 2 / 4) * h := by
      have := pinching_difference_midpoint h a b
      dsimp [p, q]
      rw [map_neg] at this
      linear_combination -this
    dsimp only [Q]
    rw [heq, finiteFreeAdditiveConvolution_add_left,
      finiteFreeAdditiveConvolution_C_mul_left]
  apply largestRoot_le hQs (by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq (by rw [hqdeg]; lia)
      hq.ne_zero hr hrn, hqdeg]
    lia)
  intro t ht
  by_contra hgt
  have hlt : largestRoot P < t := lt_of_not_ge hgt
  have hevalP := eval_pos_of_largestRoot_lt hPs hPpos hlt
  have hevalH := eval_pos_of_all_roots_lt hHpos.ne_zero hHs hHpos
    (fun s hs => (hHbound s hs).trans_lt hlt)
  have hQne : Q ≠ 0 := finiteFreeAdditiveConvolution_ne_zero_right
    (by rw [hqdeg]; lia) hq.ne_zero hr.ne_zero hrn
  have hzero := ((mem_roots hQne).mp ht).eq_zero
  rw [hidentity, eval_add, eval_mul, eval_C] at hzero
  have hc : 0 ≤ (b - a) ^ 2 / 4 := by positivity
  nlinarith [mul_nonneg hc hevalH.le]

end RealRooted.LeakeRyder
