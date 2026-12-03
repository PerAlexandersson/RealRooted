module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.LeakeRyderDegreeLoss
import RealRooted.FiniteFreeAdditive.LeakeRyderDeformation
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderPinchingBounds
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
largest convolution root as the original polynomial. The midpoint exclusion
uses the second-coefficient bound at a degree drop, rather than an informal
claim about an escaping root.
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

/-- The largest remainder root is continuous away from the midpoint, where
its degree is fixed and its leading coefficient is positive. -/
private theorem continuousAt_largestRoot_convolution_pinching_difference
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b μ : ℝ} (hμ : a + b < 2 * μ) :
    ContinuousAt (fun ν : ℝ => largestRoot (finiteFreeAdditiveConvolution n
      ((X - C a) * (X - C b) * h - (X - C ν) ^ 2 * h) r)) μ := by
  have hnear : ∀ᶠ ν in 𝓝 μ, a + b < 2 * ν :=
    (continuousAt_const.mul continuousAt_id :
      ContinuousAt (fun ν : ℝ => 2 * ν) μ).tendsto.eventually (eventually_gt_nhds hμ)
  apply continuousAt_largestRoot (d := h.natDegree + 1) (by lia)
    (fun i _ => (continuous_coeff_convolution_pinching_difference n h r a b i).continuousAt)
  · filter_upwards [hnear] with ν hν
    have hprops := convolution_pinching_difference_properties hh hhs hr hrs hrn hhn hν
    rw [degree_eq_natDegree hprops.1.ne_zero, hprops.2.2]
  · exact hnear.mono fun ν hν =>
      (convolution_pinching_difference_properties hh hhs hr hrs hrn hhn hν).2.1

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

/-- A greatest matching parameter is strictly above the midpoint. This is the
degree-loss part of Leake--Ryder, Proposition 4.4. -/
private theorem midpoint_lt_of_isGreatest_pinching
    {n : ℕ} {h r : ℝ[X]} (hh : HasPosLeadingCoeff h) (hhs : h.Splits)
    (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n)
    (hhn : h.natDegree + 2 ≤ n) {a b μ : ℝ} (hab : a < b)
    (hmax : IsGreatest
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r)} μ) :
    (a + b) / 2 < μ := by
  let m := (a + b) / 2
  let Q := fun ν : ℝ => finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r
  let R := fun ν : ℝ => finiteFreeAdditiveConvolution n
    ((X - C a) * (X - C b) * h - (X - C ν) ^ 2 * h) r
  let t := largestRoot (finiteFreeAdditiveConvolution n ((X - C a) * (X - C b) * h) r)
  have hm : m ≤ μ := hmax.1.1.1
  by_contra hnot
  have heq : μ = m := le_antisymm (le_of_not_gt hnot) hm
  have htail : ∀ ν ∈ Ioc m b, largestRoot (R ν) < largestRoot (Q ν) := by
    intro ν hν
    have hle : t ≤ largestRoot (Q ν) := by
      calc
        t = largestRoot (Q μ) := hmax.1.2.symm
        _ ≤ largestRoot (Q ν) := largestRoot_convolution_pinching_mono hh hhs hr hrs hrn hhn
          (by rw [heq]; exact hν.1.le)
    have hlt : t < largestRoot (Q ν) := by
      by_contra h
      have hequal : largestRoot (Q ν) = t := le_antisymm (le_of_not_gt h) hle
      have hνμ := hmax.2 ⟨⟨hν.1.le, hν.2⟩, hequal⟩
      rw [heq] at hνμ
      exact (not_le_of_gt hν.1) hνμ
    exact largestRoot_convolution_pinching_difference_lt hh hhs hr hrs hrn hhn
      (by dsimp [m] at hν; linarith [hν.1]) hν.2
      (by dsimp [m] at hν; linarith [hν.1]) hlt
  have hmid := convolution_pinching_midpoint_degree_leadingCoeff hh hr hrn hhn hab
  have hmiddeg : (R m).natDegree = h.natDegree := hmid.1
  have hmidneg : (R m).leadingCoeff < 0 := hmid.2
  have htop : (R m).coeff (h.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hmiddeg]; lia)
  have hpred : (R m).coeff (h.natDegree + 1 - 1) < 0 := by
    rw [Nat.add_sub_cancel, ← hmiddeg, coeff_natDegree]
    exact hmidneg
  have hnear : ∀ᶠ ν in 𝓝[>] m, ν ∈ Ioc m b := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show m < b by dsimp [m]; linarith))]
      with ν hν hνb
    exact ⟨hν, hνb.le⟩
  have hprops : ∀ᶠ ν in 𝓝[>] m, HasPosLeadingCoeff (R ν) ∧ (R ν).Splits ∧
      (R ν).natDegree = h.natDegree + 1 := by
    filter_upwards [hnear] with ν hν
    exact convolution_pinching_difference_properties hh hhs hr hrs hrn hhn
      (by dsimp [m] at hν; linarith [hν.1])
  have hbound : ∀ᶠ ν in 𝓝[>] m, ∀ z ∈ (R ν).roots, z ≤ largestRoot (Q b) := by
    filter_upwards [hnear] with ν hν z hz
    calc
      z ≤ largestRoot (R ν) := le_largestRoot hz
      _ ≤ largestRoot (Q ν) := (htail ν hν).le
      _ ≤ largestRoot (Q b) := largestRoot_convolution_pinching_mono hh hhs hr hrs hrn hhn hν.2
  have hcoeff (i : ℕ) : Continuous (fun ν => (R ν).coeff i) :=
    continuous_coeff_convolution_pinching_difference n h r a b i
  have htoplim : Tendsto (fun ν => (R ν).coeff (h.natDegree + 1)) (𝓝[>] m) (𝓝 0) := by
    rw [← htop]
    exact (hcoeff _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpredlim := (hcoeff (h.natDegree + 1 - 1)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] m ≤ 𝓝 m)
  have hnonneg := coeff_pred_nonneg_of_tendsto (by lia : 0 < h.natDegree + 1)
    (hprops.mono fun _ hx => hx.2.2) (hprops.mono fun _ hx => hx.2.1)
    (hprops.mono fun _ hx => hx.1) hbound htoplim hpredlim
  exact (not_le_of_gt hpred) hnonneg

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
  have hμ := midpoint_lt_of_isGreatest_pinching hh hhs hr hrs hrn hhn hab hmax
  refine ⟨hμ, ?_, hmax.1.2.symm⟩
  let p := (X - C a) * (X - C b) * h
  let Q := fun ν : ℝ => finiteFreeAdditiveConvolution n ((X - C ν) ^ 2 * h) r
  let R := fun ν : ℝ => finiteFreeAdditiveConvolution n
    (p - (X - C ν) ^ 2 * h) r
  let P := finiteFreeAdditiveConvolution n p r
  have hRprops := convolution_pinching_difference_properties hh hhs hr hrs hrn hhn
    (show a + b < 2 * μ by linarith)
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) hh.ne_zero
  have hpdeg : p.natDegree = h.natDegree + 2 := by
    dsimp [p]
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) hh.ne_zero,
      natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), natDegree_X_sub_C,
      natDegree_X_sub_C]
    lia
  have hPs : P.Splits := splits_finiteFreeAdditiveConvolution n
    (((Splits.X_sub_C a).mul (Splits.X_sub_C b)).mul hhs) hrs (by rw [hpdeg]; lia) hrn.le
  have hPdeg : 0 < P.natDegree := by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq (by rw [hpdeg]; lia) hp hr hrn, hpdeg]
    lia
  have hqdeg : ((X - C μ) ^ 2 * h).natDegree = h.natDegree + 2 := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hh.ne_zero,
      natDegree_pow, natDegree_X_sub_C]
    lia
  have hQdeg : 0 < (Q μ).natDegree := by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq (by rw [hqdeg]; exact hhn)
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hh.ne_zero) hr hrn, hqdeg]
    lia
  have hQs : (Q μ).Splits := splits_finiteFreeAdditiveConvolution n
    (((Splits.X_sub_C μ).pow 2).mul hhs) hrs (by rw [hqdeg]; exact hhn) hrn.le
  have htroot : largestRoot P ∈ (R μ).roots := by
    apply (mem_roots hRprops.1.ne_zero).mpr
    change (R μ).eval (largestRoot P) = 0
    dsimp only [R]
    rw [finiteFreeAdditiveConvolution_sub_left, eval_sub,
      (isRoot_of_mem_roots (largestRoot_mem_roots hPs hPdeg)).eq_zero]
    have htQ : (Q μ).eval (largestRoot P) = 0 := by
      rw [← hmax.1.2]
      exact (isRoot_of_mem_roots (largestRoot_mem_roots hQs hQdeg)).eq_zero
    rw [htQ, sub_self]
  apply le_antisymm _ (le_largestRoot htroot)
  rcases hmax.1.1.2.eq_or_lt with heq | hlt
  · subst μ
    exact largestRoot_le hRprops.2.1 (by rw [hRprops.2.2]; lia)
      (pinching_right_roots_le hh hhs hr hrs hrn hhn hab)
  · have htail : ∀ᶠ ν in 𝓝[>] μ, largestRoot (R ν) ≤ largestRoot (Q ν) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds hlt)] with ν hν hνb
      have hle : largestRoot P ≤ largestRoot (Q ν) := by
        calc
          largestRoot P = largestRoot (Q μ) := hmax.1.2.symm
          _ ≤ largestRoot (Q ν) := largestRoot_convolution_pinching_mono hh hhs hr hrs hrn hhn hν.le
      have hstrict : largestRoot P < largestRoot (Q ν) := by
        by_contra h
        have hequal : largestRoot (Q ν) = largestRoot P := le_antisymm (le_of_not_gt h) hle
        have hbad := hmax.2 ⟨⟨hμ.le.trans hν.le, hνb.le⟩, hequal⟩
        exact (not_le_of_gt hν) hbad
      exact (largestRoot_convolution_pinching_difference_lt hh hhs hr hrs hrn hhn
        (by linarith [show μ < ν from hν]) hνb.le
        (by linarith [show μ < ν from hν]) hstrict).le
    have hRcont := continuousAt_largestRoot_convolution_pinching_difference hh hhs hr hrs hrn hhn
      (show a + b < 2 * μ by linarith)
    have hQcont : ContinuousAt (fun ν => largestRoot (Q ν)) μ :=
      (continuous_largestRoot_convolution_pinching hh.ne_zero hhs hr hrs hrn hhn).continuousAt
    have hle := le_of_tendsto_of_tendsto
      (hRcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] μ ≤ 𝓝 μ))
      (hQcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] μ ≤ 𝓝 μ)) htail
    exact hle.trans_eq hmax.1.2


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
