/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.LeakeRyderDegreeLoss
import RealRooted.FiniteFreeAdditive.LeakeRyderDeformation
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderRootSign
import RealRooted.Derivative.Algebra
import RealRooted.ObreschkoffConverse.Derivative
import RealRooted.Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import RealRooted.Linear
import RealRooted.WagnerX.AffineFactors
import RealRooted.WagnerRightSum.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Pinching for the derivative operator

We prove the analogues of Leake--Ryder, *On the Further Structure of the Finite
Free Convolutions*, arXiv:1811.06382v1, Lemma 4.2, Corollary 4.3 and
Proposition 4.4, with the derivative in place of the finite free additive
convolution with a fixed kernel. These comparisons are used for the derivative
concavity lemma in the repaired proof of Theorem 1.10 (RealRooted issue #2362).

The arguments mirror the convolution versions: differentiation preserves proper
position (`StrictInterl.derivative`), the midpoint comparison follows from
positivity above the roots, and the midpoint exclusion uses the second
coefficient bound at a degree drop.
-/

public section

open Polynomial Filter Topology Set

namespace RealRooted.LeakeRyder

/-- Multiplying by a linear factor keeps a positive leading coefficient. -/
private theorem hasPosLeadingCoeff_X_sub_C_mul {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (c : ℝ) : HasPosLeadingCoeff ((X - C c) * h) := by
  simpa only [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hh

/-- Multiplying by a linear factor raises the degree by one. -/
private theorem natDegree_X_sub_C_mul {h : ℝ[X]} (hh : h ≠ 0) (c : ℝ) :
    ((X - C c) * h).natDegree = h.natDegree + 1 := by
  rw [natDegree_mul (X_sub_C_ne_zero c) hh, natDegree_X_sub_C, add_comm]

/-- Multiplying by two linear factors raises the degree by two. -/
private theorem natDegree_pinching {h : ℝ[X]} (hh : h ≠ 0) (a b : ℝ) :
    ((X - C a) * (X - C b) * h).natDegree = h.natDegree + 2 := by
  rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) hh,
    natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), natDegree_X_sub_C,
    natDegree_X_sub_C]
  lia

/-- Multiplying by a squared linear factor raises the degree by two. -/
private theorem natDegree_sq_mul {h : ℝ[X]} (hh : h ≠ 0) (μ : ℝ) :
    ((X - C μ) ^ 2 * h).natDegree = h.natDegree + 2 := by
  rw [sq]
  exact natDegree_pinching hh μ μ

/-- A nonzero split polynomial is interlaced by its product with a linear factor. -/
private theorem strictInterl_mul_X_sub_C {d : ℝ[X]} (hd : d ≠ 0) (hds : d.Splits) (a : ℝ) :
    StrictInterl d ((X - C a) * d) := by
  have := (interlaces_one_linear (natDegree_X_sub_C a)).toStrictInterl.mul_common_factor hd hds
  rwa [mul_one, mul_comm] at this

/-- Moving one root to the right gives an interlacing pair. -/
private theorem strictInterl_X_sub_C_mul {h : ℝ[X]} (hh : h ≠ 0) (hhs : h.Splits) {a b : ℝ}
    (hab : a ≤ b) : StrictInterl ((X - C a) * h) ((X - C b) * h) := by
  simpa only [mul_comm, map_neg, sub_eq_add_neg] using
    ((StrictInterl.X_add_C_iff (a := -b) (b := -a)).mpr (neg_le_neg hab)).mul_common_factor
      hh hhs

/-- Differentiating an interlacing pair with nonconstant predecessor bounds the
derivative roots of the predecessor by the largest derivative root of the successor. -/
private theorem roots_derivative_le_of_strictInterl {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hf : f.natDegree ≠ 0) : ∀ t ∈ (derivative f).roots, t ≤ largestRoot (derivative g) :=
  (hfg.derivative hf).roots_le_of_right fun _ ht => le_largestRoot ht

/-- Increasing one root of a positive-leading split polynomial increases the
largest root of its derivative. Repeated roots and a constant cofactor are allowed. -/
theorem largestRoot_derivative_mul_X_sub_C_mono {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) {a b : ℝ} (hab : a ≤ b) :
    largestRoot (derivative ((X - C a) * h)) ≤ largestRoot (derivative ((X - C b) * h)) := by
  rcases Nat.eq_zero_or_pos h.natDegree with h0 | hpos
  · simp [derivative_mul, derivative_of_natDegree_zero h0]
  · refine ((strictInterl_X_sub_C_mul hh.ne_zero hhs hab).derivative ?_).largestRoot_le ?_
    · rw [natDegree_X_sub_C_mul hh.ne_zero]
      lia
    · rw [natDegree_derivative, natDegree_X_sub_C_mul hh.ne_zero]
      lia

/-- Moving both pinched roots to the right increases the largest root of the
derivative (the monotonicity part of the derivative analogue of Leake--Ryder,
Lemma 4.2). -/
theorem largestRoot_derivative_pinching_mono {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) {μ ν : ℝ} (hμν : μ ≤ ν) :
    largestRoot (derivative ((X - C μ) ^ 2 * h)) ≤
      largestRoot (derivative ((X - C ν) ^ 2 * h)) := by
  have key (c : ℝ) := largestRoot_derivative_mul_X_sub_C_mono
    (hasPosLeadingCoeff_X_sub_C_mul hh c) ((Splits.X_sub_C c).mul hhs) hμν
  simpa only [pow_two, mul_assoc] using
    ((key μ).trans_eq (by rw [mul_left_comm])).trans (key ν)

/-- Replacing the smaller selected root by the larger one bounds the largest
derivative root from above (the second inequality of the derivative analogue of
Leake--Ryder, Lemma 4.2). -/
theorem largestRoot_derivative_le_pinching_right {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) {a b : ℝ} (hab : a ≤ b) :
    largestRoot (derivative ((X - C a) * (X - C b) * h)) ≤
      largestRoot (derivative ((X - C b) ^ 2 * h)) := by
  simpa only [pow_two, mul_assoc] using largestRoot_derivative_mul_X_sub_C_mono
    (hasPosLeadingCoeff_X_sub_C_mul hh b) ((Splits.X_sub_C b).mul hhs) hab

/-- Midpoint pinching cannot increase the largest derivative root. This is the
first inequality of the derivative analogue of Leake--Ryder, Lemma 4.2, proved
by positivity above the roots. -/
theorem largestRoot_derivative_pinching_midpoint_le {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) (a b : ℝ) :
    largestRoot (derivative ((X - C ((a + b) / 2)) ^ 2 * h)) ≤
      largestRoot (derivative ((X - C a) * (X - C b) * h)) := by
  have hFs : ((X - C a) * (X - C b) * h).Splits :=
    ((Splits.X_sub_C a).mul (Splits.X_sub_C b)).mul hhs
  have hFpos : HasPosLeadingCoeff ((X - C a) * (X - C b) * h) := by
    simpa [HasPosLeadingCoeff] using hh
  have hFdeg : ((X - C a) * (X - C b) * h).natDegree ≠ 0 := by
    rw [natDegree_pinching hh.ne_zero]
    lia
  have heq : (X - C ((a + b) / 2)) ^ 2 * h =
      (X - C a) * (X - C b) * h + C ((b - a) ^ 2 / 4) * h := by
    have hd := pinching_difference_midpoint h a b
    rw [map_neg] at hd
    linear_combination -hd
  have hDs : (derivative ((X - C ((a + b) / 2)) ^ 2 * h)).Splits :=
    (((Splits.X_sub_C _).pow 2).mul hhs).derivative
  have hDdeg : 0 < (derivative ((X - C ((a + b) / 2)) ^ 2 * h)).natDegree := by
    rw [natDegree_derivative, natDegree_sq_mul hh.ne_zero]
    lia
  refine largestRoot_le hDs hDdeg fun t ht => ?_
  by_contra! hlt
  have hP : 0 < (derivative ((X - C a) * (X - C b) * h)).eval t :=
    eval_pos_of_largestRoot_lt hFs.derivative (hFpos.derivative hFdeg) hlt
  have hH : 0 ≤ (derivative h).eval t := by
    rcases Nat.eq_zero_or_pos h.natDegree with h0 | hpos
    · simp [derivative_of_natDegree_zero h0]
    · have h₁ := (strictInterl_mul_X_sub_C hh.ne_zero hhs b).derivative hpos.ne'
      have h₂ := (strictInterl_mul_X_sub_C (mul_ne_zero (X_sub_C_ne_zero b) hh.ne_zero)
        ((Splits.X_sub_C b).mul hhs) a).derivative
          (by rw [natDegree_X_sub_C_mul hh.ne_zero]; lia)
      rw [← mul_assoc] at h₂
      have hbound := h₁.roots_le_of_right
        (h₂.roots_le_of_right fun _ hs => le_largestRoot hs)
      exact (eval_pos_of_all_roots_lt (derivative_ne_zero.mpr hpos.ne') hhs.derivative
        (hh.derivative hpos.ne') fun s hs => (hbound s hs).trans_lt hlt).le
  have hz := (isRoot_of_mem_roots ht).eq_zero
  rw [heq, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C] at hz
  have hc : 0 ≤ (b - a) ^ 2 / 4 := by positivity
  exact (add_pos_of_pos_of_nonneg hP (mul_nonneg hc hH)).ne' hz

/-- The coefficients of the derivative of a pinching deformation are continuous
in the common root. -/
private theorem continuous_coeff_derivative_pinching (h : ℝ[X]) (i : ℕ) :
    Continuous fun ν : ℝ => (derivative ((X - C ν) ^ 2 * h)).coeff i := by
  simp only [coeff_derivative]
  exact (continuous_coeff_pinching h (i + 1)).mul continuous_const

/-- The largest derivative root varies continuously when the two selected roots
move together. -/
private theorem continuous_largestRoot_derivative_pinching {h : ℝ[X]} (hh : h ≠ 0)
    (hhs : h.Splits) :
    Continuous fun ν : ℝ => largestRoot (derivative ((X - C ν) ^ 2 * h)) := by
  have hdeg (ν : ℝ) : (derivative ((X - C ν) ^ 2 * h)).natDegree = h.natDegree + 1 := by
    rw [natDegree_derivative, natDegree_sq_mul hh]
    lia
  exact continuous_iff_continuousAt.mpr fun μ =>
    continuousAt_largestRoot (d := h.natDegree + 1) (by lia)
    (fun i _ => (continuous_coeff_derivative_pinching h i).continuousAt)
    (Eventually.of_forall fun ν => by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg ν]; lia)),
        hdeg ν])
    (Eventually.of_forall fun ν => (((Splits.X_sub_C ν).pow 2).mul hhs).derivative)

/-- A pinching parameter preserves the largest derivative root (the derivative
analogue of Leake--Ryder, Corollary 4.3). -/
theorem exists_derivative_pinching_largestRoot_eq {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) {a b : ℝ} (hab : a ≤ b) :
    ∃ μ ∈ Icc ((a + b) / 2) b,
      largestRoot (derivative ((X - C μ) ^ 2 * h)) =
        largestRoot (derivative ((X - C a) * (X - C b) * h)) :=
  intermediate_value_Icc (by linarith : (a + b) / 2 ≤ b)
    (continuous_largestRoot_derivative_pinching hh.ne_zero hhs).continuousOn
    ⟨largestRoot_derivative_pinching_midpoint_le hh hhs a b,
      largestRoot_derivative_le_pinching_right hh hhs hab⟩

/-- There is a greatest pinching parameter preserving the largest derivative
root, as chosen in the derivative analogue of Leake--Ryder, Proposition 4.4. -/
theorem exists_isGreatest_derivative_pinching_largestRoot_eq {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hhs : h.Splits) {a b : ℝ} (hab : a ≤ b) :
    ∃ μ, IsGreatest
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (derivative ((X - C ν) ^ 2 * h)) =
          largestRoot (derivative ((X - C a) * (X - C b) * h))} μ := by
  have hc := continuous_largestRoot_derivative_pinching hh.ne_zero hhs
  have hcompact : IsCompact
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (derivative ((X - C ν) ^ 2 * h)) =
          largestRoot (derivative ((X - C a) * (X - C b) * h))} :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  exact hcompact.exists_isGreatest (exists_derivative_pinching_largestRoot_eq hh hhs hab)

/-- Above the midpoint, the derivative of the pinching remainder has positive
leading coefficient, splits, and has the degree of the common factor. -/
private theorem derivative_pinching_difference_properties {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hhs : h.Splits) {a b μ : ℝ} (hμ : a + b < 2 * μ) :
    HasPosLeadingCoeff (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)) ∧
      (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)).Splits ∧
      (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)).natDegree =
        h.natDegree := by
  have hprops := pinching_difference_ne_zero_splits_natDegree hh.ne_zero hhs hμ
  refine ⟨(hasPosLeadingCoeff_pinching_difference hh hμ).derivative
      (by rw [hprops.2.2]; lia), hprops.2.1.derivative, ?_⟩
  rw [natDegree_derivative, hprops.2.2]
  lia

/-- If pinching raises the largest derivative root, the remainder's largest
derivative root is strictly below the raised root (the strict comparison in the
derivative analogue of Leake--Ryder, Proposition 4.4). -/
private theorem largestRoot_derivative_pinching_difference_lt {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hhs : h.Splits) (hdeg : 1 ≤ h.natDegree) {a b μ : ℝ}
    (ha : a ≤ μ) (hb : μ ≤ b) (hμ : a + b < 2 * μ)
    (hlt : largestRoot (derivative ((X - C a) * (X - C b) * h)) <
      largestRoot (derivative ((X - C μ) ^ 2 * h))) :
    largestRoot (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)) <
      largestRoot (derivative ((X - C μ) ^ 2 * h)) := by
  have hcommon := pinching_common_interlacer hh.ne_zero hhs ha hb hμ
  have hk : ((X - C μ) * h).natDegree ≠ 0 := by
    rw [natDegree_X_sub_C_mul hh.ne_zero]
    lia
  have hKQ := hcommon.2.1.derivative hk
  have hKD := hcommon.2.2.derivative hk
  have hQdeg : 0 < (derivative ((X - C μ) ^ 2 * h)).natDegree := by
    rw [natDegree_derivative, natDegree_sq_mul hh.ne_zero]
    lia
  have hQroot := (isRoot_of_mem_roots (largestRoot_mem_roots hKQ.2.1.2 hQdeg)).eq_zero
  have hFpos : HasPosLeadingCoeff ((X - C a) * (X - C b) * h) := by
    simpa [HasPosLeadingCoeff] using hh
  have hFdeg : ((X - C a) * (X - C b) * h).natDegree ≠ 0 := by
    rw [natDegree_pinching hh.ne_zero]
    lia
  have hPeval : 0 < (derivative ((X - C a) * (X - C b) * h)).eval
      (largestRoot (derivative ((X - C μ) ^ 2 * h))) :=
    eval_pos_of_largestRoot_lt (((Splits.X_sub_C a).mul (Splits.X_sub_C b)).mul hhs).derivative
      (hFpos.derivative hFdeg) hlt
  have hDprops := derivative_pinching_difference_properties hh hhs hμ
  have hDsign : 0 < (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)).eval
      (largestRoot (derivative ((X - C μ) ^ 2 * h))) := by
    rwa [derivative_sub, eval_sub, hQroot, sub_zero]
  have hDroots := hKD.roots_lt_of_eval_pos hDprops.1
    (hKQ.roots_le_of_right fun _ ht => le_largestRoot ht) hDsign
  exact hDroots _ (largestRoot_mem_roots hDprops.2.1 (by rw [hDprops.2.2]; lia))

/-- The coefficients of the derivative of the remainder vary continuously
through the midpoint. -/
private theorem continuous_coeff_derivative_pinching_difference (h : ℝ[X]) (a b : ℝ) (i : ℕ) :
    Continuous fun ν : ℝ =>
      (derivative ((X - C a) * (X - C b) * h - (X - C ν) ^ 2 * h)).coeff i := by
  simp only [derivative_sub, coeff_sub]
  exact continuous_const.sub (continuous_coeff_derivative_pinching h i)

/-- The largest root of the derivative of the remainder is continuous away
from the midpoint. -/
private theorem continuousAt_largestRoot_derivative_pinching_difference {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hhs : h.Splits) (hdeg : 1 ≤ h.natDegree) {a b μ : ℝ}
    (hμ : a + b < 2 * μ) :
    ContinuousAt (fun ν : ℝ =>
      largestRoot (derivative ((X - C a) * (X - C b) * h - (X - C ν) ^ 2 * h))) μ := by
  have hnear : ∀ᶠ ν in 𝓝 μ, a + b < 2 * ν :=
    (continuousAt_const.mul continuousAt_id :
      ContinuousAt (fun ν : ℝ => 2 * ν) μ).tendsto.eventually (eventually_gt_nhds hμ)
  apply continuousAt_largestRoot (d := h.natDegree) (by lia)
    (fun i _ => (continuous_coeff_derivative_pinching_difference h a b i).continuousAt)
  · filter_upwards [hnear] with ν hν
    have hprops := derivative_pinching_difference_properties hh hhs hν
    rw [degree_eq_natDegree hprops.1.ne_zero, hprops.2.2]
  · exact hnear.mono fun ν hν => (derivative_pinching_difference_properties hh hhs hν).2.1

/-- At the midpoint the derivative of the remainder loses one degree and has
negative leading coefficient when the selected roots are distinct. -/
private theorem derivative_pinching_midpoint_degree_leadingCoeff {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hdeg : 1 ≤ h.natDegree) {a b : ℝ} (hab : a < b) :
    (derivative ((X - C a) * (X - C b) * h - (X - C ((a + b) / 2)) ^ 2 * h)).natDegree =
        h.natDegree - 1 ∧
      (derivative ((X - C a) * (X - C b) * h -
        (X - C ((a + b) / 2)) ^ 2 * h)).leadingCoeff < 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < (b - a) ^ 2 / 4 := by positivity
  have hc : -((b - a) ^ 2 / 4) < 0 := by linarith
  rw [pinching_difference_midpoint, derivative_C_mul]
  refine ⟨by rw [natDegree_C_mul hc.ne, natDegree_derivative], ?_⟩
  rw [leadingCoeff_mul, leadingCoeff_C]
  exact mul_neg_of_neg_of_pos hc (hh.derivative (by lia))

/-- A greatest matching parameter is strictly above the midpoint. This is the
degree-loss part of the derivative analogue of Leake--Ryder, Proposition 4.4. -/
private theorem midpoint_lt_of_isGreatest_derivative_pinching {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hhs : h.Splits) (hdeg : 1 ≤ h.natDegree) {a b μ : ℝ}
    (hab : a < b)
    (hmax : IsGreatest
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (derivative ((X - C ν) ^ 2 * h)) =
          largestRoot (derivative ((X - C a) * (X - C b) * h))} μ) :
    (a + b) / 2 < μ := by
  let m := (a + b) / 2
  let Q := fun ν : ℝ => derivative ((X - C ν) ^ 2 * h)
  let R := fun ν : ℝ => derivative ((X - C a) * (X - C b) * h - (X - C ν) ^ 2 * h)
  let t := largestRoot (derivative ((X - C a) * (X - C b) * h))
  by_contra hnot
  have heq : μ = m := le_antisymm (le_of_not_gt hnot) hmax.1.1.1
  have hnear : ∀ᶠ ν in 𝓝[>] m, ν ∈ Ioc m b := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show m < b by dsimp [m]; linarith))]
      with ν hν hνb
    exact ⟨hν, hνb.le⟩
  have hprops : ∀ᶠ ν in 𝓝[>] m, HasPosLeadingCoeff (R ν) ∧ (R ν).Splits ∧
      (R ν).natDegree = h.natDegree := by
    filter_upwards [hnear] with ν hν
    exact derivative_pinching_difference_properties hh hhs
      (by dsimp [m] at hν; linarith [hν.1])
  have hbound : ∀ᶠ ν in 𝓝[>] m, ∀ z ∈ (R ν).roots, z ≤ largestRoot (Q b) := by
    filter_upwards [hnear] with ν hν z hz
    have hle : t ≤ largestRoot (Q ν) := hmax.1.2.symm.le.trans
      (largestRoot_derivative_pinching_mono hh hhs (heq ▸ hν.1.le))
    have hlt : t < largestRoot (Q ν) := lt_of_le_of_ne hle fun hequal =>
      lt_irrefl _ (hν.1.trans_le ((hmax.2 ⟨⟨hν.1.le, hν.2⟩, hequal.symm⟩).trans_eq heq))
    exact (le_largestRoot hz).trans
      ((largestRoot_derivative_pinching_difference_lt hh hhs hdeg
        (by dsimp [m] at hν; linarith [hν.1]) hν.2
        (by dsimp [m] at hν; linarith [hν.1]) hlt).le.trans
        (largestRoot_derivative_pinching_mono hh hhs hν.2))
  obtain ⟨hmiddeg, hmidneg⟩ : (R m).natDegree = h.natDegree - 1 ∧ (R m).leadingCoeff < 0 :=
    derivative_pinching_midpoint_degree_leadingCoeff hh hdeg hab
  have hpred : (R m).coeff (h.natDegree - 1) < 0 := by
    rwa [← hmiddeg, coeff_natDegree]
  have hcoeff (i : ℕ) : Continuous (fun ν => (R ν).coeff i) :=
    continuous_coeff_derivative_pinching_difference h a b i
  have htoplim : Tendsto (fun ν => (R ν).coeff h.natDegree) (𝓝[>] m) (𝓝 0) := by
    rw [← coeff_eq_zero_of_natDegree_lt (p := R m) (n := h.natDegree) (by rw [hmiddeg]; lia)]
    exact (hcoeff _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hpred.not_ge (coeff_pred_nonneg_of_tendsto (by lia : 0 < h.natDegree)
    (hprops.mono fun _ hx => hx.2.2) (hprops.mono fun _ hx => hx.2.1)
    (hprops.mono fun _ hx => hx.1) hbound htoplim
    ((hcoeff (h.natDegree - 1)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] m ≤ 𝓝 m)))

/-- At the upper endpoint the roots of the derivative of the remainder are
bounded by the largest derivative root of the original polynomial. -/
private theorem derivative_pinching_right_roots_le {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) {a b : ℝ} (hab : a < b) :
    ∀ z ∈ (derivative ((X - C a) * (X - C b) * h - (X - C b) ^ 2 * h)).roots,
      z ≤ largestRoot (derivative ((X - C a) * (X - C b) * h)) := by
  have heq : (X - C a) * (X - C b) * h - (X - C b) ^ 2 * h =
      C (b - a) * ((X - C b) * h) := by
    rw [map_sub]
    ring
  rw [heq, derivative_C_mul, roots_C_mul _ (sub_ne_zero.mpr hab.ne')]
  have hinter := strictInterl_mul_X_sub_C (mul_ne_zero (X_sub_C_ne_zero b) hh.ne_zero)
    ((Splits.X_sub_C b).mul hhs) a
  rw [← mul_assoc] at hinter
  exact roots_derivative_le_of_strictInterl hinter
    (by rw [natDegree_X_sub_C_mul hh.ne_zero]; lia)

/-- The derivative of a pinching polynomial vanishes at its largest root. -/
private theorem eval_largestRoot_derivative_pinching {h : ℝ[X]} (hh : h ≠ 0) (hhs : h.Splits)
    (x y : ℝ) :
    (derivative ((X - C x) * (X - C y) * h)).eval
      (largestRoot (derivative ((X - C x) * (X - C y) * h))) = 0 := by
  refine (isRoot_of_mem_roots (largestRoot_mem_roots
    (((Splits.X_sub_C x).mul (Splits.X_sub_C y)).mul hhs).derivative ?_)).eq_zero
  rw [natDegree_derivative, natDegree_pinching hh]
  lia

/-- For a greatest matching parameter, the remainder has the original largest
derivative root, and the parameter is strictly above the midpoint. -/
private theorem largestRoot_derivative_pinching_difference_eq_of_isGreatest {h : ℝ[X]}
    (hh : HasPosLeadingCoeff h) (hhs : h.Splits) (hdeg : 1 ≤ h.natDegree) {a b μ : ℝ}
    (hab : a < b)
    (hmax : IsGreatest
      {ν ∈ Icc ((a + b) / 2) b |
        largestRoot (derivative ((X - C ν) ^ 2 * h)) =
          largestRoot (derivative ((X - C a) * (X - C b) * h))} μ) :
    (a + b) / 2 < μ ∧
      largestRoot (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)) =
        largestRoot (derivative ((X - C a) * (X - C b) * h)) := by
  have hμ := midpoint_lt_of_isGreatest_derivative_pinching hh hhs hdeg hab hmax
  refine ⟨hμ, ?_⟩
  have hRprops := derivative_pinching_difference_properties hh hhs
    (show a + b < 2 * μ by linarith)
  have hP := eval_largestRoot_derivative_pinching hh.ne_zero hhs a b
  have hQ : (derivative ((X - C μ) ^ 2 * h)).eval
      (largestRoot (derivative ((X - C a) * (X - C b) * h))) = 0 := by
    rw [← hmax.1.2]
    simpa only [sq] using eval_largestRoot_derivative_pinching hh.ne_zero hhs μ μ
  have htroot : largestRoot (derivative ((X - C a) * (X - C b) * h)) ∈
      (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)).roots := by
    apply (mem_roots hRprops.1.ne_zero).mpr
    change eval _ _ = 0
    rw [derivative_sub, eval_sub, hP, hQ, sub_self]
  apply le_antisymm _ (le_largestRoot htroot)
  rcases hmax.1.1.2.eq_or_lt with heq | hlt
  · subst μ
    exact largestRoot_le hRprops.2.1 (by rw [hRprops.2.2]; lia)
      (derivative_pinching_right_roots_le hh hhs hab)
  · have htail : ∀ᶠ ν in 𝓝[>] μ,
        largestRoot (derivative ((X - C a) * (X - C b) * h - (X - C ν) ^ 2 * h)) ≤
          largestRoot (derivative ((X - C ν) ^ 2 * h)) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds hlt)] with ν hν hνb
      have hmid := hμ.trans (show μ < ν from hν)
      have hle : largestRoot (derivative ((X - C a) * (X - C b) * h)) ≤
          largestRoot (derivative ((X - C ν) ^ 2 * h)) :=
        hmax.1.2.symm.trans_le (largestRoot_derivative_pinching_mono hh hhs hν.le)
      exact (largestRoot_derivative_pinching_difference_lt hh hhs hdeg
        (by linarith) hνb.le (by linarith)
        (hle.lt_of_ne fun e => (not_le_of_gt hν) (hmax.2 ⟨⟨hmid.le, hνb.le⟩, e.symm⟩))).le
    have hR := continuousAt_largestRoot_derivative_pinching_difference hh hhs hdeg
      (show a + b < 2 * μ by linarith)
    have hQc : ContinuousAt (fun ν => largestRoot (derivative ((X - C ν) ^ 2 * h))) μ :=
      (continuous_largestRoot_derivative_pinching hh.ne_zero hhs).continuousAt
    exact (le_of_tendsto_of_tendsto (hR.tendsto.mono_left nhdsWithin_le_nhds)
      (hQc.tendsto.mono_left nhdsWithin_le_nhds) htail).trans_eq hmax.1.2

/-- **Matched derivative pinching** (the derivative analogue of Leake--Ryder,
Proposition 4.4). For two distinct selected roots and a nonconstant cofactor,
there is a pinching parameter strictly above the midpoint for which both the
pinched polynomial and its positive-leading remainder have the original largest
derivative root. The cofactor must be nonconstant: for constant `h` the pinched
derivative has largest root `μ`, while the original one has `(a + b) / 2`. -/
theorem exists_derivative_pinching_largestRoots_eq {h : ℝ[X]} (hh : HasPosLeadingCoeff h)
    (hhs : h.Splits) (hdeg : 1 ≤ h.natDegree) {a b : ℝ} (hab : a < b) :
    ∃ μ ∈ Ioc ((a + b) / 2) b,
      largestRoot (derivative ((X - C μ) ^ 2 * h)) =
          largestRoot (derivative ((X - C a) * (X - C b) * h)) ∧
        largestRoot (derivative ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h)) =
          largestRoot (derivative ((X - C a) * (X - C b) * h)) := by
  obtain ⟨μ, hmax⟩ := exists_isGreatest_derivative_pinching_largestRoot_eq hh hhs hab.le
  have hmatched :=
    largestRoot_derivative_pinching_difference_eq_of_isGreatest hh hhs hdeg hab hmax
  exact ⟨μ, ⟨hmatched.1, hmax.1.1.2⟩, hmax.1.2, hmatched.2⟩

end RealRooted.LeakeRyder
