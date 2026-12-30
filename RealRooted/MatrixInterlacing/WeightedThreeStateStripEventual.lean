/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripEffective
public import RealRooted.MatrixInterlacing.WeightedThreeStateStripOscillation
public import RealRooted.SimpleRoots
public import RealRooted.MatrixInterlacing.WeightedThreeStateRows
import all RealRooted.MatrixInterlacing.WeightedThreeStateStripPhase
import all RealRooted.MatrixInterlacing.WeightedThreeStateStripOscillation
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.MatrixInterlacing.WeightedThreeStateStripEffectivePrefix
import RealRooted.EffectiveBKW.ZeroCount
import RealRooted.Interlacing.Residue
import RealRooted.MaWang.CriticalSign
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.PFPolynomial.Closure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eventual interlacing for the weighted three-state strip

This file proves Theorem A of RealRooted issue #2094 and its corollaries, for the normalized
rows `Q_n = weightedStripRow rho e n` with `rho > 0` and `e ≤ 1`.

Write `WeightedStripTailBound rho n` for the uniform amplitude condition (3),
`(k + 1) κ ^ (2 n) < 1` for every `k > 0`.  Under this condition:

* For `e < 1` we rerun the phase and first-passage argument of issue #2089 on the closed
  characteristic interval.  The phase amplitude stays in the right half-plane because the
  real residue is below one, and condition (3) replaces the bound `A ≤ 1/2` in the
  domination of the real mode.  This gives `n / 2` ordered negative roots, one in each
  phase band, and the next-row sign at each of them.
* At `e = 1` the phase amplitude vanishes at `r = rho`, so the phase is not continuous
  there.  We avoid it: rows are affine in `e`, so weak interlacing passes to the limit
  `e → 1`, and the strengthened amplitude estimate rules out common roots.
* Hence `Q_n` has simple negative zeros and strictly interlaces `Q_(n+1)`
  (`weightedStripRow_roots_of_tailBound`, `weightedStripRow_strictInterl_succ_of_tailBound`).

With the explicit cutoff `N = max(2, ⌈(1 - rho) ^ 2 / rho ^ 2⌉)` for `0 < rho ≤ 1/2` this is
Theorem A (`weightedStripRow_eventual`), with the finite-prefix equivalences for real zeros
and for adjacent interlacing.  The tail certificates give the full Theorem B
(`weightedStripRow_splits_all_of_twelfth_le`, and `weightedThreeStateRow_splits_of_twelfth_le` in
the original parameters) and the complete failure set `{7, 8, 9, 10}`
at `(rho, e) = (1/16, 1)` (`weightedStripRow_sixteenth_one_splits_iff_all`).
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted

/-! ### The uniform tail condition -/

/-- The uniform amplitude condition (3) of issue #2094 at row index `n`: `(k + 1) κ ^ (2 n) < 1`
for every `k > 0`, where `weightedStripKappaSq rho k = κ ^ 2`. -/
@[expose] def WeightedStripTailBound (rho : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℝ, 0 < k → (k + 1) * weightedStripKappaSq rho k ^ n < 1

/-- The tail condition never holds at index zero. -/
theorem WeightedStripTailBound.ne_zero {rho : ℝ} {n : ℕ} (h : WeightedStripTailBound rho n) :
    n ≠ 0 := by
  rintro rfl
  have := h 1 one_pos
  norm_num at this

/-- The explicit cutoff `N = max(2, ⌈(1 - rho) ^ 2 / rho ^ 2⌉)` of Theorem A in issue #2094. -/
@[expose] def weightedStripCutoff (rho : ℝ) : ℕ :=
  max 2 ⌈(1 - rho) ^ 2 / rho ^ 2⌉₊

/-- For `0 < rho ≤ 1/2`, the tail condition holds at every index from the explicit cutoff on. -/
theorem weightedStripTailBound_of_cutoff_le {rho : ℝ} {n : ℕ} (hrho : 0 < rho)
    (hhalf : rho ≤ 1 / 2) (hn : weightedStripCutoff rho ≤ n) : WeightedStripTailBound rho n := by
  intro k hk
  apply weightedStripKappaSq_cutoff hrho hhalf _ hk
  have h := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  rwa [div_le_iff₀ (by positivity)] at h

/-! ### Basic facts for `e ≤ 1` -/

private theorem weightedStripRow_ne_zero (rho e : ℝ) (n : ℕ) : weightedStripRow rho e n ≠ 0 := by
  intro h
  have h0 := weightedStripRow_coeff_zero rho e n
  rw [h, coeff_zero] at h0
  norm_num at h0

private theorem weightedStripRow_root_neg_of_le_one {rho e : ℝ} (hrho : 0 ≤ rho) (he : e ≤ 1)
    {n : ℕ} {x : ℝ} (hx : (weightedStripRow rho e n).IsRoot x) : x < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (weightedStripRow_hasNonnegCoeffs_of_le_one hrho he n)
    (by rw [weightedStripRow_coeff_zero]; norm_num) x
    ((mem_roots (weightedStripRow_ne_zero rho e n)).mpr hx)

private theorem weightedStripRow_hasPosLeadingCoeff_of_lt_one {rho e : ℝ} (hrho : 0 ≤ rho)
    (he : e < 1) (n : ℕ) : HasPosLeadingCoeff (weightedStripRow rho e n) := by
  rw [HasPosLeadingCoeff, leadingCoeff, weightedStripRow_natDegree_of_lt_one hrho he n]
  exact weightedStripRow_coeff_pos_of_lt_one hrho he le_rfl

/-! ### The phase for `e < 1` -/

/-- For `e < 1`, the extended real residue is below one on the closed interval. -/
theorem weightedStripAmplitude_lt_one {rho e r : ℝ} (hrho : 0 < rho) (he : e < 1)
    (hr : r ∈ Set.Icc 0 rho) : weightedStripAmplitude rho e r < 1 := by
  have hd : 0 < 3 * rho - 2 * r := by linarith [hr.2]
  rw [weightedStripAmplitude, div_lt_one hd]
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    linarith
  · nlinarith [mul_pos (sub_pos.2 he) h0, hr.2]

/-- For `e < 1`, the extended phase amplitude stays in the open right half-plane. -/
theorem weightedStripPhaseAmplitude_re_pos_of_lt_one {rho e r : ℝ} (hrho : 0 < rho)
    (he : e < 1) (hr : r ∈ Set.Icc 0 rho) : 0 < (weightedStripPhaseAmplitude rho e r).re := by
  have h := weightedStripAmplitude_lt_one hrho he hr
  change 0 < (1 - weightedStripAmplitude rho e r) / 2
  linarith

/-- For `e < 1`, the row phase is continuous on the closed characteristic interval. -/
theorem weightedStripPhase_continuousOn_of_lt_one {rho e : ℝ} (hrho : 0 < rho) (he : e < 1)
    (n : ℕ) : ContinuousOn (weightedStripPhase rho e n) (Set.Icc 0 rho) := by
  apply ContinuousOn.add
  · apply ContinuousOn.mul continuousOn_const
    exact fun r hr => (Complex.continuousAt_arg
      (weightedStripPhaseRoot_mem_slitPlane hrho hr)).comp_continuousWithinAt
        ((weightedStripPhaseRoot_continuous rho).continuousAt.continuousWithinAt)
  · intro r hr
    apply (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inl (weightedStripPhaseAmplitude_re_pos_of_lt_one hrho he hr)))).comp_continuousWithinAt
      (weightedStripPhaseAmplitude_continuousOn hrho e r hr)

/-- For `e ≤ 1`, the phase at the upper endpoint is `n pi / 2`. -/
theorem weightedStripPhase_rho_of_le_one {rho e : ℝ} (hrho : 0 < rho) (he : e ≤ 1) (n : ℕ) :
    weightedStripPhase rho e n rho = n * Real.pi / 2 := by
  have hA : weightedStripAmplitude rho e rho = e := by
    unfold weightedStripAmplitude
    field_simp [hrho.ne']
    ring
  have hL : weightedStripPhaseRoot rho rho = (rho * Real.sqrt rho : ℝ) * Complex.I := by
    have hc : (3 * rho + rho) / 4 = rho := by ring
    apply Complex.ext <;> simp [weightedStripPhaseRoot, hc]
  have hB : weightedStripPhaseAmplitude rho e rho = ((1 - e) / 2 : ℝ) := by
    apply Complex.ext <;> simp [weightedStripPhaseAmplitude, hA]
  rw [weightedStripPhase, hL, hB,
    Complex.arg_real_mul _ (mul_pos hrho (Real.sqrt_pos.mpr hrho)), Complex.arg_I,
    Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ (1 - e) / 2)]
  ring

/-- For `e < 1`, the first passage through `(j+1) pi` and the preceding last passage through
`j pi` enclose an open phase band.  No monotonicity of the phase is assumed. -/
theorem weightedStripPhase_exists_passages_of_lt_one {rho e : ℝ} (hrho : 0 < rho)
    (he : e < 1) (n j : ℕ) (hj : 2 * (j + 1) ≤ n) :
    ∃ x y, x < y ∧ Set.Icc x y ⊆ Set.Icc 0 rho ∧
      IsLeast {t | t ∈ Set.Icc 0 rho ∧ weightedStripPhase rho e n t =
        (j + 1 : ℝ) * Real.pi} y ∧
      IsGreatest {t | t ∈ Set.Icc 0 y ∧ weightedStripPhase rho e n t =
        (j : ℝ) * Real.pi} x ∧
      (∀ t ∈ Set.Ioo x y, weightedStripPhase rho e n t ∈
        Set.Ioo ((j : ℝ) * Real.pi) ((j + 1 : ℝ) * Real.pi)) ∧
      ∀ t ∈ Set.Icc 0 rho, t < y →
        weightedStripPhase rho e n t < (j + 1 : ℝ) * Real.pi := by
  apply exists_first_last_passages hrho.le (weightedStripPhase_continuousOn_of_lt_one hrho he n)
  · linarith [Real.pi_pos]
  · rw [weightedStripPhase_zero hrho]
    exact mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
  · rw [weightedStripPhase_rho_of_le_one hrho he.le]
    have h : (2 : ℝ) * (j + 1) ≤ n := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

/-! ### Amplitude domination from the tail condition -/

/-- The strengthened amplitude estimate in the open characteristic interval, from condition
(3): `A ^ 2 (1 - r) ^ (2 n) (v ^ 2 + 9 r ^ 2 / 4) < 4 |B| ^ 2 |λ_+| ^ (2 n) v ^ 2`. -/
private theorem gap_of_tailBound {rho e r v : ℝ} {n : ℕ} (hr : 0 < r) (hrrho : r < rho)
    (he : e ≤ 1) (hv : 0 < v) (hv2 : v ^ 2 = characteristicScale rho r + 3 * r ^ 2 / 4)
    (hcut : WeightedStripTailBound rho n) :
    weightedStripAmplitude rho e r ^ 2 * ((1 - r) ^ n) ^ 2 *
        (v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2) <
      4 * Complex.normSq (weightedThreeStateAmplitudeB r v (weightedStripAmplitude rho e r)) *
        Complex.normSq (1 + r / 2 + v * Complex.I) ^ n * v ^ 2 := by
  have hs : 0 < characteristicScale rho r := characteristicScale_pos hr hrrho
  have hk : 0 < characteristicScale rho r / r ^ 2 := div_pos hs (pow_pos hr 2)
  have hvk : v ^ 2 = r ^ 2 * (characteristicScale rho r / r ^ 2 + 3 / 4) := by
    rw [mul_add, mul_div_cancel₀ _ (pow_pos hr 2).ne']
    linarith
  have hAk : weightedStripAmplitude rho e r =
      weightedThreeStateAmplitudeA e (characteristicScale rho r / r ^ 2) :=
    (weightedThreeStateAmplitudeA_eq_characteristic hr hrrho).symm
  have hcrit := weightedThreeStateAmplitude_gap_of_kappaSq (e := e) (n := n) hr hv hk he hvk
    (weightedStripKappaSq_nonneg (hr.trans hrrho).le hk.le) (hcut _ hk)
  rw [← hAk] at hcrit
  have hZ := normSq_weightedThreeStateCharacteristicRoot hv2
  have hZpos : 0 < Complex.normSq (1 + r / 2 + v * Complex.I) := by
    rw [hZ]
    positivity
  have hkap : (1 - r) ^ 2 = weightedStripKappaSq rho (characteristicScale rho r / r ^ 2) *
      Complex.normSq (1 + r / 2 + v * Complex.I) := by
    have h := weightedStripKappaSq_eq_characteristic hr hrrho
      (R := Real.sqrt (Complex.normSq (1 + r / 2 + v * Complex.I)))
      (by rw [Real.sq_sqrt hZpos.le, hZ])
    rw [div_pow, Real.sq_sqrt hZpos.le] at h
    rw [← h, div_mul_cancel₀ _ hZpos.ne']
  have hpow : ((1 - r) ^ n) ^ 2 =
      weightedStripKappaSq rho (characteristicScale rho r / r ^ 2) ^ n *
        Complex.normSq (1 + r / 2 + v * Complex.I) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, hkap, mul_pow]
  have hshift : v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2 = (1 + 9 * r ^ 2 / (4 * v ^ 2)) * v ^ 2 := by
    field_simp
    ring
  have hpos : 0 < Complex.normSq (1 + r / 2 + v * Complex.I) ^ n * v ^ 2 := by positivity
  rw [hpow, hshift]
  calc _ = weightedStripAmplitude rho e r ^ 2 *
          weightedStripKappaSq rho (characteristicScale rho r / r ^ 2) ^ n *
          (1 + 9 * r ^ 2 / (4 * v ^ 2)) *
        (Complex.normSq (1 + r / 2 + v * Complex.I) ^ n * v ^ 2) := by ring
    _ < 4 * Complex.normSq (weightedThreeStateAmplitudeB r v (weightedStripAmplitude rho e r)) *
        (Complex.normSq (1 + r / 2 + v * Complex.I) ^ n * v ^ 2) :=
      mul_lt_mul_of_pos_right hcrit hpos
    _ = _ := by ring

/-- Under the tail condition and `e < 1`, the real mode is strictly dominated by the
conjugate pair on the whole closed characteristic interval. -/
theorem weightedStripOscillation_mode_lt_of_tailBound {rho e r : ℝ} (hrho : 0 < rho)
    (he : e < 1) (hr : r ∈ Set.Icc 0 rho) {n : ℕ} (hcut : WeightedStripTailBound rho n) :
    |weightedStripAmplitude rho e r * ((1 - r) * Real.sqrt (rho - r)) ^ n| <
      2 * ‖weightedStripPhaseAmplitude rho e r‖ * ‖weightedStripPhaseRoot rho r‖ ^ n := by
  have hn := hcut.ne_zero
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    have hA : weightedStripAmplitude rho e 0 = 1 / 3 := by
      simp only [weightedStripAmplitude, mul_zero, sub_zero]
      field_simp [hrho.ne']
    have hL : weightedStripPhaseRoot rho 0 = (Real.sqrt rho : ℝ) := by
      apply Complex.ext <;> simp [weightedStripPhaseRoot]
    have hB : weightedStripPhaseAmplitude rho e 0 = (1 / 3 : ℝ) := by
      apply Complex.ext <;> norm_num [weightedStripPhaseAmplitude, hA]
    have hs := pow_pos (Real.sqrt_pos.2 hrho) n
    rw [hA, hL, hB, Complex.norm_real, Complex.norm_real, sub_zero, sub_zero, one_mul,
      abs_mul, abs_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
    linarith
  rcases hr.2.lt_or_eq with h1 | h1
  · let h := Real.sqrt (rho - r)
    let V := Real.sqrt ((3 * rho + r) / 4)
    let v := r * V / h
    obtain ⟨hv, hv2, -, hB, hL⟩ := weightedStripPhase_coordinates (e := e) h0 h1
    have hg := gap_of_tailBound (e := e) h0 h1 he.le hv hv2 hcut
    have hh : 0 < h := Real.sqrt_pos.mpr (sub_pos.mpr h1)
    set A := weightedStripAmplitude rho e r
    set B := weightedThreeStateAmplitudeB r v A
    set z : ℂ := 1 + r / 2 + v * Complex.I
    have hg' : A ^ 2 * ((1 - r) ^ n) ^ 2 < 4 * Complex.normSq B * Complex.normSq z ^ n := by
      have hv0 : 0 < v ^ 2 := pow_pos hv 2
      refine lt_of_mul_lt_mul_right ?_ hv0.le
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) (sq_nonneg ((1 - r) ^ n)))
        (sq_nonneg ((1 - r) - (1 + r / 2)))]
    rw [hB, hL, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    have hnb : ‖B‖ ^ 2 = Complex.normSq B := Complex.sq_norm B
    have hnz : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
    calc (A * ((1 - r) * h) ^ n) ^ 2 = A ^ 2 * ((1 - r) ^ n) ^ 2 * (h ^ n) ^ 2 := by
          rw [mul_pow (1 - r) h n]
          ring
      _ < 4 * Complex.normSq B * Complex.normSq z ^ n * (h ^ n) ^ 2 :=
        mul_lt_mul_of_pos_right hg' (by positivity)
      _ = (2 * ‖B‖ * (h * ‖z‖) ^ n) ^ 2 := by
        rw [← hnb, ← hnz]
        ring
  · subst h1
    have hR : 0 < ‖weightedStripPhaseRoot r r‖ := norm_pos_iff.mpr
      (Complex.slitPlane_ne_zero (weightedStripPhaseRoot_mem_slitPlane hrho hr))
    have hB := (weightedStripPhaseAmplitude_re_pos_of_lt_one hrho he hr).trans_le
      (Complex.re_le_norm _)
    rw [sub_self, Real.sqrt_zero, mul_zero, zero_pow hn, mul_zero, abs_zero]
    positivity

/-- Under the tail condition and `e < 1`, the oscillation has the alternating sign at every
integral phase level. -/
theorem weightedStripOscillation_sign_of_tailBound {rho e r : ℝ} (hrho : 0 < rho)
    (he : e < 1) (hr : r ∈ Set.Icc 0 rho) {n : ℕ} (hcut : WeightedStripTailBound rho n)
    (j : ℕ) (hphase : weightedStripPhase rho e n r = (j : ℝ) * Real.pi) :
    0 < (-1 : ℝ) ^ j * weightedStripOscillation rho e n r := by
  have hbound := abs_lt.mp (weightedStripOscillation_mode_lt_of_tailBound hrho he hr hcut)
  have hpolar := re_mul_pow_eq_norm_mul_cos
    (weightedStripPhaseAmplitude rho e r) (weightedStripPhaseRoot rho r) n
  change (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).re =
    _ * Real.cos (weightedStripPhase rho e n r) at hpolar
  rw [hphase, Real.cos_nat_mul_pi] at hpolar
  rw [weightedStripOscillation, hpolar]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> nlinarith [hbound.1, hbound.2]

/-! ### Roots for `e < 1` -/

/-- Under the tail condition and `e < 1`, first and last passages select an ordered zero of
the oscillation in each of the `n / 2` phase bands. -/
theorem weightedStripOscillation_exists_roots_of_tailBound {rho e : ℝ} {n : ℕ}
    (hrho : 0 < rho) (he : e < 1) (hcut : WeightedStripTailBound rho n) :
    ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Set.Ioo 0 rho ∧ weightedStripOscillation rho e n (r i) = 0 ∧
        weightedStripPhase rho e n (r i) ∈
          Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi) := by
  have hroot (i : Fin (n / 2)) :
      ∃ t, t ∈ Set.Ioo 0 rho ∧ weightedStripOscillation rho e n t = 0 ∧
        weightedStripPhase rho e n t ∈
          Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi) ∧
        ∀ z ∈ Set.Icc 0 rho, z ≤ t →
          weightedStripPhase rho e n z < (i.val + 1 : ℝ) * Real.pi := by
    obtain ⟨x, y, hxy, hsub, hy, hx, hband, hbefore⟩ :=
      weightedStripPhase_exists_passages_of_lt_one hrho he n i.val (by have := i.isLt; lia)
    have hx0 : x ∈ Set.Icc 0 rho := hsub ⟨le_rfl, hxy.le⟩
    have hsx := weightedStripOscillation_sign_of_tailBound hrho he hx0 hcut i.val hx.1.2
    have hsy := weightedStripOscillation_sign_of_tailBound hrho he hy.1.1 hcut (i.val + 1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hy.1.2)
    obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Ioo x y, weightedStripOscillation rho e n t = 0 := by
      have hcont := (weightedStripOscillation_continuousOn (e := e) hrho n).mono hsub
      rcases neg_one_pow_eq_or ℝ i.val with h | h <;> rw [pow_succ, h] at hsy <;> rw [h] at hsx
      · exact intermediate_value_Ioo' hxy.le hcont ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo hxy.le hcont ⟨by linarith, by linarith⟩
    exact ⟨t, ⟨hx0.1.trans_lt ht.1, ht.2.trans_le hy.1.1.2⟩, hzero, hband t ht,
      fun z hz hzt => hbefore z hz (hzt.trans_lt ht.2)⟩
  choose r hr using hroot
  refine ⟨r, fun i j hij => ?_, fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1⟩⟩
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_right (show (i.val : ℝ) + 1 ≤ j.val by exact_mod_cast hij)
    Real.pi_pos.le, (hr j).2.2.1.1, (hr i).2.2.2 (r j) (Set.Ioo_subset_Icc_self (hr j).1) hn]

/-- Under the tail condition and `e < 1`, the row splits with distinct negative roots, which
have an increasing characteristic parametrization in successive phase bands. -/
theorem weightedStripRow_roots_of_tailBound_of_lt_one {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e < 1) (hcut : WeightedStripTailBound rho n) :
    (weightedStripRow rho e n).Splits ∧ (weightedStripRow rho e n).roots.Nodup ∧
      ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧
        (∀ i, r i ∈ Set.Ioo 0 rho ∧
          (weightedStripRow rho e n).IsRoot (-characteristicScale rho (r i)) ∧
          weightedStripPhase rho e n (r i) ∈
            Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi)) ∧
        ∀ z ∈ (weightedStripRow rho e n).roots,
          ∃ i, z = -characteristicScale rho (r i) := by
  obtain ⟨r, hr, hroot⟩ := weightedStripOscillation_exists_roots_of_tailBound hrho he hcut
  let x := fun i => -characteristicScale rho (r i)
  have hx : StrictAnti x := fun i j hij =>
    neg_lt_neg (characteristicScale_strictMonoOn (hroot i).1 (hroot j).1 (hr hij))
  have hxroot (i : Fin (n / 2)) : (weightedStripRow rho e n).IsRoot (x i) :=
    (mul_eq_zero.mp ((weightedStripOscillation_eq_eval (e := e) (hroot i).1.1 (hroot i).1.2
      n).symm.trans (hroot i).2.1)).resolve_left
      (pow_ne_zero _ (Real.sqrt_pos.mpr (sub_pos.mpr (hroot i).1.2)).ne')
  let S := Finset.univ.image x
  obtain ⟨hsplit, hnodup, hcover⟩ := RealRooted.EffectiveBKW.splits_nodup_of_card_roots_ge
    (weightedStripRow_ne_zero rho e n) S
    (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hxroot i)
    (by rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin,
      weightedStripRow_natDegree_of_lt_one hrho.le he])
  refine ⟨hsplit, hnodup, r, hr, fun i => ⟨(hroot i).1, hxroot i, (hroot i).2.2⟩, fun z hz => ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hcover ▸ Multiset.mem_toFinset.mpr hz : z ∈ S)
  exact ⟨i, rfl⟩

/-! ### The next-row sign for `e ≤ 1` -/

private theorem next_mul_im_neg_of_gap {A mu a v q : ℝ} {B z : ℂ} {n : ℕ}
    (hv : 0 < v) (hre : z.re = a) (him : z.im = v)
    (hgap : A ^ 2 * (mu ^ n) ^ 2 * (v ^ 2 + (mu - a) ^ 2) <
      4 * Complex.normSq B * Complex.normSq z ^ n * v ^ 2)
    (hzero : A * mu ^ n + 2 * (B * z ^ n).re = 0)
    (hnext : q = A * mu ^ (n + 1) + 2 * (B * z ^ (n + 1)).re) :
    q * (B * z ^ n).im < 0 := by
  have hmod : (B * z ^ n).re ^ 2 + (B * z ^ n).im ^ 2 =
      Complex.normSq B * Complex.normSq z ^ n := by
    rw [sq, sq, ← Complex.normSq_apply, map_mul, map_pow]
  have hstrict : (A * mu ^ n * (mu - a)) ^ 2 < (2 * (B * z ^ n).im * v) ^ 2 := by
    nlinarith [congrArg (fun x : ℝ => 4 * v ^ 2 * x) hmod,
      congrArg (fun x : ℝ => v ^ 2 * x ^ 2) (show 2 * (B * z ^ n).re = -(A * mu ^ n) by linarith)]
  have hq : q = A * mu ^ n * (mu - a) - 2 * (B * z ^ n).im * v := by
    have hn : q = A * mu ^ n * mu + 2 * ((B * z ^ n) * z).re := by
      rw [hnext, pow_succ, pow_succ, mul_assoc, mul_assoc]
    rw [Complex.mul_re, hre, him] at hn
    linear_combination hn + a * hzero
  have hprod : q * (2 * (B * z ^ n).im * v) < 0 := by
    rw [hq]
    nlinarith [sq_nonneg (A * mu ^ n * (mu - a) - 2 * (B * z ^ n).im * v)]
  by_contra hn
  nlinarith [mul_nonneg (not_lt.1 hn) (by positivity : 0 ≤ 2 * v)]

/-- Under the tail condition and `e ≤ 1`, at every negative root of `Q_n` the next row has
strictly opposite sign to the imaginary part of the dominant mode. -/
theorem weightedStripRow_eval_mul_im_neg_of_tailBound {rho e r : ℝ} {n : ℕ} (hr : 0 < r)
    (hrrho : r < rho) (he : e ≤ 1) (hcut : WeightedStripTailBound rho n)
    (hroot : (weightedStripRow rho e n).IsRoot (-characteristicScale rho r)) :
    (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r) *
      (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im < 0 := by
  let h := Real.sqrt (rho - r)
  let V := Real.sqrt ((3 * rho + r) / 4)
  let v := r * V / h
  let s := characteristicScale rho r
  let A := weightedStripAmplitude rho e r
  let B := weightedThreeStateAmplitudeB r v A
  let z : ℂ := 1 + r / 2 + v * Complex.I
  obtain ⟨hv, hv2, hA, hB, hL⟩ := weightedStripPhase_coordinates (e := e) hr hrrho
  have hs : 0 < s := characteristicScale_pos hr hrrho
  have hc : r ^ 3 = s * (rho - r) :=
    (div_mul_cancel₀ _ (sub_pos.mpr hrrho).ne').symm
  have hg := gap_of_tailBound (e := e) hr hrrho he hv hv2 hcut
  have heval := weightedStripRow_eval_eq_real_expansion (e := e) hs hv hc hv2 n
  have heval' := weightedStripRow_eval_eq_real_expansion (e := e) hs hv hc hv2 (n + 1)
  rw [← hA] at heval heval'
  have hsign := next_mul_im_neg_of_gap (A := A) (mu := 1 - r) (a := 1 + r / 2)
    (v := v) (B := B) (z := z) hv (by simp [z]) (by simp [z]) hg
    (heval.symm.trans hroot) heval'
  have hh : 0 < h ^ n := pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr hrrho)) _
  have hscaled : (weightedStripPhaseAmplitude rho e r *
      weightedStripPhaseRoot rho r ^ n).im = h ^ n * (B * z ^ n).im := by
    rw [hB, hL, mul_pow, mul_left_comm B, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rw [hscaled]
  nlinarith [mul_neg_of_pos_of_neg hh hsign]

/-- Under the tail condition and `e ≤ 1`, the rows `Q_n` and `Q_(n+1)` have no common real
root. -/
theorem weightedStripRow_no_common_root_of_tailBound {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e ≤ 1) (hcut : WeightedStripTailBound rho n) (x : ℝ)
    (hx : (weightedStripRow rho e n).IsRoot x) :
    ¬ (weightedStripRow rho e (n + 1)).IsRoot x := by
  have hxneg := weightedStripRow_root_neg_of_le_one hrho.le he hx
  obtain ⟨r, ⟨hr, hrrho, hscale⟩, _⟩ :=
    existsUnique_characteristicScale_eq hrho (neg_pos.mpr hxneg)
  have heq : -characteristicScale rho r = x := by linarith
  rw [← heq] at hx ⊢
  have hsign := weightedStripRow_eval_mul_im_neg_of_tailBound hr hrrho he hcut hx
  intro hnext
  rw [hnext.eq_zero, zero_mul] at hsign
  exact (lt_irrefl 0) hsign

/-- Under the tail condition and `e < 1`, the root of `Q_n` in phase band `j` gives the
alternating sign of `Q_(n+1)`. -/
theorem weightedStripRow_eval_succ_sign_of_tailBound {rho e r : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e < 1) (hr : r ∈ Set.Ioo 0 rho) (hcut : WeightedStripTailBound rho n) (j : ℕ)
    (hroot : (weightedStripRow rho e n).IsRoot (-characteristicScale rho r))
    (hband : weightedStripPhase rho e n r ∈
      Set.Ioo ((j : ℝ) * Real.pi) ((j + 1 : ℝ) * Real.pi)) :
    0 < (-1 : ℝ) ^ (j + 1) *
      (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r) := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hsin : 0 < (-1 : ℝ) ^ j * Real.sin (weightedStripPhase rho e n r) :=
    Real.sin_sub_nat_mul_pi _ j ▸
      Real.sin_pos_of_mem_Ioo ⟨sub_pos.2 hband.1, by linarith [hband.2]⟩
  have hL : 0 < ‖weightedStripPhaseRoot rho r‖ :=
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (weightedStripPhaseRoot_mem_slitPlane hrho hr'))
  have hB : 0 < ‖weightedStripPhaseAmplitude rho e r‖ :=
    (weightedStripPhaseAmplitude_re_pos_of_lt_one hrho he hr').trans_le (Complex.re_le_norm _)
  have hnext := weightedStripRow_eval_mul_im_neg_of_tailBound hr.1 hr.2 he.le hcut hroot
  rw [weightedStripPhase_im] at hnext
  rw [pow_succ, mul_neg_one]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] at hsin ⊢ <;>
    nlinarith [mul_pos (mul_pos hB (pow_pos hL n)) hsin]

/-! ### Strict interlacing -/

/-- Under the tail condition and `e < 1`, consecutive rows strictly interlace. -/
private theorem weightedStripRow_strictInterl_of_lt_one {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e < 1) (hcut : WeightedStripTailBound rho n) :
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) := by
  classical
  have hp := weightedStripRow_hasPosLeadingCoeff_of_lt_one hrho.le he n
  have hq := weightedStripRow_hasPosLeadingCoeff_of_lt_one hrho.le he (n + 1)
  have hpdeg := weightedStripRow_natDegree_of_lt_one hrho.le he n
  have hqdeg := weightedStripRow_natDegree_of_lt_one hrho.le he (n + 1)
  obtain ⟨hs, hnd, r, hr, hroot, hcover⟩ :=
    weightedStripRow_roots_of_tailBound_of_lt_one hrho he hcut
  set p := weightedStripRow rho e n
  set q := weightedStripRow rho e (n + 1)
  by_cases hn : p.natDegree = 0
  · exact StrictInterl.of_natDegree_eq_zero_left hp.ne_zero hn hq.ne_zero (by lia)
  · refine strictInterl_of_eval_mul_derivative_neg hs hp hq hn (by lia) (by lia) fun z hz => ?_
    obtain ⟨i, rfl⟩ := hcover z ((Polynomial.mem_roots hp.ne_zero).mpr hz)
    let x := fun i => -characteristicScale rho (r i)
    have hx : StrictAnti x := fun i j hij =>
      neg_lt_neg (characteristicScale_strictMonoOn (hroot i).1 (hroot j).1 (hr hij))
    have hmapnd : ((Finset.univ : Finset (Fin (n / 2))).val.map x).Nodup :=
      Finset.univ.nodup.map hx.injective
    have hmapsub : (Finset.univ.val.map x : Multiset ℝ) ⊆ p.roots := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
      exact (Polynomial.mem_roots hp.ne_zero).mpr (hroot j).2.1
    have hmapeq : (Finset.univ.val.map x : Multiset ℝ) = p.roots := by
      apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hmapnd).mpr hmapsub)
      rw [← hs.natDegree_eq_card_roots]
      simpa only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
        using hpdeg.le
    have hcount : p.roots.countP (fun z => x i < z) = i.val := by
      rw [← hmapeq, Multiset.countP_map]
      change (Finset.univ.filter (fun j => x i < x j)).card = i.val
      rw [show Finset.univ.filter (fun j => x i < x j) = Finset.Iio i by
        ext j; simp [hx.lt_iff_gt], Fin.card_Iio]
    have hmem : x i ∈ p.roots := (Polynomial.mem_roots hp.ne_zero).mpr (hroot i).2.1
    have hder := deriv_at_root_sign hs hp (x i) hmem
      (Multiset.count_eq_one_of_mem hnd hmem)
    rw [hcount] at hder
    have hnext := weightedStripRow_eval_succ_sign_of_tailBound hrho he (hroot i).1 hcut i.val
      (hroot i).2.1 (hroot i).2.2
    rw [pow_succ, mul_neg_one] at hnext
    rcases neg_one_pow_eq_or ℝ i.val with h | h <;>
      rw [h] at hder hnext <;> nlinarith [mul_pos hder hnext]

/-- At `e = 1`, weak interlacing follows from `e < 1` by the coefficientwise limit `e → 1`;
the tail condition does not depend on `e`. -/
private theorem weightedStripRow_interl_one {rho : ℝ} {n : ℕ} (hrho : 0 < rho)
    (hcut : WeightedStripTailBound rho n) :
    Interl (weightedStripRow rho 1 n) (weightedStripRow rho 1 (n + 1)) := by
  let e : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : e k < 1 := by
    have := one_div_pos.2 (k.cast_add_one_pos (α := ℝ))
    simp only [e]
    linarith
  have hlim : Tendsto e atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
    rw [sub_zero] at h
    exact h
  have hst (k : ℕ) := weightedStripRow_strictInterl_of_lt_one hrho (he k) hcut
  have hcoeff (m i : ℕ) : Tendsto (fun k => (weightedStripRow rho (e k) m).coeff i) atTop
      (𝓝 ((weightedStripRow rho 1 m).coeff i)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul
      (tendsto_const_nhds (x := (weightedStripRow rho 0 m).coeff i)) |>.add
      (hlim.mul (tendsto_const_nhds (x := (weightedStripRow rho 1 m).coeff i)))
    simp only [sub_self, zero_mul, one_mul, zero_add] at h
    refine h.congr fun k => ?_
    rw [weightedStripRow_eq_affine rho (e k) m, coeff_add, coeff_C_mul, coeff_C_mul]
  exact interl_of_pf_coeff_tendsto_of_natDegree_le (N := (n + 1) / 2)
    (fun k => IsPFPolynomial.of_realRooted_nonneg
      (weightedStripRow_hasNonnegCoeffs_of_le_one hrho.le (he k).le n) (hst k).1.2)
    (fun k => IsPFPolynomial.of_realRooted_nonneg
      (weightedStripRow_hasNonnegCoeffs_of_le_one hrho.le (he k).le (n + 1)) (hst k).2.1.2)
    (fun k => (hst k).toInterl)
    (fun k => (weightedStripRow_natDegree_le _ _ n).trans (by lia))
    (fun k => weightedStripRow_natDegree_le _ _ (n + 1)) (hcoeff n) (hcoeff (n + 1))

/-- Under the tail condition, for `rho > 0` and every `e ≤ 1` (including `e = 1`), the rows
`Q_n` and `Q_(n+1)` strictly interlace. -/
theorem weightedStripRow_strictInterl_succ_of_tailBound {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e ≤ 1) (hcut : WeightedStripTailBound rho n) :
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) := by
  rcases he.lt_or_eq with he | rfl
  · exact weightedStripRow_strictInterl_of_lt_one hrho he hcut
  · exact (weightedStripRow_interl_one hrho hcut).toStrictInterl_of_ne
      (weightedStripRow_ne_zero rho 1 n) (weightedStripRow_ne_zero rho 1 (n + 1))

/-- Under the tail condition, for `rho > 0` and `e ≤ 1`, the row `Q_n` splits with simple
negative roots. -/
theorem weightedStripRow_roots_of_tailBound {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e ≤ 1) (hcut : WeightedStripTailBound rho n) :
    (weightedStripRow rho e n).Splits ∧ HasSimpleRoots (weightedStripRow rho e n) ∧
      ∀ x ∈ (weightedStripRow rho e n).roots, x < 0 := by
  have hi := weightedStripRow_strictInterl_succ_of_tailBound hrho he hcut
  have hsimple := hi.hasSimpleRoots_of_no_common_root fun x h =>
    weightedStripRow_no_common_root_of_tailBound hrho he hcut x h.1 h.2
  exact ⟨hi.1.2, hsimple.1, fun x hx => weightedStripRow_root_neg_of_le_one hrho.le he
    ((mem_roots (weightedStripRow_ne_zero rho e n)).mp hx)⟩

/-! ### Finite-prefix equivalences -/

/-- If the tail condition holds from `N` on, all rows split iff the rows below `N` do. -/
theorem weightedStripRow_splits_iff_of_tailBound {rho e : ℝ} {N : ℕ} (hrho : 0 < rho)
    (he : e ≤ 1) (hN : ∀ n, N ≤ n → WeightedStripTailBound rho n) :
    (∀ n, (weightedStripRow rho e n).Splits) ↔ ∀ n < N, (weightedStripRow rho e n).Splits :=
  ⟨fun h n _ => h n, fun h n => (lt_or_ge n N).elim (h n) fun hn =>
    (weightedStripRow_roots_of_tailBound hrho he (hN n hn)).1⟩

/-- If the tail condition holds from `N` on, all adjacent pairs strictly interlace iff the
pairs `(Q_n, Q_(n+1))` with `n < N` do; this includes the pair `(Q_(N-1), Q_N)`. -/
theorem weightedStripRow_strictInterl_iff_of_tailBound {rho e : ℝ} {N : ℕ} (hrho : 0 < rho)
    (he : e ≤ 1) (hN : ∀ n, N ≤ n → WeightedStripTailBound rho n) :
    (∀ n, StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1))) ↔
      ∀ n < N, StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) :=
  ⟨fun h n _ => h n, fun h n => (lt_or_ge n N).elim (h n) fun hn =>
    weightedStripRow_strictInterl_succ_of_tailBound hrho he (hN n hn)⟩

/-! ### Theorem A -/

/-- Theorem A of issue #2094 (eventual interlacing).  For `0 < rho ≤ 1/2`, `e ≤ 1` and
`n ≥ N = max(2, ⌈(1 - rho) ^ 2 / rho ^ 2⌉)`, the row `Q_n` splits with simple negative roots,
and `Q_n`, `Q_(n+1)` strictly interlace without common roots. -/
theorem weightedStripRow_eventual {rho e : ℝ} {n : ℕ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (he : e ≤ 1) (hn : weightedStripCutoff rho ≤ n) :
    (weightedStripRow rho e n).Splits ∧ HasSimpleRoots (weightedStripRow rho e n) ∧
      (∀ x ∈ (weightedStripRow rho e n).roots, x < 0) ∧
      StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) ∧
      ∀ x, (weightedStripRow rho e n).IsRoot x → ¬ (weightedStripRow rho e (n + 1)).IsRoot x := by
  have hcut := weightedStripTailBound_of_cutoff_le hrho hhalf hn
  exact ⟨(weightedStripRow_roots_of_tailBound hrho he hcut).1,
    (weightedStripRow_roots_of_tailBound hrho he hcut).2.1,
    (weightedStripRow_roots_of_tailBound hrho he hcut).2.2,
    weightedStripRow_strictInterl_succ_of_tailBound hrho he hcut,
    weightedStripRow_no_common_root_of_tailBound hrho he hcut⟩

/-- The finite-prefix test of Theorem A for real zeros: for `0 < rho ≤ 1/2` and `e ≤ 1`, every
row splits (hence has only negative zeros) iff `Q_0, ..., Q_(N-1)` do. -/
theorem weightedStripRow_splits_iff_prefix {rho e : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (he : e ≤ 1) :
    (∀ n, (weightedStripRow rho e n).Splits) ↔
      ∀ n < weightedStripCutoff rho, (weightedStripRow rho e n).Splits :=
  weightedStripRow_splits_iff_of_tailBound hrho he fun _ hn =>
    weightedStripTailBound_of_cutoff_le hrho hhalf hn

/-- The finite-prefix test of Theorem A for adjacent interlacing: for `0 < rho ≤ 1/2` and
`e ≤ 1`, all adjacent pairs strictly interlace iff the pairs with `n < N` do. -/
theorem weightedStripRow_strictInterl_iff_prefix {rho e : ℝ} (hrho : 0 < rho)
    (hhalf : rho ≤ 1 / 2) (he : e ≤ 1) :
    (∀ n, StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1))) ↔
      ∀ n < weightedStripCutoff rho,
        StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) :=
  weightedStripRow_strictInterl_iff_of_tailBound hrho he fun _ hn =>
    weightedStripTailBound_of_cutoff_le hrho hhalf hn

/-! ### Theorem B and the failure set -/

/-- Theorem B of issue #2094 (full numerator range): for `rho ≥ 1/12` and `e ≤ 1`, every row
splits; its roots are negative since the coefficients are nonnegative with constant term one.
The case `rho ≥ 1` is the matrix theorem of issue #2088. -/
theorem weightedStripRow_splits_all_of_twelfth_le {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) (n : ℕ) : (weightedStripRow rho e n).Splits := by
  rcases le_or_gt n 9 with hn | hn
  · exact weightedStripRow_splits_of_twelfth_le hrho he hn
  rcases le_or_gt rho 1 with h1 | h1
  · exact (weightedStripRow_roots_of_tailBound (by linarith) he fun k hk =>
      weightedStripKappaSq_tail_of_twelfth_le hrho h1 hk (by lia)).1
  · have h := (weightedThreeStateRow_isRealRooted (a := 1) (b := rho) (c := 1) (eta := e)
      zero_le_one (by linarith) one_pos (by linarith)
      (le_min he (by rw [div_one]; linarith)) n).2
    rw [weightedThreeStateRow_eq_strip_comp one_ne_zero one_ne_zero n] at h
    simpa using h

/-- Theorem B of issue #2094 in the original parameters: for `a, c > 0`, `b ≥ a c / 12` and
`eta ≤ a`, every physical row splits. -/
theorem weightedThreeStateRow_splits_of_twelfth_le {a b c eta : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : a * c / 12 ≤ b) (heta : eta ≤ a) (n : ℕ) :
    (weightedThreeStateRow a b c eta n).Splits := by
  have hrho : 1 / 12 ≤ b / (a * c) := by
    rw [le_div_iff₀ (mul_pos ha hc)]
    linarith
  rw [weightedThreeStateRow_eq_strip_comp ha.ne' hc.ne' n]
  exact ((weightedStripRow_splits_all_of_twelfth_le hrho ((div_le_one ha).mpr heta)
    n).comp_of_natDegree_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)).C_mul _

/-- The complete failure set of issue #2094: at `(rho, e) = (1/16, 1)`, the row `Q_n` splits
exactly when `n ∉ {7, 8, 9, 10}`.  Rows `n ≥ 16` use the `C_(16,16)` tail certificate. -/
theorem weightedStripRow_sixteenth_one_splits_iff_all (n : ℕ) :
    (weightedStripRow (1 / 16) 1 n).Splits ↔ n < 7 ∨ 10 < n := by
  rcases lt_or_ge n 16 with hn | hn
  · exact weightedStripRow_sixteenth_one_splits_iff hn
  · exact iff_of_true (weightedStripRow_roots_of_tailBound (by norm_num) le_rfl fun k hk =>
      weightedStripKappaSq_tail_of_sixteenth_le le_rfl (by norm_num) hk hn).1 (Or.inr (by lia))

end RealRooted
