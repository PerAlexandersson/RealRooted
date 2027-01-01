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
import RealRooted.MatrixInterlacing.WeightedThreeStateStripPhase
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.MatrixInterlacing.WeightedThreeStateStripInterlacing
import RealRooted.MatrixInterlacing.WeightedThreeStateStripEffectivePrefix
import RealRooted.PFPolynomial.Closure
import Mathlib.Analysis.SpecificLimits.Basic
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

* For `e < 1` we reuse the phase and first-passage argument of issue #2089 on the closed
  characteristic interval (the `_of_mode_lt` and `_of_gap` lemmas).  The phase amplitude
  stays in the right half-plane because the real residue is below one, and condition (3)
  replaces the bound `A ≤ 1/2` in the domination of the real mode.  This gives `n / 2`
  ordered negative roots, one in each phase band, and the next-row sign at each of them.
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

private theorem weightedStripRow_root_neg_of_le_one {rho e : ℝ} (hrho : 0 ≤ rho) (he : e ≤ 1)
    {n : ℕ} {x : ℝ} (hx : (weightedStripRow rho e n).IsRoot x) : x < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (weightedStripRow_hasNonnegCoeffs_of_le_one hrho he n)
    (by rw [weightedStripRow_coeff_zero]; norm_num) x
    ((mem_roots (weightedStripRow_ne_zero rho e n)).mpr hx)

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
    obtain ⟨hA, hL, hB⟩ := weightedStripPhase_data_zero hrho e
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
    0 < (-1 : ℝ) ^ j * weightedStripOscillation rho e n r :=
  weightedStripOscillation_sign_of_mode_lt
    (weightedStripOscillation_mode_lt_of_tailBound hrho he hr hcut) j hphase

/-! ### Roots for `e < 1` -/

/-- Under the tail condition and `e < 1`, first and last passages select an ordered zero of
the oscillation in each of the `n / 2` phase bands. -/
theorem weightedStripOscillation_exists_roots_of_tailBound {rho e : ℝ} {n : ℕ}
    (hrho : 0 < rho) (he : e < 1) (hcut : WeightedStripTailBound rho n) :
    ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Set.Ioo 0 rho ∧ weightedStripOscillation rho e n (r i) = 0 ∧
        weightedStripPhase rho e n (r i) ∈
          Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi) :=
  weightedStripOscillation_exists_roots_of_mode_lt hrho he fun _ _ hr =>
    weightedStripOscillation_mode_lt_of_tailBound hrho he hr hcut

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
          ∃ i, z = -characteristicScale rho (r i) :=
  weightedStripRow_roots_of_mode_lt hrho he fun _ _ hr =>
    weightedStripOscillation_mode_lt_of_tailBound hrho he hr hcut

/-! ### The next-row sign for `e ≤ 1` -/

/-- Under the tail condition and `e ≤ 1`, at every negative root of `Q_n` the next row has
strictly opposite sign to the imaginary part of the dominant mode. -/
theorem weightedStripRow_eval_mul_im_neg_of_tailBound {rho e r : ℝ} {n : ℕ} (hr : 0 < r)
    (hrrho : r < rho) (he : e ≤ 1) (hcut : WeightedStripTailBound rho n)
    (hroot : (weightedStripRow rho e n).IsRoot (-characteristicScale rho r)) :
    (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r) *
      (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im < 0 :=
  weightedStripRow_eval_mul_im_neg_of_gap hr hrrho
    (fun _ hv hv2 => gap_of_tailBound hr hrrho he hv hv2 hcut) hroot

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
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) :=
  weightedStripRow_strictInterl_succ_of_mode_lt hrho he
    (fun _ _ hr => weightedStripOscillation_mode_lt_of_tailBound hrho he hr hcut)
    fun _ hr j => weightedStripRow_eval_succ_sign_of_tailBound hrho he hr hcut j

/-- At `e = 1`, weak interlacing follows from `e < 1` by the coefficientwise limit `e → 1`;
the tail condition does not depend on `e`. -/
private theorem weightedStripRow_interl_one {rho : ℝ} {n : ℕ} (hrho : 0 < rho)
    (hcut : WeightedStripTailBound rho n) :
    Interl (weightedStripRow rho 1 n) (weightedStripRow rho 1 (n + 1)) := by
  let e : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : e k < 1 := sub_lt_self _ (by positivity)
  have hlim : Tendsto e atTop (𝓝 1) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have hst (k : ℕ) := weightedStripRow_strictInterl_of_lt_one hrho (he k) hcut
  have hcoeff (m i : ℕ) : Tendsto (fun k => (weightedStripRow rho (e k) m).coeff i) atTop
      (𝓝 ((weightedStripRow rho 1 m).coeff i)) := by
    simp only [weightedStripRow_eq_affine rho (e _) m, coeff_add, coeff_C_mul]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul tendsto_const_nhds).add
      (hlim.mul (tendsto_const_nhds (x := (weightedStripRow rho 1 m).coeff i)))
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
