/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStrip
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective layer for the weighted three-state strip above half height

This file formalizes the parameter-uniform ingredients of RealRooted issue #2094, which
strengthens the half-height strip of issue #2089 to the full numerator range `0 ≤ e ≤ 1`.

* The normalized rows are affine in `e`, interpolating the rows at `e = 0` and `e = 1`.
* Coefficient support up to `e = 1`: for `e < 1` the row indexed by `n` has degree `n / 2`,
  while at `e = 1` (and `rho > 0`) it has degree `(n - 1) / 2`, since the coefficient of
  `x ^ j` starts at `z ^ (2 j + 1)`.  For `e > 1` the second row has a positive root.
* The amplitude identity (2) of the issue and the uniform amplitude criterion (3): if
  `(k + 1) κ ^ (2 n) < 1`, then the strengthened amplitude estimate used for strict
  interlacing holds simultaneously for every `e ≤ 1`.
* The closed form (4) of `κ ^ 2`, its monotonicity in `rho`, the elementary cutoff
  `(1 - rho) ^ 2 ≤ n rho ^ 2`, and the two exact integer tail certificates
  `C_(12,10)` and `C_(16,16)`, giving the tail bounds for `rho ∈ [1/12, 1]`, `n ≥ 10`, and
  for `rho ∈ [1/16, 1]`, `n ≥ 16`.

The phase-count argument of issue #2089 for `1/2 < e ≤ 1`, which turns these estimates into
eventual interlacing (Theorem A of issue #2094), is in `WeightedThreeStateStripEventual`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### Affine dependence on `e` -/

/-- The normalized rows are affine in the numerator parameter: the row at `e` is the
combination `(1 - e) Q_n(e = 0) + e Q_n(e = 1)`. -/
theorem weightedStripRow_eq_affine (rho e : ℝ) (n : ℕ) :
    weightedStripRow rho e n =
      C (1 - e) * weightedStripRow rho 0 n + C e * weightedStripRow rho 1 n := by
  have h := weightedStripRow_initial rho e
  have h0 := weightedStripRow_initial rho 0
  have h1 := weightedStripRow_initial rho 1
  induction n using nat_threeStepInduction with
  | zero =>
      rw [h.1, h0.1, h1.1]
      simp only [map_sub, map_one]
      ring
  | one =>
      rw [h.2.1, h0.2.1, h1.2.1]
      simp only [map_sub, map_one]
      ring
  | two =>
      rw [h.2.2, h0.2.2, h1.2.2]
      simp only [map_sub, map_one, map_zero, sub_zero, sub_self]
      ring
  | more n hn hn1 hn2 =>
      rw [weightedStripRow_add_three, weightedStripRow_add_three rho 0,
        weightedStripRow_add_three rho 1, hn, hn1, hn2]
      ring

/-! ### Coefficient support up to `e = 1` -/

/-- The three state coordinates vanish above the expected degrees, for all parameters. -/
private theorem weightedThreeState_coeff_vanish (rho e : ℝ) (n : ℕ) :
    (∀ k > n / 2, (weightedThreeState rho 0 1 e n).R.coeff k = 0) ∧
      (∀ k > n / 2, (weightedThreeState rho 0 1 e n).P.coeff k = 0) ∧
      (∀ k > (n + 1) / 2, (weightedThreeState rho 0 1 e n).D.coeff k = 0) := by
  induction n with
  | zero =>
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp [weightedThreeState, coeff_C, coeff_one, show k ≠ 0 by lia]
  | succ n ih =>
      rcases ih with ⟨hR, hP, hD⟩
      simp only [weightedThreeState, weightedThreeStateStep, C_0, C_1, zero_mul, one_mul,
        add_zero]
      refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
      · simp [hR k (by lia), hP k (by lia), hD k (by lia)]
      · simp [hP k (by lia), hD k (by lia)]
      · rintro (_ | k) hk
        · lia
        · simp [coeff_X_mul, hR k (by lia), hD (k + 1) (by lia)]

/-- For `rho ≥ 0` and `e ≤ 1`, the three state coordinates have nonnegative coefficients. -/
private theorem weightedThreeState_nonneg {rho e : ℝ} (hrho : 0 ≤ rho) (he : e ≤ 1)
    (n : ℕ) :
    HasNonnegCoeffs (weightedThreeState rho 0 1 e n).R ∧
      HasNonnegCoeffs (weightedThreeState rho 0 1 e n).P ∧
      HasNonnegCoeffs (weightedThreeState rho 0 1 e n).D := by
  induction n with
  | zero =>
      exact ⟨hasNonnegCoeffs_C (sub_nonneg.mpr he), hasNonnegCoeffs_one, hasNonnegCoeffs_zero⟩
  | succ n ih =>
      rcases ih with ⟨hRnn, hPnn, hDnn⟩
      simp only [weightedThreeState, weightedThreeStateStep, C_0, C_1, zero_mul, one_mul,
        add_zero]
      exact ⟨(hRnn.add ((hasNonnegCoeffs_C hrho).mul hPnn)).add hDnn, hPnn.add hDnn,
        (hasNonnegCoeffs_X.mul hRnn).add hDnn⟩

/-- At `e = 1` the seed coordinate `R` vanishes, which lowers every support by one half. -/
private theorem weightedThreeState_one_vanish (rho : ℝ) (n : ℕ) :
    (∀ k, n < 2 * k + 1 → (weightedThreeState rho 0 1 1 n).R.coeff k = 0) ∧
      (∀ k, 0 < k → n < 2 * k + 1 → (weightedThreeState rho 0 1 1 n).P.coeff k = 0) ∧
      (∀ k, (k = 0 ∨ n < 2 * k) → (weightedThreeState rho 0 1 1 n).D.coeff k = 0) := by
  induction n with
  | zero =>
      simp only [weightedThreeState, sub_self, C_0]
      refine ⟨fun k _ => by simp, fun k hk _ => ?_, fun k _ => by simp⟩
      simp [coeff_one, hk.ne']
  | succ n ih =>
      rcases ih with ⟨hR, hP, hD⟩
      simp only [weightedThreeState, weightedThreeStateStep, C_0, C_1, zero_mul, one_mul,
        add_zero]
      refine ⟨fun k hk => ?_, fun k hk0 hk => ?_, ?_⟩
      · simp [hR k (by lia), hP k (by lia) (by lia), hD k (Or.inr (by lia))]
      · simp [hP k hk0 (by lia), hD k (Or.inr (by lia))]
      · rintro (_ | k) hk
        · simp [hD 0 (Or.inl rfl)]
        · simp [coeff_X_mul, hR k (by lia), hD (k + 1) (Or.inr (by lia))]

/-- At `e = 1` and `rho > 0`, the three state coordinates are positive on their supports. -/
private theorem weightedThreeState_one_pos {rho : ℝ} (hrho : 0 < rho) (n : ℕ) :
    (∀ k, 2 * k + 1 ≤ n → 0 < (weightedThreeState rho 0 1 1 n).R.coeff k) ∧
      (∀ k, (k = 0 ∨ 2 * k + 1 ≤ n) → 0 < (weightedThreeState rho 0 1 1 n).P.coeff k) ∧
      (∀ k, 0 < k → 2 * k ≤ n → 0 < (weightedThreeState rho 0 1 1 n).D.coeff k) := by
  induction n with
  | zero =>
      simp only [weightedThreeState]
      refine ⟨fun k hk => by lia, fun k hk => ?_, fun k hk hk' => by lia⟩
      rcases hk with rfl | hk
      · simp
      · lia
  | succ n ih =>
      rcases ih with ⟨hR, hP, hD⟩
      rcases weightedThreeState_nonneg hrho.le le_rfl n with ⟨hRnn, hPnn, hDnn⟩
      simp only [weightedThreeState, weightedThreeStateStep, C_0, C_1, zero_mul, one_mul,
        add_zero]
      refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
      · simp only [coeff_add, coeff_C_mul]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · linarith [mul_pos hrho (hP 0 (Or.inl rfl)), hRnn 0, hDnn 0]
        · linarith [hD k hk0 (by lia), mul_nonneg hrho.le (hPnn k), hRnn k]
      · simp only [coeff_add]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · linarith [hP 0 (Or.inl rfl), hDnn 0]
        · linarith [hD k hk0 (by lia), hPnn k]
      · rintro (_ | k) hk0 hk
        · lia
        · simp only [coeff_add, coeff_X_mul]
          linarith [hR k (by lia), hDnn (k + 1)]

/-- Every normalized row has nonnegative coefficients for `rho ≥ 0` and `e ≤ 1`. -/
theorem weightedStripRow_hasNonnegCoeffs_of_le_one {rho e : ℝ} (hrho : 0 ≤ rho)
    (he : e ≤ 1) (n : ℕ) : HasNonnegCoeffs (weightedStripRow rho e n) :=
  (weightedThreeState_nonneg hrho he n).2.1

/-- For all parameters, the coefficients of the row indexed by `n` vanish above `n / 2`. -/
theorem weightedStripRow_coeff_eq_zero_of_lt (rho e : ℝ) {n k : ℕ} (hk : n / 2 < k) :
    (weightedStripRow rho e n).coeff k = 0 :=
  (weightedThreeState_coeff_vanish rho e n).2.1 k hk

/-- For all parameters, the row indexed by `n` has degree at most `n / 2`. -/
theorem weightedStripRow_natDegree_le (rho e : ℝ) (n : ℕ) :
    (weightedStripRow rho e n).natDegree ≤ n / 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk => weightedStripRow_coeff_eq_zero_of_lt rho e hk

/-- For `rho ≥ 0` and `e < 1`, every coefficient through `n / 2` is positive. -/
theorem weightedStripRow_coeff_pos_of_lt_one {rho e : ℝ} (hrho : 0 ≤ rho) (he : e < 1)
    {n k : ℕ} (hk : k ≤ n / 2) : 0 < (weightedStripRow rho e n).coeff k := by
  rcases le_or_gt e (1 / 2) with hhalf | hhalf
  · exact (weightedStripRow_coeff_support hrho hhalf n).1 k hk
  · rw [weightedStripRow_eq_affine, coeff_add, coeff_C_mul, coeff_C_mul]
    have h0 := (weightedStripRow_coeff_support hrho (by norm_num : (0 : ℝ) ≤ 1 / 2) n).1 k hk
    have h1 := weightedStripRow_hasNonnegCoeffs_of_le_one hrho le_rfl n k
    nlinarith [mul_pos (sub_pos.mpr he) h0, mul_nonneg (by linarith : (0 : ℝ) ≤ e) h1]

/-- For `rho ≥ 0` and `e < 1`, the row indexed by `n` has degree exactly `n / 2`. -/
theorem weightedStripRow_natDegree_of_lt_one {rho e : ℝ} (hrho : 0 ≤ rho) (he : e < 1)
    (n : ℕ) : (weightedStripRow rho e n).natDegree = n / 2 :=
  natDegree_eq_of_le_of_coeff_ne_zero (weightedStripRow_natDegree_le rho e n)
    (weightedStripRow_coeff_pos_of_lt_one hrho he le_rfl).ne'

/-- At `e = 1`, the coefficients of the row indexed by `n` vanish above `(n - 1) / 2`. -/
theorem weightedStripRow_one_coeff_eq_zero (rho : ℝ) {n k : ℕ} (hk : (n - 1) / 2 < k) :
    (weightedStripRow rho 1 n).coeff k = 0 :=
  (weightedThreeState_one_vanish rho n).2.1 k (by lia) (by lia)

/-- At `e = 1` and `rho > 0`, every coefficient through `(n - 1) / 2` is positive. -/
theorem weightedStripRow_one_coeff_pos {rho : ℝ} (hrho : 0 < rho) {n k : ℕ}
    (hk : k ≤ (n - 1) / 2) : 0 < (weightedStripRow rho 1 n).coeff k :=
  (weightedThreeState_one_pos hrho n).2.1 k (by lia)

/-- At `e = 1`, the row indexed by `n` has degree at most `(n - 1) / 2`. -/
theorem weightedStripRow_one_natDegree_le (rho : ℝ) (n : ℕ) :
    (weightedStripRow rho 1 n).natDegree ≤ (n - 1) / 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk => weightedStripRow_one_coeff_eq_zero rho hk

/-- The degree boundary at `e = 1` from issue #2094: for `rho > 0` the row indexed by `n`
has degree exactly `(n - 1) / 2`. -/
theorem weightedStripRow_one_natDegree {rho : ℝ} (hrho : 0 < rho) (n : ℕ) :
    (weightedStripRow rho 1 n).natDegree = (n - 1) / 2 :=
  natDegree_eq_of_le_of_coeff_ne_zero (weightedStripRow_one_natDegree_le rho n)
    (weightedStripRow_one_coeff_pos hrho le_rfl).ne'

/-- For `e > 1`, the row `Q_2 = 1 + (1 - e) x` already has the positive root `1 / (e - 1)`,
so `e ≤ 1` is necessary for nonpositive real zeros. -/
theorem weightedStripRow_two_isRoot_of_one_lt (rho : ℝ) {e : ℝ} (he : 1 < e) :
    0 < 1 / (e - 1) ∧ (weightedStripRow rho e 2).IsRoot (1 / (e - 1)) := by
  have hpos : 0 < e - 1 := sub_pos.mpr he
  refine ⟨by positivity, ?_⟩
  rw [(weightedStripRow_initial rho e).2.2, IsRoot.def]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
  field_simp
  ring

/-! ### The uniform amplitude estimate -/

/-- For `0 ≤ e ≤ 1` and `k > 0`, the real amplitude satisfies `0 < A < 1`. -/
theorem weightedThreeStateAmplitudeA_mem_unit {e k : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hk : 0 < k) :
    0 < weightedThreeStateAmplitudeA e k ∧ weightedThreeStateAmplitudeA e k < 1 := by
  have hden : 0 < 3 + k := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  rw [weightedThreeStateAmplitudeA, div_lt_one hden]
  nlinarith

/-- For `e ≤ 1` and `k > 0`, the complex amplitude has positive real part. -/
theorem weightedThreeStateAmplitudeB_re_pos {r v e k : ℝ} (he : e ≤ 1) (hk : 0 < k) :
    0 < (weightedThreeStateAmplitudeB r v (weightedThreeStateAmplitudeA e k)).re := by
  have hden : 0 < 3 + k := by positivity
  have hA : weightedThreeStateAmplitudeA e k < 1 := by
    rw [weightedThreeStateAmplitudeA, div_lt_one hden]
    nlinarith
  simp only [weightedThreeStateAmplitudeB]
  linarith

/-- Identity (2) of issue #2094: the `k`-weighted amplitude gap equals
`4 k (1 - e) ((1 - e) k ^ 2 + 3 k + 3) / ((k + 3) (4 k + 3))`. -/
theorem weightedThreeStateAmplitude_weighted_gap_eq {r v e k : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hk : 0 < k) (hvk : v ^ 2 = r ^ 2 * (k + 3 / 4)) :
    (k + 1) * (4 * Complex.normSq
        (weightedThreeStateAmplitudeB r v (weightedThreeStateAmplitudeA e k))) -
      weightedThreeStateAmplitudeA e k ^ 2 * (1 + 9 * r ^ 2 / (4 * v ^ 2)) =
      4 * k * (1 - e) * ((1 - e) * k ^ 2 + 3 * k + 3) / ((k + 3) * (4 * k + 3)) := by
  have hgap := weightedThreeStateAmplitude_gap_eq (A := weightedThreeStateAmplitudeA e k)
    hr hv hk hvk
  rw [weightedThreeStateAmplitude_gap_closedForm hk] at hgap
  have hfrac : 9 * r ^ 2 / (4 * v ^ 2) = 9 / (4 * k + 3) := by
    rw [hvk]
    field_simp
  rw [hfrac] at hgap ⊢
  have hk3 : 3 + k ≠ 0 := by positivity
  have hk3' : k + 3 ≠ 0 := by positivity
  have hk4 : 4 * k + 3 ≠ 0 := by positivity
  rw [sub_eq_iff_eq_add] at hgap
  rw [hgap, weightedThreeStateAmplitudeA]
  field_simp
  ring

/-- The uniform amplitude criterion (3) of issue #2094.  If `(k + 1) κ ^ (2 n) < 1`, written
with `kappaSq = κ ^ 2`, then the strengthened amplitude estimate
`A ^ 2 κ ^ (2 n) (1 + 9 r ^ 2 / (4 v ^ 2)) < 4 |B| ^ 2` holds for every `e ≤ 1`. -/
theorem weightedThreeStateAmplitude_gap_of_kappaSq {r v e k kappaSq : ℝ} {n : ℕ}
    (hr : 0 < r) (hv : 0 < v) (hk : 0 < k) (he : e ≤ 1)
    (hvk : v ^ 2 = r ^ 2 * (k + 3 / 4)) (hkappa : 0 ≤ kappaSq)
    (hcut : (k + 1) * kappaSq ^ n < 1) :
    weightedThreeStateAmplitudeA e k ^ 2 * kappaSq ^ n * (1 + 9 * r ^ 2 / (4 * v ^ 2)) <
      4 * Complex.normSq
        (weightedThreeStateAmplitudeB r v (weightedThreeStateAmplitudeA e k)) := by
  have hid := weightedThreeStateAmplitude_weighted_gap_eq (e := e) hr hv hk hvk
  have hrhs : 0 ≤ 4 * k * (1 - e) * ((1 - e) * k ^ 2 + 3 * k + 3) /
      ((k + 3) * (4 * k + 3)) := by
    have : 0 ≤ 1 - e := sub_nonneg.mpr he
    positivity
  set A := weightedThreeStateAmplitudeA e k
  set B := weightedThreeStateAmplitudeB r v A
  set T := A ^ 2 * (1 + 9 * r ^ 2 / (4 * v ^ 2))
  have hT : 0 ≤ T := by positivity
  have hB : 0 < 4 * Complex.normSq B := by
    have hre := weightedThreeStateAmplitudeB_re_pos (r := r) (v := v) he hk
    rw [Complex.normSq_apply]
    nlinarith [mul_pos hre hre, mul_self_nonneg B.im]
  have hpow : 0 ≤ kappaSq ^ n := pow_nonneg hkappa n
  have hTB : T ≤ (k + 1) * (4 * Complex.normSq B) := by linarith
  have hgoal : A ^ 2 * kappaSq ^ n * (1 + 9 * r ^ 2 / (4 * v ^ 2)) = kappaSq ^ n * T := by
    ring
  rw [hgoal]
  rcases hT.eq_or_lt with hT0 | hT0
  · rw [← hT0, mul_zero]
    exact hB
  · nlinarith [mul_lt_mul_of_pos_right hcut hT0]

/-! ### The explicit cutoff and tail certificates -/

/-- The squared modulus ratio `κ ^ 2` of the real and complex characteristic roots,
in the form (4) of issue #2094. -/
def weightedStripKappaSq (rho k : ℝ) : ℝ :=
  (1 + (1 - rho) * k) ^ 2 / ((1 + k) * (1 + (1 + rho) * k + rho ^ 2 * k ^ 2))

/-- Formula (4) agrees with `κ = (1 - r) / R` for the characteristic parameter `r` and
`R ^ 2 = |λ_+| ^ 2 = 1 + r + r ^ 2 + s`, where `k = s / r ^ 2`. -/
theorem weightedStripKappaSq_eq_characteristic {rho r R : ℝ} (hr : 0 < r) (hrrho : r < rho)
    (hRsq : R ^ 2 = 1 + r + r ^ 2 + characteristicScale rho r) :
    ((1 - r) / R) ^ 2 =
      weightedStripKappaSq rho (characteristicScale rho r / r ^ 2) := by
  have hsub : 0 < rho - r := sub_pos.mpr hrrho
  have hrho : 0 < rho := hr.trans hrrho
  have hk : characteristicScale rho r / r ^ 2 = r / (rho - r) := by
    rw [characteristicScale]
    field_simp
  rw [div_pow, hRsq, hk, weightedStripKappaSq, characteristicScale]
  have h1 : 0 < 1 + r / (rho - r) := by positivity
  have h2 : 0 < 1 + (1 + rho) * (r / (rho - r)) + rho ^ 2 * (r / (rho - r)) ^ 2 := by
    positivity
  field_simp
  ring

/-- The squared ratio is nonnegative for `k ≥ 0` and `rho ≥ 0`. -/
theorem weightedStripKappaSq_nonneg {rho k : ℝ} (hrho : 0 ≤ rho) (hk : 0 ≤ k) :
    0 ≤ weightedStripKappaSq rho k := by
  unfold weightedStripKappaSq
  positivity

/-- The `r`-form of `κ ^ 2` with `r = rho k / (1 + k)` used for monotonicity in `rho`. -/
private theorem weightedStripKappaSq_eq_rForm {rho k : ℝ} (hk : 0 ≤ k) :
    weightedStripKappaSq rho k =
      (1 - rho * k / (1 + k)) ^ 2 /
        (1 + rho * k / (1 + k) + (1 + k) * (rho * k / (1 + k)) ^ 2) := by
  have h1 : 0 < 1 + k := by linarith
  unfold weightedStripKappaSq
  have h2 : 0 < 1 + (1 + rho) * k + rho ^ 2 * k ^ 2 := by nlinarith [sq_nonneg (rho * k)]
  field_simp
  ring

/-- For fixed `k ≥ 0`, `κ ^ 2` decreases as `rho` increases in `[0, 1]`. -/
theorem weightedStripKappaSq_antitone {rho rho' k : ℝ} (hrho : 0 ≤ rho) (hle : rho ≤ rho')
    (hrho' : rho' ≤ 1) (hk : 0 ≤ k) :
    weightedStripKappaSq rho' k ≤ weightedStripKappaSq rho k := by
  rw [weightedStripKappaSq_eq_rForm hk, weightedStripKappaSq_eq_rForm hk]
  have h1 : 0 < 1 + k := by linarith
  have hr0 : 0 ≤ rho * k / (1 + k) := by positivity
  have hrr : rho * k / (1 + k) ≤ rho' * k / (1 + k) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hk) h1.le
  have hr1 : rho' * k / (1 + k) ≤ 1 := by
    rw [div_le_one h1]
    nlinarith
  apply div_le_div₀ (sq_nonneg _) _ (by positivity)
  · nlinarith [mul_le_mul hrr hrr hr0 (hr0.trans hrr)]
  · nlinarith

/-- For `rho > 0` and `k > 0`, the squared ratio is strictly less than one. -/
theorem weightedStripKappaSq_lt_one {rho k : ℝ} (hrho : 0 < rho) (hk : 0 < k) :
    weightedStripKappaSq rho k < 1 := by
  unfold weightedStripKappaSq
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos hrho hk, mul_pos (mul_pos hrho hk) hk, pow_pos (mul_pos hrho hk) 2,
    mul_pos (pow_pos (mul_pos hrho hk) 2) hk]

/-- The key comparison of the explicit cutoff: with `q = rho ^ 2 / (1 - rho) ^ 2`,
`κ ^ 2 (1 + q k) < 1` for `0 < rho ≤ 1/2` and `k > 0`. -/
private theorem weightedStripKappaSq_mul_lt_one {rho k : ℝ} (hrho : 0 < rho)
    (hhalf : rho ≤ 1 / 2) (hk : 0 < k) :
    weightedStripKappaSq rho k * (1 + rho ^ 2 / (1 - rho) ^ 2 * k) < 1 := by
  have h1 : 0 < 1 - rho := by linarith
  have hden : 0 < (1 + k) * (1 + (1 + rho) * k + rho ^ 2 * k ^ 2) := by positivity
  unfold weightedStripKappaSq
  rw [div_mul_eq_mul_div, div_lt_one hden]
  have hq : 1 + rho ^ 2 / (1 - rho) ^ 2 * k = ((1 - rho) ^ 2 + rho ^ 2 * k) / (1 - rho) ^ 2 := by
    field_simp
  rw [hq, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have hc0 : 0 < 3 * rho * (1 - rho) ^ 2 - rho ^ 2 := by nlinarith
  have hc1 : 0 < 3 * rho * (1 - rho) ^ 2 - 2 * rho ^ 2 * (1 - rho) := by nlinarith
  nlinarith [mul_pos hc0 hk, mul_pos (mul_pos hc1 hk) hk]

/-- The elementary explicit cutoff of issue #2094: for `0 < rho ≤ 1/2`, every `n` with
`(1 - rho) ^ 2 ≤ n rho ^ 2` satisfies `(k + 1) κ ^ (2 n) < 1` for all `k > 0`. -/
theorem weightedStripKappaSq_cutoff {rho k : ℝ} {n : ℕ} (hrho : 0 < rho)
    (hhalf : rho ≤ 1 / 2) (hn : (1 - rho) ^ 2 ≤ n * rho ^ 2) (hk : 0 < k) :
    (k + 1) * weightedStripKappaSq rho k ^ n < 1 := by
  set q := rho ^ 2 / (1 - rho) ^ 2
  have h1 : 0 < 1 - rho := by linarith
  have hq : 0 ≤ q := by positivity
  have hnq : 1 ≤ n * q := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    exact hn
  have hkap := weightedStripKappaSq_mul_lt_one hrho hhalf hk
  have hkap0 := weightedStripKappaSq_nonneg hrho.le hk.le
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hn
    nlinarith
  have hbern : 1 + n * (q * k) ≤ (1 + q * k) ^ n :=
    one_add_mul_le_pow (by nlinarith [mul_nonneg hq hk.le]) n
  have hk1 : k + 1 ≤ (1 + q * k) ^ n := by nlinarith [mul_le_mul_of_nonneg_right hnq hk.le]
  have hprod : (weightedStripKappaSq rho k * (1 + q * k)) ^ n < 1 :=
    pow_lt_one₀ (by positivity) hkap hn0
  rw [mul_pow] at hprod
  nlinarith [mul_le_mul_of_nonneg_left hk1 (pow_nonneg hkap0 n)]

/-- The exact integer tail certificate `C_(12,10)` of issue #2094, in the form
`(k + 1) κ ^ 20 < 1` at `rho = 1/12`, for every `k > 0`. -/
theorem weightedStripKappaSq_twelfth_tail {k : ℝ} (hk : 0 < k) :
    (k + 1) * weightedStripKappaSq (1 / 12) k ^ 10 < 1 := by
  have hcert : (12 + 11 * k) ^ 20 < (1 + k) ^ 9 * (k ^ 2 + 156 * k + 144) ^ 10 := by
    rw [← sub_pos]
    ring_nf
    positivity
  have hrw : weightedStripKappaSq (1 / 12) k =
      (12 + 11 * k) ^ 2 / ((1 + k) * (k ^ 2 + 156 * k + 144)) := by
    unfold weightedStripKappaSq
    field_simp
    ring
  rw [hrw, div_pow, mul_div_assoc', div_lt_one (by positivity)]
  calc (k + 1) * ((12 + 11 * k) ^ 2) ^ 10 = (1 + k) * (12 + 11 * k) ^ 20 := by ring
    _ < (1 + k) * ((1 + k) ^ 9 * (k ^ 2 + 156 * k + 144) ^ 10) :=
        mul_lt_mul_of_pos_left hcert (by linarith)
    _ = ((1 + k) * (k ^ 2 + 156 * k + 144)) ^ 10 := by ring

/-- The exact integer tail certificate `C_(16,16)` of issue #2094, in the form
`(k + 1) κ ^ 32 < 1` at `rho = 1/16`, for every `k > 0`. -/
theorem weightedStripKappaSq_sixteenth_tail {k : ℝ} (hk : 0 < k) :
    (k + 1) * weightedStripKappaSq (1 / 16) k ^ 16 < 1 := by
  have hcert : (16 + 15 * k) ^ 32 < (1 + k) ^ 15 * (k ^ 2 + 272 * k + 256) ^ 16 := by
    rw [← sub_pos]
    ring_nf
    positivity
  have hrw : weightedStripKappaSq (1 / 16) k =
      (16 + 15 * k) ^ 2 / ((1 + k) * (k ^ 2 + 272 * k + 256)) := by
    unfold weightedStripKappaSq
    field_simp
    ring
  rw [hrw, div_pow, mul_div_assoc', div_lt_one (by positivity)]
  calc (k + 1) * ((16 + 15 * k) ^ 2) ^ 16 = (1 + k) * (16 + 15 * k) ^ 32 := by ring
    _ < (1 + k) * ((1 + k) ^ 15 * (k ^ 2 + 272 * k + 256) ^ 16) :=
        mul_lt_mul_of_pos_left hcert (by linarith)
    _ = ((1 + k) * (k ^ 2 + 272 * k + 256)) ^ 16 := by ring

/-- Transfer of a tail bound to larger `rho ≤ 1` and larger indices, by monotonicity. -/
private theorem weightedStripKappaSq_tail_mono {rho0 rho k : ℝ} {N n : ℕ}
    (hrho0 : 0 < rho0) (hle : rho0 ≤ rho) (hrho : rho ≤ 1) (hk : 0 < k) (hn : N ≤ n)
    (hN : (k + 1) * weightedStripKappaSq rho0 k ^ N < 1) :
    (k + 1) * weightedStripKappaSq rho k ^ n < 1 := by
  have h0 := weightedStripKappaSq_nonneg (hrho0.trans_le hle).le hk.le
  have hanti := weightedStripKappaSq_antitone hrho0.le hle hrho hk.le
  have h1 := (weightedStripKappaSq_lt_one hrho0 hk).le
  have hpow : weightedStripKappaSq rho k ^ n ≤ weightedStripKappaSq rho0 k ^ N :=
    (pow_le_pow_left₀ h0 hanti n).trans (pow_le_pow_of_le_one (h0.trans hanti) h1 hn)
  nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ k + 1)]

/-- The tail estimate of Theorem B in issue #2094: for `1/12 ≤ rho ≤ 1` and `n ≥ 10`,
`(k + 1) κ ^ (2 n) < 1` for every `k > 0`. -/
theorem weightedStripKappaSq_tail_of_twelfth_le {rho k : ℝ} {n : ℕ}
    (hrho : 1 / 12 ≤ rho) (hrho1 : rho ≤ 1) (hk : 0 < k) (hn : 10 ≤ n) :
    (k + 1) * weightedStripKappaSq rho k ^ n < 1 :=
  weightedStripKappaSq_tail_mono (by norm_num) hrho hrho1 hk hn
    (weightedStripKappaSq_twelfth_tail hk)

/-- The `N = 16` analytic tail estimate at `rho = 1/16` from issue #2094, transferred to
`1/16 ≤ rho ≤ 1` and all `n ≥ 16`. -/
theorem weightedStripKappaSq_tail_of_sixteenth_le {rho k : ℝ} {n : ℕ}
    (hrho : 1 / 16 ≤ rho) (hrho1 : rho ≤ 1) (hk : 0 < k) (hn : 16 ≤ n) :
    (k + 1) * weightedStripKappaSq rho k ^ n < 1 :=
  weightedStripKappaSq_tail_mono (by norm_num) hrho hrho1 hk hn
    (weightedStripKappaSq_sixteenth_tail hk)

end RealRooted
