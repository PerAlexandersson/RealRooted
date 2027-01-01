module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripRootCount
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.MatrixInterlacing.WeightedThreeStateStripEffective
import RealRooted.Interlacing.Residue
import RealRooted.MaWang.CriticalSign
import RealRooted.MaWang.Weak.DerivativeSign
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacent interlacing in the positive-transition strip

The strengthened amplitude estimate fixes the next-row sign at every old root.
The phase bands orient these signs and give interlacing with no common roots.
Source: RealRooted issue #2089, characteristic-root proof.

The sign and interlacing steps are stated for an arbitrary amplitude estimate
(`weightedStripRow_eval_mul_im_neg_of_gap`) and for `e < 1` with a dominated real mode
(`weightedStripRow_strictInterl_succ_of_mode_lt`), so that the tail condition of issue #2094
in `WeightedThreeStateStripEventual` reuses them.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private theorem next_mul_im_neg {A mu a v q : ℝ} {B z : ℂ} {n : ℕ}
    (hv : 0 < v) (hre : z.re = a) (him : z.im = v)
    (hgap : A ^ 2 * (mu ^ n) ^ 2 * (v ^ 2 + (mu - a) ^ 2) <
      4 * Complex.normSq B * Complex.normSq z ^ n * v ^ 2)
    (hzero : A * mu ^ n + 2 * (B * z ^ n).re = 0)
    (hnext : q = A * mu ^ (n + 1) + 2 * (B * z ^ (n + 1)).re) :
    q * (B * z ^ n).im < 0 := by
  have hmod := Complex.normSq_apply (B * z ^ n)
  rw [map_mul, map_pow] at hmod
  have hstrict : (A * mu ^ n * (mu - a)) ^ 2 < (2 * (B * z ^ n).im * v) ^ 2 := by
    nlinarith [congrArg (fun x : ℝ => 4 * v ^ 2 * x) hmod,
      congrArg (fun x : ℝ => v ^ 2 * x ^ 2) (show 2 * (B * z ^ n).re = -(A * mu ^ n) by linarith)]
  have hq : q = A * mu ^ n * (mu - a) - 2 * (B * z ^ n).im * v := by
    rw [hnext, pow_succ, pow_succ, ← mul_assoc B, Complex.mul_re, hre, him]
    linear_combination a * hzero
  refine neg_of_mul_neg_right (a := 2 * v) ?_ (by positivity)
  rw [hq]
  nlinarith [sq_nonneg (A * mu ^ n * (mu - a) - 2 * (B * z ^ n).im * v)]

/-- At a negative root `-s(r)` of `Q_n`, the strengthened amplitude estimate
`A ^ 2 (1 - r) ^ (2 n) (v ^ 2 + 9 r ^ 2 / 4) < 4 |B| ^ 2 |λ_+| ^ (2 n) v ^ 2` forces the next
row to have strictly opposite sign to the imaginary part of the dominant mode. -/
theorem weightedStripRow_eval_mul_im_neg_of_gap {rho e r : ℝ} {n : ℕ} (hr : 0 < r)
    (hrrho : r < rho)
    (hgap : ∀ v : ℝ, 0 < v → v ^ 2 = characteristicScale rho r + 3 * r ^ 2 / 4 →
      weightedStripAmplitude rho e r ^ 2 * ((1 - r) ^ n) ^ 2 *
          (v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2) <
        4 * Complex.normSq (weightedThreeStateAmplitudeB r v (weightedStripAmplitude rho e r)) *
          Complex.normSq (1 + r / 2 + v * Complex.I) ^ n * v ^ 2)
    (hroot : (weightedStripRow rho e n).IsRoot (-characteristicScale rho r)) :
    (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r) *
      (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im < 0 := by
  let h := Real.sqrt (rho - r)
  let v := r * Real.sqrt ((3 * rho + r) / 4) / h
  let A := weightedStripAmplitude rho e r
  let B := weightedThreeStateAmplitudeB r v A
  let z : ℂ := 1 + r / 2 + v * Complex.I
  obtain ⟨hv, hv2, hA, hB, hL⟩ := weightedStripPhase_coordinates (e := e) hr hrrho
  have hev := weightedStripRow_eval_eq_real_expansion (e := e) (characteristicScale_pos hr hrrho)
    hv (div_mul_cancel₀ _ (sub_pos.mpr hrrho).ne').symm hv2
  rw [← hA] at hev
  have hsign := next_mul_im_neg (A := A) (mu := 1 - r) (a := 1 + r / 2)
    (v := v) (B := B) (z := z) hv (by simp [z]) (by simp [z])
    (hgap v hv hv2) ((hev n).symm.trans hroot) (hev (n + 1))
  have hscaled : (weightedStripPhaseAmplitude rho e r *
      weightedStripPhaseRoot rho r ^ n).im = h ^ n * (B * z ^ n).im := by
    rw [hB, hL, mul_pow, mul_left_comm B, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rw [hscaled]
  nlinarith [mul_neg_of_pos_of_neg (pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr hrrho)) n) hsign]

/-- At every negative root in the positive-`rho` strip, the next row has
strictly opposite sign to the imaginary part of the dominant mode. -/
theorem weightedStripRow_eval_mul_im_neg {rho e r : ℝ} (hr : 0 < r)
    (hrrho : r < rho) (hehalf : e ≤ 1 / 2) (n : ℕ)
    (hroot : (weightedStripRow rho e n).IsRoot (-characteristicScale rho r)) :
    (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r) *
      (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im < 0 := by
  refine weightedStripRow_eval_mul_im_neg_of_gap hr hrrho (fun v hv hv2 => ?_) hroot
  let s := characteristicScale rho r
  let A := weightedStripAmplitude rho e r
  have hs : 0 < s := characteristicScale_pos hr hrrho
  have hvk : v ^ 2 = r ^ 2 * (s / r ^ 2 + 3 / 4) := by
    rw [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
    linarith
  have hgap := weightedThreeStateAmplitude_gap_pos hr hv (div_pos hs (sq_pos_of_pos hr))
    hehalf hvk
  have hAk : weightedThreeStateAmplitudeA e (s / r ^ 2) = A :=
    weightedThreeStateAmplitudeA_eq_characteristic hr hrrho
  rw [hAk] at hgap
  have hg : A ^ 2 * (v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2) <
      4 * Complex.normSq (weightedThreeStateAmplitudeB r v A) * v ^ 2 := by
    have heq : A ^ 2 * (1 + 9 * r ^ 2 / (4 * v ^ 2)) * v ^ 2 =
        A ^ 2 * (v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2) := by
      field_simp
      ring
    nlinarith [mul_pos hgap (sq_pos_of_pos hv)]
  have hZ := normSq_weightedThreeStateCharacteristicRoot hv2
  have hpow : ((1 - r) ^ n) ^ 2 ≤ Complex.normSq (1 + r / 2 + v * Complex.I) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, hZ]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) n
  have hw : 0 < Complex.normSq (1 + r / 2 + v * Complex.I) ^ n := by
    rw [hZ]
    positivity
  nlinarith [mul_lt_mul_of_pos_right hg hw, mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (sq_nonneg A) (add_nonneg (sq_nonneg v) (sq_nonneg ((1 - r) - (1 + r / 2)))))]

/-- Adjacent rows in the positive-`rho` strip have no common real root.
This records strictness separately from `StrictInterl`, which allows shared roots. -/
theorem weightedStripRow_no_common_root_of_pos {rho e : ℝ} (hrho : 0 < rho)
    (hehalf : e ≤ 1 / 2) (n : ℕ) (x : ℝ)
    (hx : (weightedStripRow rho e n).IsRoot x) :
    ¬ (weightedStripRow rho e (n + 1)).IsRoot x := by
  have hxneg := weightedStripRow_root_neg hrho.le hehalf n hx
  obtain ⟨r, ⟨hr, hrrho, hscale⟩, _⟩ :=
    existsUnique_characteristicScale_eq hrho (neg_pos.mpr hxneg)
  have heq : -characteristicScale rho r = x := by linarith
  rw [← heq] at hx ⊢
  have hsign := weightedStripRow_eval_mul_im_neg hr hrrho hehalf n hx
  intro hnext
  rw [hnext.eq_zero, zero_mul] at hsign
  exact (lt_irrefl 0) hsign

/-- The root in band `j` gives the expected alternating sign of the next row. -/
theorem weightedStripRow_eval_succ_sign {rho e r : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (hr : r ∈ Set.Ioo 0 rho) (n j : ℕ)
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
    (weightedStripPhaseAmplitude_re_pos hrho he hehalf hr').trans_le (Complex.re_le_norm _)
  have hnext := weightedStripRow_eval_mul_im_neg hr.1 hr.2 hehalf n hroot
  rw [weightedStripPhase_im] at hnext
  rw [pow_succ, mul_neg_one]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] at hsin ⊢ <;>
    nlinarith [mul_pos (mul_pos hB (pow_pos hL n)) hsin]

/-- For `e < 1`, if the real mode of row `n` is dominated by the conjugate pair on the closed
characteristic interval and the root of `Q_n` in phase band `j` gives the alternating sign of
`Q_(n+1)`, then `Q_n` and `Q_(n+1)` strictly interlace. -/
theorem weightedStripRow_strictInterl_succ_of_mode_lt {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e < 1) (hmode : n ≠ 0 → ∀ r ∈ Set.Icc 0 rho,
      |weightedStripAmplitude rho e r * ((1 - r) * Real.sqrt (rho - r)) ^ n| <
        2 * ‖weightedStripPhaseAmplitude rho e r‖ * ‖weightedStripPhaseRoot rho r‖ ^ n)
    (hsign : ∀ r ∈ Set.Ioo 0 rho, ∀ j : ℕ,
      (weightedStripRow rho e n).IsRoot (-characteristicScale rho r) →
      weightedStripPhase rho e n r ∈ Set.Ioo ((j : ℝ) * Real.pi) ((j + 1 : ℝ) * Real.pi) →
      0 < (-1 : ℝ) ^ (j + 1) *
        (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r)) :
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) := by
  classical
  have hp := weightedStripRow_hasPosLeadingCoeff_of_lt_one hrho.le he n
  have hq := weightedStripRow_hasPosLeadingCoeff_of_lt_one hrho.le he (n + 1)
  have hpdeg := weightedStripRow_natDegree_of_lt_one hrho.le he n
  have hqdeg := weightedStripRow_natDegree_of_lt_one hrho.le he (n + 1)
  obtain ⟨hs, hnd, r, hr, hroot, hcover⟩ := weightedStripRow_roots_of_mode_lt hrho he hmode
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
    have hnext := hsign (r i) (hroot i).1 i.val (hroot i).2.1 (hroot i).2.2
    rw [pow_succ, mul_neg_one] at hnext
    rcases neg_one_pow_eq_or ℝ i.val with h | h <;>
      rw [h] at hder hnext <;> nlinarith [mul_pos hder hnext]

/-- Consecutive normalized rows in the positive-`rho` half-height strip
interlace, with orientation fixed by their positive leading coefficients. -/
theorem weightedStripRow_strictInterl_succ_of_pos {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) :=
  weightedStripRow_strictInterl_succ_of_mode_lt hrho (by linarith)
    (fun hn _ hr => weightedStripOscillation_mode_lt hrho he hehalf hr hn)
    fun _ hr j => weightedStripRow_eval_succ_sign hrho he hehalf hr n j

end RealRooted
