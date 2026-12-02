module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripRootCount
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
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
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private theorem next_mul_im_neg {A mu a v q : ℝ} {B z : ℂ} {n : ℕ}
    (hv : 0 < v) (hre : z.re = a) (him : z.im = v)
    (hmu : |mu| ≤ ‖z‖)
    (hgap : A ^ 2 * (v ^ 2 + (mu - a) ^ 2) < 4 * Complex.normSq B * v ^ 2)
    (hzero : A * mu ^ n + 2 * (B * z ^ n).re = 0)
    (hnext : q = A * mu ^ (n + 1) + 2 * (B * z ^ (n + 1)).re) :
    q * (B * z ^ n).im < 0 := by
  let Z := B * z ^ n
  have hz : z ≠ 0 := by intro h; rw [h, Complex.zero_im] at him; linarith
  have hRn : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.mpr hz) _
  have hpow : (mu ^ n) ^ 2 ≤ (‖z‖ ^ n) ^ 2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg mu) hmu n
    have hpa : |mu ^ n| ≤ ‖z‖ ^ n := by simpa only [abs_pow] using hp
    have hp2 := mul_self_le_mul_self (abs_nonneg (mu ^ n)) hpa
    nlinarith [sq_abs (mu ^ n)]
  have hmod : Z.re ^ 2 + Z.im ^ 2 = Complex.normSq B * (‖z‖ ^ n) ^ 2 := by
    calc
      _ = Complex.normSq Z := by simp only [Complex.normSq_apply]; ring
      _ = Complex.normSq B * (Complex.normSq z) ^ n := by
        simp only [Z, map_mul, map_pow]
      _ = _ := by
        rw [← Complex.sq_norm z]
        congr 1
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  have hzs : (2 * Z.re) ^ 2 = (A * mu ^ n) ^ 2 := by
    rw [show 2 * Z.re = -(A * mu ^ n) by linarith [hzero]]
    ring
  have hscale := mul_lt_mul_of_pos_right hgap (sq_pos_of_pos hRn)
  have hcomp := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (sq_nonneg A) (add_nonneg (sq_nonneg v) (sq_nonneg (mu - a))))
  have hmodv := congrArg (fun x : ℝ => 4 * v ^ 2 * x) hmod
  have hstrict : (A * mu ^ n * (mu - a)) ^ 2 < (2 * Z.im * v) ^ 2 := by
    nlinarith [hscale, hcomp, hmodv]
  have hq : q = A * mu ^ n * (mu - a) - 2 * Z.im * v := by
    have hn : q = A * mu ^ n * mu + 2 * (Z * z).re := by
      simpa only [Z, pow_succ, mul_assoc] using hnext
    rw [Complex.mul_re, hre, him] at hn
    linear_combination hn + a * hzero
  have hprod : q * (2 * Z.im * v) < 0 := by
    rw [hq]
    nlinarith [sq_nonneg (A * mu ^ n * (mu - a) - 2 * Z.im * v)]
  have hprod' : (q * Z.im) * (2 * v) < 0 := by nlinarith [hprod]
  by_contra hn
  have hnonneg : 0 ≤ q * Z.im := le_of_not_gt hn
  exact (not_lt_of_ge (mul_nonneg hnonneg (by positivity : 0 ≤ 2 * v))) hprod'

/-- At every negative root in the positive-`rho` strip, the next row has
strictly opposite sign to the imaginary part of the dominant mode. -/
theorem weightedStripRow_eval_mul_im_neg {rho e r : ℝ} (hr : 0 < r)
    (hrrho : r < rho) (hehalf : e ≤ 1 / 2) (n : ℕ)
    (hroot : (weightedStripRow rho e n).IsRoot (-characteristicScale rho r)) :
    (weightedStripRow rho e (n + 1)).eval (-characteristicScale rho r) *
      (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im < 0 := by
  let h := Real.sqrt (rho - r)
  let V := Real.sqrt ((3 * rho + r) / 4)
  let v := r * V / h
  let s := characteristicScale rho r
  let k := s / r ^ 2
  let A := weightedStripAmplitude rho e r
  let B := weightedThreeStateAmplitudeB r v A
  let z : ℂ := 1 + r / 2 + v * Complex.I
  obtain ⟨hv, hv2, hA, hB, hL⟩ := weightedStripPhase_coordinates (e := e) hr hrrho
  change 0 < v at hv
  change v ^ 2 = s + 3 * r ^ 2 / 4 at hv2
  change weightedStripPhaseAmplitude rho e r = B at hB
  change weightedStripPhaseRoot rho r = (h : ℂ) * z at hL
  have hv0 : v ≠ 0 := hv.ne'
  have hs : 0 < s := characteristicScale_pos hr hrrho
  have hk : 0 < k := div_pos hs (sq_pos_of_pos hr)
  have hc : r ^ 3 = s * (rho - r) := by
    dsimp [s, characteristicScale]
    exact (div_mul_cancel₀ _ (sub_pos.mpr hrrho).ne').symm
  have hAk : weightedThreeStateAmplitudeA e k = A := by
    exact (weightedThreeStateAmplitudeA_eq_residue hr.ne').trans hA.symm
  have hvk : v ^ 2 = r ^ 2 * (k + 3 / 4) := by
    dsimp [k]
    rw [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
    nlinarith [hv2]
  have hgap := weightedThreeStateAmplitude_gap_pos hr hv hk hehalf hvk
  rw [hAk] at hgap
  have hg : A ^ 2 * (v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2) <
      4 * Complex.normSq B * v ^ 2 := by
    have hvv : 0 < v ^ 2 := sq_pos_of_pos hv
    have heq : A ^ 2 * (1 + 9 * r ^ 2 / (4 * v ^ 2)) * v ^ 2 =
        A ^ 2 * (v ^ 2 + ((1 - r) - (1 + r / 2)) ^ 2) := by
      field_simp [hv0]
      ring
    have hm := mul_pos hgap hvv
    rw [sub_mul, heq] at hm
    exact sub_pos.mp hm
  have hmu : |1 - r| ≤ ‖z‖ := by
    apply le_of_lt
    apply abs_lt_of_sq_lt_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, normSq_weightedThreeStateCharacteristicRoot hv2]
    nlinarith
  have heval := weightedStripRow_eval_eq_real_expansion (e := e) hs hv hc hv2 n
  have heval' := weightedStripRow_eval_eq_real_expansion (e := e) hs hv hc hv2 (n + 1)
  rw [← hA] at heval heval'
  have hzero : A * (1 - r) ^ n + 2 * (B * z ^ n).re = 0 := by
    exact heval.symm.trans hroot
  have hsign := next_mul_im_neg (A := A) (mu := 1 - r) (a := 1 + r / 2)
    (v := v) (B := B) (z := z) hv (by simp [z]) (by simp [z]) hmu hg hzero heval'
  have hh : 0 < h ^ n := pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr hrrho)) _
  have hscaled : (weightedStripPhaseAmplitude rho e r *
      weightedStripPhaseRoot rho r ^ n).im = h ^ n * (B * z ^ n).im := by
    rw [hB, hL, mul_pow, mul_left_comm B, ← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hscaled]
  nlinarith [mul_neg_of_pos_of_neg hh hsign]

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
  have hsin : 0 < (-1 : ℝ) ^ j * Real.sin (weightedStripPhase rho e n r) := by
    rw [← Real.sin_sub_nat_mul_pi]
    apply Real.sin_pos_of_mem_Ioo
    constructor <;> linarith [hband.1, hband.2]
  have hL : 0 < ‖weightedStripPhaseRoot rho r‖ := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (weightedStripPhaseRoot_mem_slitPlane hrho
      (Set.Ioo_subset_Icc_self hr)))
  have hB : 0 < ‖weightedStripPhaseAmplitude rho e r‖ := by
    have hb := weightedStripPhaseAmplitude_re_pos hrho he hehalf (Set.Ioo_subset_Icc_self hr)
    exact hb.trans_le (Complex.re_le_norm _)
  have him : 0 < (-1 : ℝ) ^ j *
      (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im := by
    rw [weightedStripPhase_im]
    nlinarith [mul_pos (mul_pos hB (pow_pos hL n)) hsin]
  have hnext := weightedStripRow_eval_mul_im_neg hr.1 hr.2 hehalf n hroot
  rw [pow_succ, mul_neg_one]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] at him ⊢ <;>
    nlinarith [him, hnext]

/-- Consecutive normalized rows in the positive-`rho` half-height strip
interlace, with orientation fixed by their positive leading coefficients. -/
theorem weightedStripRow_strictInterl_succ_of_pos {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) := by
  classical
  let p := weightedStripRow rho e n
  let q := weightedStripRow rho e (n + 1)
  have hp := weightedStripRow_hasPosLeadingCoeff hrho.le hehalf n
  have hq := weightedStripRow_hasPosLeadingCoeff hrho.le hehalf (n + 1)
  have hpdeg := weightedStripRow_natDegree hrho.le hehalf n
  have hqdeg := weightedStripRow_natDegree hrho.le hehalf (n + 1)
  obtain ⟨hs, hnd, r, hr, hroot, hcover⟩ := weightedStripRow_roots_of_pos hrho he hehalf n
  by_cases hn : p.natDegree = 0
  · apply StrictInterl.of_natDegree_eq_zero_left hp.ne_zero hn hq.ne_zero
    change q.natDegree ≤ 1
    change p.natDegree = n / 2 at hpdeg
    change q.natDegree = (n + 1) / 2 at hqdeg
    lia
  · apply strictInterl_of_eval_mul_derivative_neg hs hp hq hn
    · change p.natDegree ≤ q.natDegree
      change p.natDegree = n / 2 at hpdeg
      change q.natDegree = (n + 1) / 2 at hqdeg
      lia
    · change q.natDegree ≤ p.natDegree + 1
      change p.natDegree = n / 2 at hpdeg
      change q.natDegree = (n + 1) / 2 at hqdeg
      lia
    intro z hz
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
      have heq : Finset.univ.filter (fun j => x i < x j) = Finset.Iio i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx.lt_iff_gt,
          Finset.mem_Iio]
      rw [heq, Fin.card_Iio]
    have hmem : x i ∈ p.roots := (Polynomial.mem_roots hp.ne_zero).mpr (hroot i).2.1
    have hder := deriv_at_root_sign hs hp (x i) hmem
      (Multiset.count_eq_one_of_mem hnd hmem)
    rw [hcount] at hder
    have hnext := weightedStripRow_eval_succ_sign hrho he hehalf (hroot i).1 n i.val
      (hroot i).2.1 (hroot i).2.2
    rw [pow_succ, mul_neg_one] at hnext
    rcases neg_one_pow_eq_or ℝ i.val with h | h <;>
      rw [h] at hder hnext <;> nlinarith [mul_pos hder hnext]

end RealRooted
