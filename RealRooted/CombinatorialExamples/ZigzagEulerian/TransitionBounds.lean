module

public import RealRooted.CombinatorialExamples.ZigzagEulerian.Multiplication
import RealRooted.CenteredEulerian.ColumnBound
import RealRooted.CenteredEulerian.ArcsinBound
import RealRooted.CenteredEulerian.HBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The correction in the first-order zig-zag recurrence

We separate the limiting ratio from the exponentially small errors. The first
part is controlled by the series for `x / arcsin x`, whose square is already
estimated in the centered Eulerian library. For the errors we sum absolute
values over the two dual indices in the reverse order.

We use the existing Euler coefficient formula and arcsine bound. Only
scalar inequalities from the column estimates enter this proof.
-/

public section

open Finset PowerSeries Real RealRooted.CenteredEulerian

noncomputable section

namespace RealRooted.ZigzagEulerian

private theorem fourth : eulerCoeff 4 = 5 / 24 := by
  have h := coeff_eulerS_mul_cosS 4
  simp [Finset.Nat.sum_antidiagonal_succ, coeff_cosS, coeff_sinS, eulerCoeff_zero,
    eulerCoeff_two] at h
  norm_num [Nat.factorial] at h
  linarith

theorem ratio_one : ratio 1 = 2 := by norm_num [ratio, eulerCoeff_one, eulerCoeff_two]

theorem ratio_two : ratio 2 = 3 / 2 := by norm_num [ratio, eulerCoeff_two, eulerCoeff_three]

private theorem ratio_three : ratio 3 = 8 / 5 := by norm_num [ratio, eulerCoeff_three, fourth]

private theorem tail_bound (k : ℕ) :
    |Tsum (k + 4)| ≤ 0.018 * (1 / 3 : ℝ) ^ k := by
  refine (abs_Tsum_le (by lia : 2 ≤ k + 4)).trans ?_
  have h := Ssum_shift_le (k + 1)
  rw [pow_succ] at h
  have hx : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith [mul_le_mul_of_nonneg_left Ssum_three_le
    (by positivity : 0 ≤ (1 / 3 : ℝ) ^ k)]

/-- The ratio approaches the limiting value with a geometric error. -/
theorem abs_ratio_sub_le (k : ℕ) :
    |ratio (k + 3) - π / 2| ≤ 0.04 * (1 / 3 : ℝ) ^ k := by
  have ht := tail_bound (k + 1)
  rw [pow_succ] at ht
  have hs : 0.994 ≤ 1 + Tsum (k + 5) := by
    linarith [neg_abs_le (Tsum (k + 5)),
      pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)]
  have hp : 0 < 1 + Tsum (k + 5) := by linarith
  have ha : ratio (k + 3) - π / 2 =
      π / 2 * ((Tsum (k + 4) - Tsum (k + 5)) / (1 + Tsum (k + 5))) := by
    rw [ratio, eulerCoeff_formula (by lia), eulerCoeff_formula (by lia)]
    have := Real.pi_pos
    rw [show k + 3 + 1 + 1 = k + 4 + 1 by lia, pow_succ _ (k + 4)]
    field_simp
    ring
  have ht' : |Tsum (k + 4) - Tsum (k + 5)| ≤ 0.024 * (1 / 3 : ℝ) ^ k := by
    linarith [abs_sub (Tsum (k + 4)) (Tsum (k + 5)), tail_bound k]
  rw [ha, abs_mul, abs_of_pos (by positivity : 0 < π / 2), abs_div, abs_of_pos hp,
    ← mul_div_assoc, div_le_iff₀ hp]
  exact (mul_le_mul (by linarith [Real.pi_lt_d4] : π / 2 ≤ 1.571) ht' (abs_nonneg _)
    (by norm_num)).trans (by
      have hx : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
      linarith [mul_le_mul_of_nonneg_right hs hx])

theorem ratio_le (n : ℕ) : ratio (n + 2) ≤ 8 / 5 := by
  rcases n with _ | _ | n
  · rw [ratio_two]; norm_num
  · exact ratio_three.le
  · have hh := abs_ratio_sub_le (n + 1)
    rw [pow_succ] at hh
    linarith [le_abs_self (ratio (n + 4) - π / 2), Real.pi_lt_d4,
      pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)]

private theorem qf_small (k : ℕ) : |alpha (k + 4) 1| ≤ 1 / 6 := by
  rw [alpha_one_eq, coeff_qf_eq, ite_eq_left (by lia), show k + 4 - 2 = k + 2 by lia,
    abs_of_nonpos (sub_nonpos.mpr (uc_props (k + 2)).2)]
  rcases k with _ | _ | k
  · norm_num [uc_rec, uc_two, uc_zero]
  · norm_num [uc_rec, uc_three, uc_one]
  · rw [uc_rec (k + 2 + 2)]
    push_cast
    field_simp
    linarith [uc_le_one (k + 4), Nat.cast_nonneg (α := ℝ) k]

/-- Multiplication by `q f` preserves the coefficient bound of a nonnegative series.
Its coefficient at one is 1, all later coefficients are nonpositive and their absolute
values sum to at most 1. -/
private theorem qf_mul_le {P : ℝ⟦X⟧} (hp : NonnegPS P) (hb : ∀ i, coeff i P ≤ 1)
    (n : ℕ) : |coeff n (qS * fS * P)| ≤ 1 := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_fS]
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      sum_range_succ']
    have h0 : coeff 0 (qS * fS) = 0 := by
      rw [coeff_qf_eq, uc_zero]; norm_num
    have h1 : coeff 1 (qS * fS) = 1 := by
      rw [coeff_qf_eq, uc_one]; norm_num
    rw [h0, h1, zero_mul, one_mul, Nat.add_sub_cancel, add_zero]
    have hn : ∀ i, coeff (i + 2) (qS * fS) ≤ 0 := by
      intro i
      rw [coeff_qf_eq, ite_eq_left (by lia), Nat.add_sub_cancel]
      exact sub_nonpos.mpr (uc_props i).2
    have hc : ∀ i, coeff (i + 2) (qS * fS) * coeff (n + 1 - (i + 2)) P ≤ 0 :=
      fun i ↦ mul_nonpos_of_nonpos_of_nonneg (hn i) (hp _)
    have hl := sum_abs_coeff_qf_le n
    have hu : ∑ i ∈ range n, -(coeff (i + 2) (qS * fS) * coeff (n + 1 - (i + 2)) P) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hl
      rw [abs_of_nonpos (hn i)]
      nlinarith [mul_le_mul_of_nonpos_left (hb (n + 1 - (i + 2))) (hn i)]
    rw [Finset.sum_neg_distrib] at hu
    rw [abs_le]
    constructor <;> linarith [hp n, hb n, Finset.sum_nonpos (s := range n) fun i _ ↦ hc i]

private theorem alpha_two (n : ℕ) : |alpha n 2| ≤ 1 := by
  rw [alpha, sq, ← mul_assoc]
  apply qf_mul_le nonnegPS_fS
  rintro (_ | i)
  · rw [coeff_fS_zero]; norm_num
  · rw [coeff_fS_succ, div_le_iff₀ (by positivity)]
    linarith [ic_le_one i, Nat.cast_nonneg (α := ℝ) i]

private theorem alpha_tail (n k : ℕ) : |alpha n (k + 3)| ≤ (π / 2) ^ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, alpha, show fS ^ (0 + 3) = fS * fS ^ 2 by ring, ← mul_assoc]
    apply qf_mul_le (nonnegPS_fS.pow 2)
    intro i
    rw [fS_sq_eq, coeff_X_pow_mul']
    split
    · exact coeff_AtS_le_one _
    · norm_num
  | succ k ih =>
    rw [alpha, show k + 1 + 3 = k + 3 + 1 by lia, pow_succ fS, ← mul_assoc, mul_comm,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      pow_succ (π / 2), mul_comm _ (π / 2)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_coeff_fS_le (n + 1)) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (coeff_fS_nonneg i)]
    exact mul_le_mul_of_nonneg_left (ih _) (coeff_fS_nonneg i)

/-- The first two errors occur in opposite parities. -/
theorem initial_error (n : ℕ) :
    |(ratio 1 - π / 2) * alpha (n + 4) 1| +
      |(ratio 2 - π / 2) * alpha (n + 4) 2| ≤ 0.072 := by
  rw [ratio_one, ratio_two, abs_mul, abs_mul]
  have h1 : |2 - π / 2| ≤ 0.43 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_lt_d4, Real.pi_gt_d4]
  have h2 : |3 / 2 - π / 2| ≤ 0.072 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_lt_d4, Real.pi_gt_d4]
  by_cases hn : Even (n + 4)
  · rw [alpha_parity (n := n + 4) (k := 1) (by simp [hn]), abs_zero, mul_zero, zero_add]
    simpa using mul_le_mul h2 (alpha_two (n + 4)) (abs_nonneg _) (by norm_num)
  · rw [alpha_parity (n := n + 4) (k := 2) (by simp [hn]), abs_zero, mul_zero, add_zero]
    exact (mul_le_mul h1 (qf_small n) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- A summable majorant for the remaining errors. -/
theorem tail_error (n k : ℕ) :
    |(ratio (k + 3) - π / 2) * alpha n (k + 3)| ≤ 0.15 * (π / 6) ^ (k + 2) := by
  rw [abs_mul]
  apply (mul_le_mul (abs_ratio_sub_le k) (alpha_tail n k) (abs_nonneg _) (by positivity)).trans
  rw [mul_assoc, ← mul_pow, show 1 / 3 * (π / 2) = π / 6 by ring, pow_add, mul_left_comm]
  nlinarith [mul_le_mul_of_nonneg_right (show 0.04 ≤ 0.15 * (π / 6) ^ 2 by
    nlinarith [Real.pi_gt_d4]) (by positivity : 0 ≤ (π / 6) ^ k)]

/-! ## The main term and the full correction -/

private def kernel : ℝ⟦X⟧ := fT * hS

private theorem kernel_sq : kernel * kernel = hS := by
  rw [kernel, mul_mul_mul_comm, ← sq, ← AtS, ← mul_assoc, AtS_mul_hS, one_mul]

private theorem kernel_zero : coeff 0 kernel = 1 := by
  rw [kernel, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_fT,
    ← coeff_zero_eq_constantCoeff_apply, coeff_hS_zero, one_mul]

private theorem kernel_rec (n : ℕ) :
    2 * |coeff (n + 1) kernel| ≤ |coeff (n + 1) hS| +
      ∑ i ∈ range n, |coeff (i + 1) kernel| * |coeff (n - i) kernel| := by
  have he := congrArg (coeff (n + 1)) kernel_sq
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
    sum_range_succ, Nat.sub_self, kernel_zero, Nat.sub_zero, one_mul, mul_one] at he
  have hh : 2 * coeff (n + 1) kernel = coeff (n + 1) hS -
      ∑ i ∈ range n, coeff (i + 1) kernel * coeff (n - i) kernel := by
    simp only [Nat.add_sub_add_right] at he
    linarith
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, hh]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
    (fun i ↦ coeff (i + 1) kernel * coeff (n - i) kernel) (range n)

private theorem triangle_sum_le (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (∑ k ∈ range (n + 1), ∑ i ∈ range k, a (i + 1) * a (k - i)) ≤
      (∑ k ∈ range n, a (k + 1)) ^ 2 := by
  rw [sum_range_succ', sum_range_zero, add_zero, sq, Finset.sum_mul_sum]
  have he (k : ℕ) : ∑ i ∈ range (k + 1), a (i + 1) * a (k + 1 - i) =
      ∑ i ∈ range (k + 1), a (i + 1) * a (k - i + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show k + 1 - i = k - i + 1 by simp at hi; lia]
  simp_rw [he]
  rw [Finset.sum_range_diag_flip n fun i j ↦ a (i + 1) * a (j + 1)]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le _ _)) fun j _ _ ↦ mul_nonneg (ha _) (ha _)

private theorem kernel_sum (n : ℕ) : ∑ i ∈ range n, |coeff (i + 1) kernel| ≤ 0.37 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hh := Finset.sum_le_sum (s := range (n + 1)) fun k _ ↦ kernel_rec k
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hh
    have hc := (triangle_sum_le (fun i ↦ |coeff i kernel|) (fun _ ↦ abs_nonneg _) n).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ih 2)
    have he : 0.4 ≤ 1 / aConst := by
      rw [le_div_iff₀ (by linarith [aConst_bounds.1])]
      linarith [aConst_bounds.2]
    linarith [sum_abs_coeff_hS_le (n + 1)]

private theorem kernel_shift (n j : ℕ) :
    ∑ k ∈ range (n + 1), alpha n k * beta (j + 2) (k + 1) =
      coeff n (kernel * X ^ (j + 1)) := by
  have hb (k : ℕ) : beta (j + 2) (k + 1) = coeff k (X * (wS * sinS ^ j)) := by
    cases k with
    | zero => rw [beta_eq_zero_of_lt (by lia)]; simp
    | succ k => rw [coeff_succ_X_mul]; exact phi_eq j k
  have hs := hasSubst_of_cc_zero constantCoeff_fS
  simp_rw [hb]
  rw [← coeff_qS_mul_subst_fS, subst_mul hs, subst_mul hs, subst_pow hs,
    subst_X' _ constantCoeff_fS, sinS_subst_fS]
  rw [kernel, ← qS_mul_wS_subst_fS, fS_eq_X_mul, pow_succ]
  ring_nf

private theorem transition_expansion (n j : ℕ) :
    transition (n + 2) (j + 2) = π / 2 * coeff (n + 2) (kernel * X ^ (j + 1))
      + (if j = 0 then (ratio 1 - π / 2) * alpha (n + 2) 1 else 0)
      + (if j = 1 then (ratio 2 - π / 2) * alpha (n + 2) 2 else 0)
      + ∑ k ∈ range n, (ratio (k + 3) - π / 2) * alpha (n + 2) (k + 3) * phi j (k + 2) := by
  have hm : transition (n + 2) (j + 2) = π / 2 * coeff (n + 2) (kernel * X ^ (j + 1))
      + ∑ k ∈ range (n + 3), (ratio k - π / 2) * alpha (n + 2) k * beta (j + 2) (k + 1) := by
    rw [← kernel_shift, Finset.mul_sum, ← Finset.sum_add_distrib, transition]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h0 := beta_eq_zero_of_lt (by lia : 0 + 1 < j + 2)
  rw [hm, sum_range_succ' _ (n + 2), sum_range_succ' _ (n + 1), sum_range_succ' _ n,
    h0, show beta (j + 2) (1 + 1) = _ from phi_zero j,
    show beta (j + 2) (1 + 1 + 1) = _ from phi_one j]
  unfold phi
  split_ifs <;> ring

private theorem kernel_row (n : ℕ) :
    ∑ j ∈ range n, |π / 2 * coeff (n + 2) (kernel * X ^ (j + 1))| ≤ 0.582 := by
  have he : ∑ j ∈ range n, |π / 2 * coeff (n + 2) (kernel * X ^ (j + 1))| =
      π / 2 * ∑ j ∈ range n, |coeff (j + 2) kernel| := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hj
    rw [coeff_mul_X_pow', ite_eq_left (by lia), abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    congr 4
    lia
  rw [he]
  have hk := kernel_sum (n + 1)
  rw [sum_range_succ'] at hk
  apply (mul_le_mul_of_nonneg_left (show ∑ j ∈ range n, |coeff (j + 2) kernel| ≤ 0.37 by
    linarith [abs_nonneg (coeff 1 kernel)]) (by positivity : 0 ≤ π / 2)).trans
  linarith [Real.pi_lt_d4]

private def majorant (n j : ℕ) : ℝ :=
  ∑ k ∈ range n, |phi j (k + 2)| * (π / 6) ^ (k + 2)

private theorem majorant_zero (n : ℕ) : majorant n 0 ≤ 0.082 := by
  exact (sum_abs_phi_tail_zero_le n).trans (by linarith [wb_le])

private theorem majorant_tail (n j : ℕ) : majorant n (j + 2) ≤ 1.082 * 0.55 ^ (j + 2) := by
  exact (sum_abs_phi_tail_le (j + 2) n).trans
    (mul_le_mul (by linarith [wb_le]) (pow_le_pow_left₀ ub_bounds.1
      (by linarith [ub_bounds.2]) _) (pow_nonneg ub_bounds.1 _) (by norm_num))

private theorem sum_majorant (n : ℕ) :
    ∑ j ∈ range (n + 2), majorant (n + 2) j ≤ 0.9 := by
  rw [sum_range_add_two]
  have h1 : majorant (n + 2) 1 ≤ 0.07 :=
    (sum_abs_phi_tail_one_le _).trans wb_ub_sub_le
  have ht := Finset.sum_le_sum (s := range n) fun j _ ↦ majorant_tail (n + 2) j
  simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul] at ht
  linarith [majorant_zero (n + 2), geom_partial_le (by norm_num : (0 : ℝ) ≤ 0.55)
    (by norm_num) n]

private theorem error_sum (n j : ℕ) :
    |∑ k ∈ range n, (ratio (k + 3) - π / 2) * alpha (n + 2) (k + 3) * phi j (k + 2)| ≤
      0.15 * majorant n j := by
  rw [majorant, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, mul_left_comm (0.15 : ℝ), mul_comm |phi j (k + 2)|]
  exact mul_le_mul_of_nonneg_right (tail_error _ _) (abs_nonneg _)

private theorem correction_estimate (n : ℕ) :
    ∑ j ∈ range n, |transition (n + 2) (j + 2)| ≤
      0.582 + |(ratio 1 - π / 2) * alpha (n + 2) 1| + |(ratio 2 - π / 2) * alpha (n + 2) 2|
      + 0.15 * ∑ j ∈ range n, majorant n j := by
  have he (m : ℕ) (x : ℝ) : ∑ j ∈ range n, |if j = m then x else 0| ≤ |x| := by
    simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq']
    split <;> simp
  rw [Finset.mul_sum]
  apply le_trans _ (add_le_add (add_le_add (add_le_add (kernel_row n) (he 0 _)) (he 1 _)) le_rfl)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [transition_expansion]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) (error_sum n j))

/-- The absolute sum of all the lower terms in the recurrence is at most `4/5`. -/
theorem sum_abs_transition_le (n : ℕ) :
    ∑ j ∈ range n, |transition (n + 2) (j + 2)| ≤ 4 / 5 := by
  rcases n with _ | _ | n
  · norm_num
  · apply (correction_estimate 1).trans
    rw [ratio_one, show alpha (1 + 2) 1 = -1 / 3 by rw [alpha_one_eq]; exact coeff_qf_three,
      alpha_parity (n := 1 + 2) (k := 2) (by decide), mul_zero, abs_zero, Finset.sum_range_one,
      abs_mul, abs_of_nonneg (by linarith [Real.pi_lt_d4] : 0 ≤ 2 - π / 2)]
    norm_num
    linarith [majorant_zero 1, Real.pi_gt_d4]
  · apply (correction_estimate (n + 2)).trans
    linarith [initial_error n, sum_majorant n]

end RealRooted.ZigzagEulerian
