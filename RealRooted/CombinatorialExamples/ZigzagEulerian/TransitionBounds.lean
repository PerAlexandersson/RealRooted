module

public import RealRooted.CombinatorialExamples.ZigzagEulerian.Multiplication
import RealRooted.CombinatorialExamples.ZigzagEulerian.EulerRatios
import RealRooted.CombinatorialExamples.ZigzagEulerian.LegalWords
import RealRooted.CombinatorialExamples.ZigzagEulerian.FiniteBounds
import RealRooted.CenteredEulerian.ChangeBasis
import RealRooted.CenteredEulerian.Majorants
import RealRooted.Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# The correction in the first-order zig-zag recurrence

We subtract the last ratio in each row. This leaves a multiple of the
reciprocal legal word series and a sum of ratio differences. We sum the
latter by columns, keeping only the parity of the row in question.
-/

public section

open Finset PowerSeries RealRooted.CenteredEulerian

noncomputable section

namespace RealRooted.ZigzagEulerian

open LegalWords

private theorem qf_small (k : ℕ) : |alpha (k + 4) 1| ≤ 2 / 15 := by
  rw [alpha_one_eq, coeff_qf_eq, ite_eq_left (by lia), show k + 4 - 2 = k + 2 by lia,
    abs_of_nonpos (sub_nonpos.mpr (uc_props (k + 2)).2)]
  rcases k with _ | _ | _ | _ | k
  · norm_num [uc_rec, uc_two, uc_zero]
  · norm_num [uc_rec, uc_three, uc_one]
  · norm_num [uc_rec, uc_two, uc_zero]
  · norm_num [uc_rec, uc_three, uc_one]
  · rw [uc_rec (k + 4 + 2)]
    push_cast
    field_simp
    linarith [uc_le_one (k + 6), Nat.cast_nonneg (α := ℝ) k]

private theorem nonnegPS_fS : NonnegPS fS := coeff_fS_nonneg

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

private theorem alpha_tail (n k : ℕ) : |alpha n (k + 3)| ≤ (8 / 5 : ℝ) ^ k := by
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
      pow_succ (8 / 5 : ℝ), mul_comm _ (8 / 5 : ℝ)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_fS_le (n + 1)) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (coeff_fS_nonneg i)]
    exact mul_le_mul_of_nonneg_left (ih _) (coeff_fS_nonneg i)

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
    transition (n + 2) (j + 2) = ratio (n + 2) * coeff (n + 2) (kernel * X ^ (j + 1))
      + (if j = 0 then (ratio 1 - ratio (n + 2)) * alpha (n + 2) 1 else 0)
      + (if j = 1 then (ratio 2 - ratio (n + 2)) * alpha (n + 2) 2 else 0)
      + ∑ k ∈ range n, (ratio (k + 3) - ratio (n + 2)) * alpha (n + 2) (k + 3) *
          beta (j + 2) (k + 4) := by
  have hm : transition (n + 2) (j + 2) = ratio (n + 2) * coeff (n + 2) (kernel * X ^ (j + 1))
      + ∑ k ∈ range (n + 3), (ratio k - ratio (n + 2)) * alpha (n + 2) k *
          beta (j + 2) (k + 1) := by
    rw [← kernel_shift, Finset.mul_sum, ← Finset.sum_add_distrib, transition]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h0 := beta_eq_zero_of_lt (by lia : 0 + 1 < j + 2)
  rw [hm, sum_range_succ' _ (n + 2), sum_range_succ' _ (n + 1), sum_range_succ' _ n,
    h0, show beta (j + 2) (1 + 1) = _ from phi_zero j,
    show beta (j + 2) (1 + 1 + 1) = _ from phi_one j]
  split_ifs <;> ring

private theorem kernel_row (n : ℕ) :
    ∑ j ∈ range n, |ratio (n + 2) * coeff (n + 2) (kernel * X ^ (j + 1))| ≤ 3 / 5 := by
  have he : ∑ j ∈ range n, |ratio (n + 2) * coeff (n + 2) (kernel * X ^ (j + 1))| =
      ratio (n + 2) * ∑ j ∈ range n, |coeff (j + 2) kernel| := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hj
    rw [coeff_mul_X_pow', ite_eq_left (by lia), abs_mul, abs_of_pos (ratio_pos _)]
    congr 4
    lia
  rw [he]
  have hk := kernel_sum (n + 1)
  rw [sum_range_succ'] at hk
  apply (mul_le_mul_of_nonneg_left (show ∑ j ∈ range n, |coeff (j + 2) kernel| ≤ 3 / 8 by
    linarith [abs_nonneg (coeff 1 kernel)]) (ratio_pos _).le).trans
  linarith [ratio_le n]


private def error (n k : ℕ) : ℝ :=
  |(ratio (k + 3) - ratio (n + 2)) * alpha (n + 2) (k + 3)| *
    ∑ j ∈ range n, |beta (j + 2) (k + 4)|

private theorem scalar_error (n k : ℕ) :
    |(ratio (k + 3) - ratio (n + 2)) * alpha (n + 2) (k + 3)| ≤
      3 / 80 * (3 / 5 : ℝ) ^ k := by
  rcases le_or_gt (k + 3) (n + 2) with h | h
  · rw [abs_mul, show (3 / 5 : ℝ) = 3 / 8 * (8 / 5) by norm_num, mul_pow, ← mul_assoc]
    exact mul_le_mul (ratio_gap k _ h) (alpha_tail _ _) (abs_nonneg _) (by positivity)
  · rw [alpha_eq_zero_of_lt h, mul_zero, abs_zero]; positivity

private theorem error_le (n i t : ℕ) (ht : t = 0 ∨ t = 1) :
    error n (2 * i + t) ≤ 9 / 160 * (3 / 5 : ℝ) ^ t * (27 / 50) ^ i := by
  have hb : ∑ j ∈ range n, |beta (j + 2) (2 * i + t + 4)| ≤ (3 / 2 : ℝ) ^ (i + 1) := by
    rw [show 2 * i + t + 4 = 2 * (i + 1) + (t + 2) by lia]
    exact column_bound _ _ (by lia) _
  apply (mul_le_mul (scalar_error n _) hb (sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity)).trans
  rw [pow_add, pow_mul, pow_succ (3 / 2 : ℝ) i,
    show (27 / 50 : ℝ) = (3 / 5) ^ 2 * (3 / 2) by norm_num, mul_pow _ _ i]
  exact le_of_eq (by ring)

private theorem geometric (n : ℕ) :
    ∑ i ∈ range n, (27 / 50 : ℝ) ^ i ≤ 50 / 23 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ', ← mul_sum]
    linarith

private theorem error_sum (n t : ℕ) (ht : t = 0 ∨ t = 1) (hp : Even n ↔ t = 1) :
    ∑ k ∈ range n, error n k ≤ 9 / 160 * (3 / 5 : ℝ) ^ t * (50 / 23) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show n ≤ 2 * n by lia)) (fun k _ _ => by unfold error; positivity))
  rw [sum_range_two_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric n) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := error_le n i t ht
  rcases ht with rfl | rfl
  · have hh : error n (2 * i + 1) = 0 := by
      unfold error
      rw [alpha_parity (by simp [parity_simps, hp]), mul_zero, abs_zero, zero_mul]
    rw [hh, add_zero]
    exact h
  · have hh : error n (2 * i) = 0 := by
      unfold error
      rw [alpha_parity (by simp [parity_simps, hp]), mul_zero, abs_zero, zero_mul]
    rw [hh, zero_add]
    exact h

private theorem combined_error (n : ℕ) (hn : 0 < n) :
    |(ratio 1 - ratio (n + 2)) * alpha (n + 2) 1| +
    |(ratio 2 - ratio (n + 2)) * alpha (n + 2) 2| +
    ∑ k ∈ range n, error n k ≤ 1 / 5 := by
  rw [ratio_one, ratio_two, abs_mul, abs_mul,
    abs_of_nonneg (by linarith [ratio_le n] : 0 ≤ 2 - ratio (n + 2)),
    abs_of_nonpos (sub_nonpos.mpr (ratio_ge n))]
  rcases n with _ | _ | n
  · lia
  · rw [show alpha (1 + 2) 1 = -1 / 3 by rw [alpha_one_eq]; exact coeff_qf_three,
      alpha_parity (n := 1 + 2) (k := 2) (by decide), sum_range_one,
      show error 1 0 = 0 by simp [error]]
    norm_num
    linarith [ratio_ge 1]
  · by_cases hp : Even (n + 2)
    · rw [alpha_parity (n := n + 2 + 2) (k := 1) (by simp [Nat.even_add, hp]), abs_zero, mul_zero,
        zero_add]
      have h := error_sum (n + 2) 1 (.inr rfl) (by simp [hp])
      have h' := mul_le_of_le_one_right (neg_nonneg.mpr (sub_nonpos.mpr (ratio_ge (n + 2))))
        (alpha_two (n + 2 + 2))
      linarith [ratio_le (n + 2)]
    · rw [alpha_parity (n := n + 2 + 2) (k := 2) (by simp [Nat.even_add, hp]), abs_zero, mul_zero,
        add_zero]
      have h := error_sum (n + 2) 0 (.inl rfl) (by simp [hp])
      have h' := mul_le_mul_of_nonneg_left (qf_small n)
        (by linarith [ratio_le (n + 2)] : 0 ≤ 2 - ratio (n + 2 + 2))
      linarith [ratio_ge (n + 2)]

private theorem tail_sum (n : ℕ) :
    ∑ j ∈ range n, |∑ k ∈ range n, (ratio (k + 3) - ratio (n + 2)) *
      alpha (n + 2) (k + 3) * beta (j + 2) (k + 4)| ≤ ∑ k ∈ range n, error n k := by
  apply le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  exact sum_le_sum fun k _ => by simp only [error, mul_sum, abs_mul, le_refl]

/-- The absolute sum of all the lower terms in the recurrence is at most `4/5`. -/
theorem sum_abs_transition_le (n : ℕ) :
    ∑ j ∈ range n, |transition (n + 2) (j + 2)| ≤ 4 / 5 := by
  by_cases hn : n = 0
  · subst n; norm_num
  have he (m : ℕ) (x : ℝ) : ∑ j ∈ range n, |if j = m then x else 0| ≤ |x| := by
    simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq']
    split <;> simp
  have h := combined_error n (by lia)
  have hb := (add_le_add (add_le_add
    (he 0 ((ratio 1 - ratio (n + 2)) * alpha (n + 2) 1))
    (he 1 ((ratio 2 - ratio (n + 2)) * alpha (n + 2) 2))) (tail_sum n)).trans h
  refine le_trans ?_ ((add_le_add (kernel_row n) hb).trans (by norm_num))
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [transition_expansion, add_assoc (ratio _ * _), add_assoc (ratio _ * _)]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)))

end RealRooted.ZigzagEulerian
