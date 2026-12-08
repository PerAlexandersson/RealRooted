module

public import RealRooted.Combinatorics.BellCatalyticStatesSupport
import RealRooted.Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Finite identities for threshold-Bell catalytic states

We derive the finite positive derivative expansion and the distinguished-block endpoint
identity of [issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990)
from the canonical threshold-Bell recurrence. No interlacing hypothesis is used.
-/

public section

open Finset Polynomial

noncomputable section

namespace RealRooted

/-- Reindexing the large-block convolution gives a finite derivative sum without indicators. -/
theorem thresholdBell_derivative_add {j : ℕ} (hj : 2 ≤ j) (m : ℕ) :
    (thresholdBell j (m + j)).derivative = ∑ r ∈ range (m + 1),
      C ((m + j).choose (j + r) : ℝ) * thresholdBell j (m - r) := by
  rw [thresholdBell_derivative hj]
  rw [show m + j + 1 = j + (m + 1) by lia, sum_range_add]
  have hz : (∑ h ∈ range j,
      C (if j ≤ h then ((m + j).choose h : ℝ) else 0) *
        thresholdBell j (m + j - h)) = 0 := by
    apply sum_eq_zero
    intro h hh
    simp only [ite_eq_right (not_le.mpr (mem_range.mp hh)), map_zero, zero_mul]
  rw [hz, zero_add]
  apply sum_congr rfl
  intro r _
  simp only [ite_eq_left (show j ≤ j + r by lia),
    show m + j - (j + r) = m - r by lia]

private theorem sum_choose_mul_choose_cutoff {j : ℕ} (hj : 2 ≤ j) (m r : ℕ) :
    (∑ i ∈ range (m + 1), i.choose r * (m + j - i - 1).choose (j - 1)) =
      (m + j).choose (j + r) := by
  rw [← sum_choose_mul_choose_sub (m + j) r j (by lia) (by lia)]
  apply sum_subset (range_mono (by lia))
  intro i _ hnot
  have him : m + 1 ≤ i := by simpa only [mem_range, not_lt] using hnot
  have hij : m + j - i - 1 < j - 1 := by lia
  rw [Nat.choose_eq_zero_of_lt hij, mul_zero]

/-- The derivative is a positive finite sum of Pascal states, identity (D) of issue #1990. -/
theorem thresholdBell_derivative_eq_sum_pascalState {j : ℕ} (hj : 2 ≤ j) (m : ℕ) :
    (thresholdBell j (m + j)).derivative = ∑ i ∈ range (m + 1),
      C ((m + j - i - 1).choose (j - 1) : ℝ) * bellPascalState j m i := by
  rw [thresholdBell_derivative_add hj]
  simp only [bellPascalState, mul_sum, ← mul_assoc, ← C_mul]
  have hext (i : ℕ) (hi : i ∈ range (m + 1)) :
      (∑ r ∈ range (i + 1),
        C (((m + j - i - 1).choose (j - 1) : ℝ) * i.choose r) *
          thresholdBell j (m - r)) =
      ∑ r ∈ range (m + 1),
        C (((m + j - i - 1).choose (j - 1) : ℝ) * i.choose r) *
          thresholdBell j (m - r) := by
    apply sum_subset (range_mono (by have := mem_range.mp hi; lia))
    intro r _ hr
    have hc : i.choose r = 0 := Nat.choose_eq_zero_of_lt (by
      have := not_lt.mp (mt mem_range.mpr hr)
      lia)
    rw [hc]
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul]
  rw [sum_congr rfl hext, sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← sum_mul, ← map_sum]
  congr 2
  have h := sum_choose_mul_choose_cutoff hj m r
  exact_mod_cast h.symm.trans (sum_congr rfl (fun i _ => mul_comm _ _))

/-- At every cutoff at least two, the singleton row has weight one. -/
@[simp] theorem thresholdBell_one {j : ℕ} (hj : 2 ≤ j) : thresholdBell j 1 = 1 := by
  simp [thresholdBell, show ¬ j ≤ 1 by lia]

/-- The active state collects exactly the parent-block sizes at least `j - 1`. -/
theorem bellActive_eq_sum {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    bellActive j k = ∑ r ∈ range (k + 1),
      if j - 1 ≤ r then C (k.choose r : ℝ) * thresholdBell j (k - r) else 0 := by
  rw [bellActive, thresholdBell_derivative hj]
  simp only [apply_ite C, map_zero, ite_mul, zero_mul]
  by_cases hk : j - 1 ≤ k
  · have hb : C (k.choose (j - 1) : ℝ) * thresholdBell j (k - j + 1) =
        ∑ r ∈ range (k + 1),
          if r = j - 1 then C (k.choose r : ℝ) * thresholdBell j (k - r) else 0 := by
      rw [sum_ite_eq' (range (k + 1)) (j - 1), ite_eq_left (mem_range.mpr (by lia))]
      by_cases hjk : j ≤ k
      · rw [show k - (j - 1) = k - j + 1 by lia]
      · rw [show k - j + 1 = 1 by lia, show k - (j - 1) = 0 by lia,
          thresholdBell_one hj, thresholdBell_zero]
    rw [hb, ← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    by_cases hlt : j ≤ r
    · simp [hlt, show j - 1 ≤ r by lia, show r ≠ j - 1 by lia]
    · by_cases heq : r = j - 1
      · subst r
        simp [show ¬ j ≤ j - 1 by lia]
      · simp [hlt, heq, show ¬ j - 1 ≤ r by lia]
  · rw [Nat.choose_eq_zero_of_lt (by lia)]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro r hr
    have hrk := mem_range.mp hr
    simp [show ¬ j ≤ r by lia, show ¬ j - 1 ≤ r by lia]

/-- The remainder collects exactly the parent-block sizes below `j - 1`. -/
theorem bellRemainder_eq_sum {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    bellRemainder j k = ∑ r ∈ range (k + 1),
      if r < j - 1 then C (k.choose r : ℝ) * thresholdBell j (k - r) else 0 := by
  rw [bellRemainder]
  calc
    _ = ∑ r ∈ range (min k (j - 2) + 1),
        if r < j - 1 then C (k.choose r : ℝ) * thresholdBell j (k - r) else 0 := by
      apply sum_congr rfl
      intro r hr
      rw [ite_eq_left (by have := mem_range.mp hr; have := min_le_right k (j - 2); lia)]
    _ = _ := by
      apply sum_subset (range_mono (Nat.add_le_add_right (min_le_left _ _) 1))
      intro r hr hnot
      have := mem_range.mp hr
      have := not_lt.mp (mt mem_range.mpr hnot)
      rw [ite_eq_right (by lia)]

/-- The terminal Pascal state is the sum of the active and remainder states. -/
theorem bellPascalState_self {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    bellPascalState j k k = bellActive j k + bellRemainder j k := by
  rw [bellActive_eq_sum hj, bellRemainder_eq_sum hj, ← sum_add_distrib, bellPascalState]
  apply sum_congr rfl
  intro r _
  by_cases h : j - 1 ≤ r
  · simp [h, show ¬ r < j - 1 by lia]
  · simp [h, show r < j - 1 by lia]

/-- The canonical distinguished-block endpoint is `X` times the active state plus remainder. -/
theorem thresholdBell_succ_eq_active_remainder {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    thresholdBell j (k + 1) = X * bellActive j k + bellRemainder j k := by
  rw [thresholdBell_succ, bellActive_eq_sum hj, bellRemainder_eq_sum hj,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : j - 1 ≤ r
  · simp only [ite_eq_left h, ite_eq_right (show ¬ r < j - 1 by lia),
      ite_eq_left (show j ≤ r + 1 by lia), pow_one, add_zero]
    ring
  · simp only [ite_eq_right h, ite_eq_left (show r < j - 1 by lia),
      ite_eq_right (show ¬ j ≤ r + 1 by lia), pow_zero, mul_one, mul_zero, zero_add]

/-- Every threshold-Bell row is nonzero, since its constant coefficient is positive. -/
theorem thresholdBell_ne_zero {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    thresholdBell j n ≠ 0 := by
  intro hz
  have h := bellSmall_pos hj n
  simp only [bellSmall, hz, coeff_zero, lt_self_iff_false] at h

/-- The degree counts the maximum possible number of large blocks. -/
theorem thresholdBell_natDegree {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    (thresholdBell j n).natDegree = n / j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < j
      · rw [thresholdBell_eq_C_bellSmall hj hn, natDegree_C, Nat.div_eq_of_lt hn]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + j := ⟨n - j, by lia⟩
        have hm : (thresholdBell j m).natDegree = m / j := ih m (by lia)
        have hle : (thresholdBell j (m + j)).derivative.natDegree ≤ m / j := by
          rw [thresholdBell_derivative_add hj]
          apply natDegree_sum_le_of_forall_le
          intro r _
          exact (natDegree_C_mul_le _ _).trans
            ((ih (m - r) (by lia)).le.trans (Nat.div_le_div_right (Nat.sub_le m r)))
        have hpos : 0 < (thresholdBell j (m + j)).derivative.coeff (m / j) := by
          rw [thresholdBell_derivative_add hj, finsetSum_coeff]
          have hfirst : 0 < (C ((m + j).choose (j + 0) : ℝ) *
              thresholdBell j (m - 0)).coeff (m / j) := by
            rw [coeff_C_mul, Nat.add_zero, Nat.sub_zero, ← hm, coeff_natDegree]
            exact mul_pos (by exact_mod_cast Nat.choose_pos (by lia))
              ((thresholdBell_hasNonnegCoeffs j m).pos_leadingCoeff
                (thresholdBell_ne_zero hj m))
          exact hfirst.trans_le (single_le_sum
            (fun r _ => (hasNonnegCoeffs_C_mul
              (a := ((m + j).choose (j + r) : ℝ)) (by positivity)
              (thresholdBell_hasNonnegCoeffs j (m - r))) (m / j))
            (mem_range.mpr (by lia) : 0 ∈ range (m + 1)))
        have hder0 : (thresholdBell j (m + j)).derivative ≠ 0 := by
          intro hz
          rw [hz, coeff_zero] at hpos
          exact (lt_irrefl 0) hpos
        have hdeg : (thresholdBell j (m + j)).derivative.natDegree = m / j :=
          le_antisymm hle (le_natDegree_of_ne_zero hpos.ne')
        have hn0 := derivative_ne_zero.mp hder0
        rw [Polynomial.natDegree_derivative] at hdeg
        rw [Nat.add_div_right m (by lia)]
        lia

/-- Differentiation is nonzero as soon as one large block fits. -/
theorem thresholdBell_derivative_ne_zero {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) :
    (thresholdBell j k).derivative ≠ 0 := by
  apply derivative_ne_zero.mpr
  rw [thresholdBell_natDegree hj]
  exact Nat.ne_of_gt (Nat.div_pos hk (by lia))

end RealRooted
