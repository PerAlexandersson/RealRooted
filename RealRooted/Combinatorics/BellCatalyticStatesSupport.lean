module

public import RealRooted.Combinatorics.BellCatalyticStates
import RealRooted.CombinatorialExamples.RestrictedExponential
import RealRooted.CoefficientDominance.Sequence
import RealRooted.ExponentialRows.Insertion
import RealRooted.TuranHurwitz.CoefficientDerivation
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.List.Intervals
import Mathlib.Tactic

/-!
# Activation and support of threshold-Bell atoms

We prove the support assertions of
[issue #1982](https://github.com/PerAlexandersson/RealRooted/issues/1982).
The small-block constant terms, divided by factorials, satisfy the restricted-exponential
recurrence. Its log-concavity makes the normalized one-large-block coefficients increase
strictly after activation. These are support results, with no interlacing assumptions or
conclusions. The all-threshold real-rootedness conjecture fails at threshold nine (#1773).
-/

@[expose] public section

open Finset Polynomial

noncomputable section

namespace RealRooted

/-- The number of partitions having no block of size at least `j`. -/
def bellSmall (j n : ℕ) : ℝ := (thresholdBell j n).coeff 0

/-- The factorial-normalized small-block counts. -/
def bellSmallExp (j n : ℕ) : ℝ := bellSmall j n / (n.factorial : ℝ)

/-- Threshold-Bell rows normalized to constant coefficient one. -/
def bellNormalized (j n : ℕ) : ℝ[X] := C (bellSmall j n)⁻¹ * thresholdBell j n

/-- The centered increment from rank `n` to rank `n + 1`. -/
def bellIncrement (j n : ℕ) : ℝ[X] :=
  (bellNormalized j (n + 1) - bellNormalized j n).divX

/-- The constant term of the distinguished-block recurrence retains only small blocks. -/
theorem bellSmall_succ (j n : ℕ) :
    bellSmall j (n + 1) = ∑ a ∈ range (n + 1),
      (if a + 1 < j then (n.choose a : ℝ) else 0) * bellSmall j (n - a) := by
  simp only [bellSmall, thresholdBell_succ, finsetSum_coeff,
    mul_coeff_zero, coeff_X_pow]
  apply sum_congr rfl
  intro a _
  by_cases h : j ≤ a + 1
  · simp [h, show ¬ a + 1 < j by lia]
  · simp [h, show a + 1 < j by lia]

/-- Factorial normalization turns the small-block recurrence into restricted convolution. -/
theorem bellSmallExp_succ (j n : ℕ) :
    ((n : ℝ) + 1) * bellSmallExp j (n + 1) =
      ∑ a ∈ range (n + 1),
        (if a < j - 1 then 1 / (a.factorial : ℝ) else 0) *
          bellSmallExp j (n - a) := by
  simp only [bellSmallExp, bellSmall_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, sum_div, mul_sum]
  apply sum_congr rfl
  intro a ha
  have ha' : a ≤ n := by have := mem_range.mp ha; lia
  have hfac : (n.choose a : ℝ) * (a.factorial : ℝ) * ((n - a).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
  by_cases h : a + 1 < j
  · rw [ite_eq_left h, ite_eq_left (by lia)]
    have hna : ((n - a).factorial : ℝ) ≠ 0 := by positivity
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have ha0 : (a.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination bellSmall j (n - a) * hfac
  · rw [ite_eq_right h, ite_eq_right (by lia)]
    simp only [zero_mul, zero_div, mul_zero]

/-- Restricted-exponential log-concavity applies to the actual small-block counts. -/
theorem bellSmallExp_pos_logConcave {j : ℕ} (hj : 2 ≤ j) :
    (∀ n, 0 < bellSmallExp j n) ∧
      ∀ n, bellSmallExp j n * bellSmallExp j (n + 2) ≤ bellSmallExp j (n + 1) ^ 2 := by
  apply restrictedExp_pos_logConcave (j - 1) (by lia)
  · simp [bellSmallExp, bellSmall]
  · exact bellSmallExp_succ j

/-- Small-block counts are strictly positive, including at the smallest cutoff two. -/
theorem bellSmall_pos {j : ℕ} (hj : 2 ≤ j) (n : ℕ) : 0 < bellSmall j n := by
  have h := (bellSmallExp_pos_logConcave hj).1 n
  exact (div_pos_iff_of_pos_right (by positivity)).mp h

/-- Normalization gives constant coefficient one in every rank. -/
@[simp] theorem bellNormalized_coeff_zero {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    (bellNormalized j n).coeff 0 = 1 := by
  simp only [bellNormalized, coeff_C_mul]
  exact inv_mul_cancel₀ (ne_of_gt (bellSmall_pos hj n))

private theorem thresholdBell_eq_insertionRow (j n : ℕ) :
    thresholdBell j n = ExponentialRows.insertionRow
      (fun r => X ^ (if j ≤ r then 1 else 0)) n := by
  exact ExponentialRows.eq_insertionRow (thresholdBell_zero j) (thresholdBell_succ j) n

/-- Differentiating with respect to the block marker selects one large block. -/
theorem thresholdBell_derivative {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    (thresholdBell j n).derivative = ∑ h ∈ range (n + 1),
      C (if j ≤ h then (n.choose h : ℝ) else 0) * thresholdBell j (n - h) := by
  let w : ℕ → ℝ[X] := fun r => X ^ (if j ≤ r then 1 else 0)
  let F := ExponentialRows.insertionSeries w
  let G := ExponentialRows.blockWeightSeries w
  let D := Polynomial.derivative' (R := ℝ)
  have hG : PowerSeries.constantCoeff G = 0 :=
    ExponentialRows.blockWeightSeries_constantCoeff w
  have hF : F = (PowerSeries.exp ℝ).subst G := by
    change ExponentialRows.insertionSeries w = _
    rw [ExponentialRows.insertionSeries, ← PowerSeries.map_exp (C : ℝ →+* ℝ[X])]
    exact TuranHurwitz.subst_map_algebraMap (PowerSeries.exp ℝ) G
      (PowerSeries.HasSubst.of_constantCoeff_zero' hG)
  have hD : PowerSeries.mapDerivation D F = PowerSeries.mapDerivation D G * F := by
    rw [hF, TuranHurwitz.mapDerivation_subst _ _ _ hG, PowerSeries.derivative_exp]
    exact mul_comm _ _
  have hcoeff (h : ℕ) :
      ExponentialRows.factorialCoeff (PowerSeries.mapDerivation D G) h =
        C (if j ≤ h then (1 : ℝ) else 0) := by
    cases h with
    | zero => simp [ExponentialRows.factorialCoeff, G, ExponentialRows.blockWeightSeries,
        PowerSeries.coeff_mapDerivation, D, show ¬ j ≤ 0 by lia]
    | succ h =>
      have hpar (S : PowerSeries ℝ[X]) :
          ExponentialRows.factorialCoeff (PowerSeries.mapDerivation D S) (h + 1) =
            (ExponentialRows.factorialCoeff S (h + 1)).derivative := by
        simp [ExponentialRows.factorialCoeff, PowerSeries.coeff_mapDerivation, D]
      rw [hpar, ExponentialRows.factorialCoeff_blockWeightSeries]
      dsimp [w]
      split_ifs <;> simp
  rw [thresholdBell_eq_insertionRow, ExponentialRows.insertionRow_eq_factorialCoeff]
  change (ExponentialRows.factorialCoeff F n).derivative = _
  have hpar : (ExponentialRows.factorialCoeff F n).derivative =
      ExponentialRows.factorialCoeff (PowerSeries.mapDerivation D F) n := by
    simp [ExponentialRows.factorialCoeff, PowerSeries.coeff_mapDerivation, D]
  rw [hpar, hD, ExponentialRows.factorialCoeff_mul]
  apply sum_congr rfl
  intro h _
  rw [hcoeff, ← ExponentialRows.insertionRow_eq_factorialCoeff,
    ← thresholdBell_eq_insertionRow]
  split_ifs <;> simp

/-- The linear coefficient counts a unique large block and a small-block complement. -/
theorem thresholdBell_coeff_one {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    (thresholdBell j n).coeff 1 = ∑ h ∈ range (n + 1),
      (if j ≤ h then (n.choose h : ℝ) else 0) * bellSmall j (n - h) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff 0) (thresholdBell_derivative hj n)
  simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one,
    finsetSum_coeff, coeff_C_mul, bellSmall] using h

/-- The normalized linear coefficient is a factorial-weighted sum of small-block ratios. -/
theorem bellNormalized_coeff_one {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    (bellNormalized j n).coeff 1 = ∑ h ∈ range (n + 1),
      if j ≤ h then (1 / (h.factorial : ℝ)) *
        (bellSmallExp j (n - h) / bellSmallExp j n) else 0 := by
  rw [bellNormalized, coeff_C_mul, thresholdBell_coeff_one hj, mul_sum]
  apply sum_congr rfl
  intro h hh
  by_cases hjh : j ≤ h
  · rw [ite_eq_left hjh, ite_eq_left hjh]
    have hh' : h ≤ n := by have := mem_range.mp hh; lia
    have hfac : (n.choose h : ℝ) * (h.factorial : ℝ) * ((n - h).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hh'
    have hu : bellSmall j n ≠ 0 := ne_of_gt (bellSmall_pos hj n)
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hh0 : (h.factorial : ℝ) ≠ 0 := by positivity
    have hnh : ((n - h).factorial : ℝ) ≠ 0 := by positivity
    simp only [bellSmallExp]
    field_simp
    linear_combination bellSmall j (n - h) * hfac
  · simp only [ite_eq_right hjh, zero_mul, mul_zero]

/-- Positive log-concavity makes each fixed-lag small-block ratio increase with rank. -/
theorem bellSmallExp_ratio_le {j n h : ℕ} (hj : 2 ≤ j) (hh : h ≤ n) :
    bellSmallExp j (n - h) / bellSmallExp j n ≤
      bellSmallExp j (n + 1 - h) / bellSmallExp j (n + 1) := by
  obtain ⟨hpos, hlc⟩ := bellSmallExp_pos_logConcave hj
  rw [div_le_div_iff₀ (hpos n) (hpos (n + 1))]
  have hr := CoefficientDominance.ratio_le hpos hlc (n - h) h
  rw [Nat.sub_add_cancel hh] at hr
  simpa only [show n - h + 1 = n + 1 - h by lia, mul_comm] using hr

/-- Before a large block fits, the raw row equals its constant term. -/
theorem thresholdBell_eq_C_bellSmall {j n : ℕ} (hj : 2 ≤ j) (hn : n < j) :
    thresholdBell j n = C (bellSmall j n) := by
  apply eq_C_of_derivative_eq_zero
  rw [thresholdBell_derivative hj]
  apply sum_eq_zero
  intro h hh
  have hjh : ¬ j ≤ h := by have := mem_range.mp hh; lia
  simp only [ite_eq_right hjh, map_zero, zero_mul]

/-- Every row before the first large block is one after normalization. -/
theorem bellNormalized_eq_one {j n : ℕ} (hj : 2 ≤ j) (hn : n < j) :
    bellNormalized j n = 1 := by
  rw [bellNormalized, thresholdBell_eq_C_bellSmall hj hn, ← map_mul,
    inv_mul_cancel₀ (ne_of_gt (bellSmall_pos hj n)), map_one]

/-- The increment vanishes before activation; this uses normalized rather than raw rows. -/
theorem bellIncrement_eq_zero {j n : ℕ} (hj : 2 ≤ j) (hn : n < j - 1) :
    bellIncrement j n = 0 := by
  rw [bellIncrement, bellNormalized_eq_one hj (by lia),
    bellNormalized_eq_one hj (by lia), sub_self, divX_zero]

/-- The normalized linear coefficient gains at least the contribution of the full new block. -/
theorem bellNormalized_coeff_one_succ {j n : ℕ} (hj : 2 ≤ j) (hn : j - 1 ≤ n) :
    (bellNormalized j n).coeff 1 + 1 / bellSmall j (n + 1) ≤
      (bellNormalized j (n + 1)).coeff 1 := by
  rw [bellNormalized_coeff_one hj n, bellNormalized_coeff_one hj (n + 1),
    sum_range_succ _ (n + 1)]
  have hlast :
      (if j ≤ n + 1 then (1 / ((n + 1).factorial : ℝ)) *
        (bellSmallExp j (n + 1 - (n + 1)) / bellSmallExp j (n + 1)) else 0) =
        1 / bellSmall j (n + 1) := by
    rw [ite_eq_left (by lia)]
    have hz : bellSmallExp j 0 = 1 := by simp [bellSmallExp, bellSmall]
    rw [Nat.sub_self, hz, bellSmallExp]
    field_simp [ne_of_gt (bellSmall_pos hj (n + 1))]
  rw [hlast]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro h hh
  by_cases hjh : j ≤ h
  · simp only [ite_eq_left hjh]
    exact mul_le_mul_of_nonneg_left (bellSmallExp_ratio_le hj
      (by have := mem_range.mp hh; lia)) (by positivity)
  · simp only [ite_eq_right hjh, le_refl]

/-- Once activated, the increment has constant term at least the reciprocal next count. -/
theorem bellIncrement_coeff_zero_ge {j n : ℕ} (hj : 2 ≤ j) (hn : j - 1 ≤ n) :
    1 / bellSmall j (n + 1) ≤ (bellIncrement j n).coeff 0 := by
  have h := bellNormalized_coeff_one_succ hj hn
  simpa only [bellIncrement, coeff_divX, zero_add, coeff_sub, le_sub_iff_add_le,
    add_comm] using h

/-- Every activated increment has a strictly positive constant coefficient. -/
theorem bellIncrement_coeff_zero_pos {j n : ℕ} (hj : 2 ≤ j) (hn : j - 1 ≤ n) :
    0 < (bellIncrement j n).coeff 0 := by
  exact (one_div_pos.mpr (bellSmall_pos hj (n + 1))).trans_le
    (bellIncrement_coeff_zero_ge hj hn)

/-- The zero increments are exactly the ranks before activation. -/
theorem bellIncrement_eq_zero_iff {j n : ℕ} (hj : 2 ≤ j) :
    bellIncrement j n = 0 ↔ n < j - 1 := by
  refine ⟨?_, bellIncrement_eq_zero hj⟩
  intro hz
  by_contra hn
  have h := bellIncrement_coeff_zero_pos hj (Nat.le_of_not_gt hn)
  rw [hz, coeff_zero] at h
  exact lt_irrefl 0 h

/-- The successor normalized row is obtained by adjoining the centered increment. -/
theorem bellNormalized_succ {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    bellNormalized j (n + 1) = bellNormalized j n + X * bellIncrement j n := by
  have h := X_mul_divX_add (bellNormalized j (n + 1) - bellNormalized j n)
  rw [coeff_sub, bellNormalized_coeff_zero hj, bellNormalized_coeff_zero hj,
    sub_self, map_zero, add_zero] at h
  dsimp only [bellIncrement]
  rw [h]
  ring

/-- The newest-first atom, padded by zero when its older row would have negative rank. -/
def bellAtom (j n a : ℕ) : ℝ[X] :=
  if a < n then bellIncrement j (n - a - 1) else 0

/-- A finite newest-first window of centered atoms. -/
def bellAtoms (j n m : ℕ) : List ℝ[X] := (List.range m).map (bellAtom j n)

/-- The nonzero atoms occupy precisely the initial segment of length `n + 1 - j`. -/
theorem bellAtom_ne_zero_iff {j n a : ℕ} (hj : 2 ≤ j) :
    bellAtom j n a ≠ 0 ↔ a < n + 1 - j := by
  simp only [bellAtom]
  split_ifs with ha
  · rw [ne_eq, bellIncrement_eq_zero_iff hj]
    lia
  · simp only [ne_self_iff_false, false_iff]
    lia

/-- Old atoms shift one position to the right in every successor window. -/
theorem bellAtom_succ (j n a : ℕ) : bellAtom j (n + 1) (a + 1) = bellAtom j n a := by
  simp only [bellAtom, Nat.add_lt_add_iff_right]
  split_ifs with ha
  · congr 1
    lia
  · rfl

/-- The newly prepended atom is the current increment. -/
theorem bellAtom_zero (j n : ℕ) : bellAtom j (n + 1) 0 = bellIncrement j n := by
  simp [bellAtom]

/-- A successor window consists of the current increment followed by the retained old atoms. -/
theorem bellAtoms_succ (j n m : ℕ) :
    bellAtoms j (n + 1) (m + 1) = bellIncrement j n :: bellAtoms j n m := by
  simp only [bellAtoms, List.range_succ_eq_map, List.map_cons, List.map_map,
    bellAtom_zero, Function.comp_def, bellAtom_succ]

/-- Zero pruning retains exactly the newest initial segment, in its original order. -/
theorem bellAtoms_filter_ne_zero {j : ℕ} (hj : 2 ≤ j) (n m : ℕ) :
    (bellAtoms j n m).filter (fun p => p ≠ 0) =
      bellAtoms j n (min m (n + 1 - j)) := by
  classical
  simp only [bellAtoms, List.filter_map, Function.comp_def]
  have hpred : (fun a => decide (bellAtom j n a ≠ 0)) =
      (fun a => decide (a < n + 1 - j)) := by
    funext a
    simp only [bellAtom_ne_zero_iff hj]
  rw [hpred, ← List.Ico.zero_bot m, List.Ico.filter_lt, List.Ico.zero_bot]

/-- The exact zero-pruned support count, including empty and one-atom windows. -/
theorem bellAtoms_filter_length {j : ℕ} (hj : 2 ≤ j) (n m : ℕ) :
    ((bellAtoms j n m).filter (fun p => p ≠ 0)).length = min m (n + 1 - j) := by
  classical
  rw [bellAtoms_filter_ne_zero hj]
  simp only [bellAtoms, List.length_map, List.length_range]

/-- After activation the support count increases by one, capped by the window length. -/
theorem bellAtoms_filter_length_succ {j n : ℕ} (hj : 2 ≤ j) (hn : j - 1 ≤ n)
    (m : ℕ) :
    ((bellAtoms j (n + 1) m).filter (fun p => p ≠ 0)).length =
      min (((bellAtoms j n m).filter (fun p => p ≠ 0)).length + 1) m := by
  classical
  rw [bellAtoms_filter_length hj, bellAtoms_filter_length hj]
  simp only [min_def]
  split_ifs <;> lia

/-- Once all retained ranks are activated, zero pruning leaves the window unchanged. -/
theorem bellAtoms_filter_eq_self {j : ℕ} (hj : 2 ≤ j) {n m : ℕ}
    (hn : j + m ≤ n + 1) :
    (bellAtoms j n m).filter (fun p => p ≠ 0) = bellAtoms j n m := by
  classical
  rw [bellAtoms_filter_ne_zero hj, min_eq_left (by lia)]

/-- Every atom in a length-`j` packet is nonzero at rank at least `2 * j - 1`. -/
theorem bellAtoms_filter_eq_self_of_mature {j n : ℕ} (hj : 2 ≤ j)
    (hn : 2 * j - 1 ≤ n) :
    (bellAtoms j n j).filter (fun p => p ≠ 0) = bellAtoms j n j := by
  exact bellAtoms_filter_eq_self hj (by lia)

/-- Evaluation at zero is the constant coefficient in the activation bound. -/
theorem bellIncrement_eval_zero_ge {j n : ℕ} (hj : 2 ≤ j) (hn : j - 1 ≤ n) :
    1 / bellSmall j (n + 1) ≤ (bellIncrement j n).eval 0 := by
  simpa only [coeff_zero_eq_eval_zero] using bellIncrement_coeff_zero_ge hj hn

/-- The canonical newest-first atom is the quotient of its two consecutive normalized rows. -/
theorem bellAtom_eq_divX {j n a : ℕ} (ha : a < n) :
    bellAtom j n a = (bellNormalized j (n - a) -
      bellNormalized j (n - a - 1)).divX := by
  rw [bellAtom, ite_eq_left ha, bellIncrement, show n - a - 1 + 1 = n - a by lia]

end RealRooted
