module

public import RealRooted.EulerianMixedCompatibility.EulerForcingRows
public import RealRooted.EulerianMixedCompatibility.AnchoredCapacity
public import RealRooted.SimpleRoots
import RealRooted.SimpleRoots.ConstantPerturbation
import RealRooted.EulerianMixedCompatibility.EulerForcingRoots
import RealRooted.MaWang.ForcingBudget
import RealRooted.Interlacing.OuterDifference
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Real-rooted anchored Euler rows

The capacity argument in the application of the unpublished A157012 short-proof
manuscript, using its referee's endpoint corrections. It applies to every real
parameter sequence `cₙ ≥ 2`. The conclusion is splitness of all original rows
and the full interval of shifts `[1 - cₙ, 1]` at the successor row.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.EulerForcing

/-- The affine derivative companion of an anchored Euler row. -/
def companionRow (c : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  C ((n : ℝ) + 1) * row c n + (1 - X) * (row c n).derivative

/-- The companion is the difference of two consecutive deflated rows. -/
theorem companionRow_eq_deflatedRow_sub (c : ℕ → ℝ) (n : ℕ) :
    companionRow c n = deflatedRow c (n + 1) - C (c n) * deflatedRow c n := by
  rw [companionRow, row_eq_one_add_X_mul, deflatedRow_succ]
  simp only [derivative_mul, derivative_one, derivative_X,
    zero_add, one_mul, map_add, map_one]
  ring

/-- The degree, leading sign, and coefficient gates for the affine companion. -/
private theorem companionRow_degree_pos_nonneg {c : ℕ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    (companionRow c n).natDegree = n ∧
      HasPosLeadingCoeff (companionRow c n) ∧ HasNonnegCoeffs (companionRow c n) := by
  have he : eulerInsertionStep 0 n (row c n) = X * companionRow c n :=
    eulerInsertionStep_zero_eq_X_mul n (row c n)
  have hp := eulerInsertionStep_degree_pos (c := 0) (row_degree_pos c n).1.le
    (row_degree_pos c n).2
  have hn := (row_hasNonnegCoeffs hc n).eulerInsertionStep (c := 0) (by norm_num)
    (row_degree_pos c n).1.le
  rw [he] at hp hn
  have hne : companionRow c n ≠ 0 := by
    intro hz
    exact hp.2.ne_zero (by rw [hz, mul_zero])
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_X_mul hne, (row_degree_pos c n).1] at hp
    lia
  · simpa only [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_X, one_mul]
      using hp.2
  · intro k
    simpa only [coeff_X_mul] using hn (k + 1)

/-- The affine companion precedes the constant-deleted row. -/
theorem companionRow_strictInterl_sub_one {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n)
    {n : ℕ} (hn : n ≠ 0) : StrictInterl (companionRow c n) (row c n - 1) := by
  have hc0 : ∀ k, 0 ≤ c k := fun k => by linarith [hc k]
  obtain ⟨hi, hcop, hs, -, -, -⟩ := deflatedRow_strict_package hc hn
  have hm := companionRow_degree_pos_nonneg hc0 n
  have hbm : StrictInterl (deflatedRow c n) (companionRow c n) := by
    refine ((strictInterl_isCoprime_iff_eval_mul_derivative_neg
      (deflatedRow_hasPosLeadingCoeff c hn) hi.1.2 hs.roots_nodup hm.2.1
      (by rw [deflatedRow_natDegree, hm.1]; lia)
      (by rw [deflatedRow_natDegree, hm.1]; lia)).mpr ?_).1
    intro r hr
    rw [companionRow_eq_deflatedRow_sub]
    simpa only [eval_sub, eval_mul, eval_C, hr.eq_zero, mul_zero, sub_zero] using
      hi.eval_mul_derivative_neg_of_left_root_of_isCoprime
        (deflatedRow_hasPosLeadingCoeff c hn)
        (deflatedRow_hasPosLeadingCoeff c (by lia)) hcop hr
  have hmx := strictInterl_mul_X_of_strictInterl_of_nonneg hbm
    (deflatedRow_hasNonnegCoeffs hc0 n) hm.2.2
  rw [row_eq_one_add_X_mul]
  simpa only [add_sub_cancel_left] using hmx

/-- Every shift below level one retains nonnegative coefficients. -/
theorem row_sub_const_hasNonnegCoeffs {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (n : ℕ) {s : ℝ} (hs : s ≤ 1) : HasNonnegCoeffs (row c n - C s) := by
  intro k
  cases k with
  | zero => simp only [coeff_sub, row_coeff_zero, coeff_C_zero]; linarith
  | succ k =>
    simpa only [coeff_sub, coeff_C, Nat.succ_ne_zero, ite_false, sub_zero] using
      row_hasNonnegCoeffs hc n (k + 1)

/-- The endpoint theorem transports the full capacity interval in one step. -/
private theorem row_capacity_of_splits {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n)
    {n : ℕ} (hn : n ≠ 0) (hp : (row c n).Splits) :
    LevelCapacity (1 - c n) 1 (row c (n + 1)) := by
  have hc0 : ∀ k, 0 ≤ c k := fun k => by linarith [hc k]
  have hm := companionRow_degree_pos_nonneg hc0 n
  have hb := companionRow_strictInterl_sub_one hc hn
  have hcap := levelCapacity_eulerInsertionStep_add_const_of_endpoint
    (c := c n) (b := 1) (lambda := 1 - c n) (by linarith [hc n]) hp
    (by rw [(row_degree_pos c n).1]; exact hn) (row_degree_pos c n).1.le
    (row_hasNonnegCoeffs hc0 n) hm.2.1 hm.2.2
    (by simpa only [C_1, companionRow] using hb)
    (fun s _ hs => row_sub_const_hasNonnegCoeffs hc0 n hs)
  simpa only [row, mul_one, sub_add_cancel] using hcap

/-- Every anchored Euler row is real-rooted for all real boundary weights at least two. -/
theorem row_splits {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) (n : ℕ) : (row c n).Splits := by
  induction n with
  | zero => exact Splits.one
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact Splits.of_natDegree_le_one (by rw [(row_degree_pos c 1).1])
    · have hcap := row_capacity_of_splits hc hn ih
      simpa only [C_0, sub_zero] using hcap 0 (by linarith [hc n]) (by norm_num)

/-- The entire interval of constant shifts predicted by the anchored Euler theorem splits. -/
theorem row_levelCapacity {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) (n : ℕ) :
    LevelCapacity (1 - c n) 1 (row c (n + 1)) := by
  by_cases hn : n = 0
  · subst n
    intro s _ _
    apply Splits.of_natDegree_le_one
    exact (natDegree_sub_le _ _).trans
      (max_le (by rw [(row_degree_pos c 1).1]) (by simp))
  · exact row_capacity_of_splits hc hn (row_splits hc n)

/-- The nonzero two-sided capacity excludes repeated roots in every anchored row. -/
theorem row_hasSimpleRoots {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) (n : ℕ) :
    HasSimpleRoots (row c n) := by
  cases n with
  | zero =>
    exact hasSimpleRoots_of_natDegree_le_one (row_degree_pos c 0).2.ne_zero
      (by rw [(row_degree_pos c 0).1]; norm_num)
  | succ n =>
    have hcap := row_levelCapacity hc n
    apply hasSimpleRoots_of_splits_add_C_of_splits_sub_C
      (row_degree_pos c (n + 1)).2.ne_zero (v := 1) one_ne_zero
    · simpa only [map_neg, neg_one_mul, sub_neg_eq_add] using
        hcap (-1) (by linarith [hc n]) (by norm_num)
    · simpa only [map_neg, sub_eq_add_neg] using
        hcap 1 (by linarith [hc n]) le_rfl

/-- Every anchored row has exactly its degree many distinct negative roots. -/
theorem row_roots {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) (n : ℕ) :
    (row c n).roots.card = n ∧ (row c n).roots.Nodup ∧
      ∀ r ∈ (row c n).roots, r < 0 := by
  refine ⟨(splits_iff_card_roots.mp (row_splits hc n)).trans (row_degree_pos c n).1,
    (row_hasSimpleRoots hc n).roots_nodup, ?_⟩
  apply roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (row_hasNonnegCoeffs (fun k => by linarith [hc k]) n)
  rw [row_coeff_zero]
  norm_num

end RealRooted.EulerForcing
