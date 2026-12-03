module

public import RealRooted.Recurrence.CubicEvaluation
import RealRooted.Recurrence.CubicCriterion
import RealRooted.Recurrence.CubicSignChanges
import RealRooted.Recurrence.Uniqueness
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Noncrossing caterpillars by diameter: A361357

The reduced cubic recurrence and the row formula are those in the unpublished
A361357 manuscript, checked in its referee report. The theorem
`add_three_splits_of_recurrence` accepts the existing downstream `Rp_one`,
`Rp_two`, `Rp_three`, and `Rp_rec` API, so the existing coefficient bridge can
be retained unchanged.
-/

@[expose] public section

namespace RealRooted.A361357

open Polynomial CubicRecurrence

noncomputable section

/-- The reduced cubic family, with the auxiliary seed at zero equal to one. -/
def reduced : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 4 * X
  | 2 => 1 + 12 * X + 4 * X ^ 2
  | n + 3 => (X + 3) * reduced (n + 2) - 3 * reduced (n + 1) + reduced n

/-- The order-three recurrence for the reduced family. -/
theorem reduced_add_three (n : ℕ) :
    reduced (n + 3) = (X + 3) * reduced (n + 2) - 3 * reduced (n + 1) + reduced n := by
  rfl

/-- Every reduced row has value one at zero. -/
theorem reduced_eval_zero (n : ℕ) : (reduced n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 | 1 | 2 => norm_num [reduced]
      | n + 3 =>
          rw [reduced_add_three]
          simp only [eval_add, eval_sub, eval_mul, eval_X, eval_ofNat,
            ih n (by lia), ih (n + 1) (by lia), ih (n + 2) (by lia)]
          norm_num

private theorem reduced_degree_data (n : ℕ) :
    (reduced n).natDegree = n ∧ (reduced n).leadingCoeff = if n = 0 then 1 else 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp [reduced]
      | 1 =>
          have hd : (reduced 1).natDegree = 1 := by rw [reduced]; compute_degree!
          refine ⟨hd, ?_⟩
          rw [← coeff_natDegree, hd]
          norm_num [reduced, coeff_one, coeff_X]
      | 2 =>
          have hd : (reduced 2).natDegree = 2 := by rw [reduced]; compute_degree!
          refine ⟨hd, ?_⟩
          rw [← coeff_natDegree, hd]
          norm_num [reduced, coeff_one, coeff_X]
      | n + 3 =>
          have h₀ := ih n (by lia)
          have h₁ := ih (n + 1) (by lia)
          have h₂ := ih (n + 2) (by lia)
          have hne : reduced (n + 2) ≠ 0 := by
            intro h
            rw [h, natDegree_zero] at h₂
            lia
          have hx : (X + 3 : ℝ[X]).natDegree = 1 := by compute_degree!
          have hxlc : (X + 3 : ℝ[X]).leadingCoeff = 1 := by
            rw [← coeff_natDegree, hx]
            norm_num
          have hxne : (X + 3 : ℝ[X]) ≠ 0 := by
            intro h
            rw [h, natDegree_zero] at hx
            contradiction
          have hm : ((X + 3) * reduced (n + 2)).natDegree = n + 3 := by
            rw [natDegree_mul hxne hne, hx, h₂.1]
            lia
          have ht : (-3 * reduced (n + 1) + reduced n).natDegree ≤ n + 1 := by
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_mul_le.trans (by simp [h₁.1]))
            · exact h₀.1.le.trans (by lia)
          have hlt : (-3 * reduced (n + 1) + reduced n).degree <
              ((X + 3) * reduced (n + 2)).degree :=
            degree_lt_degree (by rw [hm]; lia)
          have heq : reduced (n + 3) =
              (X + 3) * reduced (n + 2) + (-3 * reduced (n + 1) + reduced n) := by
            rw [reduced_add_three]
            ring
          rw [heq]
          constructor
          · exact (natDegree_add_eq_left_of_degree_lt hlt).trans hm
          · rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul, hxlc, h₂.2]
            norm_num

/-- The reduced row has degree equal to its index. -/
theorem reduced_natDegree (n : ℕ) : (reduced n).natDegree = n :=
  (reduced_degree_data n).1

/-- Every positive-index reduced row has leading coefficient four. -/
theorem reduced_leadingCoeff {n : ℕ} (hn : 0 < n) : (reduced n).leadingCoeff = 4 := by
  rw [(reduced_degree_data n).2, ite_eq_right (by lia)]

/-- The real characteristic amplitude of the caterpillar family. -/
theorem amplitude_reduced {u : ℝ} (hu : 1 < u) :
    amplitude reduced u = (u - 2) ^ 2 / (1 + 2 * u) := by
  have hu0 : u ≠ 0 := by linarith
  have hu1 : u - 1 ≠ 0 := by linarith
  have hu2 : 1 + 2 * u ≠ 0 := by linarith
  simp only [amplitude, reduced, eval_add, eval_mul, eval_pow, eval_one,
    eval_ofNat, eval_X, coordinate]
  field_simp
  ring

private theorem reduced_margin (u : ℝ) (hu : u ∈ Set.Ioo (1 : ℝ) 4) :
    0 ≤ amplitude reduced u ∧ amplitude reduced u ≤ 1 ∧
      3 < (1 - amplitude reduced u) * growthBound u - amplitude reduced u / growthBound u ^ 2 := by
  rw [amplitude_reduced hu.1]
  have hd : 0 < 1 + 2 * u := by linarith [hu.1]
  have hnonneg : 0 ≤ (u - 2) ^ 2 / (1 + 2 * u) := div_nonneg (sq_nonneg _) hd.le
  unfold growthBound
  split_ifs with h₁ h₂
  · have hb : (u - 2) ^ 2 / (1 + 2 * u) ≤ 1 / 3 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.1] : 0 ≤ u - 1)
        (by linarith : 3 * u - 11 ≤ 0)]
    refine ⟨hnonneg, hb.trans (by norm_num), ?_⟩
    norm_num
    linarith
  · have hb : (u - 2) ^ 2 / (1 + 2 * u) ≤ 1 / 5 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (by linarith : 0 ≤ u - 4 / 3) (by linarith : u - 3 ≤ 0)]
    refine ⟨hnonneg, hb.trans (by norm_num), ?_⟩
    norm_num
    linarith
  · have hb : (u - 2) ^ 2 / (1 + 2 * u) ≤ 1 / 2 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (by linarith : 0 ≤ u - 3) (by linarith [hu.2] : u - 4 ≤ 0)]
    refine ⟨hnonneg, hb.trans (by norm_num), ?_⟩
    norm_num
    linarith

private theorem shifted_degree_data {n : ℕ} (hn : 0 < n) :
    (reduced n + 3).natDegree = n ∧ (reduced n + 3).leadingCoeff = 4 := by
  have hlt : (3 : ℝ[X]).degree < (reduced n).degree :=
    degree_lt_degree (by simpa only [natDegree_ofNat, reduced_natDegree] using hn)
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans (reduced_natDegree n),
    (leadingCoeff_add_of_degree_lt' hlt).trans (reduced_leadingCoeff hn)⟩

/-- For every index at least four, adding three leaves exactly `n` simple negative roots. -/
theorem reduced_add_three_roots {n : ℕ} (hn : 4 ≤ n) :
    (reduced n + 3).Splits ∧ (reduced n + 3).roots.Nodup ∧
      ∀ z ∈ (reduced n + 3).roots, z < 0 := by
  apply roots_add_of_bounded reduced rfl reduced_add_three (by norm_num : (0 : ℝ) ≤ 3)
    reduced_margin hn (3 : ℝ[X])
  · intro t ht
    norm_num
  · exact (shifted_degree_data (by lia : 0 < n)).1
  · rw [(shifted_degree_data (by lia : 0 < n)).2]
    norm_num
  · rw [eval_add, reduced_eval_zero]
    norm_num

private theorem reduced_add_three_roots_small {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3) :
    (reduced n + 3).Splits ∧ (reduced n + 3).roots.Nodup ∧
      ∀ z ∈ (reduced n + 3).roots, z < 0 := by
  let x : Fin n → ℝ := fun i => -(i : ℝ) ^ 2 / 2
  apply roots_of_phase_signs hn (shifted_degree_data hn).1
    (by rw [(shifted_degree_data hn).2]; norm_num) x
  · intro i j hij
    have hi : (0 : ℝ) ≤ i := by positivity
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    dsimp [x]
    nlinarith
  · intro i
    dsimp [x]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  · intro i
    interval_cases n <;> fin_cases i <;> norm_num [x, reduced]

/-- Every positive-index reduced row plus three has distinct negative roots. -/
theorem reduced_add_three_roots_pos {n : ℕ} (hn : 0 < n) :
    (reduced n + 3).Splits ∧ (reduced n + 3).roots.Nodup ∧
      ∀ z ∈ (reduced n + 3).roots, z < 0 := by
  by_cases hn' : 4 ≤ n
  · exact reduced_add_three_roots hn'
  · exact reduced_add_three_roots_small hn (by lia)

/-- Every reduced row plus three splits, including the auxiliary constant row. -/
theorem reduced_add_three_splits (n : ℕ) : (reduced n + 3).Splits := by
  cases n with
  | zero => exact Splits.of_natDegree_le_one (by norm_num [reduced])
  | succ n => exact (reduced_add_three_roots_pos (by lia)).1

/-- A family with the downstream `Rp` seeds and recurrence agrees with the reduced
family at every positive index. The unused index-zero seed may be arbitrary. -/
theorem eq_reduced_of_recurrence (P : ℕ → ℝ[X])
    (hone : P 1 = 1 + 4 * X) (htwo : P 2 = 1 + 12 * X + 4 * X ^ 2)
    (hthree : P 3 = 1 + 25 * X + 24 * X ^ 2 + 4 * X ^ 3)
    (hrec : ∀ j, 1 ≤ j →
      P (j + 3) = (X + 3) * P (j + 2) - 3 * P (j + 1) + P j)
    {n : ℕ} (hn : 1 ≤ n) : P n = reduced n := by
  have h₃ : P 3 = reduced 3 := by rw [hthree]; simp only [reduced]; ring
  have heq := sequence_eq_of_same_lag_three_recurrence
    (P := fun j => P (j + 1)) (Q := fun j => reduced (j + 1))
    (fun _ a b c => (X + 3) * a - 3 * b + c)
    hone htwo h₃
    (fun j => by simpa only [Nat.add_right_comm j 3 1, Nat.add_right_comm j 2 1,
      Nat.add_right_comm j 1 1] using hrec (j + 1) (by lia))
    (fun j => by simpa only [Nat.add_right_comm j 3 1, Nat.add_right_comm j 2 1,
      Nat.add_right_comm j 1 1] using reduced_add_three (j + 1)) (n - 1)
  simpa only [Nat.sub_add_cancel hn] using heq

/-- Direct replacement for the downstream reduced-factor splitting proof: only
`Rp_one`, `Rp_two`, `Rp_three`, and `Rp_rec` are needed. -/
theorem add_three_splits_of_recurrence (P : ℕ → ℝ[X])
    (hone : P 1 = 1 + 4 * X) (htwo : P 2 = 1 + 12 * X + 4 * X ^ 2)
    (hthree : P 3 = 1 + 25 * X + 24 * X ^ 2 + 4 * X ^ 3)
    (hrec : ∀ j, 1 ≤ j →
      P (j + 3) = (X + 3) * P (j + 2) - 3 * P (j + 1) + P j)
    {n : ℕ} (hn : 1 ≤ n) : (P n + 3).Splits := by
  rw [eq_reduced_of_recurrence P hone htwo hthree hrec hn]
  exact reduced_add_three_splits n

/-- The noncrossing-caterpillar row, in the established reduced-factor coordinates. -/
def row : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => 3 * X ^ 2
  | n + 3 => X ^ 2 * C (((n : ℝ) + 4) / 4) *
      ((reduced (n + 1)).comp (C 2 * X) + 3)

/-- Every row of A361357 is real-rooted. -/
theorem row_splits (n : ℕ) : (row n).Splits := by
  match n with
  | 0 => exact Splits.one
  | 1 => exact Splits.X
  | 2 =>
      exact (Splits.of_natDegree_le_one (by norm_num : (3 : ℝ[X]).natDegree ≤ 1)).mul
        (Splits.X.pow 2)
  | n + 3 =>
      rw [row]
      have hs := (reduced_add_three_splits (n + 1)).comp_of_natDegree_le_one
        (g := C 2 * X) (by compute_degree!)
      have heq : (reduced (n + 1) + 3).comp (C 2 * X) =
          (reduced (n + 1)).comp (C 2 * X) + 3 := by simp
      rw [heq] at hs
      exact ((Splits.X.pow 2).mul (Splits.C _)).mul hs

/-- The nonzero factor after removing the double zero from row `n + 2`. -/
def factor (n : ℕ) : ℝ[X] :=
  C (((n : ℝ) + 3) / 4) * (reduced n + 3).comp (C 2 * X)

/-- The reduced-coordinate factorization of every row beyond the initial three. -/
theorem row_add_two {n : ℕ} (hn : 1 ≤ n) : row (n + 2) = X ^ 2 * factor n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  simp only [row, factor, Nat.cast_add, Nat.cast_one, add_comp, ofNat_comp]
  ring

/-- The factor left after the double zero has degree `n`, is nonzero at zero,
and has exactly `n` distinct negative roots. -/
theorem factor_roots {n : ℕ} (hn : 1 ≤ n) :
    (factor n).natDegree = n ∧ (factor n).eval 0 = (n : ℝ) + 3 ∧
      (factor n).Splits ∧ (factor n).roots.Nodup ∧
        ∀ z ∈ (factor n).roots, z < 0 := by
  have hnpos : 0 < n := by lia
  have hc : ((n : ℝ) + 3) / 4 ≠ 0 := by positivity
  have hg : (C 2 * X : ℝ[X]).natDegree = 1 := by compute_degree!
  obtain ⟨hsplit, hnodup, hnegative⟩ := reduced_add_three_roots_pos hnpos
  have hmap : ((reduced n + 3).comp (C 2 * X)).roots.map (fun x : ℝ => 2 * x) =
      (reduced n + 3).roots := by
    have h := map_roots_comp_C_mul_X_add_C (reduced n + 3) (2 : ℝ) 0
      (isUnit_iff_ne_zero.mpr (by norm_num))
    simp only [C_0, add_zero] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [factor, natDegree_C_mul hc, natDegree_comp, (shifted_degree_data hnpos).1, hg,
      mul_one]
  · simp only [factor, eval_mul, eval_C, eval_comp, eval_X, mul_zero, eval_add,
      reduced_eval_zero, eval_ofNat]
    ring
  · exact (hsplit.comp_of_natDegree_le_one hg.le).C_mul _
  · rw [factor, roots_C_mul _ hc]
    exact Multiset.Nodup.of_map _ (hmap.symm ▸ hnodup)
  · intro z hz
    rw [factor, roots_C_mul _ hc] at hz
    have hz' : 2 * z ∈ (reduced n + 3).roots := by
      rw [← hmap]
      exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    have := hnegative _ hz'
    linarith

/-- A361357 has a double zero and precisely the simple negative roots of its
nonzero factor. The multiset formula includes multiplicities. -/
theorem row_roots {n : ℕ} (hn : 1 ≤ n) :
    (row (n + 2)).roots = {0, 0} + (factor n).roots ∧
      (factor n).roots.card = n ∧ (factor n).roots.Nodup ∧
        ∀ z ∈ (factor n).roots, z < 0 := by
  obtain ⟨_, heval, hsplit, hnodup, hnegative⟩ := factor_roots hn
  have hf : factor n ≠ 0 := by
    intro h
    rw [h, eval_zero] at heval
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨?_, ?_, hnodup, hnegative⟩
  · rw [row_add_two hn, roots_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hf), roots_X_pow]
    rfl
  · rw [splits_iff_card_roots.mp hsplit, (factor_roots hn).1]

/-- The first row of degree two consists precisely of the double zero at the origin. -/
theorem row_two_roots : (row 2).roots = {0, 0} := by
  change (C (3 : ℝ) * X ^ 2).roots = {0, 0}
  rw [roots_C_mul _ (by norm_num), roots_X_pow]
  rfl

/-- The degree of every A361357 row is its index. -/
theorem row_natDegree (n : ℕ) : (row n).natDegree = n := by
  match n with
  | 0 => simp [row]
  | 1 => simp [row]
  | 2 => rw [row]; compute_degree!
  | n + 3 =>
      have hn : 1 ≤ n + 1 := by lia
      have hd := factor_roots hn
      have hf : factor (n + 1) ≠ 0 := by
        intro h
        have heval := hd.2.1
        rw [h, eval_zero] at heval
        have : (0 : ℝ) ≤ n + 1 := by positivity
        linarith
      rw [show n + 3 = (n + 1) + 2 by lia, row_add_two hn,
        natDegree_mul (pow_ne_zero 2 X_ne_zero) hf, natDegree_X_pow, hd.1]
      lia

/-- The row formula transfers splitting to an independently defined OEIS family,
so the existing `A361357_eq_Ap` identity can be used without importing its old proof. -/
theorem splits_of_row_identity (P : ℕ → ℝ[X]) (hzero : P 0 = 1) (hone : P 1 = X)
    (htwo : P 2 = 3 * X ^ 2)
    (hrow : ∀ n, 1 ≤ n → P (n + 2) =
      X ^ 2 * C (((n : ℝ) + 3) / 4) * ((reduced n).comp (C 2 * X) + 3))
    (n : ℕ) : (P n).Splits := by
  have heq : P n = row n := by
    match n with
    | 0 => exact hzero
    | 1 => exact hone
    | 2 => exact htwo
    | n + 3 =>
        rw [show n + 3 = (n + 1) + 2 by lia, hrow (n + 1) (by lia)]
        simp only [Nat.cast_add, Nat.cast_one, row]
        ring
  rw [heq]
  exact row_splits n

/-- The downstream splitting interface, combining the existing recurrence seeds
and the established row identity. -/
theorem splits_of_recurrence_and_row_identity (P R : ℕ → ℝ[X])
    (hzero : P 0 = 1) (hone : P 1 = X) (htwo : P 2 = 3 * X ^ 2)
    (hRone : R 1 = 1 + 4 * X) (hRtwo : R 2 = 1 + 12 * X + 4 * X ^ 2)
    (hRthree : R 3 = 1 + 25 * X + 24 * X ^ 2 + 4 * X ^ 3)
    (hRrec : ∀ j, 1 ≤ j →
      R (j + 3) = (X + 3) * R (j + 2) - 3 * R (j + 1) + R j)
    (hrow : ∀ j, 1 ≤ j → P (j + 2) =
      X ^ 2 * C (((j : ℝ) + 3) / 4) * ((R j).comp (C 2 * X) + 3))
    (n : ℕ) : (P n).Splits := by
  apply splits_of_row_identity P hzero hone htwo ?_ n
  intro j hj
  rw [hrow j hj, eq_reduced_of_recurrence R hRone hRtwo hRthree hRrec hj]

end

end RealRooted.A361357
