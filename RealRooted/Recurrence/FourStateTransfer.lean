module

public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
public import RealRooted.PFPolynomial
import RealRooted.Linear
import RealRooted.MaWang.Strong
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive four-state transfers with row-dependent weights

We study the transfer
`S' = (a + b X) S + c X A + d X E`, `A' = a S + c X A + d X E`,
`E' = (a + b X) A + d X K`, `K' = a A + d X K`
with weights `a n, b n, c n > 0` and `d n ≥ 0` that may depend on the row `n`, started from
constants `(s, a, e, c)` with `s > 0`, all nonnegative and `s c ≤ e a`.

The determinant `E A - S K` satisfies `D (n + 1) = b X² (c A² + d D)`
(`determinant_succ`), so it stays nonnegative. At a zero of `S (n + 1)` this forces
`S (n + 2)` and `S n` to have opposite signs, and the Liu--Wang criterion gives
`S n ⊳ S (n + 1)` and real-rootedness of every first state (`row_interlaces_and_no_common`,
`row_splits`, `row_isPFPolynomial`).

Eliminating the three auxiliary states gives a recurrence with four earlier rows
(`row_add_four`); its coefficients are polynomials in the weights. Any sequence with this
recurrence and matching first four rows therefore splits (`splits_of_row_recurrence`).

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFourStateVarying.lean`, with the
transfer itself from `ProofsOeis/Tactic/RowFourStateTransfer.lean`, which adapts the private
transfer of `RealRooted.Applications.OEIS.A259454`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.FourStateTransfer

/-- Row-dependent weights of the four-state transfer. -/
structure Weights where
  /-- The constant weight. -/
  a : ℕ → ℝ
  /-- The weight of `X` on the diagonal of the first and third states. -/
  b : ℕ → ℝ
  /-- The weight of `X` from the second state. -/
  c : ℕ → ℝ
  /-- The weight of `X` from the third and fourth states. -/
  d : ℕ → ℝ

/-- The constant initial values of the four states. -/
structure Seed where
  /-- The initial first state. -/
  s : ℝ
  /-- The initial second state. -/
  a : ℝ
  /-- The initial third state. -/
  e : ℝ
  /-- The initial fourth state. -/
  c : ℝ

/-- Positive weights: `a n, b n, c n > 0` and `d n ≥ 0` for every row. -/
def Weights.Positive (w : Weights) : Prop :=
  ∀ n, 0 < w.a n ∧ 0 < w.b n ∧ 0 < w.c n ∧ 0 ≤ w.d n

/-- Admissible initial values: nonnegative, positive first value, nonnegative determinant. -/
def Seed.Admissible (z : Seed) : Prop :=
  0 < z.s ∧ 0 ≤ z.a ∧ 0 ≤ z.e ∧ 0 ≤ z.c ∧ z.s * z.c ≤ z.e * z.a

/-- The four states. -/
abbrev State := ℝ[X] × ℝ[X] × ℝ[X] × ℝ[X]

/-- The initial state. -/
def initial (z : Seed) : State := (C z.s, C z.a, C z.e, C z.c)

/-- A positive four-state transfer with a preserved determinant inequality. -/
def advance (w : Weights) (n : ℕ) (q : State) : State :=
  ((C (w.a n) + C (w.b n) * X) * q.1 + C (w.c n) * X * q.2.1 +
      C (w.d n) * X * q.2.2.1,
    C (w.a n) * q.1 + C (w.c n) * X * q.2.1 + C (w.d n) * X * q.2.2.1,
    (C (w.a n) + C (w.b n) * X) * q.2.1 + C (w.d n) * X * q.2.2.2,
    C (w.a n) * q.2.1 + C (w.d n) * X * q.2.2.2)

/-- The state after `n` steps. -/
def state (w : Weights) (z : Seed) : ℕ → State
  | 0 => initial z
  | n + 1 => advance w n (state w z n)

/-- The first state, the row of interest. -/
def row (w : Weights) (z : Seed) (n : ℕ) : ℝ[X] := (state w z n).1
/-- The second state. -/
def auxA (w : Weights) (z : Seed) (n : ℕ) : ℝ[X] := (state w z n).2.1
/-- The third state. -/
def auxE (w : Weights) (z : Seed) (n : ℕ) : ℝ[X] := (state w z n).2.2.1
/-- The fourth state. -/
def auxC (w : Weights) (z : Seed) (n : ℕ) : ℝ[X] := (state w z n).2.2.2

variable (w : Weights) (z : Seed)

local notation "S" => row w z
local notation "A" => auxA w z
local notation "E" => auxE w z
local notation "K" => auxC w z

/-- The initial first state. -/
theorem row_zero : S 0 = C z.s := rfl
/-- The initial second state. -/
theorem auxA_zero : A 0 = C z.a := rfl
/-- The initial third state. -/
theorem auxE_zero : E 0 = C z.e := rfl
/-- The initial fourth state. -/
theorem auxC_zero : K 0 = C z.c := rfl

/-- The transfer step for the first state. -/
theorem row_succ (n : ℕ) : S (n + 1) =
    (C (w.a n) + C (w.b n) * X) * S n + C (w.c n) * X * A n +
      C (w.d n) * X * E n := rfl

/-- The transfer step for the second state. -/
theorem auxA_succ (n : ℕ) : A (n + 1) =
    C (w.a n) * S n + C (w.c n) * X * A n + C (w.d n) * X * E n := rfl

/-- The transfer step for the third state. -/
theorem auxE_succ (n : ℕ) : E (n + 1) =
    (C (w.a n) + C (w.b n) * X) * A n + C (w.d n) * X * K n := rfl

/-- The transfer step for the fourth state. -/
theorem auxC_succ (n : ℕ) : K (n + 1) =
    C (w.a n) * A n + C (w.d n) * X * K n := rfl

/-- The second state is a difference of two consecutive first states. -/
theorem auxA_succ_eq (n : ℕ) : A (n + 1) = S (n + 1) - C (w.b n) * X * S n := by
  rw [row_succ, auxA_succ]
  ring

/-- The determinant `E A - S K` of the state. -/
def determinant (n : ℕ) : ℝ[X] := E n * A n - S n * K n

/-- This identity holds without any sign assumptions and for variable coefficients. -/
theorem determinant_succ (n : ℕ) :
    determinant w z (n + 1) = C (w.b n) * X ^ 2 *
      (C (w.c n) * A n ^ 2 + C (w.d n) * determinant w z n) := by
  simp only [determinant, row_succ, auxA_succ, auxE_succ, auxC_succ]
  ring

/-- The determinant is nonnegative on the real line. -/
theorem determinant_nonneg (hw : w.Positive) (hz : z.Admissible) (n : ℕ) (x : ℝ) :
    0 ≤ (determinant w z n).eval x := by
  induction n with
  | zero =>
      simpa only [determinant, row_zero, auxA_zero, auxE_zero, auxC_zero,
        eval_sub, eval_mul, eval_C] using sub_nonneg.mpr hz.2.2.2.2
  | succ n ih =>
      rw [determinant_succ]
      simp only [eval_mul, eval_pow, eval_X, eval_add, eval_C]
      obtain ⟨_, hb, hc, hd⟩ := hw n
      exact mul_nonneg (mul_nonneg hb.le (sq_nonneg x))
        (add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (mul_nonneg hd ih))

/-- Every state after `n` steps has degree at most `n`. -/
theorem state_degree (n : ℕ) :
    (S n).natDegree ≤ n ∧ (A n).natDegree ≤ n ∧
      (E n).natDegree ≤ n ∧ (K n).natDegree ≤ n := by
  induction n with
  | zero => simp [row_zero, auxA_zero, auxE_zero, auxC_zero]
  | succ n ih =>
      obtain ⟨hs, ha, he, hc⟩ := ih
      rw [row_succ, auxA_succ, auxE_succ, auxC_succ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> compute_degree <;> lia

/-- All states have nonnegative coefficients. -/
theorem state_nonneg (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    HasNonnegCoeffs (S n) ∧ HasNonnegCoeffs (A n) ∧
      HasNonnegCoeffs (E n) ∧ HasNonnegCoeffs (K n) := by
  induction n with
  | zero =>
      simp only [row_zero, auxA_zero, auxE_zero, auxC_zero]
      exact ⟨hasNonnegCoeffs_C hz.1.le, hasNonnegCoeffs_C hz.2.1,
        hasNonnegCoeffs_C hz.2.2.1, hasNonnegCoeffs_C hz.2.2.2.1⟩
  | succ n ih =>
      obtain ⟨ha, hb, hc, hd⟩ := hw n
      have ha' := hasNonnegCoeffs_C ha.le
      have hb' := (hasNonnegCoeffs_C hb.le).mul hasNonnegCoeffs_X
      have hc' := (hasNonnegCoeffs_C hc.le).mul hasNonnegCoeffs_X
      have hd' := (hasNonnegCoeffs_C hd).mul hasNonnegCoeffs_X
      rw [row_succ, auxA_succ, auxE_succ, auxC_succ]
      exact ⟨(((ha'.add hb').mul ih.1).add (hc'.mul ih.2.1)).add (hd'.mul ih.2.2.1),
        ((ha'.mul ih.1).add (hc'.mul ih.2.1)).add (hd'.mul ih.2.2.1),
        ((ha'.add hb').mul ih.2.1).add (hd'.mul ih.2.2.2),
        (ha'.mul ih.2.1).add (hd'.mul ih.2.2.2)⟩

/-- The coefficient of `X ^ n` in the `n`-th row is positive. -/
theorem row_top_pos (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    0 < (S n).coeff n := by
  induction n with
  | zero => simpa only [row_zero, coeff_C_zero] using hz.1
  | succ n ih =>
      have hzero : (S n).coeff (n + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by have := (state_degree w z n).1; lia)
      rw [row_succ]
      simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul,
        hzero, mul_zero, zero_add]
      have hnonneg := state_nonneg w z hw hz n
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos (hw n).2.1 ih)
          (mul_nonneg (hw n).2.2.1.le (hnonneg.2.1 n)))
        (mul_nonneg (hw n).2.2.2 (hnonneg.2.2.1 n))

/-- The `n`-th row has degree exactly `n`. -/
theorem row_natDegree (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    (S n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (state_degree w z n).1
    (row_top_pos w z hw hz n).ne'

/-- Every row has positive leading coefficient. -/
theorem row_leadingCoeff_pos (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    0 < (S n).leadingCoeff := by
  rw [leadingCoeff, row_natDegree w z hw hz]
  exact row_top_pos w z hw hz n

/-- Every row is nonzero. -/
theorem row_ne_zero (hw : w.Positive) (hz : z.Admissible) (n : ℕ) : S n ≠ 0 :=
  leadingCoeff_ne_zero.mp (row_leadingCoeff_pos w z hw hz n).ne'

/-- Every row is positive at zero. -/
theorem row_eval_zero_pos (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    0 < (S n).eval 0 := by
  induction n with
  | zero => simpa only [row_zero, eval_C] using hz.1
  | succ n ih =>
      simpa only [row_succ, eval_add, eval_mul, eval_C, eval_X,
        mul_zero, add_zero, zero_mul] using mul_pos (hw n).1 ih

/-- All real roots of the rows are negative. -/
theorem row_root_neg (hw : w.Positive) (hz : z.Admissible) {n : ℕ} {r : ℝ}
    (hr : (S n).IsRoot r) : r < 0 := by
  refine lt_of_le_of_ne (isRoot_nonpos_of_hasNonnegCoeffs
    (state_nonneg w z hw hz n).1 (row_ne_zero w z hw hz n) hr) ?_
  rintro rfl
  exact (row_eval_zero_pos w z hw hz n).ne' hr.eq_zero

/-- At a root of row `n + 1` that is not a root of row `n`, rows `n + 2` and `n` have opposite
signs. -/
theorem row_root_sign (hw : w.Positive) (hz : z.Admissible) (n : ℕ) {r : ℝ}
    (hr : (S (n + 1)).IsRoot r) (hprev : ¬ (S n).IsRoot r) :
    (S (n + 2)).eval r * (S n).eval r < 0 := by
  have hnegative := row_root_neg w z hw hz hr
  have hdet := determinant_nonneg w z hw hz (n + 1) r
  have hA : (A (n + 1)).eval r = -(w.b n * r * (S n).eval r) := by
    rw [auxA_succ_eq]
    simp only [eval_sub, eval_mul, eval_C, eval_X, hr.eq_zero, zero_sub]
  have hF : (S (n + 2)).eval r =
      w.c (n + 1) * r * (A (n + 1)).eval r +
        w.d (n + 1) * r * (E (n + 1)).eval r := by
    rw [row_succ w z (n + 1)]
    simp only [eval_add, eval_mul, eval_C, eval_X, hr.eq_zero, mul_zero, zero_add]
  simp only [determinant, eval_sub, eval_mul, hr.eq_zero, zero_mul, sub_zero] at hdet
  have hAne : (A (n + 1)).eval r ≠ 0 := by
    rw [hA]
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (hw n).2.1.ne' hnegative.ne) hprev)
  have hidentity : w.b n * ((S (n + 2)).eval r * (S n).eval r) =
      -(w.c (n + 1) * (A (n + 1)).eval r ^ 2 +
        w.d (n + 1) * ((E (n + 1)).eval r * (A (n + 1)).eval r)) := by
    rw [hF]
    linear_combination
      (w.c (n + 1) * (A (n + 1)).eval r + w.d (n + 1) * (E (n + 1)).eval r) * hA
  have hpos := add_pos_of_pos_of_nonneg
    (mul_pos (hw (n + 1)).2.2.1 (sq_pos_of_ne_zero hAne))
    (mul_nonneg (hw (n + 1)).2.2.2 hdet)
  have hweighted : w.b n * ((S (n + 2)).eval r * (S n).eval r) < 0 := by
    rw [hidentity]
    exact neg_neg_of_pos hpos
  by_contra h
  exact (not_lt_of_ge (mul_nonneg (hw n).2.1.le (le_of_not_gt h))) hweighted

/-- Consecutive rows interlace and have no common root. -/
theorem row_interlaces_and_no_common (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    Interlaces (S n) (S (n + 1)) ∧
      ∀ r, (S (n + 1)).IsRoot r → ¬ (S n).IsRoot r := by
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · rw [row_zero]
        exact interlaces_C_linear hz.1.ne' (row_natDegree w z hw hz 1)
      · intro r _ hr
        have hs : (S 0).eval r ≠ 0 := by simpa only [row_zero, eval_C] using hz.1.ne'
        exact hs hr.eq_zero
  | succ n ih =>
      have hsign := fun r hr => row_root_sign w z hw hz n hr (ih.2 r hr)
      have hi := strictInterl_of_interlaces_eval_mul_neg_succ ih.1
        (row_leadingCoeff_pos w z hw hz n) (row_leadingCoeff_pos w z hw hz (n + 2))
        (by rw [row_natDegree w z hw hz, row_natDegree w z hw hz]) hsign
      refine ⟨hi.toInterlaces (by rw [row_natDegree w z hw hz, row_natDegree w z hw hz]), ?_⟩
      intro r hr hrprev
      have h := hsign r hrprev
      rw [hr.eq_zero, zero_mul] at h
      exact (lt_irrefl 0) h

/-- Every row is real-rooted. -/
theorem row_splits (hw : w.Positive) (hz : z.Admissible) (n : ℕ) : (S n).Splits :=
  (row_interlaces_and_no_common w z hw hz n).1.toStrictInterl.1.2

/-- Every row is a Pólya--Frequency polynomial. -/
theorem row_isPFPolynomial (hw : w.Positive) (hz : z.Admissible) (n : ℕ) :
    IsPFPolynomial (S n) :=
  IsPFPolynomial.of_realRooted_nonneg (state_nonneg w z hw hz n).1
    (row_splits w z hw hz n)

/-- A complete state recurrence and its initial state identify any proposed source. -/
theorem splits_of_state_recurrence {Q : ℕ → State} (hw : w.Positive) (hz : z.Admissible)
    (hzero : Q 0 = initial z) (hrec : ∀ n, Q (n + 1) = advance w n (Q n))
    (n : ℕ) : (Q n).1.Splits := by
  have h : ∀ k, Q k = state w z k := by
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih => rw [hrec, ih]; rfl
  rw [h]
  exact row_splits w z hw hz n

/-- The recurrence of the first state with four earlier rows, for all weights and all first
values. -/
theorem row_add_four (n : ℕ) :
    S (n + 4) =
      (C (w.a (n + 3)) + C (w.b (n + 3) + w.c (n + 3) + w.d (n + 3)) * X) * S (n + 3) -
      C (w.c (n + 3) * w.b (n + 2) + w.d (n + 3) * w.c (n + 2)) * X ^ 2 * S (n + 2) -
      C (w.d (n + 3) * w.b (n + 1)) * X ^ 2 *
        (C (w.a (n + 2)) + C (w.b (n + 2) + w.d (n + 2) - w.c (n + 2)) * X) * S (n + 1) +
      C (w.d (n + 3) * w.d (n + 2) * w.b (n + 1) * w.b n) * X ^ 4 * S n := by
  simp only [row_succ, auxA_succ, auxE_succ, auxC_succ, map_add, map_sub, map_mul]
  ring

/-- Rows with the four-row recurrence of a positive transfer and matching first rows are
multiples of the transfer rows, and therefore real-rooted. -/
theorem splits_of_row_recurrence {P : ℕ → ℝ[X]} (scale : ℝ)
    (hw : w.Positive) (hz : z.Admissible)
    (hrec : ∀ n, P (n + 4) =
      (C (w.a (n + 3)) + C (w.b (n + 3) + w.c (n + 3) + w.d (n + 3)) * X) * P (n + 3) -
      C (w.c (n + 3) * w.b (n + 2) + w.d (n + 3) * w.c (n + 2)) * X ^ 2 * P (n + 2) -
      C (w.d (n + 3) * w.b (n + 1)) * X ^ 2 *
        (C (w.a (n + 2)) + C (w.b (n + 2) + w.d (n + 2) - w.c (n + 2)) * X) * P (n + 1) +
      C (w.d (n + 3) * w.d (n + 2) * w.b (n + 1) * w.b n) * X ^ 4 * P n)
    (h₀ : P 0 = C scale * S 0) (h₁ : P 1 = C scale * S 1)
    (h₂ : P 2 = C scale * S 2) (h₃ : P 3 = C scale * S 3) (n : ℕ) :
    (P n).Splits := by
  have key : ∀ n, P n = C scale * S n ∧ P (n + 1) = C scale * S (n + 1) ∧
      P (n + 2) = C scale * S (n + 2) ∧ P (n + 3) = C scale * S (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨h₀, h₁, h₂, h₃⟩
    | succ n ih =>
        obtain ⟨i₀, i₁, i₂, i₃⟩ := ih
        refine ⟨i₁, i₂, i₃, ?_⟩
        rw [show n + 1 + 3 = n + 4 by lia, hrec, i₀, i₁, i₂, i₃, row_add_four]
        ring
  rw [(key n).1]
  exact (row_splits w z hw hz n).C_mul scale

end RealRooted.FourStateTransfer

end
