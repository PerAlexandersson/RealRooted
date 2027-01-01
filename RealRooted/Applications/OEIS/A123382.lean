module

public import RealRooted.Transforms.FallingFactorialTransformRules
import RealRooted.Transforms.FallingFactorialTransformSimple
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# OEIS A123382 by a weighted falling-factorial transform

We formalize the factorization in the unpublished manuscript *A123382: a short
proof*, using the referee's endpoint conventions. The literal downstream
recurrence transforms to a positive multiple of `(2 X+3)_n`.  This is the instance
`scale = 4`, `transformParameter = alpha = 3/2`, `beta = boundary = 3` of the general
rising-product criterion `FallingFactorialPochhammer` in
`RealRooted.Transforms.FallingFactorialTransformRules`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.OEIS

/-- The literal A123382 row recurrence, indexed from the constant row. -/
def A123382 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 4 * X
  | n + 2 =>
      (C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) * (24 + 9 * n)) * X +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) * (-96 + (-36 * n))) * X ^ 2) *
          (A123382 (n + 1)).derivative +
      (C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (35 / 2 + (3 + (n : ℝ)) ^ 2 + 13 / 2 * n)) +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (-220 + (-80 * n) + 50 * (3 + (n : ℝ)) ^ 2)) * X) * A123382 (n + 1) +
      (C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (-15 / 2 + (3 + (n : ℝ)) ^ 2 + (-7 / 2 * n))) +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (60 + (-8) * (3 + (n : ℝ)) ^ 2 + 28 * n)) * X +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (-120 + (-56 * n) + 16 * (3 + (n : ℝ)) ^ 2)) * X ^ 2) * A123382 n


open FallingFactorialWindow RisingProductSource FallingFactorialPochhammer

private def leading (n : ℕ) : ℝ := ((n : ℝ) + 4) * (2 * n + 7)

private def coeffA (n : ℕ) : ℝ := 9 * (n : ℝ) + 24

private def coeffB (n : ℕ) : ℝ := (2 * (n : ℝ) ^ 2 + 25 * n + 53) / 2

private def coeffC (n : ℕ) : ℝ := (9 * (n : ℝ) + 24) * (3 * n + 7) / 2

private def coeffD (n : ℕ) : ℝ := ((n : ℝ) + 1) * (2 * n + 3) / 2

private theorem leading_ne_zero (n : ℕ) : leading n ≠ 0 := by
  unfold leading
  positivity

private theorem recurrence (n : ℕ) :
    C (leading n) * A123382 (n + 2) =
      step 4 (coeffA n) (coeffB n) (coeffC n) (coeffD n) (A123382 (n + 1)) (A123382 n) := by
  rw [A123382]
  apply Polynomial.funext
  intro z
  simp only [step, leading, coeffA, coeffB, coeffC, coeffD, eval_add, eval_mul, eval_C, eval_X,
    eval_pow, eval_sub, eval_one]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp
  ring

/-- The A123382 coefficients satisfy the rising-product residual condition. -/
private theorem residual_eq_zero (n : ℕ) :
    residual (3 / 2) 3 3 (3 / 2) n (coeffA n) (coeffB n) (coeffC n) (coeffD n) (leading n) =
      0 := by
  apply Polynomial.funext
  intro z
  simp only [FallingFactorialPochhammer.residual, shiftFactor, linear, shiftProduct, ratio,
    leading, coeffA, coeffB, coeffC, coeffD, eval_add, eval_mul, eval_C, eval_X, eval_sub,
    eval_zero, Nat.cast_add, Nat.cast_one]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp
  ring

/-- Every literal row has degree at most its row index. -/
theorem natDegree_A123382_le (n : ℕ) : (A123382 n).natDegree ≤ n :=
  row_degree A123382 4 coeffA coeffB coeffC coeffD leading leading_ne_zero
    (by simp [A123382]) (by simp [A123382]) recurrence n

/-- The weighted falling-factorial transform of the literal row is exactly
`((3/2)_n / (3)_n) (2 X+3)_n`. -/
theorem fallingFactorialTransform_A123382 (n : ℕ) :
    fallingFactorialTransform (3 / 2) 4 n (A123382 n) =
      C ((ascPochhammer ℝ n).eval (3 / 2) / (ascPochhammer ℝ n).eval 3) *
        (ascPochhammer ℝ n).comp (C 2 * X + C 3) := by
  have hzero : fallingFactorialTransform (3 / 2) 4 0 (A123382 0) = scaled (3 / 2) 3 3 0 := by
    rw [A123382, ← C_1, fallingFactorialTransform_C]
    simp [scaled, normalization, row]
  have hone : fallingFactorialTransform (3 / 2) 4 1 (A123382 1) = scaled (3 / 2) 3 3 1 := by
    rw [A123382, show (1 + 4 * X : ℝ[X]) = 1 + C (2 * (3 / 2) / 3 * 4) * X by
      rw [show (2 * (3 / 2) / 3 * 4 : ℝ) = 4 by norm_num, map_ofNat]]
    exact initial_one (by norm_num) (by norm_num) (by norm_num)
  exact eq_transformed_source A123382 (scaled (3 / 2) 3 3) (3 / 2) 4 coeffA coeffB coeffC coeffD
    leading (by norm_num) leading_ne_zero natDegree_A123382_le recurrence
    (fun k => source_recurrence _ _ _ _ k _ _ _ _ _ (residual_eq_zero k)) hzero hone n

private theorem transformed_properties (n : ℕ) :
    (fallingFactorialTransform (3 / 2) 4 n (A123382 n)).natDegree = n ∧
      HasPosLeadingCoeff (fallingFactorialTransform (3 / 2) 4 n (A123382 n)) ∧
      (fallingFactorialTransform (3 / 2) 4 n (A123382 n)).Splits ∧
      ∀ r ∈ (fallingFactorialTransform (3 / 2) 4 n (A123382 n)).roots, r < 0 := by
  rw [show _ = scaled (3 / 2) 3 3 n from fallingFactorialTransform_A123382 n]
  exact scaled_properties (by norm_num) (by norm_num) (by norm_num) n

/-- Every A123382 row has degree `n`, positive constant coefficient, and only
strictly negative real roots. The constant row is included. -/
theorem A123382_negative_roots (n : ℕ) :
    (A123382 n).natDegree = n ∧ 0 < (A123382 n).coeff 0 ∧
      (A123382 n).Splits ∧ ∀ r ∈ (A123382 n).roots, r < 0 := by
  obtain ⟨hdeg, hlc, hsp, hroots⟩ := transformed_properties n
  exact fallingFactorialTransform_negative_roots (by norm_num) (by norm_num)
    (natDegree_A123382_le n) hdeg hlc hsp hroots

/-- The real roots of every A123382 row are distinct. -/
theorem roots_nodup_A123382 (n : ℕ) : (A123382 n).roots.Nodup := by
  obtain ⟨hdeg, hlc, hsp, hroots⟩ := transformed_properties n
  exact (hasSimpleRoots_of_fallingFactorialTransform (by norm_num) (by norm_num)
    (natDegree_A123382_le n) hdeg hlc hsp hroots).roots_nodup

/-- Every row of the literal A123382 recurrence splits over the reals. -/
theorem A123382_splits (n : ℕ) : (A123382 n).Splits :=
  (A123382_negative_roots n).2.2.1

/-- Every A123382 row has exactly `n` negative roots, counted with multiplicity. -/
theorem card_roots_A123382 (n : ℕ) : (A123382 n).roots.card = n := by
  rw [← (A123382_splits n).natDegree_eq_card_roots, (A123382_negative_roots n).1]

/-- The A123382 row of index `n` has exactly `n` distinct strictly negative real roots. -/
theorem A123382_roots (n : ℕ) :
    (A123382 n).roots.Nodup ∧ (A123382 n).roots.card = n ∧
      ∀ r ∈ (A123382 n).roots, r < 0 :=
  ⟨roots_nodup_A123382 n, card_roots_A123382 n, (A123382_negative_roots n).2.2.2⟩

/-- A downstream sequence satisfying the literal A123382 recurrence has split rows.
This interface accepts the generated recurrence directly, without a model-identification proof. -/
theorem A123382_splits_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1)
    (h1 : P 1 = 1 + 4 * X)
    (hrec : ∀ n : ℕ, P (n + 2) =
      (C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) * (24 + 9 * n)) * X +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) * (-96 + (-36 * n))) * X ^ 2) *
          (P (n + 1)).derivative +
      (C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (35 / 2 + (3 + (n : ℝ)) ^ 2 + 13 / 2 * n)) +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (-220 + (-80 * n) + 50 * (3 + (n : ℝ)) ^ 2)) * X) * P (n + 1) +
      (C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (-15 / 2 + (3 + (n : ℝ)) ^ 2 + (-7 / 2 * n))) +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (60 + (-8) * (3 + (n : ℝ)) ^ 2 + 28 * n)) * X +
        C ((1 / (10 + 2 * (3 + (n : ℝ)) ^ 2 + 3 * n)) *
          (-120 + (-56 * n) + 16 * (3 + (n : ℝ)) ^ 2)) * X ^ 2) * P n)
    (n : ℕ) : (P n).Splits := by
  suffices P = A123382 from this ▸ A123382_splits n
  refine funext fun m => Nat.twoStepInduction h0 h1 (fun m ih0 ih1 => ?_) m
  rw [hrec, A123382, ih0, ih1]

end RealRooted.OEIS
