module

public import RealRooted.Transforms.FallingFactorialTransformRules
import RealRooted.Transforms.FallingFactorialTransformSimple
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# OEIS A123382 by a weighted falling-factorial transform

We formalize the factorization in the unpublished manuscript *A123382: a short
proof*, using the referee's endpoint conventions. The literal downstream
recurrence transforms to a positive multiple of `(2 X+3)_n`.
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


private def step (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C ((9 * (n : ℝ) + 24)) * ((1 - C 4 * X) * (X * p.derivative)) +
    C ((2 * (n : ℝ) ^ 2 + 25 * n + 53) / 2) * ((1 - C 4 * X) * p) +
    C ((9 * (n : ℝ) + 24) * (3 * n + 7) / 2) * (C 4 * (X * p)) +
    C (((n : ℝ) + 1) * (2 * n + 3) / 2) *
      ((1 - C 4 * X) * ((1 - C 4 * X) * q))

private theorem recurrence (n : ℕ) :
    A123382 (n + 2) = C (((n : ℝ) + 4) * (2 * n + 7))⁻¹ *
      step n (A123382 (n + 1)) (A123382 n) := by
  rw [A123382]
  apply Polynomial.funext
  intro z
  simp only [step, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp
  ring

private theorem theta_degree (p : ℝ[X]) : (X * p.derivative).natDegree ≤ p.natDegree := by
  simpa using natDegree_C_mul_add_affine_mul_derivative_le p 0 0 1

private theorem factor_degree (p : ℝ[X]) :
    ((1 - C 4 * X) * p).natDegree ≤ p.natDegree + 1 := by
  have hlin : (1 - C 4 * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact natDegree_mul_le.trans (by lia)

/-- Every literal row has degree at most its row index. -/
theorem natDegree_A123382_le (n : ℕ) : (A123382 n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A123382]
  | one => simp [A123382]
  | more n h0 h1 =>
      rw [recurrence]
      apply (natDegree_C_mul_le _ _).trans
      unfold step
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · exact (natDegree_C_mul_le _ _).trans
              ((factor_degree _).trans (by have := theta_degree (A123382 (n + 1)); lia))
          · exact (natDegree_C_mul_le _ _).trans ((factor_degree _).trans (by lia))
        · exact (natDegree_C_mul_le _ _).trans
            ((natDegree_C_mul_le _ _).trans
              ((natDegree_mul_le).trans (by rw [natDegree_X]; lia)))
      · exact (natDegree_C_mul_le _ _).trans
          ((factor_degree _).trans (by have := factor_degree (A123382 n); lia))

private def normalization (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (3 / 2) / (ascPochhammer ℝ n).eval 3

private theorem normalization_pos (n : ℕ) : 0 < normalization n :=
  div_pos (ascPochhammer_pos n _ (by norm_num)) (ascPochhammer_pos n _ (by norm_num))

private theorem normalization_succ (n : ℕ) :
    normalization (n + 1) = normalization n * (2 * (n : ℝ) + 3) / (2 * n + 6) := by
  simp only [normalization, ascPochhammer_succ_eval]
  field_simp
  ring

private def factorialRow (n : ℕ) : ℝ[X] :=
  (ascPochhammer ℝ n).comp (C 2 * X + C 3)

private theorem factorialRow_succ (n : ℕ) :
    factorialRow (n + 1) = (C 2 * X + C ((n : ℝ) + 3)) * factorialRow n := by
  simp only [factorialRow, ascPochhammer_succ_right, mul_comp, add_comp, X_comp,
    natCast_comp]
  simp only [map_add, map_natCast]
  ring

private theorem factorialRow_shift (n : ℕ) :
    (C 2 * X + C ((n : ℝ) + 2)) * (factorialRow (n + 1)).comp (X - 1) =
      (C 2 * X + C 1) * (C 2 * X + C 2) * factorialRow n := by
  have hshift : (C 2 * X + C 3 : ℝ[X]).comp (X - 1) = C 2 * X + C 1 := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one]
    ring
  have htwo : (X + 1 : ℝ[X]).comp (C 2 * X + C 1) = C 2 * X + C 2 := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp, eval_add, eval_C, eval_X, eval_one, eval_mul]
    ring
  have hthree : (X + 1 : ℝ[X]).comp (C 2 * X + C 2) = C 2 * X + C 3 := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp, eval_add, eval_C, eval_X, eval_one, eval_mul]
    ring
  calc
    (C 2 * X + C ((n : ℝ) + 2)) * (factorialRow (n + 1)).comp (X - 1) =
        (ascPochhammer ℝ (n + 2)).comp (C 2 * X + C 1) := by
      rw [factorialRow, comp_assoc, hshift, ascPochhammer_succ_right (S := ℝ) (n + 1)]
      simp only [mul_comp, add_comp, X_comp, natCast_comp, Nat.cast_add, Nat.cast_one,
        map_add, map_natCast, map_ofNat, C_1, one_comp]
      ring
    _ = (C 2 * X + C 1) * (C 2 * X + C 2) * factorialRow n := by
      rw [ascPochhammer_succ_left (S := ℝ) (n + 1), mul_comp, X_comp, comp_assoc, htwo,
        ascPochhammer_succ_left (S := ℝ) n, mul_comp, X_comp, comp_assoc, hthree]
      rw [factorialRow]
      ring

private theorem transform_step (n : ℕ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) :
    fallingFactorialTransform (3 / 2) 4 (n + 2) (step n p q) =
      C (9 * (n : ℝ) + 24) * ((C (3 / 2 + ((n : ℝ) + 1)) - X) *
        (X * fallingFactorialTransform (3 / 2) 4 (n + 1) p -
          X * (fallingFactorialTransform (3 / 2) 4 (n + 1) p).comp (X - 1))) +
      C ((2 * (n : ℝ) ^ 2 + 25 * n + 53) / 2) *
        ((C (3 / 2 + ((n : ℝ) + 1)) - X) *
          fallingFactorialTransform (3 / 2) 4 (n + 1) p) +
      C ((9 * (n : ℝ) + 24) * (3 * n + 7) / 2) *
        (X * (fallingFactorialTransform (3 / 2) 4 (n + 1) p).comp (X - 1)) +
      C (((n : ℝ) + 1) * (2 * n + 3) / 2) *
        ((C (3 / 2 + ((n : ℝ) + 1)) - X) *
          ((C (3 / 2 + (n : ℝ)) - X) * fallingFactorialTransform (3 / 2) 4 n q)) := by
  have hθ := (theta_degree p).trans hp
  have hf : ((1 - C 4 * X) * q).natDegree ≤ n + 1 :=
    (factor_degree q).trans (by lia)
  have hx := fallingFactorialTransform_smul_X (by norm_num : (4 : ℝ) ≠ 0)
    (3 / 2) (n + 1) p
  rw [fallingFactorialTransform_C_mul] at hx
  simp only [step, fallingFactorialTransform_add, fallingFactorialTransform_C_mul]
  rw [fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hθ,
    fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hp, hx,
    fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hf,
    fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hq,
    fallingFactorialTransform_X_mul_derivative]
  simp only [Nat.cast_add, Nat.cast_one]

private theorem model_recurrence (n : ℕ) :
    C (((n : ℝ) + 4) * (2 * n + 7)) *
        (C (normalization (n + 2)) * factorialRow (n + 2)) =
      C (9 * (n : ℝ) + 24) * ((C (3 / 2 + ((n : ℝ) + 1)) - X) *
        (X * (C (normalization (n + 1)) * factorialRow (n + 1)) -
          X * (C (normalization (n + 1)) * factorialRow (n + 1)).comp (X - 1))) +
      C ((2 * (n : ℝ) ^ 2 + 25 * n + 53) / 2) *
        ((C (3 / 2 + ((n : ℝ) + 1)) - X) *
          (C (normalization (n + 1)) * factorialRow (n + 1))) +
      C ((9 * (n : ℝ) + 24) * (3 * n + 7) / 2) *
        (X * (C (normalization (n + 1)) * factorialRow (n + 1)).comp (X - 1)) +
      C (((n : ℝ) + 1) * (2 * n + 3) / 2) *
        ((C (3 / 2 + ((n : ℝ) + 1)) - X) *
          ((C (3 / 2 + (n : ℝ)) - X) * (C (normalization n) * factorialRow n))) := by
  have hshift := factorialRow_shift n
  apply Polynomial.funext
  intro z
  have hs := congrArg (fun p : ℝ[X] => p.eval z) hshift
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_comp, eval_sub, eval_one] at hs
  rw [normalization_succ (n + 1), normalization_succ n]
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_comp, eval_sub, eval_one,
    Nat.cast_add, Nat.cast_one]
  have hrow := congrArg (fun p : ℝ[X] => p.eval z) (factorialRow_succ n)
  have hrow2 := congrArg (fun p : ℝ[X] => p.eval z) (factorialRow_succ (n + 1))
  simp only [eval_mul, eval_add, eval_C, eval_X, Nat.cast_add, Nat.cast_one] at hrow hrow2
  rw [hrow2, hrow]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn6 : 2 * (n : ℝ) + 6 ≠ 0 := by positivity
  have hn8 : 2 * ((n : ℝ) + 1) + 6 ≠ 0 := by positivity
  linear_combination (norm := skip)
    -(normalization n * (2 * (n : ℝ) + 3) / (2 * n + 6) * (9 * n + 24) / 2 * z) * hs
  field_simp
  ring

/-- The weighted falling-factorial transform of the literal row is exactly
`((3/2)_n / (3)_n) (2 X+3)_n`. -/
theorem fallingFactorialTransform_A123382 (n : ℕ) :
    fallingFactorialTransform (3 / 2) 4 n (A123382 n) =
      C ((ascPochhammer ℝ n).eval (3 / 2) / (ascPochhammer ℝ n).eval 3) *
        (ascPochhammer ℝ n).comp (C 2 * X + C 3) := by
  change fallingFactorialTransform (3 / 2) 4 n (A123382 n) =
    C (normalization n) * factorialRow n
  induction n using Nat.twoStepInduction with
  | zero =>
      change fallingFactorialTransform (3 / 2) 4 0 (C 1) = _
      rw [fallingFactorialTransform_C]
      simp [normalization, factorialRow]
  | one =>
      rw [A123382]
      change fallingFactorialTransform (3 / 2) 4 1 (C 1 + C 4 * X) = _
      rw [fallingFactorialTransform_add, fallingFactorialTransform_C]
      have hx : fallingFactorialTransform (3 / 2) 4 1 (C 4 * X) = X := by
        have h := fallingFactorialTransform_smul_X (by norm_num : (4 : ℝ) ≠ 0)
          (3 / 2) 0 (C 1)
        rw [fallingFactorialTransform_C] at h
        simpa using h
      rw [hx]
      apply Polynomial.funext
      intro z
      norm_num [normalization, factorialRow]
      ring
  | more n h0 h1 =>
      rw [recurrence, fallingFactorialTransform_C_mul,
        transform_step n (natDegree_A123382_le (n + 1)) (natDegree_A123382_le n), h0, h1]
      rw [← model_recurrence]
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]

private theorem factorialRow_properties (n : ℕ) :
    (factorialRow n).natDegree = n ∧ IsPFPolynomial (factorialRow n) ∧
      0 < (factorialRow n).coeff 0 := by
  induction n with
  | zero =>
      refine ⟨by simp [factorialRow], ?_, by simp [factorialRow]⟩
      simpa only [factorialRow, ascPochhammer_zero, one_comp] using IsPFPolynomial.one
  | succ n ih =>
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlin : IsPFPolynomial (C 2 * X + C ((n : ℝ) + 3)) := by
        simpa only [C_0, sub_zero] using
          IsPFPolynomial.C_mul_X_add_C_sub_C
            (a := 2) (d := (n : ℝ) + 3) (u := 0) (by norm_num) (by positivity) le_rfl
      have hzero : factorialRow n ≠ 0 := by
        intro h
        simp [h] at ih
      have hlinzero : (C 2 * X + C ((n : ℝ) + 3) : ℝ[X]) ≠ 0 := by
        intro h
        have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
        norm_num at hc
      rw [factorialRow_succ]
      refine ⟨?_, hlin.mul ih.2.1, ?_⟩
      · rw [natDegree_mul hlinzero hzero, natDegree_add_C,
          natDegree_C_mul_X 2 (by norm_num), ih.1]
        lia
      · simp only [mul_coeff_zero, coeff_add, coeff_X_zero, mul_zero,
          coeff_C_zero, zero_add]
        exact mul_pos (by positivity) ih.2.2

private theorem transformed_properties (n : ℕ) :
    (fallingFactorialTransform (3 / 2) 4 n (A123382 n)).natDegree = n ∧
      HasPosLeadingCoeff (fallingFactorialTransform (3 / 2) 4 n (A123382 n)) ∧
      (fallingFactorialTransform (3 / 2) 4 n (A123382 n)).Splits ∧
      ∀ r ∈ (fallingFactorialTransform (3 / 2) 4 n (A123382 n)).roots, r < 0 := by
  have hmodel := fallingFactorialTransform_A123382 n
  change fallingFactorialTransform (3 / 2) 4 n (A123382 n) =
    C (normalization n) * factorialRow n at hmodel
  have hprops := factorialRow_properties n
  have hpos := normalization_pos n
  have hconstant : 0 < (C (normalization n) * factorialRow n).coeff 0 := by
    rw [coeff_C_mul]
    exact mul_pos hpos hprops.2.2
  have hnonzero : C (normalization n) * factorialRow n ≠ 0 := by
    intro h
    simp [h] at hconstant
  have hpf := hprops.2.1.const_mul hpos
  rw [hmodel]
  refine ⟨?_, hpf.hasNonnegCoeffs.pos_leadingCoeff hnonzero,
    (hpf.ne_zero_and_splits hnonzero).2,
    roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hpf.hasNonnegCoeffs hconstant.ne'⟩
  rw [natDegree_C_mul hpos.ne', hprops.1]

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
  have heq : ∀ m, P m = A123382 m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more m ih0 ih1 => rw [hrec, A123382, ih0, ih1]
  rw [heq]
  exact A123382_splits n

end RealRooted.OEIS
