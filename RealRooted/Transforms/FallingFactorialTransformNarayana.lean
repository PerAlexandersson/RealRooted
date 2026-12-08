module

public import RealRooted.Transforms.FallingFactorialTransformRules
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# A one-parameter Narayana recurrence

The reuse corollary of the unpublished manuscript *A123382: a short proof*
applies the weighted falling-factorial criterion to
`(n+2α) P_(n+2) = (2n+2α+1)(1+X)P_(n+1) - (n+1)(1-X)^2 P_n`.
The parameters `α=1,2` give the literal A008459 and A001263 recurrences.
We state the result for any sequence satisfying the recurrence, so that no
additional definition of either OEIS family is needed.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted

private def step (α : ℝ) (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C (((n : ℝ) + 2 * α)⁻¹) *
    (C (2 * n + 2 * α + 1) * ((1 + X) * p) -
      C ((n : ℝ) + 1) * ((1 - X) * ((1 - X) * q)))

private theorem factor_degree (p : ℝ[X]) (ε : ℝ) :
    ((1 + C ε * X) * p).natDegree ≤ p.natDegree + 1 := by
  have hlin : (1 + C ε * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact natDegree_mul_le.trans (by lia)

private theorem step_degree (α : ℝ) (n : ℕ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) :
    (step α n p q).natDegree ≤ n + 2 := by
  have hplus (r : ℝ[X]) : ((1 + X) * r).natDegree ≤ r.natDegree + 1 := by
    simpa only [C_1, one_mul] using factor_degree r 1
  have hminus (r : ℝ[X]) : ((1 - X) * r).natDegree ≤ r.natDegree + 1 := by
    simpa only [map_neg, map_one, neg_one_mul, sub_eq_add_neg] using factor_degree r (-1)
  unfold step
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans ((hplus p).trans (by lia))
  · exact (natDegree_C_mul_le _ _).trans
      ((hminus _).trans (by have := hminus q; lia))

private theorem transform_step (α : ℝ) (n : ℕ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) :
    fallingFactorialTransform α 1 (n + 2) (step α n p q) =
      C (((n : ℝ) + 2 * α)⁻¹) *
        (C (2 * n + 2 * α + 1) * ((C (α + ((n : ℝ) + 1)) - X) *
          fallingFactorialTransform α 1 (n + 1) p) +
        C (2 * (2 * n + 2 * α + 1)) *
          (X * (fallingFactorialTransform α 1 (n + 1) p).comp (X - 1)) +
        C (-((n : ℝ) + 1)) * ((C (α + ((n : ℝ) + 1)) - X) *
          ((C (α + (n : ℝ)) - X) * fallingFactorialTransform α 1 n q))) := by
  have hf : ((1 - C 1 * X) * q).natDegree ≤ n + 1 := by
    simpa only [C_1, one_mul, map_neg, map_one, neg_one_mul, sub_eq_add_neg] using
      (factor_degree q (-1)).trans (by lia)
  have heq : step α n p q = C (((n : ℝ) + 2 * α)⁻¹) *
      (C (2 * n + 2 * α + 1) * ((1 - C 1 * X) * p) +
        C (2 * (2 * n + 2 * α + 1)) * (X * p) +
        C (-((n : ℝ) + 1)) * ((1 - C 1 * X) * ((1 - C 1 * X) * q))) := by
    apply Polynomial.funext
    intro z
    simp only [step, eval_mul, eval_add, eval_sub, eval_C, eval_one, eval_X]
    ring
  have hx := fallingFactorialTransform_smul_X (s := 1) (by norm_num) α (n + 1) p
  simp only [C_1, one_mul] at hx
  rw [heq]
  simp only [fallingFactorialTransform_C_mul, fallingFactorialTransform_add]
  rw [fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hp, hx,
    fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hf,
    fallingFactorialTransform_one_sub_smul_X (by norm_num) _ hq]
  simp only [Nat.cast_add, Nat.cast_one]

private def model (α : ℝ) (n : ℕ) : ℝ[X] :=
  (ascPochhammer ℝ n).comp (X + C α)

private theorem model_succ (α : ℝ) (n : ℕ) :
    model α (n + 1) = (X + C (α + n)) * model α n := by
  rw [model, ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, model]
  simp only [map_add, map_natCast]
  ring

private theorem model_shift (α : ℝ) (n : ℕ) :
    (model α (n + 1)).comp (X - 1) = (X + C (α - 1)) * model α n := by
  rw [model, ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc]
  have h1 : (X + C α : ℝ[X]).comp (X - 1) = X + C (α - 1) := by
    simp only [add_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have h2 : (X + 1 : ℝ[X]).comp (X + C α) = X + C (α + 1) := by
    simp only [add_comp, X_comp, one_comp, map_add, map_one]
    ring
  rw [h2, mul_comp, comp_assoc, h1]
  have h3 : (X + C (α + 1) : ℝ[X]).comp (X - 1) = X + C α := by
    simp only [add_comp, X_comp, C_comp, map_add, map_one, one_comp]
    ring
  rw [h3, model]

private theorem model_step {α : ℝ} (hα : 0 < α) (n : ℕ) :
    model α (n + 2) = C (((n : ℝ) + 2 * α)⁻¹) *
      (C (2 * n + 2 * α + 1) * ((C (α + ((n : ℝ) + 1)) - X) * model α (n + 1)) +
      C (2 * (2 * n + 2 * α + 1)) * (X * (model α (n + 1)).comp (X - 1)) +
      C (-((n : ℝ) + 1)) *
        ((C (α + ((n : ℝ) + 1)) - X) * ((C (α + (n : ℝ)) - X) * model α n))) := by
  rw [model_shift]
  rw [model_succ α (n + 1), model_succ α n]
  apply Polynomial.funext
  intro z
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, Nat.cast_add, Nat.cast_one]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp
  ring

private theorem model_isPF {α : ℝ} (hα : 0 < α) (n : ℕ) : IsPFPolynomial (model α n) := by
  induction n with
  | zero => simpa only [model, ascPochhammer_zero, one_comp] using IsPFPolynomial.one
  | succ n ih =>
      rw [model_succ]
      exact (isPFPolynomial_X_add_C (by positivity)).mul ih

/-- The Narayana recurrence with parameter `α > 0` has degree-`n` rows,
positive constant coefficients, and only strictly negative real roots.
This includes A008459 at `α=1` and A001263 at `α=2`. -/
theorem negative_roots_of_narayana_recurrence {α : ℝ} (hα : 0 < α)
    (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1 + X)
    (hrec : ∀ n : ℕ, P (n + 2) = C (((n : ℝ) + 2 * α)⁻¹) *
      (C (2 * n + 2 * α + 1) * ((1 + X) * P (n + 1)) -
        C ((n : ℝ) + 1) * ((1 - X) * ((1 - X) * P n)))) (n : ℕ) :
    (P n).natDegree = n ∧ 0 < (P n).coeff 0 ∧
      (P n).Splits ∧ ∀ r ∈ (P n).roots, r < 0 := by
  change ∀ n, P (n + 2) = step α n (P (n + 1)) (P n) at hrec
  have hpack : ∀ m, (P m).natDegree ≤ m ∧
      fallingFactorialTransform α 1 m (P m) = model α m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
        rw [h0]
        refine ⟨by simp, ?_⟩
        change fallingFactorialTransform α 1 0 (C 1) = _
        rw [fallingFactorialTransform_C]
        simp [model]
    | one =>
        rw [h1]
        refine ⟨by simp, ?_⟩
        change fallingFactorialTransform α 1 1 (C 1 + X) = _
        have hx := fallingFactorialTransform_smul_X (s := 1) (by norm_num) α 0 (C 1)
        rw [fallingFactorialTransform_C] at hx
        simp only [C_1, mul_one, ascPochhammer_zero, eval_one, one_mul, one_comp] at hx
        rw [fallingFactorialTransform_add, fallingFactorialTransform_C, hx]
        simp [model, add_comm]
    | more m ih0 ih1 =>
        rw [hrec]
        refine ⟨step_degree α m ih1.1 ih0.1, ?_⟩
        rw [transform_step α m ih1.1 ih0.1, ih0.2, ih1.2, ← model_step hα]
  have hpf := model_isPF hα n
  have hc : 0 < (model α n).coeff 0 := by
    simpa only [model, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
      zero_add] using ascPochhammer_pos n α hα
  have hz : model α n ≠ 0 := by
    intro h
    simp [h] at hc
  apply fallingFactorialTransform_negative_roots hα (by norm_num : (0 : ℝ) < 1) (hpack n).1
  · rw [(hpack n).2]
    simp [model, natDegree_comp, ascPochhammer_natDegree]
  · rw [(hpack n).2]
    exact hpf.hasNonnegCoeffs.pos_leadingCoeff hz
  · rw [(hpack n).2]
    exact (hpf.ne_zero_and_splits hz).2
  · rw [(hpack n).2]
    exact roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hpf.hasNonnegCoeffs hc.ne'

namespace OEIS

/-- Rows satisfying the literal A008459 recurrence split over the reals. -/
theorem A008459_splits_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1)
    (h1 : P 1 = 1 + X)
    (hrec : ∀ n : ℕ, P (n + 2) =
      (C ((1 / (-2 + (-1 * (n : ℝ)))) * (-3 + (-2 * n))) +
        C ((1 / (-2 + (-1 * (n : ℝ)))) * (-3 + (-2 * n))) * X) * P (n + 1) +
      (C ((1 / (-2 + (-1 * (n : ℝ)))) * (1 + n)) +
        C ((1 / (-2 + (-1 * (n : ℝ)))) * (-2 + (-2 * n))) * X +
        C ((1 / (-2 + (-1 * (n : ℝ)))) * (1 + n)) * X ^ 2) * P n)
    (n : ℕ) : (P n).Splits := by
  refine (negative_roots_of_narayana_recurrence (α := 1) (by norm_num) P h0 h1 ?_ n).2.2.1
  intro m
  rw [hrec]
  apply Polynomial.funext
  intro z
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd : -2 + (-1 * (m : ℝ)) = -((m : ℝ) + 2) := by ring
  simp only [hd, one_div, inv_neg]
  field_simp
  ring

/-- Rows satisfying the literal A001263 recurrence split over the reals. -/
theorem A001263_splits_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1)
    (h1 : P 1 = 1 + X)
    (hrec : ∀ n : ℕ, P (n + 2) =
      (C ((1 / (4 + (n : ℝ))) * (5 + 2 * n)) +
        C ((1 / (4 + (n : ℝ))) * (5 + 2 * n)) * X) * P (n + 1) +
      (C ((1 / (4 + (n : ℝ))) * (-1 + (-1 * n))) +
        C ((1 / (4 + (n : ℝ))) * (2 + 2 * n)) * X +
        C ((1 / (4 + (n : ℝ))) * (-1 + (-1 * n))) * X ^ 2) * P n)
    (n : ℕ) : (P n).Splits := by
  refine (negative_roots_of_narayana_recurrence (α := 2) (by norm_num) P h0 h1 ?_ n).2.2.1
  intro m
  rw [hrec]
  apply Polynomial.funext
  intro z
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  field_simp
  ring

end OEIS

end RealRooted
