module

public import RealRooted.CenteredEulerian.SeriesBasic
public import RealRooted.CombinatorialExamples.ZigzagEulerian.WordPairs
public import RealRooted.CombinatorialExamples.ZigzagEulerian.GeneratingSeries
import RealRooted.CombinatorialExamples.ZigzagEulerian.WordSeries

/-!
# Leading coefficients of weak alternating word counts

Complementing alternate letters identifies the matrix moments with the
order polynomial. We transfer inequalities to its leading coefficient
using the Archimedean property and a finite polynomial bound.
-/

public section

open Finset Polynomial RealRooted.CenteredEulerian

noncomputable section

namespace RealRooted.ZigzagEulerian.WordPairs

variable {N m : ℕ}

private theorem cons_iff (a : Fin N) (w : Fin (m + 1) → Fin N) :
    IsWeakUpDown (Fin.cons (α := fun _ => Fin N) a fun i => (w i).rev) ↔
      a.val + (w 0).val < N ∧ IsWeakUpDown w := by
  constructor
  · intro h
    constructor
    · have h₀ := h 0 (Fin.succ 0) rfl
      simp [Fin.le_def, Fin.val_rev] at h₀
      lia
    · intro i j hij
      have hh := h i.succ j.succ (by simp [hij])
      simp only [Fin.cons_succ, Fin.val_succ, Nat.even_add_one, Fin.le_def, Fin.val_rev] at hh ⊢
      split_ifs at * <;> lia
  · rintro ⟨ha, hw⟩ i j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        intro h
        have hj : j = 0 := by simpa using h
        subst j
        simp [Fin.le_def, Fin.val_rev]
        lia
      | succ i =>
        intro h
        have hh := hw i j (by simpa using h)
        simp only [Fin.cons_succ, Fin.val_succ, Nat.even_add_one, Fin.le_def, Fin.val_rev] at hh ⊢
        split_ifs at * <;> lia

private theorem walks_count (a : Fin N) (k : ℕ) :
    walks N k a = ∑ w : Fin k → Fin N,
      open scoped Classical in
      if IsWeakUpDown (Fin.cons (α := fun _ => Fin N) a w) then 1 else 0 := by
  classical
  induction k generalizing a with
  | zero =>
    have h : ∀ w : Fin 1 → Fin N, IsWeakUpDown w := by
      intro w i j
      simp [Fin.eq_zero i, Fin.eq_zero j]
    simp [walks, h]
  | succ k ih =>
    let e := (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)).trans
      (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, walks]
    refine sum_congr rfl fun b _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change _ = if IsWeakUpDown (Fin.cons (α := fun _ => Fin N) a fun i =>
      ((Fin.cons (α := fun _ => Fin N) b w) i).rev) then 1 else 0
    rw [cons_iff, Fin.cons_zero, entry]
    split_ifs <;> simp_all

theorem total_eq_count (N k : ℕ) : total N k = weakUpDownWordCount (k + 1) N := by
  classical
  unfold weakUpDownWordCount total
  rw [← sum_boole, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => walks_count a k


private def mom : ℕ → ℝ[X]
  | 0 => 1
  | i + 1 => C (1 / (2 : ℝ) ^ (i + 2)) *
    ∑ j ∈ range (i + 2 + 1), C (eulerCoeff j * alpha (i + 2) j) *
      (C 2 + X) ^ j * X ^ (i + 2 - j)

private theorem mom_zero (i : ℕ) : (mom i).eval 0 = eulerCoeff (i + 1) := by
  cases i with
  | zero => simp [mom, eulerCoeff_one]
  | succ i =>
    rw [mom, eval_mul, eval_C, eval_finsetSum,
      sum_eq_single_of_mem (i + 2) (by simp)]
    · simp [alpha_self]
      field_simp
    · intro j hj h
      rw [mem_range] at hj
      simp [zero_pow (show i + 2 - j ≠ 0 by lia)]

private theorem mom_eval (i : ℕ) (hN : 0 < N) :
    (mom i).eval (1 / (N : ℝ)) = total N i / (N : ℝ) ^ (i + 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  cases i with
  | zero => simp [mom, total, walks, hn.ne']
  | succ i =>
    have he := polynomial_eval_odd_weakWordCount (n := i + 2) (by lia) N
    rw [eval_polynomial] at he
    rw [mom, eval_mul, eval_C, eval_finsetSum, total_eq_count]
    have hterm (j : ℕ) (hj : j ∈ range (i + 2 + 1)) :
        (2 + 1 / (N : ℝ)) ^ j * (1 / N : ℝ) ^ (i + 2 - j) =
          (2 * N + 1 : ℝ) ^ j / (N : ℝ) ^ (i + 2) := by
      rw [show (2 + 1 / (N : ℝ)) = (2 * N + 1) / N by field_simp, div_pow, div_pow,
        one_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (by simpa using hj), mul_one]
    simp only [eval_mul, eval_C, eval_add, eval_X, eval_pow, mul_assoc]
    rw [sum_congr rfl fun j hj => congrArg
      (fun x => eulerCoeff j * (alpha (i + 2) j * x))
      (hterm j hj)]
    simp only [← mul_div_assoc, ← mul_assoc, ← sum_div, he]
    field_simp

private theorem finite_bound (p : ℝ[X]) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → |(n : ℝ) * (p.eval (1 / (n : ℝ)) - p.eval 0)| ≤ B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨B, hB⟩ := hp
    obtain ⟨D, hD⟩ := hq
    refine ⟨B + D, fun n hn => ?_⟩
    rw [eval_add, eval_add, add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hB n hn) (hD n hn))
  | monomial k a =>
    refine ⟨|a|, fun n hn => ?_⟩
    have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn
    cases k with
    | zero => simp
    | succ k =>
      rw [eval_monomial, eval_monomial, zero_pow (by lia), mul_zero, sub_zero, pow_succ,
        ← mul_assoc a, mul_comm (n : ℝ), mul_assoc, one_div_mul_cancel (by linarith : (n : ℝ) ≠ 0),
        mul_one, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / n)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity)
        (one_div_le_one_div_of_le (by norm_num) hu |>.trans (by norm_num)))

private theorem constant_nonneg (p : ℝ[X])
    (h : ∀ n : ℕ, 0 < n → 0 ≤ p.eval (1 / (n : ℝ))) : 0 ≤ p.eval 0 := by
  by_contra! h₀
  obtain ⟨B, hB⟩ := finite_bound p
  obtain ⟨n, hn⟩ := exists_nat_gt (max (B / -p.eval 0) 0)
  rw [max_lt_iff] at hn
  have hp : 0 < n := by exact_mod_cast hn.2
  have hlt := (div_lt_iff₀ (by linarith : 0 < -p.eval 0)).mp hn.1
  nlinarith [le_abs_self _ |>.trans (hB n hp), mul_nonneg hn.2.le (h n hp)]

theorem euler_determinant_sign (i l : ℕ) :
    0 ≤ (-1 : ℝ) ^ i * (eulerCoeff (i + 1) * eulerCoeff (i + l + 2) -
      eulerCoeff (i + l + 1) * eulerCoeff (i + 2)) := by
  let p := C (-1 : ℝ) ^ i * (mom i * mom (i + l + 1) - mom (i + l) * mom (i + 1))
  suffices 0 ≤ p.eval 0 by
    simpa only [p, eval_mul, eval_pow, eval_C, eval_sub, mom_zero] using this
  apply constant_nonneg
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [p, eval_mul, eval_pow, eval_C, eval_sub, mom_eval _ hn, pow_succ]
  field_simp
  simpa only [zero_mul] using determinant_sign n i l

private theorem constant_abs (p q : ℝ[X])
    (h : ∀ n : ℕ, 0 < n → |p.eval (1 / (n : ℝ))| ≤ q.eval (1 / (n : ℝ))) :
    |p.eval 0| ≤ q.eval 0 := by
  rw [abs_le]
  have h₁ := constant_nonneg (q + p) fun n hn => by
    rw [eval_add]; linarith [(abs_le.mp (h n hn)).1]
  have h₂ := constant_nonneg (q - p) fun n hn => by
    rw [eval_sub]; exact sub_nonneg.mpr (le_abs_self _ |>.trans (h n hn))
  rw [eval_add] at h₁
  rw [eval_sub] at h₂
  constructor <;> linarith

theorem euler_determinant_le (i : ℕ) :
    |eulerCoeff (i + 3) * eulerCoeff (i + 5) - eulerCoeff (i + 4) ^ 2| ≤
      (1 / 7 : ℝ) ^ i * (eulerCoeff 3 * eulerCoeff 5 - eulerCoeff 4 ^ 2) := by
  let p := mom (i + 2) * mom (i + 4) - mom (i + 3) ^ 2
  let q := ((1 + C 7 * X) ^ 2 * C (1 / 7 : ℝ)) ^ i * (mom 2 * mom 4 - mom 3 ^ 2)
  suffices |p.eval 0| ≤ q.eval 0 by
    simpa [p, q, mom_zero] using this
  apply constant_abs
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [p, q, eval_mul, eval_sub, eval_pow, eval_C, eval_add, eval_X, eval_one,
    mom_eval _ hn]
  rw [show (1 + 7 * (1 / (n : ℝ))) ^ 2 * (1 / 7) = ((n + 7 : ℝ) ^ 2 / 7) / n ^ 2
      by field_simp, div_pow _ _ i, pow_right_comm (n : ℝ) 2 i]
  simp only [pow_succ (n : ℝ)]
  field_simp
  rw [abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) ^ i) ^ 2 * n ^ 8),
    mul_div_cancel₀ _ (by positivity)]
  exact determinant_le n i

end RealRooted.ZigzagEulerian.WordPairs
