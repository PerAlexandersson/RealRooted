module

import RealRooted.Recurrence.Uniqueness
import RealRooted.Recurrence.RowModel
public import RealRooted.CombinatorialExamples.BigDescentsOddBinom
public import RealRooted.GeneralizedEulerian
import RealRooted.Mathlib.Algebra.Polynomial.Coeff

/-!
# Degree and leading-coefficient models for higher-order derivative recurrences

Closed forms and uniqueness transfers for recurrence rows whose top terms cancel.  The
registered transfers let the row tactics identify a downstream recurrence from its
explicit base window and update, without family-specific tactic code.
-/

@[expose] public section

open Polynomial

namespace RealRooted.Applications.OEIS.HigherOrderDegreeModels

noncomputable section

namespace A367873

/-- The order-three update for the A367873 polynomial rows. -/
def nextRow (n : ℕ) (p₂ p₁ p₀ : ℝ[X]) : ℝ[X] :=
  let r : ℝ := n
  (C (32 / 11 - r / 22) * X + C (-32 / 11 + r / 22) * X ^ 2) * p₂.derivative
    + (C (3 / 11) * X + C (97 / 33) * X ^ 2 - C (106 / 33) * X ^ 3) *
        p₁.derivative
    + (C (2 / 11 + r / 22) * X ^ 2 + C (-2 / 11 - r / 22) * X ^ 3) *
        p₀.derivative
    + (C (-17 / 11 - 31 * r / 22) + C (80 / 33 + 65 * r / 66) * X) * p₂
    + (C (-3 * r / 22) + C (-17 / 11 - 97 * r / 66) * X
        + C (106 / 33 + 53 * r / 33) * X ^ 2) * p₁
    + (C (-2 / 11) * X + C (1 / 3 + 14 * r / 33) * X ^ 2) * p₀

/-- The recurrence model for the A367873 rows. -/
def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | 2 => 4 * X
  | n + 3 => nextRow n (polynomial (n + 2)) (polynomial (n + 1)) (polynomial n)

/-- Closed forms of the A367873 model rows: even rows are monomials and odd rows are a
monomial times a linear factor. -/
theorem polynomial_closed_pair (k : ℕ) :
    polynomial (2 * k) = C (2 * (k : ℝ) ^ 2 + (k : ℝ) + 1) * X ^ k ∧
      polynomial (2 * k + 1) =
        C ((k : ℝ) ^ 2 + (k : ℝ) + 1) * X ^ (k + 1) +
          C (((k : ℝ) + 1) ^ 2) * X ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨by norm_num [polynomial, map_ofNat], by norm_num [polynomial, map_ofNat]; ring⟩
    | 1 =>
      refine ⟨by norm_num [polynomial, map_ofNat], Polynomial.funext fun x => ?_⟩
      simp [polynomial, nextRow]
      ring
    | j + 2 =>
      have hprev := ih (j + 1) (by lia)
      have heven : polynomial (2 * (j + 2)) =
          C (2 * ((j + 2 : ℕ) : ℝ) ^ 2 + ((j + 2 : ℕ) : ℝ) + 1) * X ^ (j + 2) := by
        rw [show 2 * (j + 2) = 2 * j + 1 + 3 by lia, polynomial,
          show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by lia, show 2 * j + 1 + 1 = 2 * (j + 1) by lia,
          hprev.2, hprev.1, (ih j (by lia)).2]
        refine Polynomial.funext fun x => ?_
        simp only [nextRow, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
        rcases j with _ | j <;> simp <;> ring
      refine ⟨heven, ?_⟩
      rw [show 2 * (j + 2) + 1 = 2 * j + 2 + 3 by lia, polynomial,
        show 2 * j + 2 + 2 = 2 * (j + 2) by lia, show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by lia,
        show 2 * j + 2 = 2 * (j + 1) by lia, heven, hprev.2, hprev.1]
      refine Polynomial.funext fun x => ?_
      simp only [nextRow, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
      simp
      ring

private theorem even_coefficient_pos (k : ℕ) :
    0 < 2 * (k : ℝ) ^ 2 + (k : ℝ) + 1 := by
  positivity

private theorem odd_coefficient_pos (k : ℕ) :
    0 < (k : ℝ) ^ 2 + (k : ℝ) + 1 := by
  positivity

/-- The A367873 model row indexed by `n` has degree `(n + 1) / 2`. -/
theorem polynomial_natDegree (n : ℕ) :
    (polynomial n).natDegree = (n + 1) / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(polynomial_closed_pair k).1,
      natDegree_C_mul (ne_of_gt (even_coefficient_pos k)), natDegree_X_pow]
    lia
  · rw [(polynomial_closed_pair k).2]
    have hdegree :
        (C ((k : ℝ) ^ 2 + (k : ℝ) + 1) * X ^ (k + 1) +
          C (((k : ℝ) + 1) ^ 2) * X ^ k : ℝ[X]).natDegree = k + 1 := by
      have := odd_coefficient_pos k
      compute_degree!
    rw [hdegree]
    lia

/-- Every A367873 model row has a positive leading coefficient. -/
theorem polynomial_leadingCoeff_pos (n : ℕ) : 0 < (polynomial n).leadingCoeff := by
  rw [leadingCoeff, polynomial_natDegree]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(polynomial_closed_pair k).1]
    have h : (2 * k + 1) / 2 = k := by lia
    simpa only [h, coeff_C_mul_X_pow, ite_true] using even_coefficient_pos k
  · rw [(polynomial_closed_pair k).2]
    have h : (2 * k + 1 + 1) / 2 = k + 1 := by lia
    simpa only [h, coeff_add, coeff_C_mul_X_pow, ite_true,
      ite_eq_right (Nat.ne_of_gt (Nat.lt_succ_self k)), add_zero] using odd_coefficient_pos k

private theorem polynomial_step (n : ℕ) :
    polynomial (n + 3) =
      nextRow n (polynomial (n + 2)) (polynomial (n + 1)) (polynomial n) := rfl

/-- Every sequence with the A367873 initial rows and update has degree `(n + 1) / 2`. -/
@[rr_row_model]
theorem natDegree_of_recurrence
    {P : ℕ → ℝ[X]}
    (hinit : ∀ i < 3, P i = polynomial i)
    (hrec : ∀ n, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) :
    (P n).natDegree = (n + 1) / 2 := by
  rw [sequence_eq_of_same_finite_recurrence (k := 3)
    (op := fun n w ↦ nextRow n (w 2) (w 1) (w 0)) hinit hrec polynomial_step n]
  exact polynomial_natDegree n

/-- Every sequence with these initial rows and update has positive leading coefficients. -/
@[rr_row_model]
theorem leadingCoeff_pos_of_recurrence
    {P : ℕ → ℝ[X]}
    (hinit : ∀ i < 3, P i = polynomial i)
    (hrec : ∀ n, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) : 0 < (P n).leadingCoeff := by
  rw [sequence_eq_of_same_finite_recurrence (k := 3)
    (op := fun n w ↦ nextRow n (w 2) (w 1) (w 0)) hinit hrec polynomial_step n]
  exact polynomial_leadingCoeff_pos n

/-- Every A367873 model row is nonzero. -/
theorem polynomial_ne_zero (n : ℕ) : polynomial n ≠ 0 :=
  fun h ↦ (polynomial_leadingCoeff_pos n).ne' (by rw [h, leadingCoeff_zero])

/-- Odd model rows factor as `X^k ((k^2+k+1)X + (k+1)^2)`. -/
theorem polynomial_odd_eq (k : ℕ) :
    polynomial (2 * k + 1) =
      X ^ k * (C ((k : ℝ) ^ 2 + (k : ℝ) + 1) * X + C (((k : ℝ) + 1) ^ 2)) := by
  rw [(polynomial_closed_pair k).2]
  ring

/-- Every A367873 model row is real-rooted. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(polynomial_closed_pair k).1]
    exact (Splits.C _).mul (Splits.X_pow _)
  · rw [polynomial_odd_eq]
    exact (Splits.X_pow _).mul (Splits.of_natDegree_le_one (by compute_degree))

/-- Every zero of an A367873 model row lies in `[-4/3, 0]`. The endpoint `-4/3` is the
nonzero root of row three. -/
theorem roots_polynomial_mem (n : ℕ) {r : ℝ} (hr : r ∈ (polynomial n).roots) :
    -4 / 3 ≤ r ∧ r ≤ 0 := by
  have h := (mem_roots (polynomial_ne_zero n)).1 hr
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(polynomial_closed_pair k).1, IsRoot, eval_mul, eval_C, eval_pow, eval_X] at h
    have h0 := (pow_eq_zero_iff'.1 ((mul_eq_zero.1 h).resolve_left
      (even_coefficient_pos k).ne')).1
    constructor <;> linarith
  · rw [polynomial_odd_eq, IsRoot, eval_mul, eval_pow, eval_X] at h
    rcases mul_eq_zero.1 h with h0 | h1
    · have := (pow_eq_zero_iff'.1 h0).1
      constructor <;> linarith
    · simp only [eval_add, eval_mul, eval_C, eval_X] at h1
      have hb := odd_coefficient_pos k
      have hr0 : r < 0 := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
      exact ⟨by nlinarith [sq_nonneg ((k : ℝ) - 1)], hr0.le⟩

/-- The zero root of model row `n` has multiplicity exactly `n / 2`. -/
theorem rootMultiplicity_zero_polynomial (n : ℕ) :
    (polynomial n).rootMultiplicity 0 = n / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hk : 2 * k / 2 = k := by lia
    rw [hk, (polynomial_closed_pair k).1, rootMultiplicity_C_mul (even_coefficient_pos k).ne',
      ← sub_zero (X : ℝ[X]), ← map_zero C, rootMultiplicity_X_sub_C_pow]
  · have hk : (2 * k + 1) / 2 = k := by lia
    have hq : (C ((k : ℝ) ^ 2 + (k : ℝ) + 1) * X + C (((k : ℝ) + 1) ^ 2)) ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, eval_zero] at this
      exact absurd this (by positivity)
    have hX : (X : ℝ[X]) ^ k = (X - C 0) ^ k := by simp
    rw [hk, polynomial_odd_eq, mul_comm, hX, rootMultiplicity_mul_X_sub_C_pow hq,
      rootMultiplicity_eq_zero, zero_add]
    rw [IsRoot.def]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add]
    positivity

/-- The nonzero root `-(k+1)^2/(k^2+k+1)` of odd model row `2k+1`. -/
noncomputable def oddRoot (k : ℕ) : ℝ := -(((k : ℝ) ^ 2 + (k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) ^ 2)

/-- The nonzero root of an odd model row is negative. -/
theorem oddRoot_neg (k : ℕ) : oddRoot k < 0 := by
  have := odd_coefficient_pos k
  exact neg_neg_of_pos (by positivity)

/-- Even model rows have only the root zero, with multiplicity `k`. -/
theorem roots_polynomial_even (k : ℕ) :
    (polynomial (2 * k)).roots = Multiset.replicate k 0 := by
  rw [(polynomial_closed_pair k).1, roots_C_mul _ (even_coefficient_pos k).ne', roots_X_pow,
    Multiset.nsmul_singleton]

/-- Odd model rows have the root zero with multiplicity `k` and the simple root `oddRoot k`. -/
theorem roots_polynomial_odd (k : ℕ) :
    (polynomial (2 * k + 1)).roots = oddRoot k ::ₘ Multiset.replicate k 0 := by
  have hne := polynomial_ne_zero (2 * k + 1)
  rw [polynomial_odd_eq] at hne ⊢
  rw [roots_mul hne, roots_X_pow, roots_C_mul_X_add_C _ (odd_coefficient_pos k).ne',
    Multiset.nsmul_singleton, add_comm, Multiset.singleton_add, oddRoot]

private theorem listInterlaces_replicate_zero (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ListInterlaces (List.replicate k 0) (x :: List.replicate k 0) := by
  induction k generalizing x with
  | zero => exact trivial
  | succ k ih => exact ⟨hx, le_rfl, ih le_rfl⟩

private theorem pairwise_oddRoot_cons (k : ℕ) :
    (oddRoot k :: List.replicate k (0 : ℝ)).Pairwise (· ≤ ·) :=
  List.pairwise_cons.2 ⟨fun _ ha ↦ (List.eq_of_mem_replicate ha) ▸ (oddRoot_neg k).le,
    List.pairwise_replicate.2 (Or.inr le_rfl)⟩

/-- Consecutive A367873 model rows interlace in the weak sense of `StrictInterl`: the roots
of each row weakly alternate with those of the next, with the shared zero roots allowed. -/
theorem strictInterl_polynomial_succ (n : ℕ) :
    StrictInterl (polynomial n) (polynomial (n + 1)) := by
  refine ⟨⟨polynomial_ne_zero n, polynomial_splits n⟩,
    ⟨polynomial_ne_zero _, polynomial_splits _⟩, ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨List.replicate k 0, oddRoot k :: List.replicate k 0,
      List.pairwise_replicate.2 (Or.inr le_rfl), pairwise_oddRoot_cons k, ?_, ?_,
      Or.inl ⟨by simp, listInterlaces_replicate_zero k (oddRoot_neg k).le⟩⟩
    · rw [roots_polynomial_even, Multiset.coe_replicate]
    · rw [roots_polynomial_odd, ← Multiset.cons_coe, Multiset.coe_replicate]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by lia]
    refine ⟨oddRoot k :: List.replicate k 0, List.replicate (k + 1) 0,
      pairwise_oddRoot_cons k, List.pairwise_replicate.2 (Or.inr le_rfl), ?_, ?_,
      Or.inr ⟨by simp, (oddRoot_neg k).le, listInterlaces_replicate_zero k le_rfl⟩⟩
    · rw [roots_polynomial_odd, ← Multiset.cons_coe, Multiset.coe_replicate]
    · rw [roots_polynomial_even, Multiset.coe_replicate]

/-- Every sequence with the A367873 initial rows and update is nonzero, real-rooted, and has
its zeros in `[-4/3, 0]`. -/
theorem splits_of_recurrence
    {P : ℕ → ℝ[X]}
    (hinit : ∀ i < 3, P i = polynomial i)
    (hrec : ∀ n, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) :
    P n ≠ 0 ∧ (P n).Splits ∧ ∀ r ∈ (P n).roots, -4 / 3 ≤ r ∧ r ≤ 0 := by
  rw [sequence_eq_of_same_finite_recurrence (k := 3)
    (op := fun n w ↦ nextRow n (w 2) (w 1) (w 0)) hinit hrec polynomial_step n]
  exact ⟨polynomial_ne_zero n, polynomial_splits n, fun r hr ↦ roots_polynomial_mem n hr⟩

end A367873

namespace A110205

/-- The order-three update for the A110205 polynomial rows. -/
def nextRow (n : ℕ) (p₂ p₁ p₀ : ℝ[X]) : ℝ[X] :=
  (C 16 + C 13 * X + C (-24) * X ^ 2 + C (-21) * X ^ 3) * p₂.derivative
    + (C (-96) + C 104 * X + C 304 * X ^ 2 + C 104 * X ^ 3) * p₁.derivative
    + (C 128 + C (-384) * X + C (-512) * X ^ 2) * p₀.derivative
    + (C (-61 / 3 - 16 * (n : ℝ)) + C (91 / 3 + 3 * (n : ℝ)) * X
        + C (42 + 21 * (n : ℝ)) * X ^ 2) * p₂
    + (C (-224 + 96 * (n : ℝ)) + C (-312 - 200 * (n : ℝ)) * X
        + C (-40 - 104 * (n : ℝ)) * X ^ 2) * p₁
    + (C (2368 / 3 - 128 * (n : ℝ)) + C (-1856 / 3 + 512 * (n : ℝ)) * X
        + C (-448 / 3) * X ^ 2 + C (-64 / 3) * X ^ 3) * p₀

/-- The recurrence model for the A110205 rows. -/
def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 9 + 27 * X
  | 2 => 73 + 368 * X + 343 * X ^ 2
  | n + 3 => nextRow n (polynomial (n + 2)) (polynomial (n + 1)) (polynomial n)

/-- The quadratic factor in the A110205 closed form. -/
def quadraticFactor (t : ℝ) : ℝ[X] :=
  C ((t - 1) ^ 3) * X ^ 2 +
    C ((6 * t ^ 3 - 7 * t ^ 2 - 7 * t + 8) / 7) * X + C ((t ^ 3 - 1) / 7)

private theorem derivative_pow_mul (k : ℕ) (Q : ℝ[X]) :
    (X + 1) * ((X + 1) ^ k * Q).derivative =
      (X + 1) ^ k * (C (k : ℝ) * Q + (X + 1) * Q.derivative) := by
  cases k with
  | zero => simp
  | succ k =>
      rw [derivative_mul, derivative_pow]
      simp only [derivative_add, derivative_X, derivative_one, add_zero, mul_one,
        Nat.add_sub_cancel]
      grind

private theorem core_identity (m : ℕ) (T : ℝ) :
    (X + 1) ^ 4 * quadraticFactor (8 * T) =
      (C 16 + C 13 * X + C (-24) * X ^ 2 + C (-21) * X ^ 3) *
          ((X + 1) ^ 2 * (C ((m : ℝ) + 2) * quadraticFactor (4 * T) +
            (X + 1) * (quadraticFactor (4 * T)).derivative))
      + (C (-96) + C 104 * X + C 304 * X ^ 2 + C 104 * X ^ 3) *
          ((X + 1) * (C ((m : ℝ) + 1) * quadraticFactor (2 * T) +
            (X + 1) * (quadraticFactor (2 * T)).derivative))
      + (C 128 + C (-384) * X + C (-512) * X ^ 2) *
          (C (m : ℝ) * quadraticFactor T + (X + 1) * (quadraticFactor T).derivative)
      + (C (-61 / 3 - 16 * ((m : ℝ) + 2)) +
          C (91 / 3 + 3 * ((m : ℝ) + 2)) * X +
          C (42 + 21 * ((m : ℝ) + 2)) * X ^ 2) *
          ((X + 1) ^ 3 * quadraticFactor (4 * T))
      + (C (-224 + 96 * ((m : ℝ) + 2)) +
          C (-312 - 200 * ((m : ℝ) + 2)) * X +
          C (-40 - 104 * ((m : ℝ) + 2)) * X ^ 2) *
          ((X + 1) ^ 2 * quadraticFactor (2 * T))
      + (C (2368 / 3 - 128 * ((m : ℝ) + 2)) +
          C (-1856 / 3 + 512 * ((m : ℝ) + 2)) * X +
          C (-448 / 3) * X ^ 2 + C (-64 / 3) * X ^ 3) *
          ((X + 1) * quadraticFactor T) := by
  simp only [quadraticFactor]
  apply Polynomial.funext
  intro r
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, eval_zero]
  ring

private theorem closed_step (m : ℕ) (T : ℝ) :
    (C 16 + C 13 * X + C (-24) * X ^ 2 + C (-21) * X ^ 3) *
        ((X + 1) ^ (m + 2) * quadraticFactor (4 * T)).derivative
    + (C (-96) + C 104 * X + C 304 * X ^ 2 + C 104 * X ^ 3) *
        ((X + 1) ^ (m + 1) * quadraticFactor (2 * T)).derivative
    + (C 128 + C (-384) * X + C (-512) * X ^ 2) *
        ((X + 1) ^ m * quadraticFactor T).derivative
    + (C (-61 / 3 - 16 * ((m : ℝ) + 2)) +
        C (91 / 3 + 3 * ((m : ℝ) + 2)) * X +
        C (42 + 21 * ((m : ℝ) + 2)) * X ^ 2) *
        ((X + 1) ^ (m + 2) * quadraticFactor (4 * T))
    + (C (-224 + 96 * ((m : ℝ) + 2)) +
        C (-312 - 200 * ((m : ℝ) + 2)) * X +
        C (-40 - 104 * ((m : ℝ) + 2)) * X ^ 2) *
        ((X + 1) ^ (m + 1) * quadraticFactor (2 * T))
    + (C (2368 / 3 - 128 * ((m : ℝ) + 2)) +
        C (-1856 / 3 + 512 * ((m : ℝ) + 2)) * X +
        C (-448 / 3) * X ^ 2 + C (-64 / 3) * X ^ 3) *
        ((X + 1) ^ m * quadraticFactor T) =
      (X + 1) ^ (m + 3) * quadraticFactor (8 * T) := by
  have hX1 : ((X : ℝ[X]) + 1) ≠ 0 := by simpa using X_add_C_ne_zero (R := ℝ) 1
  apply mul_left_cancel₀ hX1
  have d4 := derivative_pow_mul (m + 2) (quadraticFactor (4 * T))
  have d2 := derivative_pow_mul (m + 1) (quadraticFactor (2 * T))
  have d0 := derivative_pow_mul m (quadraticFactor T)
  have hc := core_identity m T
  push_cast at d4 d2 d0 ⊢
  linear_combination (norm := ring_nf)
    (C 16 + C 13 * X + C (-24) * X ^ 2 + C (-21) * X ^ 3) * d4
    + (C (-96) + C 104 * X + C 304 * X ^ 2 + C 104 * X ^ 3) * d2
    + (C 128 + C (-384) * X + C (-512) * X ^ 2) * d0
    - (X + 1) ^ m * hc

private theorem closed_zero :
    polynomial 2 = (X + 1) ^ 0 * quadraticFactor (2 ^ 3) := by
  simp only [polynomial, quadraticFactor]
  apply Polynomial.funext
  intro r
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat, eval_one]
  grind

private theorem closed_one :
    polynomial 3 = (X + 1) ^ 1 * quadraticFactor (2 ^ 4) := by
  simp only [polynomial, nextRow, quadraticFactor]
  apply Polynomial.funext
  intro r
  simp only [derivative_add, derivative_mul, derivative_X, derivative_one, derivative_pow,
    eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, eval_ofNat, eval_zero]
  norm_num
  ring

private theorem closed_two :
    polynomial 4 = (X + 1) ^ 2 * quadraticFactor (2 ^ 5) := by
  simp only [polynomial, nextRow, quadraticFactor]
  apply Polynomial.funext
  intro r
  simp only [derivative_add, derivative_mul, derivative_X, derivative_one, derivative_pow,
    derivative_C, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow,
    eval_ofNat, eval_zero]
  norm_num
  ring

private theorem polynomial_closed (n : ℕ) :
    polynomial (n + 2) = (X + 1) ^ n * quadraticFactor (2 ^ (n + 3)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => exact closed_zero
      | 1 => exact closed_one
      | 2 => exact closed_two
      | m + 3 =>
          rw [show m + 3 + 2 = m + 2 + 3 from rfl, polynomial, nextRow,
            ih (m + 2) (by lia), ih (m + 1) (by lia), ih m (by lia),
            show (2 : ℝ) ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) by ring,
            show (2 : ℝ) ^ (m + 2 + 3) = 4 * 2 ^ (m + 3) by ring,
            show (2 : ℝ) ^ (m + 3 + 3) = 8 * 2 ^ (m + 3) by ring]
          simpa using closed_step m ((2 : ℝ) ^ (m + 3))

private theorem quadraticFactor_leading_pos (t : ℝ) (ht : 8 ≤ t) :
    0 < (t - 1) ^ 3 := by
  have h7 : (7 : ℝ) ≤ t - 1 := by linarith
  nlinarith [sq_nonneg (t - 1), h7]

private theorem quadraticFactor_natDegree (t : ℝ) (ht : 8 ≤ t) :
    (quadraticFactor t).natDegree = 2 :=
  natDegree_quadratic (ne_of_gt (quadraticFactor_leading_pos t ht))

/-- The bound `8 ≤ 2 ^ (m + 3)`. -/
private theorem pow_three_le (m : ℕ) : (8 : ℝ) ≤ 2 ^ (m + 3) :=
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (m + 3) := pow_le_pow_right₀ (by norm_num) (by lia)

/-- The A110205 model row indexed by `n` has degree `n`. -/
theorem polynomial_natDegree (n : ℕ) : (polynomial n).natDegree = n := by
  match n with
  | 0 => simp [polynomial]
  | 1 => rw [show polynomial 1 = 9 + 27 * X from rfl]; compute_degree!
  | m + 2 =>
      have ht := pow_three_le m
      have hQ := quadraticFactor_natDegree _ ht
      rw [polynomial_closed m, show (X + 1 : ℝ[X]) = X + C 1 by simp, natDegree_mul
        (pow_ne_zero _ (X_add_C_ne_zero _)) (fun h => by simp [h] at hQ),
        (monic_X_add_C (1 : ℝ)).natDegree_pow, natDegree_X_add_C, mul_one, hQ]

/-- Every A110205 model row has a positive leading coefficient. -/
theorem polynomial_leadingCoeff_pos (n : ℕ) : 0 < (polynomial n).leadingCoeff := by
  match n with
  | 0 => norm_num [polynomial]
  | 1 =>
      rw [leadingCoeff, polynomial_natDegree]
      norm_num [polynomial]
  | m + 2 =>
      have h := quadraticFactor_leading_pos _ (pow_three_le m)
      rw [polynomial_closed m, show (X + 1 : ℝ[X]) = X + C 1 by simp, leadingCoeff_mul,
        leadingCoeff_pow, (monic_X_add_C (1 : ℝ)).leadingCoeff, one_pow, one_mul, quadraticFactor,
        leadingCoeff_quadratic h.ne']
      exact h

private theorem polynomial_step (n : ℕ) :
    polynomial (n + 3) =
      nextRow n (polynomial (n + 2)) (polynomial (n + 1)) (polynomial n) := rfl

/-- Every sequence with the A110205 initial rows and update has degree `n`. -/
@[rr_row_model]
theorem natDegree_of_recurrence
    {P : ℕ → ℝ[X]}
    (hinit : ∀ i < 3, P i = polynomial i)
    (hrec : ∀ n, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) :
    (P n).natDegree = n := by
  rw [sequence_eq_of_same_finite_recurrence (k := 3)
    (op := fun n w ↦ nextRow n (w 2) (w 1) (w 0)) hinit hrec polynomial_step n]
  exact polynomial_natDegree n

/-- Every sequence with these initial rows and update has positive leading coefficients. -/
@[rr_row_model]
theorem leadingCoeff_pos_of_recurrence
    {P : ℕ → ℝ[X]}
    (hinit : ∀ i < 3, P i = polynomial i)
    (hrec : ∀ n, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) : 0 < (P n).leadingCoeff := by
  rw [sequence_eq_of_same_finite_recurrence (k := 3)
    (op := fun n w ↦ nextRow n (w 2) (w 1) (w 0)) hinit hrec polynomial_step n]
  exact polynomial_leadingCoeff_pos n

end A110205


end

end RealRooted.Applications.OEIS.HigherOrderDegreeModels
