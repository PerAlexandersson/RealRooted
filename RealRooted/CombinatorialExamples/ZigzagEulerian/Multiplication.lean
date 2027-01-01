module

public import RealRooted.CenteredEulerian.Basis
public import RealRooted.CombinatorialExamples.ZigzagEulerian.Identification
import RealRooted.CombinatorialExamples.ZigzagEulerian.CenteredSeries
import RealRooted.CombinatorialExamples.ZigzagEulerian.WordSeries
import RealRooted.CombinatorialExamples.ZigzagEulerian.Degree
import RealRooted.IntervalDifferential.CenteredBasis
import RealRooted.IntervalDifferential.Degree
import RealRooted.CenteredEulerian.Riccati

/-!
# Multiplication by the alphabet parameter in the zig-zag basis

The basis change for multiplication by the first power of the centered variable
gives a differential recurrence for the homogenized swap enumerators. We index
the rows by their degree, so row zero corresponds to permutations of size two.
-/

@[expose] public section

open Polynomial Finset RealRooted.IntervalDifferential RealRooted.CenteredEulerian

noncomputable section

namespace RealRooted.ZigzagEulerian

/-- Ratio of consecutive coefficients of the exponential series for alternating permutations. -/
def ratio (k : ℕ) : ℝ := eulerCoeff k / eulerCoeff (k + 1)

/-- The coefficient of the basis polynomial of index `j` in `X * polynomial n`. -/
def transition (n j : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), ratio k * alpha n k * beta j (k + 1)

/-- The quadratic recurrence counts splits at the largest letter. -/
theorem eulerCoeff_pos_of_recurrence (n : ℕ) : 0 < eulerCoeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [eulerCoeff_zero]; norm_num
    | succ n =>
      have he := congrArg (PowerSeries.coeff n) derivative_eulerS
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, map_add, sq,
        PowerSeries.coeff_mul, PowerSeries.coeff_one] at he
      have hp : 0 < ∑ p ∈ antidiagonal n, eulerCoeff p.1 * eulerCoeff p.2 := by
        apply sum_pos
        · intro p hp
          rw [mem_antidiagonal] at hp
          exact mul_pos (ih p.1 (by lia)) (ih p.2 (by lia))
        · exact ⟨(n, 0), by simp⟩
      apply pos_of_mul_pos_left _ (show (0 : ℝ) ≤ n + 1 by positivity)
      unfold eulerCoeff at hp ⊢
      rw [he]
      split <;> positivity

theorem ratio_pos (k : ℕ) : 0 < ratio k :=
  div_pos (eulerCoeff_pos_of_recurrence _) (eulerCoeff_pos_of_recurrence _)

/-- We shift the dual basis by one before multiplying back by the original basis. -/
theorem X_mul_polynomial (n : ℕ) :
    X * polynomial n = ∑ j ∈ range (n + 2), C (transition n j) * polynomial j := by
  ext m
  rw [← pow_one (X : ℝ[X]), coeff_X_pow_mul', finsetSum_coeff]
  simp only [coeff_C_mul, coeff_polynomial, transition, Finset.sum_mul]
  have hk : ∀ k ∈ range (n + 1), ∑ j ∈ range (n + 2),
      ratio k * alpha n k * beta j (k + 1) * (eulerCoeff m * alpha j m) =
      if m = k + 1 then eulerCoeff k * alpha n k else 0 := by
    intro k hk
    have h := alpha_beta_dual' m (k + 1) (n + 2) (by simp at hk; lia)
    simp_rw [mul_mul_mul_comm _ (beta _ _), mul_comm (beta _ _), ← Finset.mul_sum, h]
    split_ifs with h
    · subst m
      rw [mul_one, mul_right_comm, show ratio k * eulerCoeff (k + 1) = eulerCoeff k from
        div_mul_cancel₀ _ (eulerCoeff_pos_of_recurrence _).ne']
    · ring
  rw [Finset.sum_comm, Finset.sum_congr rfl hk]
  cases m with
  | zero => simp
  | succ m =>
    simp only [add_left_inj, Finset.sum_ite_eq, Finset.mem_range,
      Nat.add_sub_cancel, ite_eq_left (by lia : 1 ≤ m + 1)]
    refine (ite_eq_left_iff.2 fun h ↦ ?_).symm
    rw [alpha_eq_zero_of_lt (by lia), mul_zero]

private theorem initial_terms (n : ℕ) (hn : 2 ≤ n) :
    transition n 0 = 0 ∧ transition n 1 = 0 := by
  have h := X_mul_polynomial n
  have e1 := congrArg (eval 1) h
  have e2 := congrArg (eval (-1)) h
  simp [eval_finsetSum, Finset.sum_range_succ', polynomial_zero, polynomial_one,
    polynomial_eval_one, polynomial_eval_neg_one, polynomial_eval_one hn,
    polynomial_eval_neg_one hn] at e1 e2
  constructor <;> linarith

theorem transition_succ (n : ℕ) : transition n (n + 1) = ratio n := by
  rw [transition, Finset.sum_eq_single_of_mem n (mem_range.mpr (by lia)), alpha_self,
    beta_self, mul_one, mul_one]
  intro k hk hkn
  rw [beta_eq_zero_of_lt (by simp at hk; lia), mul_zero]

theorem transition_self (n : ℕ) : transition n n = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : Even n ↔ Even k
  · rw [beta_parity, mul_zero]
    simp [Nat.even_add, hk, -Nat.not_even_iff_odd]
  · rw [alpha_parity hk, mul_zero, zero_mul]

/-- Multiplication leaves the span starting at index two invariant. -/
private theorem shifted_expansion (n : ℕ) :
    X * polynomial (n + 2) =
      C (ratio (n + 2)) * polynomial (n + 1 + 2) +
      ∑ j ∈ range n, C (transition (n + 2) (j + 2)) * polynomial (j + 2) := by
  obtain ⟨h0, h1⟩ := initial_terms (n + 2) (by lia)
  rw [X_mul_polynomial, Finset.sum_range_succ, transition_succ, Finset.sum_range_succ,
    transition_self]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [h0, h1, add_comm, add_left_comm, add_assoc]

/-- The factor 2 makes the value at 1 of the constant row equal to 1. -/
def normalizedQuotient (n : ℕ) : ℝ[X] :=
  C (2 / ((n + 2).factorial : ℝ)) * zigzagCenteredQuotient (n + 2)

/-- The row of degree `n` obtained by the centered Eulerian operator. -/
def row (n : ℕ) : ℝ[X] := zigzagTransform (normalizedQuotient n)

private theorem quotient_eq (n : ℕ) :
    (X ^ 2 - 1) * normalizedQuotient n = C 2 * polynomial (n + 2) := by
  rw [normalizedQuotient, mul_left_comm, zigzagCenteredQuotient_series _ (by lia),
    ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (by positivity)]

private theorem quad_ne : (X ^ 2 - 1 : ℝ[X]) ≠ 0 := by
  intro h
  simpa using congrArg (eval 0) h

private theorem quotient_succ (n : ℕ) :
    normalizedQuotient n * X =
      C (ratio (n + 2)) * normalizedQuotient (n + 1) +
      ∑ j ∈ range n, C (transition (n + 2) (j + 2)) * normalizedQuotient j := by
  apply mul_left_cancel₀ quad_ne
  rw [← mul_assoc, quotient_eq, mul_add, mul_left_comm _ (C _), quotient_eq, Finset.mul_sum]
  simp_rw [mul_left_comm (X ^ 2 - 1 : ℝ[X]) (C _), quotient_eq]
  rw [mul_assoc, mul_comm _ X, shifted_expansion, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The differential recurrence, including the empty correction in degree zero. -/
theorem zigzagOperator_row (n : ℕ) :
    zigzagOperator (row n) =
      C (ratio (n + 2)) * row (n + 1) +
      ∑ j ∈ range n, C (transition (n + 2) (j + 2)) * row j := by
  unfold row
  rw [← zigzagTransform_mul_X, quotient_succ, zigzagTransform_add,
    zigzagTransform_C_mul, zigzagTransform_finsetSum]
  simp_rw [zigzagTransform_C_mul]

theorem natDegree_row (n : ℕ) : (row n).natDegree = n := by
  rw [row, zigzagTransform_natDegree, normalizedQuotient, natDegree_C_mul (by positivity),
    zigzagCenteredQuotient_natDegree _ (by lia), Nat.add_sub_cancel]

theorem row_ne (n : ℕ) : row n ≠ 0 :=
  zigzagTransform_ne_zero _ (mul_ne_zero (C_ne_zero.mpr (by positivity))
    (zigzagCenteredQuotient_ne_zero _ (by lia)))

theorem eval_row (n : ℕ) (z : ℝ) (hz : z + 1 ≠ 0) :
    (row n).eval z = (z + 1) ^ n *
      (zigzagEulerianPolynomial (n + 2)).eval ((z - 1) / (z + 1)) := by
  rw [row, normalizedQuotient, zigzagTransform_C_mul, eval_mul, eval_C,
    ← zigzagCenteredQuotient_eval_identity _ (by lia) z hz, Nat.add_sub_cancel]

/-- Evaluation at the right endpoint is evaluation at the eigenvalue three. -/
private theorem eval_transform_one (P : ℝ[X]) : (zigzagTransform P).eval 1 = P.eval 3 := by
  induction P using Polynomial.recOnHorner with
  | M0 => simp
  | MC p a _ _ ih =>
    rw [zigzagTransform_add, zigzagTransform_C, eval_add, eval_add, ih, eval_C, eval_C]
  | MX p _ ih =>
    rw [zigzagTransform_mul_X, zigzagOperator_apply]
    rw [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_mul, eval_C,
      eval_X, ih, eval_mul, eval_X]
    ring

private theorem words_one (n : ℕ) : weakUpDownWordCount n 1 = 1 := by
  classical
  have hw : ∀ w : Fin n → Fin 1, IsWeakUpDown w := by
    intro w i j _
    rw [Subsingleton.elim (w i) (w j)]
    simp
  simp [weakUpDownWordCount, hw]

theorem eval_row_one (n : ℕ) : (row n).eval 1 = 2 ^ n := by
  rw [row, eval_transform_one]
  have he := congrArg (eval (2 * (1 : ℕ) + 1 : ℝ)) (quotient_eq n)
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C,
    polynomial_eval_odd_weakWordCount (by lia) 1, words_one] at he
  norm_num [pow_add] at he
  linarith

private theorem transform_comp_neg_X (P : ℝ[X]) :
    zigzagTransform (P.comp (-X)) = (zigzagTransform P).comp (-X) := by
  induction P using Polynomial.recOnHorner with
  | M0 => simp
  | MC p a _ _ ih =>
    rw [add_comp, C_comp, zigzagTransform_add, zigzagTransform_add, add_comp,
      zigzagTransform_C, C_comp, ih]
  | MX p _ ih =>
    rw [mul_comp, X_comp, mul_neg, ← neg_one_mul, ← C_1, ← map_neg, zigzagTransform_C_mul,
      zigzagTransform_mul_X, zigzagTransform_mul_X, ih, zigzagOperator_apply,
      zigzagOperator_apply, derivative_comp, derivative_neg, derivative_X, add_comp,
      mul_comp, sub_comp, pow_comp, X_comp, one_comp, mul_comp, mul_comp, C_comp, X_comp,
      map_neg, map_one]
    ring

theorem row_comp_neg_X (n : ℕ) : (row n).comp (-X) = C ((-1 : ℝ) ^ n) * row n := by
  have hp : (normalizedQuotient n).comp (-X) = C ((-1 : ℝ) ^ n) * normalizedQuotient n := by
    have he := congrArg (fun P : ℝ[X] ↦ P.comp (-X)) (quotient_eq n)
    simp only [mul_comp, sub_comp, pow_comp, X_comp, neg_sq, one_comp, C_comp,
      polynomial_comp_neg_X, pow_add, neg_sq, one_pow, mul_one] at he
    apply mul_left_cancel₀ quad_ne
    rw [he, mul_left_comm (X ^ 2 - 1) (C ((-1 : ℝ) ^ n)), quotient_eq]
    ring
  rw [row, ← transform_comp_neg_X, hp, zigzagTransform_C_mul]

theorem eval_row_neg_one (n : ℕ) : (row n).eval (-1) = (-1 : ℝ) ^ n * (row n).eval 1 := by
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using
    congrArg (eval 1) (row_comp_neg_X n)

theorem eval_row_neg_one_sq (n : ℕ) : (row n).eval (-1) ^ 2 = (row n).eval 1 ^ 2 := by
  rw [eval_row_neg_one, mul_pow, ← pow_mul, mul_comm n, pow_mul, neg_sq, one_pow,
    one_pow, one_mul]

/-- Comparison of leading coefficients in the recurrence. -/
theorem leadingCoeff_row_succ (n : ℕ) :
    ratio (n + 2) * (row (n + 1)).leadingCoeff = ((n : ℝ) + 3) * (row n).leadingCoeff := by
  have hh := congrArg (fun P : ℝ[X] ↦ P.coeff (n + 1)) (zigzagOperator_row n)
  have he : (zigzagOperator (row n)).coeff (n + 1) = ((n : ℝ) + 3) * (row n).leadingCoeff := by
    have h := zigzagOperator_leadingCoeff _ (row_ne n)
    rwa [leadingCoeff, zigzagOperator_natDegree _ (row_ne n), natDegree_row] at h
  simp only [he, coeff_add, finsetSum_coeff, coeff_C_mul] at hh
  have hz : ∀ j ∈ range n, transition (n + 2) (j + 2) * (row j).coeff (n + 1) = 0 := by
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_row]; simp at hj; lia), mul_zero]
  rw [Finset.sum_eq_zero hz, add_zero, show (row (n + 1)).coeff (n + 1) =
    (row (n + 1)).leadingCoeff by rw [leadingCoeff, natDegree_row]] at hh
  exact hh.symm

end RealRooted.ZigzagEulerian
