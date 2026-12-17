module

public import RealRooted.Kurtz
import Mathlib.Tactic

/-!
# OEIS A111636: bicolored labeled graphs

Row `n` of A111636 counts labeled graphs on `n` nodes, each colored blue or green, in which only
nodes of different colors may be adjacent, by the number `k` of blue nodes:
`T(n, k) = 2 ^ (k * (n - k)) * binomial(n, k)`.

The entry records the observation (Peter Bala, 2013) that the row polynomials appear to have only
real zeros.  We prove this for the more general rows `∑ binomial(n, k) * q ^ (k * (n - k)) * X ^ k`
with a real `q ≥ 2`: their coefficients satisfy the strict Hutchinson--Kurtz inequalities, because
`a_k ^ 2 / (a_(k-1) * a_(k+1)) = q ^ 2 * (k + 1) * (n - k + 1) / (k * (n - k)) > 4`.

Human proof: https://www.symmetricfunctions.com/oeisA111636.htm
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted.A111636

/-- The row `∑ k ≤ n, binomial(n, k) * q ^ (k * (n - k)) * X ^ k`. -/
def bicoloredRow (q : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * q ^ (k * (n - k))) * X ^ k

/-- Row `n` of A111636. -/
abbrev rowPolynomial (n : ℕ) : ℝ[X] :=
  bicoloredRow 2 n

theorem coeff_bicoloredRow (q : ℝ) (n i : ℕ) :
    (bicoloredRow q n).coeff i = (n.choose i : ℝ) * q ^ (i * (n - i)) := by
  classical
  simp only [bicoloredRow, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, zero_mul]

theorem natDegree_bicoloredRow (q : ℝ) (n : ℕ) : (bicoloredRow q n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_bicoloredRow, Nat.choose_eq_zero_of_lt (by exact_mod_cast hN), Nat.cast_zero,
      zero_mul]
  · rw [coeff_bicoloredRow, Nat.choose_self, Nat.sub_self, Nat.mul_zero, pow_zero]
    norm_num

/-- Strict log-concavity of a binomial row with the weight `q ^ (k * (n - k))`, `q ≥ 2`, strong
enough for Kurtz's criterion. -/
theorem four_mul_coeff_lt_sq {q : ℝ} (hq : 2 ≤ q) (a b : ℕ) :
    4 * (((a + b + 2).choose a : ℝ) * q ^ (a * (a + b + 2 - a))) *
        (((a + b + 2).choose (a + 2) : ℝ) * q ^ ((a + 2) * (a + b + 2 - (a + 2)))) <
      (((a + b + 2).choose (a + 1) : ℝ) * q ^ ((a + 1) * (a + b + 2 - (a + 1)))) ^ 2 := by
  set n := a + b + 2 with hn
  have e0 : n - a = b + 2 := by lia
  have e1 : n - (a + 1) = b + 1 := by lia
  have e2 : n - (a + 2) = b := by lia
  rw [e0, e1, e2]
  -- ratios of consecutive binomial coefficients
  have h1 : ((n.choose (a + 1) : ℕ) : ℝ) * (a + 1) = (n.choose a : ℝ) * (b + 2) := by
    have := Nat.choose_succ_right_eq n a
    rw [e0] at this
    exact_mod_cast this
  have h2 : ((n.choose (a + 2) : ℕ) : ℝ) * (a + 2) = (n.choose (a + 1) : ℝ) * (b + 1) := by
    have := Nat.choose_succ_right_eq n (a + 1)
    rw [e1] at this
    exact_mod_cast this
  have hc1 : (0 : ℝ) < n.choose (a + 1) := by exact_mod_cast Nat.choose_pos (by lia)
  have hc0 : (0 : ℝ) ≤ n.choose a := by positivity
  have hc2 : (0 : ℝ) ≤ n.choose (a + 2) := by positivity
  -- the binomial part: `c0 * c2 < c1 ^ 2`
  have hbin : (n.choose a : ℝ) * n.choose (a + 2) < (n.choose (a + 1) : ℝ) ^ 2 := by
    have ha : (0 : ℝ) ≤ a := by positivity
    have hb : (0 : ℝ) ≤ b := by positivity
    have key : (n.choose a : ℝ) * n.choose (a + 2) * ((b + 2) * (a + 2)) =
        (n.choose (a + 1) : ℝ) ^ 2 * ((a + 1) * (b + 1)) := by
      linear_combination (-((n.choose (a + 2) : ℝ) * (a + 2))) * h1 +
        ((n.choose (a + 1) : ℝ) * (a + 1)) * h2
    nlinarith [mul_pos hc1 hc1]
  -- the powers of `q`
  have hq0 : 0 < q := by linarith
  set u := q ^ (a * (b + 2)) with hu
  set v := q ^ ((a + 2) * b) with hv
  have hpow : (q ^ ((a + 1) * (b + 1))) ^ 2 = u * v * q ^ 2 := by
    rw [hu, hv, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have huv : 0 < u * v := by positivity
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  rw [mul_pow, hpow]
  have : 4 * ((n.choose a : ℝ) * n.choose (a + 2)) ≤
      q ^ 2 * ((n.choose a : ℝ) * n.choose (a + 2)) :=
    mul_le_mul_of_nonneg_right hq2 (mul_nonneg hc0 hc2)
  have h' : q ^ 2 * ((n.choose a : ℝ) * n.choose (a + 2)) <
      q ^ 2 * (n.choose (a + 1) : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_left hbin (by positivity)
  nlinarith [mul_lt_mul_of_pos_right (this.trans_lt h') huv]

/-- For real `q ≥ 2` every row `∑ binomial(n, k) * q ^ (k * (n - k)) * X ^ k` is real-rooted. -/
theorem bicoloredRow_splits {q : ℝ} (hq : 2 ≤ q) (n : ℕ) : (bicoloredRow q n).Splits := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine Polynomial.Splits.of_natDegree_le_one ?_
    rw [natDegree_bicoloredRow]
    lia
  · refine Kurtz.coefficient_criterion ?_ ?_ ?_
    · rw [natDegree_bicoloredRow]
      exact hn
    · intro i hi
      rw [natDegree_bicoloredRow] at hi
      rw [coeff_bicoloredRow]
      have : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
      positivity
    · intro i hi0 hin
      rw [natDegree_bicoloredRow] at hin
      obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by lia⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 2 := ⟨n - a - 2, by lia⟩
      simp only [coeff_bicoloredRow, Nat.add_sub_cancel]
      exact four_mul_coeff_lt_sq hq a b

/-- OEIS A111636: the row polynomials have only real zeros. -/
theorem rowPolynomial_splits (n : ℕ) : (rowPolynomial n).Splits :=
  bicoloredRow_splits le_rfl n

example : rowPolynomial 3 = 1 + 12 * X + 12 * X ^ 2 + X ^ 3 := by
  simp [rowPolynomial, bicoloredRow, Finset.sum_range_succ, C_ofNat]
  norm_num

end RealRooted.A111636
