/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Binomial sections for Legendre perturbations

We define the binomial sections and their independently weighted alternating
sums from Theorem 1 of the unpublished manuscript `short-proofs/A176331/REPORT.md`,
using the normalizations confirmed in `REFEREE_REPORT.md`.
The vanishing and reindexing results here hold for arbitrary real weights.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.LegendrePerturbation

/-- The binomial section `Bⱼ = ∑ₖ choose(n-j,k) choose(n-j,n-k) Xᵏ`. -/
def binomialSection (n j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1),
    monomial k ((Nat.choose (n - j) k : ℝ) * Nat.choose (n - j) (n - k))

/-- The alternating row with independent real weights on its binomial sections. -/
def polynomial (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n / 2 + 1), C ((-1 : ℝ) ^ j * a j) * binomialSection n j

/-- Coefficients of a binomial section in its degree box. -/
theorem coeff_binomialSection (n j k : ℕ) (hk : k ≤ n) :
    (binomialSection n j).coeff k =
      (Nat.choose (n - j) k : ℝ) * Nat.choose (n - j) (n - k) := by
  simp [binomialSection, coeff_monomial, Finsupp.single_apply, hk]

/-- A binomial section has no coefficients beyond the row degree. -/
theorem coeff_binomialSection_eq_zero (n j k : ℕ) (hk : n < k) :
    (binomialSection n j).coeff k = 0 := by
  simp [binomialSection, coeff_monomial, Finsupp.single_apply, hk.not_ge]

/-- The binomial sections have degree at most the row index. -/
theorem natDegree_binomialSection_le (n j : ℕ) :
    (binomialSection n j).natDegree ≤ n := by
  exact natDegree_le_iff_coeff_eq_zero.mpr
    (fun k hk => coeff_binomialSection_eq_zero n j k hk)

/-- A section beyond half the row index vanishes, provided its index is at
most the row index. This condition makes natural subtraction unambiguous. -/
theorem binomialSection_eq_zero {n j : ℕ} (hj : j ≤ n) (hnj : n < 2 * j) :
    binomialSection n j = 0 := by
  ext k
  by_cases hk : k ≤ n
  · rw [coeff_binomialSection n j k hk, coeff_zero]
    by_cases hkj : k ≤ n - j
    · rw [Nat.choose_eq_zero_of_lt (by lia : n - j < n - k)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by lia : n - j < k)]
      simp
  · exact coeff_binomialSection_eq_zero n j k (by lia)

/-- All weighted rows have degree at most their row index. -/
theorem natDegree_polynomial_le (n : ℕ) (a : ℕ → ℝ) :
    (polynomial n a).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (natDegree_binomialSection_le n j)

/-- Only the zeroth section contributes to the constant coefficient. -/
theorem coeff_polynomial_zero (n : ℕ) (a : ℕ → ℝ) :
    (polynomial n a).coeff 0 = a 0 := by
  rw [polynomial, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_binomialSection n _ 0 (Nat.zero_le n), Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [Nat.choose_eq_zero_of_lt (by
      have := mem_range.mp hj
      have : n / 2 ≤ n := Nat.div_le_self n 2
      lia : n - j < n)]
    simp
  · simp

/-- Only the zeroth section contributes to the leading coefficient in degree `n`. -/
theorem coeff_polynomial_self (n : ℕ) (a : ℕ → ℝ) :
    (polynomial n a).coeff n = a 0 := by
  rw [polynomial, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_binomialSection n _ n le_rfl, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [Nat.choose_eq_zero_of_lt (by
      have := mem_range.mp hj
      have : n / 2 ≤ n := Nat.div_le_self n 2
      lia : n - j < n)]
    simp
  · simp

/-- A nonzero zeroth weight gives the exact degree of every row. -/
theorem natDegree_polynomial {a : ℕ → ℝ} (n : ℕ) (ha : a 0 ≠ 0) :
    (polynomial n a).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_polynomial_le n a)
  rwa [coeff_polynomial_self]

/-- A nonzero zeroth weight gives a nonzero row. -/
theorem polynomial_ne_zero {a : ℕ → ℝ} (n : ℕ) (ha : a 0 ≠ 0) :
    polynomial n a ≠ 0 := by
  intro h
  have := coeff_polynomial_zero n a
  simp_all

/-- The leading coefficient of a weighted row is its zeroth weight. -/
theorem leadingCoeff_polynomial {a : ℕ → ℝ} (n : ℕ) (ha : a 0 ≠ 0) :
    (polynomial n a).leadingCoeff = a 0 := by
  rw [leadingCoeff, natDegree_polynomial n ha, coeff_polynomial_self]

/-- Every row with zeroth weight one is monic. -/
theorem monic_polynomial {a : ℕ → ℝ} (n : ℕ) (ha : a 0 = 1) :
    (polynomial n a).Monic := by
  rw [Monic, leadingCoeff_polynomial n (by rw [ha]; norm_num), ha]

/-- Extending the section sum to `n` introduces only zero terms. -/
theorem polynomial_eq_sum_range (n : ℕ) (a : ℕ → ℝ) :
    polynomial n a =
      ∑ j ∈ range (n + 1), C ((-1 : ℝ) ^ j * a j) * binomialSection n j := by
  apply sum_subset (range_mono (by have := Nat.div_le_self n 2; lia))
  intro j hj hj'
  rw [binomialSection_eq_zero (by have := mem_range.mp hj; lia) (by
    have := mem_range.mp hj
    have : ¬ j < n / 2 + 1 := by simpa only [mem_range] using hj'
    have := Nat.mod_lt n (by decide : 0 < 2)
    have := Nat.mod_add_div n 2
    lia), mul_zero]

/-- Coefficients in a row are alternating sums of binomial products. -/
theorem coeff_polynomial (n k : ℕ) (a : ℕ → ℝ) (hk : k ≤ n) :
    (polynomial n a).coeff k =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * a j *
        ((Nat.choose (n - j) k : ℝ) * Nat.choose (n - j) (n - k)) := by
  rw [polynomial_eq_sum_range, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_binomialSection n _ k hk]

end RealRooted.LegendrePerturbation
