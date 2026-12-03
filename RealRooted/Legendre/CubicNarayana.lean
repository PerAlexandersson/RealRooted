/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.CubicBinomial
public import RealRooted.NarayanaTransformation.Coefficients
import RealRooted.SimpleRoots
import RealRooted.NarayanaTransformation.SimpleRoots
import RealRooted.NarayanaTransformation.Endpoints
import RealRooted.NarayanaTransformation.Recurrences.Identities
import Mathlib.Tactic

/-!
# The Narayana model of a binomial section

Each section in the unpublished manuscript `short-proofs/A176331/REPORT.md`
is a monomial times a generalized Narayana polynomial. In particular the
zero-tail specialization is the squared Pascal triangle, OEIS A008459.
These are algebraic identifications, independent of the analytic perturbation
estimate needed for the general signed sum.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.LegendrePerturbation

private theorem choose_product_div (d j k : ℕ) :
    (Nat.choose (d + j) (j + k) : ℝ) * Nat.choose (d + j) k =
      (Nat.choose (d + j) j : ℝ) * narayanaTransformCoeff j d k := by
  have h := Nat.choose_mul (n := d + j) (by lia : j ≤ j + k)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left,
    Nat.choose_symm_of_eq_add (show j + k = j + k from rfl)] at h
  have hden : (Nat.choose (j + k) k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by lia : k ≤ j + k)
  have hreal : (Nat.choose (d + j) (j + k) : ℝ) * Nat.choose (j + k) k =
      (Nat.choose (d + j) j : ℝ) * Nat.choose d k := by exact_mod_cast h
  rw [narayanaTransformCoeff, ← mul_div_assoc]
  apply (eq_div_iff hden).2
  linear_combination (Nat.choose (d + j) k : ℝ) * hreal

/-- The `j`th binomial section is a monomial times a generalized Narayana
polynomial of degree `d = n - 2j`. -/
theorem binomialSection_eq_narayanaPolynomial (d j : ℕ) :
    binomialSection (d + 2 * j) j =
      C (Nat.choose (d + j) j : ℝ) * (X ^ j * narayanaPolynomial j d) := by
  ext k
  rw [coeff_C_mul, coeff_X_pow_mul']
  by_cases hk : j ≤ k
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hr : r ≤ d
    · rw [coeff_binomialSection _ _ _ (by lia), coeff_narayanaPolynomial_of_le hr,
        show d + 2 * j - j = d + j by lia,
        show d + 2 * j - (j + r) = d + j - r by lia,
        Nat.choose_symm (by lia : r ≤ d + j)]
      exact choose_product_div d j r
    · rw [coeff_narayanaPolynomial_of_lt (by lia : d < r), mul_zero]
      by_cases hjr : j + r ≤ d + 2 * j
      · rw [coeff_binomialSection _ _ _ hjr,
          show d + 2 * j - j = d + j by lia,
          Nat.choose_eq_zero_of_lt (by lia : d + j < j + r)]
        simp
      · exact coeff_binomialSection_eq_zero _ _ _ (by lia)
  · rw [ite_eq_right hk, mul_zero, coeff_binomialSection _ _ _ (by lia),
      Nat.choose_eq_zero_of_lt (by lia : d + 2 * j - j < d + 2 * j - k)]
    simp

/-- The zeroth binomial section is the squared-binomial Narayana polynomial. -/
theorem binomialSection_zero_eq_narayanaPolynomial (n : ℕ) :
    binomialSection n 0 = narayanaPolynomial 0 n := by
  simpa only [mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, map_one,
    pow_zero, one_mul] using binomialSection_eq_narayanaPolynomial n 0

/-- Vanishing of all nonzero-index weights selects the zeroth section. -/
theorem polynomial_eq_binomialSection_zero {a : ℕ → ℝ} (n : ℕ)
    (ha : a 0 = 1) (htail : ∀ j, j ≠ 0 → a j = 0) :
    polynomial n a = binomialSection n 0 := by
  rw [polynomial, sum_eq_single 0]
  · simp [ha]
  · intro j _ hj
    simp [htail j hj]
  · simp

/-- Squared Pascal rows have the expected degree, split over the reals, and
have `n` distinct strictly negative roots. -/
theorem binomialSection_zero_roots (n : ℕ) :
    (binomialSection n 0).natDegree = n ∧
      (binomialSection n 0).Splits ∧ (binomialSection n 0).roots.Nodup ∧
      (binomialSection n 0).roots.card = n ∧
      ∀ r, (binomialSection n 0).IsRoot r → r < 0 := by
  rw [binomialSection_zero_eq_narayanaPolynomial]
  have hs := splits_narayanaPolynomial 0 n
  have hn := natDegree_narayanaPolynomial 0 n
  refine ⟨hn, hs, (narayanaPolynomial_hasSimpleRoots 0 n).roots_nodup,
    by rw [← hs.natDegree_eq_card_roots, hn], ?_⟩
  intro r hr
  have hle := narayanaPolynomial_root_nonpos hr
  have hne : r ≠ 0 := by
    rintro rfl
    have := narayanaPolynomial_eval_pos_of_nonneg (by rfl : (0 : ℝ) ≤ 0) 0 n
    exact this.ne' hr
  exact lt_of_le_of_ne hle hne

end RealRooted.LegendrePerturbation
