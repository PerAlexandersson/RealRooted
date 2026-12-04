module

public import RealRooted.PFPolynomial
import RealRooted.Basic.Coefficients
import RealRooted.GarloffWagner.Algebra
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.MultiplierSequence
import RealRooted.MultiplierSequence.Infinite
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.Mathlib.RingTheory.Polynomial.Pochhammer
import RealRooted.CombinatorialExamples.PathPowerIndependence
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic

/-!
# Normalized products of path-power independence polynomials

The unpublished short proof of A110319, Theorem 1 (with its referee's correction),
proves real-rootedness on every nonnegative integral diagonal of the Narayana triangle.
The normalized coefficientwise product preserves PF polynomials even for different degrees.
Taking the two factors to be path-power independence polynomials gives the diagonal rows.
At slope zero these are A001263; at slope one they are A089732.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted

/-- The coefficientwise product divided by `k + 1` preserves PF polynomials.
The two inputs may have different degrees, and zero inputs are allowed.
This is the normalized-product lemma used in the unpublished short proof of A110319. -/
theorem IsPFPolynomial.of_coeff_eq_mul_div_succ {p q f : ℝ[X]}
    (hp : IsPFPolynomial p) (hq : IsPFPolynomial q)
    (hf : ∀ k, f.coeff k = p.coeff k * q.coeff k / ((k : ℝ) + 1)) :
    IsPFPolynomial f := by
  have hγ := isPFMultiplierSequence_inv_ascPochhammer (α := 2) (by norm_num)
  have h := hγ.diagonalOperator_isPF (hp.factorialHadamardProduct hq)
  convert h using 1
  ext k
  rw [hf, coeff_diagonalOperator, coeff_factorialHadamardProduct,
    ascPochhammer_eval_two, Nat.factorial_succ]
  push_cast
  field_simp [show (k.factorial : ℝ) ≠ 0 by positivity,
    show (k : ℝ) + 1 ≠ 0 by positivity]

/-- The normalized product of the path-power polynomials with parameters `(r, m)` and
`(s, n)`. Independent parameters allow factors of different degrees. -/
def matchingProductPolynomial (r m s n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (min m n + 1),
    C (((m - r * k).choose k : ℝ) * ((n - s * k).choose k : ℝ) / (k + 1)) * X ^ k

/-- Coefficients of a normalized product of two path-power polynomials. -/
theorem coeff_matchingProductPolynomial (r m s n k : ℕ) :
    (matchingProductPolynomial r m s n).coeff k =
      ((m - r * k).choose k : ℝ) * ((n - s * k).choose k : ℝ) / (k + 1) := by
  simp only [matchingProductPolynomial, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · rcases le_total m n with h | h
    · rw [min_eq_left h] at hk
      rw [Nat.choose_eq_zero_of_lt (by lia : m - r * k < k)]
      simp
    · rw [min_eq_right h] at hk
      rw [Nat.choose_eq_zero_of_lt (by lia : n - s * k < k)]
      simp

/-- Every normalized product of path-power independence polynomials is PF. -/
theorem isPFPolynomial_matchingProductPolynomial (r m s n : ℕ) :
    IsPFPolynomial (matchingProductPolynomial r m s n) := by
  have hcoeff (a b k : ℕ) :
      (∑ j ∈ range (b + 1), C ((b - a * j).choose j : ℝ) * X ^ j).coeff k =
        ((b - a * k).choose k : ℝ) := by
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range]
    split_ifs with hk
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]
  have hpf (a b : ℕ) :
      IsPFPolynomial (∑ j ∈ range (b + 1), C ((b - a * j).choose j : ℝ) * X ^ j) := by
    apply IsPFPolynomial.of_realRooted_nonneg _ (splits_sum_choose_sub_mul a b)
    intro k
    rw [hcoeff]
    positivity
  apply (hpf r m).of_coeff_eq_mul_div_succ (hpf s n)
  intro k
  rw [coeff_matchingProductPolynomial, hcoeff, hcoeff]

/-- The integral diagonal of slope `r` of the Narayana triangle, indexed from zero. -/
def narayanaDiagonal (r n : ℕ) : ℝ[X] :=
  matchingProductPolynomial r n r (n + 1)

/-- The binomial coefficient formula for every integral Narayana diagonal. -/
theorem coeff_narayanaDiagonal (r n k : ℕ) :
    (narayanaDiagonal r n).coeff k =
      ((n - r * k).choose k : ℝ) * ((n + 1 - r * k).choose k : ℝ) / (k + 1) :=
  coeff_matchingProductPolynomial r n r (n + 1) k

/-- Every integral diagonal of the Narayana triangle is PF, including slope zero. -/
theorem isPFPolynomial_narayanaDiagonal (r n : ℕ) :
    IsPFPolynomial (narayanaDiagonal r n) :=
  isPFPolynomial_matchingProductPolynomial r n r (n + 1)

/-- The constant term on every integral Narayana diagonal is one. -/
@[simp]
theorem coeff_zero_narayanaDiagonal (r n : ℕ) : (narayanaDiagonal r n).coeff 0 = 1 := by
  simp [coeff_narayanaDiagonal]

/-- Every row on every nonnegative integral Narayana diagonal splits over the reals. -/
theorem narayanaDiagonal_splits (r n : ℕ) : (narayanaDiagonal r n).Splits :=
  (isPFPolynomial_narayanaDiagonal r n).splits

/-- All roots on an integral Narayana diagonal are strictly negative. -/
theorem roots_narayanaDiagonal_neg (r n : ℕ) {x : ℝ}
    (hx : x ∈ (narayanaDiagonal r n).roots) : x < 0 := by
  exact roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (isPFPolynomial_narayanaDiagonal r n).hasNonnegCoeffs
    (by simp) x hx

/-- The diagonal coefficient is positive exactly on the expected support. -/
theorem coeff_narayanaDiagonal_pos_iff (r n k : ℕ) :
    0 < (narayanaDiagonal r n).coeff k ↔ (r + 1) * k ≤ n := by
  rw [coeff_narayanaDiagonal]
  constructor
  · intro h
    by_contra hk
    have hlt : n - r * k < k := by
      by_cases hr : r * k ≤ n
      · have := Nat.sub_add_cancel hr
        nlinarith
      · rw [Nat.sub_eq_zero_of_le (by lia)]
        nlinarith
    have hz : (n - r * k).choose k = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [hz] at h
  · intro hk
    have hr : r * k ≤ n := by nlinarith
    have hsub := Nat.sub_add_cancel hr
    have hsub' := Nat.sub_add_cancel (hr.trans (Nat.le_succ n))
    have h1 : 0 < (n - r * k).choose k := Nat.choose_pos (by nlinarith)
    have h2 : 0 < (n + 1 - r * k).choose k := Nat.choose_pos (by nlinarith)
    positivity

/-- The exact degree on the diagonal of slope `r` is `⌊n / (r + 1)⌋`. -/
theorem natDegree_narayanaDiagonal (r n : ℕ) :
    (narayanaDiagonal r n).natDegree = n / (r + 1) := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have hnot : ¬ (r + 1) * k ≤ n := by
      intro h
      have := (Nat.le_div_iff_mul_le (by lia : 0 < r + 1)).mpr
        (by simpa only [Nat.mul_comm] using h)
      lia
    have hnonneg := (isPFPolynomial_narayanaDiagonal r n).hasNonnegCoeffs k
    have := mt (coeff_narayanaDiagonal_pos_iff r n k).mp hnot
    exact le_antisymm (le_of_not_gt this) hnonneg
  · apply le_natDegree_of_ne_zero
    apply ne_of_gt
    apply (coeff_narayanaDiagonal_pos_iff r n _).mpr
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self n (r + 1)

/-- The finite-sum formula, with the exact upper endpoint of the support. -/
theorem narayanaDiagonal_eq_sum (r n : ℕ) :
    narayanaDiagonal r n = ∑ k ∈ range (n / (r + 1) + 1),
      C (((n - r * k).choose k : ℝ) * ((n + 1 - r * k).choose k : ℝ) / (k + 1)) * X ^ k := by
  conv_lhs => rw [(narayanaDiagonal r n).as_sum_range_C_mul_X_pow]
  simp only [natDegree_narayanaDiagonal, coeff_narayanaDiagonal]

/-- The diagonal has exactly `⌊n / (r + 1)⌋` real roots, counted with multiplicity. -/
theorem card_roots_narayanaDiagonal (r n : ℕ) :
    (narayanaDiagonal r n).roots.card = n / (r + 1) := by
  rw [← (narayanaDiagonal_splits r n).natDegree_eq_card_roots, natDegree_narayanaDiagonal]

end RealRooted
