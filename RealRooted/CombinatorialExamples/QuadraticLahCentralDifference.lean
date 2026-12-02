module

public import RealRooted.CombinatorialExamples.QuadraticLahConnection
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Central-difference extraction for quadratic Lah rows

The even central difference at zero extracts a single coefficient in the
quadratic Newton basis. The proof uses Mathlib's forward-difference degree
and factorial identities. This is the algebraic extractor in the unpublished
proof in RealRooted #2065, comment 7303709226, equation (5), and #2684.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.QuadraticLah

/-- The quadratic Newton basis `∏ j < n, (X² - d j²)`. -/
def quadraticBasis (d : ℝ) (n : ℕ) : ℝ[X] :=
  (newtonBasisPolynomial (fun j => -d * (j : ℝ) ^ 2) n).comp (X ^ 2)

/-- Appending the last quadratic factor gives the successor basis element. -/
theorem quadraticBasis_succ (d : ℝ) (n : ℕ) :
    quadraticBasis d (n + 1) =
      (X ^ 2 - C (d * (n : ℝ) ^ 2)) * quadraticBasis d n := by
  rw [quadraticBasis, newtonBasisPolynomial_succ, mul_comp, add_comp, X_comp, C_comp]
  simp only [quadraticBasis, neg_mul, C_neg, sub_eq_add_neg]

/-- The quadratic Newton basis is monic. -/
theorem monic_quadraticBasis (d : ℝ) (n : ℕ) : (quadraticBasis d n).Monic := by
  induction n with
  | zero => simp [quadraticBasis]
  | succ n ih =>
      rw [quadraticBasis_succ]
      exact (monic_X_pow_sub_C _ (by norm_num)).mul ih

/-- The quadratic basis element has degree `2n`. -/
theorem natDegree_quadraticBasis (d : ℝ) (n : ℕ) :
    (quadraticBasis d n).natDegree = 2 * n := by
  induction n with
  | zero => simp [quadraticBasis]
  | succ n ih =>
      rw [quadraticBasis_succ,
        natDegree_mul (monic_X_pow_sub_C _ (by norm_num)).ne_zero
          (monic_quadraticBasis d n).ne_zero, natDegree_X_pow_sub_C, ih]
      ring

/-- The quadratic basis is even on the real line. -/
theorem eval_quadraticBasis_neg (d z : ℝ) (n : ℕ) :
    (quadraticBasis d n).eval (-z) = (quadraticBasis d n).eval z := by
  induction n with
  | zero => simp [quadraticBasis]
  | succ n ih =>
      simp only [quadraticBasis_succ, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
        neg_sq, ih]

/-- Every square-grid point below the degree index is a zero of the basis element. -/
theorem eval_quadraticBasis_eq_zero (h : ℝ) (n m : ℕ) (hm : m < n) :
    (quadraticBasis (h ^ 2) n).eval (h * m) = 0 := by
  induction n with
  | zero => lia
  | succ n ih =>
      rw [quadraticBasis_succ, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
      by_cases hmn : m = n
      · subst m
        ring
      · rw [ih (by lia), mul_zero]

/-- The even central difference `δ_h^(2k) p(0)`, written as its finite sampling sum. -/
def centralDifferenceValue (h : ℝ) (k : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ j ∈ range (2 * k + 1), (-1 : ℝ) ^ (2 * k - j) * ((2 * k).choose j : ℝ) *
    p.eval (h * ((j : ℝ) - k))

/-- Rescaling the polynomial identifies the central sampling sum with a forward difference. -/
theorem centralDifferenceValue_eq_fwdDiff (h : ℝ) (k : ℕ) (p : ℝ[X]) :
    centralDifferenceValue h k p =
      ((fwdDiff (1 : ℝ))^[2 * k] (p.comp (C h * X)).eval) (-(k : ℝ)) := by
  rw [centralDifferenceValue, fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro j _
  simp only [eval_comp, eval_mul, eval_C, eval_X, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one]
  congr 2
  ring

/-- Central differences are additive in the input polynomial. -/
theorem centralDifferenceValue_add (h : ℝ) (k : ℕ) (p q : ℝ[X]) :
    centralDifferenceValue h k (p + q) =
      centralDifferenceValue h k p + centralDifferenceValue h k q := by
  simp only [centralDifferenceValue, eval_add, mul_add, sum_add_distrib]

/-- Central differences commute with multiplication by a constant. -/
theorem centralDifferenceValue_C_mul (h a : ℝ) (k : ℕ) (p : ℝ[X]) :
    centralDifferenceValue h k (C a * p) = a * centralDifferenceValue h k p := by
  simp only [centralDifferenceValue, eval_mul, eval_C, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private theorem centralDifferenceValue_quadraticBasis_of_lt (h : ℝ) (k l : ℕ)
    (hl : l < k) : centralDifferenceValue h k (quadraticBasis (h ^ 2) l) = 0 := by
  rw [centralDifferenceValue_eq_fwdDiff]
  have hdeg : ((quadraticBasis (h ^ 2) l).comp (C h * X)).natDegree < 2 * k := by
    have hb := natDegree_C_mul_X_pow_le h 1
    have hcomp := (natDegree_comp_le (p := quadraticBasis (h ^ 2) l)
      (q := C h * X)).trans (Nat.mul_le_mul_left _ (by simpa using hb))
    rw [natDegree_quadraticBasis, mul_one] at hcomp
    lia
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]

private theorem centralDifferenceValue_quadraticBasis_of_gt (h : ℝ) (k l : ℕ)
    (hl : k < l) : centralDifferenceValue h k (quadraticBasis (h ^ 2) l) = 0 := by
  apply sum_eq_zero
  intro j hj
  have hjk : j ≤ 2 * k := by have := mem_range.mp hj; lia
  have hz : (quadraticBasis (h ^ 2) l).eval (h * ((j : ℝ) - k)) = 0 := by
    by_cases hkj : k ≤ j
    · rw [← Nat.cast_sub hkj]
      exact eval_quadraticBasis_eq_zero h l (j - k) (by lia)
    · have hdiff : h * ((j : ℝ) - k) = -(h * ((k - j : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by lia)]
        ring
      rw [hdiff, eval_quadraticBasis_neg]
      exact eval_quadraticBasis_eq_zero h l (k - j) (by lia)
  rw [hz, mul_zero]

/-- The diagonal central difference of a monic quadratic basis element is a factorial. -/
theorem centralDifferenceValue_quadraticBasis_self {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    centralDifferenceValue h k (quadraticBasis (h ^ 2) k) =
      h ^ (2 * k) * ((2 * k).factorial : ℝ) := by
  have hdeg : ((quadraticBasis (h ^ 2) k).comp (C h * X)).natDegree = 2 * k := by
    rw [natDegree_comp, natDegree_quadraticBasis, natDegree_C_mul_X _ hh, mul_one]
  rw [centralDifferenceValue_eq_fwdDiff, ← hdeg,
    Polynomial.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply]
  rw [hdeg, leadingCoeff_comp (by rw [natDegree_C_mul_X _ hh]; norm_num),
    (monic_quadraticBasis (h ^ 2) k).leadingCoeff, leadingCoeff_C_mul_X,
    natDegree_quadraticBasis, one_mul]
  rfl

/-- Central differences annihilate all other quadratic basis elements and extract the diagonal. -/
theorem centralDifferenceValue_quadraticBasis {h : ℝ} (hh : h ≠ 0) (k l : ℕ) :
    centralDifferenceValue h k (quadraticBasis (h ^ 2) l) =
      if l = k then h ^ (2 * k) * ((2 * k).factorial : ℝ) else 0 := by
  rcases lt_trichotomy l k with hl | rfl | hl
  · rw [ite_eq_right (by lia), centralDifferenceValue_quadraticBasis_of_lt h k l hl]
  · rw [ite_eq_left rfl, centralDifferenceValue_quadraticBasis_self hh]
  · rw [ite_eq_right (by lia), centralDifferenceValue_quadraticBasis_of_gt h k l hl]

/-- The even central difference extracts the `k`th coefficient of an arbitrary Newton expansion. -/
theorem centralDifferenceValue_basisTransform {h : ℝ} (hh : h ≠ 0) (k : ℕ) (p : ℝ[X]) :
    centralDifferenceValue h k
      ((basisTransform (newtonBasisPolynomial (fun j => -(h ^ 2) * (j : ℝ) ^ 2)) p).comp
        (X ^ 2)) = h ^ (2 * k) * ((2 * k).factorial : ℝ) * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [basisTransform_add, add_comp, centralDifferenceValue_add, hp, hq, coeff_add]
      ring
  | monomial l a =>
      rw [basisTransform_monomial, mul_comp, C_comp, centralDifferenceValue_C_mul]
      change a * centralDifferenceValue h k (quadraticBasis (h ^ 2) l) = _
      rw [centralDifferenceValue_quadraticBasis hh]
      by_cases hl : l = k
      · subst l
        simp only [↓reduceIte, coeff_monomial_same]
        ring
      · simp [hl, coeff_monomial, Ne.symm hl]

/-- Exact central-difference coefficient identity for every quadratic Lah row. -/
theorem centralDifferenceValue_polynomial {h : ℝ} (hh : h ≠ 0) (c : ℝ) (n k : ℕ) :
    centralDifferenceValue h k
      ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) n).comp (X ^ 2)) =
      h ^ (2 * k) * ((2 * k).factorial : ℝ) * (polynomial c (h ^ 2) n).coeff k := by
  rw [← basisTransform_polynomial c (h ^ 2) n]
  exact centralDifferenceValue_basisTransform hh k _

/-- Division by the nonzero factorial factor recovers each coefficient for `d > 0`. -/
theorem coeff_polynomial_eq_centralDifference {d : ℝ} (hd : 0 < d)
    (c : ℝ) (n k : ℕ) :
    (polynomial c d n).coeff k =
      centralDifferenceValue (Real.sqrt d) k
        ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) n).comp (X ^ 2)) /
          (Real.sqrt d ^ (2 * k) * ((2 * k).factorial : ℝ)) := by
  have hh := (Real.sqrt_pos.mpr hd).ne'
  have h := centralDifferenceValue_polynomial hh c n k
  rw [Real.sq_sqrt hd.le] at h
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hh)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).mpr
  linear_combination -h

end RealRooted.QuadraticLah
