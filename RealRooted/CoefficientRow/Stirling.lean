module

public import RealRooted.CoefficientRow.Basic
public import RealRooted.CombinatorialExamples.Touchard
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.NarayanaTransformation.Basis
public import RealRooted.NarayanaTransformation.Basis.Stirling
public import RealRooted.NarayanaTransformation.Rising
public import RealRooted.Transforms.BrandenE.OrderedBell
public import RealRooted.Transforms.BrandenE.ProperPosition
import RealRooted.Mathlib.Algebra.Polynomial.Coeff

/-!
# Coefficient rows with Stirling numbers

* `scaledCoefficientModel p c a b = C c * (p.scaleRoots a).comp (C b * X)` has the coefficients
  `c * p.coeff k * a ^ (deg p - k) * b ^ k` and splits with `p`; with `p` a Touchard, ordered Bell
  or rising-factorial row it covers scaled Stirling coefficients;
* `coeff_orderedBellPolynomial`: the ordered Bell coefficients are `k! * S(n, k)`;
* `sum_range_monomial_basisTransform`, `sum_range_monomial_basisTransform_Icc`: a convolution of
  coefficients with the coefficients of a basis is a basis transform.

Ported from `sqrt-of-2/real-rooted-oeis-proofs`, file `ProofsOeis/Tactic/SplitsStirling.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A polynomial with an independent scalar, root scaling and dilation of the variable. -/
def scaledCoefficientModel (p : ℝ[X]) (c a b : ℝ) : ℝ[X] :=
  C c * (p.scaleRoots a).comp (C b * X)

/-- Scaling does not increase the degree. -/
theorem natDegree_scaledCoefficientModel_le (p : ℝ[X]) (c a b : ℝ) :
    (scaledCoefficientModel p c a b).natDegree ≤ p.natDegree := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  calc
    (p.scaleRoots a).natDegree * (C b * X).natDegree ≤ p.natDegree * 1 := by
      apply Nat.mul_le_mul
      · simp
      · compute_degree!
    _ = p.natDegree := Nat.mul_one _

/-- The coefficients of a scaled polynomial. -/
theorem coeff_scaledCoefficientModel (p : ℝ[X]) (c a b : ℝ) (k : ℕ) :
    (scaledCoefficientModel p c a b).coeff k =
      c * (p.coeff k * a ^ (p.natDegree - k)) * b ^ k := by
  simp only [scaledCoefficientModel, coeff_C_mul, comp_C_mul_X_coeff, coeff_scaleRoots]
  ring

/-- Scaling preserves splitting, also by zero. -/
theorem splits_scaledCoefficientModel {p : ℝ[X]} (hp : p.Splits) (c a b : ℝ) :
    (scaledCoefficientModel p c a b).Splits :=
  ((hp.scaleRoots a).comp_of_natDegree_le_one (by compute_degree!)).C_mul c

/-- The coefficients of the ordered Bell polynomials are `k! * S(n, k)`. -/
theorem coeff_orderedBellPolynomial : ∀ n k : ℕ,
    (orderedBellPolynomial (R := ℝ) n).coeff k = (k.factorial : ℝ) * Nat.stirlingSecond n k
  | 0, 0 => by simp [orderedBellPolynomial]
  | 0, k + 1 => by simp [orderedBellPolynomial, coeff_one]
  | n + 1, 0 => by simp [orderedBellPolynomial_succ]
  | n + 1, k + 1 => by
    rw [coeff_orderedBellPolynomial_succ, coeff_orderedBellPolynomial,
      coeff_orderedBellPolynomial, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
    push_cast
    ring

/-- The unit-step rising factorial `X (X + 1) ⋯ (X + n - 1)` has degree `n`. -/
theorem natDegree_risingFactorialPolynomial_one (n : ℕ) :
    (risingFactorialPolynomial 1 n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold risingFactorialPolynomial
    calc
      (∏ i ∈ Finset.range n, (X + C ((i : ℝ) * 1))).natDegree ≤
          ∑ i ∈ Finset.range n, (X + C ((i : ℝ) * 1) : ℝ[X]).natDegree := natDegree_prod_le _ _
      _ = n := by simp only [natDegree_X_add_C]; simp
  · simp [coeff_risingFactorialPolynomial_one, Nat.stirlingFirst_self]

/-- A convolution of coefficients with the coefficients of a basis of degrees at most `n` is the
basis transform of the coefficient row. -/
theorem sum_range_monomial_basisTransform (B : ℕ → ℝ[X]) (a : ℕ → ℝ) (n : ℕ)
    (hB : ∀ j ≤ n, (B j).natDegree ≤ n) :
    (∑ k ∈ Finset.range (n + 1), monomial k
      (∑ j ∈ Finset.range (n + 1), a j * (B j).coeff k)) =
      basisTransform B (∑ j ∈ Finset.range (n + 1), monomial j (a j)) := by
  rw [basisTransform_finset_sum]
  simp only [basisTransform_monomial]
  apply sum_range_monomial_eq_of_coeff
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (hB j (by simpa using Finset.mem_range.mp hj))
  · intro k _
    simp only [finsetSum_coeff, coeff_C_mul]

/-- The triangular form of `sum_range_monomial_basisTransform` for a basis with `deg B j ≤ j`. -/
theorem sum_range_monomial_basisTransform_Icc (B : ℕ → ℝ[X]) (a : ℕ → ℝ) (n : ℕ)
    (hB : ∀ j, (B j).natDegree ≤ j) :
    (∑ k ∈ Finset.range (n + 1), monomial k
      (∑ j ∈ Finset.Icc k n, a j * (B j).coeff k)) =
      basisTransform B (∑ j ∈ Finset.range (n + 1), monomial j (a j)) := by
  rw [← sum_range_monomial_basisTransform B a n (fun j hj => (hB j).trans hj)]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (monomial k)
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; lia)
  · intro j hj hjk
    have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
    have hjlt : j < k := by
      by_contra h
      exact hjk (Finset.mem_Icc.mpr ⟨by lia, hjn⟩)
    rw [coeff_eq_zero_of_natDegree_lt ((hB j).trans_lt hjlt), mul_zero]

end RealRooted
