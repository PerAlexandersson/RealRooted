module

public import RealRooted.Hermite.PoulainInterlacing
public import RealRooted.PFPolynomial
public import RealRooted.FiniteFreeAdditive
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.OperatorMatrix.Directed

/-!
# Finite-degree tests for constant-coefficient differential operators

This file proves the scalar degree-capped test for constant-coefficient
differential operators and the first ordered-pair recurrence consequence.
-/

@[expose] public section

open Polynomial BigOperators

noncomputable section

namespace RealRooted

open HermitePoulain

/-- The degree-`N` monomial test for the constant-coefficient symbol `h`. -/
def finiteDifferentialTest (N : ℕ) (h : ℝ[X]) : ℝ[X] :=
  applyAsDifferentialOperator h (X ^ N)

/-- A constant-coefficient differential symbol preserves the polynomial PF
cone through degree `N`. -/
def PreservesPFUpTo (N : ℕ) (h : ℝ[X]) : Prop :=
  ∀ {p : ℝ[X]}, IsPFPolynomial p → p.natDegree ≤ N →
    IsPFPolynomial (applyAsDifferentialOperator h p)

/-- Two constant-coefficient differential symbols give ordered PF images
through degree `N`. -/
def PreservesOrderedPFUpTo (N : ℕ) (h k : ℝ[X]) : Prop :=
  ∀ {p : ℝ[X]}, IsPFPolynomial p → p.natDegree ≤ N →
    IsPFPolynomial (applyAsDifferentialOperator h p) ∧
      IsPFPolynomial (applyAsDifferentialOperator k p) ∧
        Interl (applyAsDifferentialOperator h p)
          (applyAsDifferentialOperator k p)

/-- The coefficients of the degree-`N` test are the symbol coefficients multiplied by falling
factorials. -/
theorem coeff_finiteDifferentialTest_of_le
    (N : ℕ) (h : ℝ[X]) {j : ℕ} (hj : j ≤ N) :
    (finiteDifferentialTest N h).coeff (N - j) =
      (N.descFactorial j : ℝ) * h.coeff j := by
  rw [finiteDifferentialTest, applyAsDifferentialOperator_eq_sum_range_right,
    Polynomial.natDegree_X_pow, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
      Nat.sub_add_cancel hj]
    simp only [nsmul_eq_mul, Polynomial.coeff_X_pow_self, mul_one]
    ring
  · intro k _ hkj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative]
    simp [coeff_X_pow, show N - j + k ≠ N by lia]

/-- The degree-`N` monomial test has degree at most `N`. -/
theorem natDegree_finiteDifferentialTest_le (N : ℕ) (h : ℝ[X]) :
    (finiteDifferentialTest N h).natDegree ≤ N := by
  simpa only [finiteDifferentialTest, natDegree_X_pow] using
    natDegree_applyAsDifferentialOperator_le h (X ^ N)

/-- If the degree-`N` test is PF, the symbol coefficients up to `N` are nonnegative. -/
theorem finiteDifferentialTest_coeff_nonneg
    {N : ℕ} {h : ℝ[X]} (hF : IsPFPolynomial (finiteDifferentialTest N h))
    {j : ℕ} (hj : j ≤ N) :
    0 ≤ h.coeff j := by
  have hcoeff := hF.hasNonnegCoeffs (N - j)
  rw [coeff_finiteDifferentialTest_of_le N h hj] at hcoeff
  have hfall : 0 < (N.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hj
  nlinarith

/-- If the finite differential test polynomial is PF, the operator sends nonnegative inputs to
polynomials with nonnegative coefficients. -/
theorem applyAsDifferentialOperator_hasNonnegCoeffs_of_test
    {N : ℕ} {h p : ℝ[X]}
    (hF : IsPFPolynomial (finiteDifferentialTest N h))
    (hp : HasNonnegCoeffs p) (hpdeg : p.natDegree ≤ N) :
    HasNonnegCoeffs (applyAsDifferentialOperator h p) := by
  rw [applyAsDifferentialOperator_eq_sum_range_right]
  apply hasNonnegCoeffs_finsetSum
  intro j hj
  have hjle : j ≤ N := by
    have := Finset.mem_range.mp hj
    lia
  exact (hasNonnegCoeffs_C (finiteDifferentialTest_coeff_nonneg hF hjle)).mul
    (hp.iterate_derivative j)

/-- The cap image realizes the differential action as finite-free additive
convolution in the common ambient degree. -/
theorem finiteFreeAdditiveConvolution_finiteDifferentialTest
    (N : ℕ) (h p : ℝ[X]) (hpdeg : p.natDegree ≤ N) :
    finiteFreeAdditiveConvolution N (finiteDifferentialTest N h) p =
      applyAsDifferentialOperator h p := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative N _ hpdeg,
    applyAsDifferentialOperator_eq_sum_range_right]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (N + 1)) :
      C (((N - i).factorial : ℝ) / N.factorial *
        (finiteDifferentialTest N h).coeff (N - i)) * derivative^[i] p =
      C (h.coeff i) * derivative^[i] p := by
    have hiN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_finiteDifferentialTest_of_le N h hiN]
    have hfactor : ((N - i).factorial : ℝ) * N.descFactorial i = N.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hiN
    congr 2
    have hfac : (N.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination h.coeff i * hfactor
  rw [Finset.sum_congr rfl hterm]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hpdeg))
  intro i _ hi
  rw [iterate_derivative_eq_zero (by simp only [Finset.mem_range, not_lt] at hi; lia),
    mul_zero]

/-- A constant-coefficient differential operator preserves PF polynomials
through degree `N` exactly when its image of `X ^ N` is PF. -/
theorem PreservesPFUpTo.iff_finiteDifferentialTest
    (N : ℕ) (h : ℝ[X]) :
    PreservesPFUpTo N h ↔ IsPFPolynomial (finiteDifferentialTest N h) := by
  constructor
  · intro hpres
    exact hpres (isPFPolynomial_X_pow N) (by simp)
  · intro hF p hp hpdeg
    apply IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
    · exact applyAsDifferentialOperator_hasNonnegCoeffs_of_test
        hF hp.hasNonnegCoeffs hpdeg
    · rw [← finiteFreeAdditiveConvolution_finiteDifferentialTest N h p hpdeg]
      exact Or.inr <| splits_finiteFreeAdditiveConvolution N
        hF.splits hp.splits
        (natDegree_finiteDifferentialTest_le N h) hpdeg

/-- Ordered preservation through degree `N` forces the two monomial-test
images to be PF and ordered. -/
theorem _root_.RealRooted.PreservesOrderedPFUpTo.differentialTests
    {N : ℕ} {h k : ℝ[X]} (hpres : PreservesOrderedPFUpTo N h k) :
    IsPFPolynomial (finiteDifferentialTest N h) ∧
      IsPFPolynomial (finiteDifferentialTest N k) ∧
        Interl (finiteDifferentialTest N h) (finiteDifferentialTest N k) := by
  exact hpres (isPFPolynomial_X_pow N) (by simp)

/-- An ordered PF pair remains ordered after adjoining `X` to its left
member and adding a nonnegative multiple of its right member. -/
theorem interl_X_mul_add_C_mul {f g : ℝ[X]} (hf : IsPFPolynomial f)
    (hg : IsPFPolynomial g) (hfg : Interl f g) {a : ℝ} (ha : 0 ≤ a) :
    Interl f (X * f + C a * g) := by
  have hX : Interl f (X * f) :=
    interl_mul_X_of_interl hf.interl_self hf.hasNonnegCoeffs hf.hasNonnegCoeffs
  simpa using interl_nonneg_combo_right_of_common_left_of_nonneg hX hfg
    hf.X_mul.hasNonnegCoeffs hg.hasNonnegCoeffs zero_le_one ha

/-- Adjoining `X` to the left member of an ordered PF pair and adding a
nonnegative multiple of its right member remains in the PF cone. -/
theorem isPFPolynomial_X_mul_add_C_mul {f g : ℝ[X]}
    (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g)
    {a : ℝ} (ha : 0 ≤ a) : IsPFPolynomial (X * f + C a * g) := by
  have horder := (interl_iff_interl_X_mul hf hg).mp hfg
  simpa only [add_comm] using ((IsPFPolynomial.of_C_nonneg ha).mul hg).add_of_interl
    hf.X_mul (horder.C_mul_left_of_nonneg ha)

/-- Recurrence form of the ordered-pair step for two differential symbols. -/
theorem differentialRecurrence_isPFPolynomial_and_interl {h k p : ℝ[X]}
    (hh : IsPFPolynomial (applyAsDifferentialOperator h p))
    (hk : IsPFPolynomial (applyAsDifferentialOperator k p))
    (horder : Interl (applyAsDifferentialOperator h p)
      (applyAsDifferentialOperator k p)) {a : ℝ} (ha : 0 ≤ a) :
    IsPFPolynomial
        (X * applyAsDifferentialOperator h p +
          C a * applyAsDifferentialOperator k p) ∧
      Interl (applyAsDifferentialOperator h p)
        (X * applyAsDifferentialOperator h p +
          C a * applyAsDifferentialOperator k p) := by
  exact ⟨isPFPolynomial_X_mul_add_C_mul hh hk horder ha,
    interl_X_mul_add_C_mul hh hk horder ha⟩

end RealRooted
