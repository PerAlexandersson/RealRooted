module

public import RealRooted.MultiplierSequence.Infinite
public import RealRooted.Mathlib.RingTheory.Polynomial.Laguerre.Basic
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.Laguerre.Roots
import RealRooted.BorceaBranden.Applications.CoordinatePFMultiplier

/-!
# Finite hypergeometric multipliers

The falling-factorial Jensen polynomial is a reciprocal generalized Laguerre polynomial.
Combining it with the reciprocal rising-factorial multiplier proves Lemma `stab:hypergeometric`
of U. Shankar, *Multivariate stability of powered triangular recurrences and parametrised Eulerian
polynomials*, arXiv:2609.15651. This proof uses existing Laguerre zero theorems instead of the
paper's Jacobi representation and limiting argument.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The falling-factorial Jensen polynomial is a padded reciprocal Laguerre polynomial. -/
theorem jensenPolynomial_descPochhammer (d : ℕ) (C : ℝ) :
    jensenPolynomial d (fun j => (descPochhammer ℝ j).eval C) =
      reciprocalShift d (generalizedLaguerre d (C - d)) := by
  ext j
  rw [coeff_jensenPolynomial, coeff_reciprocalShift]
  by_cases hj : j ≤ d
  · rw [Polynomial.revAt_le hj, coeff_generalizedLaguerre]
    simp only [hj, Nat.sub_le, ite_true, Nat.sub_sub_self hj, Nat.choose_symm hj]
    rw [descPochhammer_eval_eq_ascPochhammer]
    congr 3
    rw [Nat.cast_sub hj]
    ring
  · rw [Polynomial.revAt_eq_self_of_lt (by lia), coeff_generalizedLaguerre]
    simp only [hj, ite_false]

/-- Falling factorials form a finite PF multiplier through every degree below `C + 1`. -/
theorem isPFPolynomial_jensenPolynomial_descPochhammer {d : ℕ} {C : ℝ}
    (hC : (d : ℝ) - 1 < C) :
    IsPFPolynomial (jensenPolynomial d (fun j => (descPochhammer ℝ j).eval C)) := by
  rw [jensenPolynomial_descPochhammer]
  exact (IsPFPolynomial.of_realRooted_nonneg
    (generalizedLaguerre_hasNonnegCoeffs d (by linarith))
    (generalizedLaguerre_splits d (by linarith))).reciprocalShift
      (natDegree_generalizedLaguerre_le d (C - d))

/-- The finite hypergeometric multiplier from Shankar's stability theorem, before scaling. -/
theorem isPFPolynomial_jensenPolynomial_desc_div_ascPochhammer
    {d : ℕ} {A C : ℝ} (hA : 0 < A) (hC : (d : ℝ) - 1 < C) :
    IsPFPolynomial (jensenPolynomial d
      (fun j => (descPochhammer ℝ j).eval C / (ascPochhammer ℝ j).eval A)) := by
  have heq : jensenPolynomial d
      (fun j => (descPochhammer ℝ j).eval C / (ascPochhammer ℝ j).eval A) =
      diagonalOperator (fun j => ((ascPochhammer ℝ j).eval A)⁻¹)
        (jensenPolynomial d (fun j => (descPochhammer ℝ j).eval C)) := by
    ext j
    simp only [coeff_jensenPolynomial, coeff_diagonalOperator]
    split_ifs <;> ring
  rw [heq]
  exact (isPFMultiplierSequence_inv_ascPochhammer hA).diagonalOperator_isPF
    (isPFPolynomial_jensenPolynomial_descPochhammer hC)

/-- Positive geometric multipliers correspond to positive rescaling of the variable. -/
theorem jensenPolynomial_geometric_mul (d : ℕ) (q : ℝ) (γ : ℕ → ℝ) :
    jensenPolynomial d (fun j => q ^ j * γ j) =
      (jensenPolynomial d γ).comp (Polynomial.C q * X) := by
  ext j
  rw [coeff_jensenPolynomial, comp_C_mul_X_coeff, coeff_jensenPolynomial]
  split_ifs <;> ring

/-- A positive rescaling preserves a PF Jensen polynomial. -/
theorem IsPFPolynomial.jensenPolynomial_geometric_mul {d : ℕ} {γ : ℕ → ℝ}
    (hJ : IsPFPolynomial (jensenPolynomial d γ)) {q : ℝ} (hq : 0 ≤ q) :
    IsPFPolynomial (jensenPolynomial d (fun j => q ^ j * γ j)) := by
  rw [RealRooted.jensenPolynomial_geometric_mul]
  exact IsPFPolynomial.of_realRooted_nonneg
    (by
      intro j
      rw [comp_C_mul_X_coeff]
      exact mul_nonneg (hJ.hasNonnegCoeffs j) (pow_nonneg hq j))
    (hJ.splits.comp_of_natDegree_le_one
      ((natDegree_C_mul_le q X).trans natDegree_X_le))

/-- All three scaled hypergeometric multiplier sequences of Shankar's lemma are finite PF. -/
theorem isPFPolynomial_jensenPolynomial_hypergeometric
    {d : ℕ} {A C q : ℝ} (hA : 0 < A) (hC : (d : ℝ) - 1 < C) (hq : 0 < q) :
    IsPFPolynomial (jensenPolynomial d
      (fun j => q ^ j * ((descPochhammer ℝ j).eval C / (ascPochhammer ℝ j).eval A))) ∧
    IsPFPolynomial (jensenPolynomial d
      (fun j => q ^ j * ((ascPochhammer ℝ j).eval A)⁻¹)) ∧
    IsPFPolynomial (jensenPolynomial d
      (fun j => q ^ j * (descPochhammer ℝ j).eval C)) := by
  exact ⟨IsPFPolynomial.jensenPolynomial_geometric_mul
      (isPFPolynomial_jensenPolynomial_desc_div_ascPochhammer hA hC) hq.le,
    (isPFPolynomial_jensenPolynomial_of_PFMultiplierSequence
      (isPFMultiplierSequence_inv_ascPochhammer hA) d).jensenPolynomial_geometric_mul hq.le,
    (isPFPolynomial_jensenPolynomial_descPochhammer hC).jensenPolynomial_geometric_mul hq.le⟩

/-- Binomial coefficients form an infinite PF multiplier sequence. -/
theorem isPFMultiplierSequence_choose (m : ℕ) :
    IsPFMultiplierSequence (fun j => (m.choose j : ℝ)) := by
  have h := (BorceaBranden.isPFMultiplierSequence_descFactorial m).mul
    isPFMultiplierSequence_inv_factorial
  convert h using 1
  funext j
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end RealRooted
