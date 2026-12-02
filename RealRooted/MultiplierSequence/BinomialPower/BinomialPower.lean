module

public import RealRooted.MultiplierSequence.BinomialPower.ModifiedLaguerre
public import RealRooted.MultiplierSequence.TwoSidedJensen
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Hadamard.SchurSzegoStrict
import RealRooted.Hadamard.SchurSzegoSigns

/-!
# Zeros of binomial-power polynomials

We prove Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 4.3.
The coefficient identity (12) expresses `P_{n,s+1}` as the reciprocal-factorial
transform of a reversed Jensen polynomial. Reversal and Schur–Szegő composition
preserve splitting and simplicity.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.BinomialPower

/-- Equation (12) in Kabluchko–Marynych (2026), arXiv:2611.40129,
for arbitrary real exponents. -/
theorem binomialPowerPolynomial_add_one_eq (n : ℕ) (s : ℝ) :
    binomialPowerPolynomial n (s + 1) =
      C ((n.factorial : ℝ) ^ s) *
        twoSidedJensenPolynomial n (reciprocalFactorialPower s) (reciprocalFactorialPower s) := by
  ext k
  rw [coeff_binomialPowerPolynomial, coeff_C_mul,
    coeff_twoSidedJensenPolynomial (reciprocalFactorialPower_pos s)]
  by_cases hk : k ≤ n
  · simp only [hk, ite_true, reciprocalFactorialPower]
    have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hcpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    rw [Real.rpow_add_one hcpos.ne', ← hc,
      Real.mul_rpow (mul_nonneg hcpos.le (by positivity)) (by positivity),
      Real.mul_rpow hcpos.le (by positivity)]
    field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < k.factorial) s).ne',
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n - k).factorial) s).ne']
  · simp only [hk, ite_false, mul_zero]

/-- The reversal of a reflected real-exponent modified Laguerre polynomial has
simple roots for `s ≥ 1`. -/
theorem hasSimpleRoots_reverse_factorialJensenPolynomial (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    HasSimpleRoots (factorialJensenPolynomial n s).reverse := by
  have hj := isSimpleRealRooted_factorialJensenPolynomial n hs
  apply HasSimpleRoots.of_roots_nodup (reverse_eq_zero.not.mpr hj.1)
  rw [roots_reverse_eq_map_inv hj.2.1
    (by rw [coeff_zero_factorialJensenPolynomial]; exact one_ne_zero)]
  exact hj.2.2.roots_nodup.map inv_injective

/-- `P_{n,γ}` has exactly `n` simple negative zeros for every real `γ ≥ 2`;
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 4.3. -/
theorem binomialPowerPolynomial_roots (n : ℕ) {γ : ℝ} (hγ : 2 ≤ γ) :
    (binomialPowerPolynomial n γ).natDegree = n ∧
      IsSimpleRealRooted (binomialPowerPolynomial n γ) ∧
      (binomialPowerPolynomial n γ).roots.card = n ∧
      ∀ r ∈ (binomialPowerPolynomial n γ).roots, r < 0 := by
  let s := γ - 1
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hj := isSimpleRealRooted_factorialJensenPolynomial n hs
  have hrevdeg : (factorialJensenPolynomial n s).reverse.natDegree ≤ n :=
    (reverse_natDegree_le _).trans (natDegree_factorialJensenPolynomial n s).le
  have hcomp : schurSzegoComp n (factorialJensenPolynomial n s).reverse
      (factorialJensenPolynomial n s) =
      twoSidedJensenPolynomial n (reciprocalFactorialPower s) (reciprocalFactorialPower s) := by
    rw [schurSzegoComp_comm]
    exact schurSzegoComp_jensenPolynomial_eq_diagonalOperator_of_natDegree_le hrevdeg
  have hsplit := splits_schurSzegoComp_of_roots_neg hrevdeg hj.2.1.reverse
    (natDegree_factorialJensenPolynomial n s).le hj.2.1
    (roots_factorialJensenPolynomial_neg n s)
  have hsimple := hasSimpleRoots_schurSzegoComp_of_roots_neg hrevdeg hj.2.1.reverse
    (hasSimpleRoots_reverse_factorialJensenPolynomial n hs)
    (natDegree_factorialJensenPolynomial n s) hj.2.1
    (hasPosLeadingCoeff_factorialJensenPolynomial n s)
    (roots_factorialJensenPolynomial_neg n s)
  rw [hcomp] at hsplit hsimple
  have hid : binomialPowerPolynomial n γ =
      C ((n.factorial : ℝ) ^ s) *
        twoSidedJensenPolynomial n (reciprocalFactorialPower s) (reciprocalFactorialPower s) := by
    have heq : γ = s + 1 := by dsimp [s]; ring
    rw [heq, binomialPowerPolynomial_add_one_eq]
  have hsimpleP : HasSimpleRoots (binomialPowerPolynomial n γ) := by
    rw [hid]
    exact hsimple.C_mul (Real.rpow_pos_of_pos (by positivity) s).ne'
  have hsplitP : (binomialPowerPolynomial n γ).Splits := by
    rw [hid]
    exact hsplit.C_mul _
  have hnn : HasNonnegCoeffs (binomialPowerPolynomial n γ) := by
    intro k
    rw [coeff_binomialPowerPolynomial]
    split_ifs <;> positivity
  exact ⟨natDegree_binomialPowerPolynomial n γ, ⟨hsimpleP.ne_zero, hsplitP, hsimpleP⟩,
    hsplitP.natDegree_eq_card_roots.symm.trans (natDegree_binomialPowerPolynomial n γ),
    roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hnn
      (by rw [coeff_zero_binomialPowerPolynomial]; exact one_ne_zero)⟩

end RealRooted.BinomialPower
