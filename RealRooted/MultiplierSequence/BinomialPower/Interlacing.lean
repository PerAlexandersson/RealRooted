module

public import RealRooted.MultiplierSequence.BinomialPower.BinomialPower
import RealRooted.Derivative.Interlacing
import RealRooted.Hadamard.SchurSzegoStrict

/-!
# Strict interlacing of binomial-power polynomials

We prove Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 5.1,
for all real `γ ≥ 2`. The reversed Jensen family is Appell, and finite
Schur–Szegő composition preserves interlacing without common roots.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.BinomialPower

private theorem coeff_reverse_factorialJensenPolynomial (n k : ℕ) (s : ℝ) :
    (factorialJensenPolynomial n s).reverse.coeff k =
      if k ≤ n then (n.choose k : ℝ) / ((n - k).factorial : ℝ) ^ s else 0 := by
  rw [coeff_reverse, natDegree_factorialJensenPolynomial]
  by_cases hk : k ≤ n
  · rw [revAt_le hk, coeff_factorialJensenPolynomial]
    simp only [Nat.sub_le, ite_true, hk, Nat.choose_symm hk]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hk), coeff_factorialJensenPolynomial]
    simp only [hk, ite_false]

private theorem natDegree_reverse_factorialJensenPolynomial (n : ℕ) (s : ℝ) :
    (factorialJensenPolynomial n s).reverse.natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
    ((reverse_natDegree_le _).trans (natDegree_factorialJensenPolynomial n s).le)
  rw [coeff_reverse_factorialJensenPolynomial]
  simp only [le_refl, ite_true, Nat.choose_self, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, Real.one_rpow, div_one, ne_eq, one_ne_zero, not_false_eq_true]

private theorem monic_reverse_factorialJensenPolynomial (n : ℕ) (s : ℝ) :
    (factorialJensenPolynomial n s).reverse.Monic := by
  rw [Monic, ← coeff_natDegree, natDegree_reverse_factorialJensenPolynomial,
    coeff_reverse_factorialJensenPolynomial]
  simp only [le_refl, ite_true, Nat.choose_self, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, Real.one_rpow, div_one]

/-- The Appell identity (13) in Kabluchko–Marynych (2026), arXiv:2611.40129,
for the reversed real-exponent Jensen polynomials. -/
theorem derivative_reverse_factorialJensenPolynomial_succ (n : ℕ) (s : ℝ) :
    (factorialJensenPolynomial (n + 1) s).reverse.derivative =
      C (n + 1 : ℝ) * (factorialJensenPolynomial n s).reverse := by
  ext k
  rw [coeff_derivative, coeff_C_mul, coeff_reverse_factorialJensenPolynomial,
    coeff_reverse_factorialJensenPolynomial]
  by_cases hk : k ≤ n
  · rw [ite_eq_left (by lia : k + 1 ≤ n + 1), ite_eq_left hk]
    rw [show n + 1 - (k + 1) = n - k by lia]
    have hc : (n + 1 : ℝ) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← hc]
  · rw [ite_eq_right (by lia : ¬ k + 1 ≤ n + 1), ite_eq_right hk, zero_mul, mul_zero]

private theorem strictInterl_reverse_factorialJensenPolynomial_succ (n : ℕ) {s : ℝ}
    (hs : 1 ≤ s) :
    StrictInterl (factorialJensenPolynomial n s).reverse
      (factorialJensenPolynomial (n + 1) s).reverse ∧
      ∀ r, (factorialJensenPolynomial n s).reverse.IsRoot r →
        ¬ (factorialJensenPolynomial (n + 1) s).reverse.IsRoot r := by
  have hsplit := (isSimpleRealRooted_factorialJensenPolynomial (n + 1) hs).2.1.reverse
  have hdegree : (factorialJensenPolynomial (n + 1) s).reverse.natDegree ≠ 0 := by
    rw [natDegree_reverse_factorialJensenPolynomial]
    lia
  have hinter := (derivative_interlaces_of_natDegree_ne_zero hsplit hdegree).toStrictInterl
  rw [derivative_reverse_factorialJensenPolynomial_succ] at hinter
  have hscale : (n + 1 : ℝ) ≠ 0 := by positivity
  have hinter' := hinter.C_mul_left (inv_ne_zero hscale)
  simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hscale, C_1, one_mul] at hinter'
  refine ⟨hinter', fun r hr hroot => ?_⟩
  apply (hasSimpleRoots_reverse_factorialJensenPolynomial (n + 1) hs).eval_derivative_ne_zero
    hroot
  rw [derivative_reverse_factorialJensenPolynomial_succ,
    eval_mul, eval_C, hr.eq_zero, mul_zero]

/-- Consecutive binomial-power polynomials strictly interlace and have no common
root for every real `γ ≥ 2`; Kabluchko–Marynych (2026), arXiv:2611.40129,
Proposition 5.1. -/
theorem strictInterl_binomialPowerPolynomial_succ {γ : ℝ} (hγ : 2 ≤ γ) (n : ℕ) :
    StrictInterl (binomialPowerPolynomial n γ) (binomialPowerPolynomial (n + 1) γ) ∧
      ∀ r, (binomialPowerPolynomial n γ).IsRoot r →
        ¬ (binomialPowerPolynomial (n + 1) γ).IsRoot r := by
  let s := γ - 1
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hj := isSimpleRealRooted_factorialJensenPolynomial (n + 1) hs
  obtain ⟨hinter, hno⟩ := strictInterl_reverse_factorialJensenPolynomial_succ n hs
  have hcomp := strictInterl_schurSzegoComp_of_roots_neg (by lia : n + 1 ≠ 0)
    (by rw [natDegree_reverse_factorialJensenPolynomial]; lia)
    (by rw [natDegree_reverse_factorialJensenPolynomial])
    (hasPosLeadingCoeff_of_monic (monic_reverse_factorialJensenPolynomial n s))
    (hasPosLeadingCoeff_of_monic (monic_reverse_factorialJensenPolynomial (n + 1) s))
    hinter hno (natDegree_factorialJensenPolynomial (n + 1) s) hj.2.1
    (hasPosLeadingCoeff_factorialJensenPolynomial (n + 1) s)
    (roots_factorialJensenPolynomial_neg (n + 1) s)
  have hidentity (d : ℕ) (hd : d ≤ n + 1) :
      schurSzegoComp (n + 1) (factorialJensenPolynomial d s).reverse
          (factorialJensenPolynomial (n + 1) s) =
        twoSidedJensenPolynomial d (reciprocalFactorialPower s) (reciprocalFactorialPower s) := by
    rw [schurSzegoComp_comm]
    apply schurSzegoComp_jensenPolynomial_eq_diagonalOperator_of_natDegree_le
    rw [natDegree_reverse_factorialJensenPolynomial]
    exact hd
  rw [hidentity n (by lia), hidentity (n + 1) le_rfl] at hcomp
  have hγeq : γ = s + 1 := by dsimp [s]; ring
  rw [hγeq, binomialPowerPolynomial_add_one_eq, binomialPowerPolynomial_add_one_eq]
  have hfac (d : ℕ) : (d.factorial : ℝ) ^ s ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) s).ne'
  refine ⟨(hcomp.1.C_mul_left (hfac n)).C_mul_right (hfac (n + 1)), ?_⟩
  intro r hr ht
  apply hcomp.2 r
  · simpa only [IsRoot.def, eval_mul, eval_C, hfac n, mul_eq_zero, false_or] using hr
  · simpa only [IsRoot.def, eval_mul, eval_C, hfac (n + 1), mul_eq_zero, false_or] using ht

end RealRooted.BinomialPower
