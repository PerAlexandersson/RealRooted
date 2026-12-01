module

public import RealRooted.MultiplierSequence
public import RealRooted.Hadamard.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Binomial powers and modified Laguerre polynomials

We define the real-parameter families in Kabluchko–Marynych (2026),
arXiv:2611.40129, equations (1) and (8), using `Real.rpow`. We establish
coefficients, degrees, parameter continuity and the coefficient identities
used in Propositions 3.1–4.3. Natural exponents use the same definitions,
with `Real.rpow_natCast` supplying the usual integer-power formulas.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.BinomialPower

/-- The reciprocal-factorial weights at real exponents, from Kabluchko–Marynych
(2026), arXiv:2611.40129, Proposition 4.2. -/
def reciprocalFactorialPower (s : ℝ) (k : ℕ) : ℝ :=
  ((k.factorial : ℝ) ^ s)⁻¹

/-- The reflected modified Laguerre polynomial at a real exponent, as in
Kabluchko–Marynych (2026), arXiv:2611.40129, Section 4. -/
def factorialJensenPolynomial (n : ℕ) (s : ℝ) : ℝ[X] :=
  jensenPolynomial n (reciprocalFactorialPower s)

/-- The real-exponent modified Laguerre polynomial of Kabluchko–Marynych
(2026), arXiv:2611.40129, equation (8). -/
def modifiedLaguerre (n : ℕ) (s : ℝ) : ℝ[X] :=
  (factorialJensenPolynomial n s).comp (-X)

/-- The real-exponent binomial-power polynomial of Kabluchko–Marynych (2026),
arXiv:2611.40129, equation (1). -/
def binomialPowerPolynomial (n : ℕ) (γ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k ((n.choose k : ℝ) ^ γ)

/-- Reciprocal-factorial weights are strictly positive. -/
theorem reciprocalFactorialPower_pos (s : ℝ) (k : ℕ) :
    0 < reciprocalFactorialPower s k := by
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) s)

/-- Coefficients of the reflected real-exponent modified Laguerre polynomial. -/
@[simp] theorem coeff_factorialJensenPolynomial (n k : ℕ) (s : ℝ) :
    (factorialJensenPolynomial n s).coeff k =
      if k ≤ n then (n.choose k : ℝ) / (k.factorial : ℝ) ^ s else 0 := by
  simp only [factorialJensenPolynomial, coeff_jensenPolynomial, reciprocalFactorialPower,
    div_eq_mul_inv]

/-- The real-exponent reflected modified Laguerre polynomial has constant term one. -/
@[simp] theorem coeff_zero_factorialJensenPolynomial (n : ℕ) (s : ℝ) :
    (factorialJensenPolynomial n s).coeff 0 = 1 := by
  simp only [coeff_factorialJensenPolynomial, Nat.zero_le, ite_true,
    Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, Real.one_rpow, div_one]

/-- The degree of the reflected modified Laguerre polynomial is fixed in the real parameter. -/
@[simp] theorem natDegree_factorialJensenPolynomial (n : ℕ) (s : ℝ) :
    (factorialJensenPolynomial n s).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jensenPolynomial_le n _)
  change (factorialJensenPolynomial n s).coeff n ≠ 0
  rw [coeff_factorialJensenPolynomial]
  simp only [le_refl, ite_true, Nat.choose_self, Nat.cast_one]
  exact (div_pos zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)).ne'

/-- Coefficients of `Q_{n,s}` from Kabluchko–Marynych (2026),
arXiv:2611.40129, equation (8). -/
theorem coeff_modifiedLaguerre (n k : ℕ) (s : ℝ) :
    (modifiedLaguerre n s).coeff k =
      if k ≤ n then (-1 : ℝ) ^ k * (n.choose k : ℝ) / (k.factorial : ℝ) ^ s else 0 := by
  rw [modifiedLaguerre, show (-X : ℝ[X]) = C (-1) * X by simp,
    comp_C_mul_X_coeff, coeff_factorialJensenPolynomial]
  split_ifs <;> ring

/-- The real-exponent modified Laguerre polynomial has constant term one. -/
@[simp] theorem modifiedLaguerre_eval_zero (n : ℕ) (s : ℝ) :
    (modifiedLaguerre n s).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_modifiedLaguerre]
  simp only [Nat.zero_le, ite_true, pow_zero, Nat.choose_zero_right, Nat.factorial_zero,
    Nat.cast_one, Real.one_rpow, mul_one, div_one]

/-- The degree of `Q_{n,s}` is `n` for every real parameter. -/
@[simp] theorem natDegree_modifiedLaguerre (n : ℕ) (s : ℝ) :
    (modifiedLaguerre n s).natDegree = n := by
  rw [modifiedLaguerre, natDegree_comp, natDegree_neg, natDegree_X, mul_one,
    natDegree_factorialJensenPolynomial]

/-- The coefficients of `Q_{n,s}` vary continuously in `s`, as required for
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.1. -/
theorem continuous_coeff_modifiedLaguerre (n k : ℕ) :
    Continuous (fun s : ℝ => (modifiedLaguerre n s).coeff k) := by
  simp only [coeff_modifiedLaguerre]
  by_cases hk : k ≤ n
  · simp only [hk, ite_true]
    exact continuous_const.div (Real.continuous_const_rpow (by positivity))
      (fun s => (Real.rpow_pos_of_pos (by positivity) s).ne')
  · simp only [hk, ite_false]
    exact continuous_const

/-- Schur–Szegő composition adds real reciprocal-factorial exponents, as used in
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.2. -/
theorem schurSzegoComp_factorialJensenPolynomial (n : ℕ) (s t : ℝ) :
    schurSzegoComp n (factorialJensenPolynomial n s)
        (factorialJensenPolynomial n t) = factorialJensenPolynomial n (s + t) := by
  ext k
  rw [coeff_schurSzegoComp, coeff_factorialJensenPolynomial,
    coeff_factorialJensenPolynomial, coeff_factorialJensenPolynomial]
  by_cases hk : k ≤ n
  · simp only [hk, ite_true]
    rw [Real.rpow_add (by positivity)]
    have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hf (u : ℝ) : (k.factorial : ℝ) ^ u ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) u).ne'
    field_simp [hc, hf]
  · simp only [hk, ite_false]

/-- Coefficients of the real-exponent binomial-power polynomial. -/
@[simp] theorem coeff_binomialPowerPolynomial (n k : ℕ) (γ : ℝ) :
    (binomialPowerPolynomial n γ).coeff k =
      if k ≤ n then (n.choose k : ℝ) ^ γ else 0 := by
  simp only [binomialPowerPolynomial, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- The real-exponent binomial-power polynomial has constant coefficient one. -/
@[simp] theorem coeff_zero_binomialPowerPolynomial (n : ℕ) (γ : ℝ) :
    (binomialPowerPolynomial n γ).coeff 0 = 1 := by
  simp only [coeff_binomialPowerPolynomial, Nat.zero_le, ite_true,
    Nat.choose_zero_right, Nat.cast_one, Real.one_rpow]

/-- The degree of the binomial-power polynomial is `n` for every real exponent. -/
@[simp] theorem natDegree_binomialPowerPolynomial (n : ℕ) (γ : ℝ) :
    (binomialPowerPolynomial n γ).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [coeff_binomialPowerPolynomial, not_le.mpr hk, ite_false]
  · simp only [coeff_binomialPowerPolynomial, le_refl, ite_true, Nat.choose_self,
      Nat.cast_one, Real.one_rpow, ne_eq, one_ne_zero, not_false_eq_true]

/-- The coefficient recurrence in the proof of Kabluchko–Marynych (2026),
arXiv:2611.40129, Proposition 3.1. -/
theorem coeff_modifiedLaguerre_succ (n k : ℕ) (s : ℝ) :
    (k + 1 : ℝ) ^ s * (k + 1 : ℝ) * (modifiedLaguerre n s).coeff (k + 1) =
      ((k : ℝ) - n) * (modifiedLaguerre n s).coeff k := by
  rw [coeff_modifiedLaguerre, coeff_modifiedLaguerre]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_left (by lia : k + 1 ≤ n), ite_eq_left hk.le]
    have hc : (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
        (n.choose k : ℝ) * ((n : ℝ) - k) := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le] using h
    have hp : (0 : ℝ) < k + 1 := by positivity
    have hf : (0 : ℝ) < k.factorial := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.mul_rpow hp.le hf.le, pow_succ]
    calc
      _ = -((-1 : ℝ) ^ k) * ((n.choose (k + 1) : ℝ) * (k + 1 : ℝ)) /
          (k.factorial : ℝ) ^ s := by
        field_simp [(Real.rpow_pos_of_pos hp s).ne', (Real.rpow_pos_of_pos hf s).ne']
      _ = _ := by rw [hc]; ring
  · rw [ite_eq_right (by lia : ¬ k + 1 ≤ k), ite_eq_left le_rfl]
    simp only [sub_self, mul_zero, zero_mul]
  · rw [ite_eq_right (by lia : ¬ k + 1 ≤ n), ite_eq_right (not_le.mpr hk),
      mul_zero, mul_zero]

/-- The reflected real-parameter Laguerre polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_factorialJensenPolynomial (n : ℕ) (s : ℝ) :
    HasNonnegCoeffs (factorialJensenPolynomial n s) := by
  intro k
  rw [coeff_factorialJensenPolynomial]
  split_ifs <;> positivity

/-- Every real zero of a reflected real-parameter Laguerre polynomial is negative. -/
theorem roots_factorialJensenPolynomial_neg (n : ℕ) (s : ℝ) :
    ∀ r ∈ (factorialJensenPolynomial n s).roots, r < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (hasNonnegCoeffs_factorialJensenPolynomial n s)
    (by rw [coeff_zero_factorialJensenPolynomial]; exact one_ne_zero)

/-- Every real zero of the real-parameter modified Laguerre polynomial is positive. -/
theorem roots_modifiedLaguerre_pos (n : ℕ) (s : ℝ) :
    ∀ r ∈ (modifiedLaguerre n s).roots, 0 < r := by
  rw [modifiedLaguerre, roots_comp_neg_X]
  intro r hr
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hr
  exact neg_pos.mpr (roots_factorialJensenPolynomial_neg n s t ht)

/-- The reflected modified Laguerre polynomial has positive leading coefficient. -/
theorem hasPosLeadingCoeff_factorialJensenPolynomial (n : ℕ) (s : ℝ) :
    HasPosLeadingCoeff (factorialJensenPolynomial n s) := by
  change 0 < (factorialJensenPolynomial n s).leadingCoeff
  rw [← coeff_natDegree, natDegree_factorialJensenPolynomial, coeff_factorialJensenPolynomial]
  simp only [le_refl, ite_true, Nat.choose_self, Nat.cast_one]
  exact div_pos zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)

end RealRooted.BinomialPower
