module

public import RealRooted.ExponentialRows.SubstitutionKernel
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionMixed
public import RealRooted.ExponentialRows.SubproductEuler
public import RealRooted.CubicDiscriminant
import RealRooted.ExponentialRows.SubstitutionPolynomial
import RealRooted.EulerOperator
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Polynomial examples of the mixed PF criterion

We recover constant translates and Euler symbols, divide the positive-degree
coefficients of an arbitrary PF polynomial by `k + γ`, and treat the quartic
`10 X + 10 X² + 5 X³ + X⁴` and the binomial quotient family.

Source: RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
The Euler-symbol case credits silverdolphin863's argument linked in that issue.
-/

@[expose] public section

open Polynomial

namespace RealRooted.ExponentialRows

/-- The constant-translate criterion is the `β = 0, α = 1` specialization. -/
theorem isPFPolynomial_exponentialSubstitution_translate {Φ : ℝ[X]} {K : ℝ}
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K) (hP : IsPFPolynomial (C K + Φ))
    (hne : C K + Φ ≠ 0) {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (Φ : PowerSeries ℝ) p) := by
  apply isPFPolynomial_exponentialSubstitution_mixed hΦ0 hK (α := 1) (β := 0)
    zero_le_one le_rfl (by norm_num) _ _ hp
  · simpa only [map_one, one_mul, map_zero, zero_mul, add_zero] using hP
  · simpa only [map_one, one_mul, map_zero, zero_mul, add_zero] using hne

/-- The Euler-symbol criterion is the `α = 0, β = 1` specialization,
including symbols with a zero root and outer series with vanishing linear term. -/
theorem isPFPolynomial_exponentialSubstitution_euler {Φ : ℝ[X]} {K : ℝ}
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K)
    (hP : IsPFPolynomial (C K + X * Φ.derivative))
    (hne : C K + X * Φ.derivative ≠ 0) {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (Φ : PowerSeries ℝ) p) := by
  apply isPFPolynomial_exponentialSubstitution_mixed hΦ0 hK (α := 0) (β := 1)
    le_rfl zero_le_one (by norm_num) _ _ hp
  · simpa only [map_zero, zero_mul, add_zero, map_one, one_mul] using hP
  · simpa only [map_zero, zero_mul, add_zero, map_one, one_mul] using hne

/-- Divide the positive-degree coefficients of `P` by `k + γ`, discarding its constant. -/
noncomputable def eulerPrimitive (γ : ℝ) (P : ℝ[X]) : ℝ[X] :=
  inverseEuler γ 1 (P - C (P.coeff 0))

/-- Euler primitives have zero constant coefficient, also when `γ = 0`. -/
theorem coeff_zero_eulerPrimitive (γ : ℝ) (P : ℝ[X]) :
    (eulerPrimitive γ P).coeff 0 = 0 := by
  simp only [eulerPrimitive, coeff_inverseEuler, coeff_sub, coeff_C_zero, sub_self, zero_div]

/-- The positive-degree coefficients of the Euler primitive have the stated denominator. -/
theorem coeff_eulerPrimitive_succ (γ : ℝ) (P : ℝ[X]) (k : ℕ) :
    (eulerPrimitive γ P).coeff (k + 1) = P.coeff (k + 1) / (k + 1 + γ) := by
  simp only [eulerPrimitive, coeff_inverseEuler, coeff_sub, coeff_C_succ, sub_zero, one_mul]
  congr 1
  push_cast
  ring

/-- Every polynomial is the mixed symbol of its Euler primitive for `γ ≥ 0`. -/
theorem eulerPrimitive_symbol {γ : ℝ} (hγ : 0 ≤ γ) (P : ℝ[X]) :
    C (P.coeff 0) + C γ * eulerPrimitive γ P +
      X * (eulerPrimitive γ P).derivative = P := by
  ext k
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_mul_derivative]
  cases k with
  | zero => simp only [coeff_C_zero, coeff_zero_eulerPrimitive, mul_zero, add_zero]
  | succ k =>
    rw [coeff_C_succ, zero_add, coeff_eulerPrimitive_succ]
    have hc : (k + 1 : ℝ) + γ ≠ 0 := ne_of_gt (by positivity)
    push_cast
    field_simp
    ring

/-- Every PF polynomial gives a PF-preserving substitution by dividing
its positive-degree coefficients by `k + γ`, for every `γ ≥ 0`. -/
theorem isPFPolynomial_exponentialSubstitution_eulerPrimitive {γ : ℝ} (hγ : 0 ≤ γ)
    {P p : ℝ[X]} (hP : IsPFPolynomial P) (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (eulerPrimitive γ P : PowerSeries ℝ) p) := by
  by_cases hPne : P = 0
  · subst P
    simpa only [eulerPrimitive, coeff_zero, map_zero, sub_zero, Polynomial.coe_zero] using
      isPFPolynomial_exponentialSubstitution_polynomial IsPFPolynomial.zero hp
  · have heq : C (P.coeff 0) + C γ * eulerPrimitive γ P +
        C 1 * (X * (eulerPrimitive γ P).derivative) = P := by
      simpa only [map_one, one_mul] using eulerPrimitive_symbol hγ P
    exact isPFPolynomial_exponentialSubstitution_mixed (coeff_zero_eulerPrimitive γ P)
      (hP.hasNonnegCoeffs 0) hγ zero_le_one (by linarith)
      (heq.symm ▸ hP) (heq.symm ▸ hPne) hp

/-- The Euler-primitive polynomial family preserves all directed weak PF interlacings. -/
theorem interl_exponentialSubstitution_eulerPrimitive {γ : ℝ} (hγ : 0 ≤ γ)
    {P f g : ℝ[X]} (hP : IsPFPolynomial P)
    (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl (exponentialSubstitution (eulerPrimitive γ P : PowerSeries ℝ) f)
      (exponentialSubstitution (eulerPrimitive γ P : PowerSeries ℝ) g) := by
  by_cases hPne : P = 0
  · subst P
    simpa only [eulerPrimitive, coeff_zero, map_zero, sub_zero, Polynomial.coe_zero] using
      interl_exponentialSubstitution_polynomial IsPFPolynomial.zero hf hg hfg
  · have heq : C (P.coeff 0) + C γ * eulerPrimitive γ P +
        C 1 * (X * (eulerPrimitive γ P).derivative) = P := by
      simpa only [map_one, one_mul] using eulerPrimitive_symbol hγ P
    exact interl_exponentialSubstitution_mixed (coeff_zero_eulerPrimitive γ P)
      (hP.hasNonnegCoeffs 0) hγ zero_le_one (by linarith)
      (heq.symm ▸ hP) (heq.symm ▸ hPne) hf hg hfg

/-- A quartic outer polynomial satisfying the genuinely mixed criterion. -/
noncomputable def mixedQuartic : ℝ[X] :=
  C 10 * X + C 10 * X ^ 2 + C 5 * X ^ 3 + X ^ 4

/-- The mixed quartic has the PF symbol `5 (1 + X)^4`. -/
theorem mixedQuartic_symbol :
    C 5 + mixedQuartic + X * mixedQuartic.derivative = C 5 * (1 + X) ^ 4 := by
  simp only [mixedQuartic, map_add, derivative_C_mul, derivative_X, derivative_X_pow]
  norm_num only [map_ofNat]
  ring

/-- The quartic `10 X + 10 X² + 5 X³ + X⁴` gives PF-preserving exponential substitution. -/
theorem isPFPolynomial_exponentialSubstitution_mixedQuartic {p : ℝ[X]}
    (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (mixedQuartic : PowerSeries ℝ) p) := by
  apply isPFPolynomial_exponentialSubstitution_mixed (Φ := mixedQuartic) (K := 5)
    (α := 1) (β := 1) (by simp [mixedQuartic]) (by norm_num) zero_le_one zero_le_one
    (by norm_num) _ _ hp
  · rw [map_one, one_mul, one_mul, mixedQuartic_symbol]
    apply IsPFPolynomial.const_mul (by norm_num : (0 : ℝ) < 5)
    simpa only [add_comm, C_1] using (isPFPolynomial_X_add_C zero_le_one).pow 4
  · rw [map_one, one_mul, one_mul, mixedQuartic_symbol]
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num))
      (pow_ne_zero _ (by simpa only [add_comm, C_1] using X_add_C_ne_zero (1 : ℝ)))

/-- The derivative of the mixed quartic has negative cubic discriminant. -/
theorem cubicDiscr_derivative_mixedQuartic : cubicDiscr mixedQuartic.derivative = -200 := by
  norm_num [cubicDiscr, mixedQuartic, coeff_derivative, coeff_add, coeff_C_mul, coeff_X_pow]

/-- The derivative of the Euler symbol also has negative cubic discriminant. -/
theorem cubicDiscr_derivative_euler_mixedQuartic :
    cubicDiscr (X * mixedQuartic.derivative).derivative = -8200 := by
  norm_num [cubicDiscr, mixedQuartic, coeff_derivative, coeff_X_mul_derivative,
    coeff_add, coeff_C_mul, coeff_X_pow]

/-- No constant translate of the mixed quartic is real-rooted. -/
theorem not_splits_translate_mixedQuartic (K : ℝ) : ¬ (C K + mixedQuartic).Splits := by
  intro h
  have hd : mixedQuartic.derivative.Splits := by
    simpa only [map_add, derivative_C, zero_add] using h.derivative
  apply not_splits_of_cubicDiscr_neg_of_natDegree_le_three _
    (by rw [cubicDiscr_derivative_mixedQuartic]; norm_num) hd
  simp only [mixedQuartic, map_add, derivative_C_mul, derivative_X, derivative_X_pow]
  compute_degree

/-- No constant translate of the Euler symbol of the mixed quartic is real-rooted. -/
theorem not_splits_translate_euler_mixedQuartic (K : ℝ) :
    ¬ (C K + X * mixedQuartic.derivative).Splits := by
  intro h
  have hd : (X * mixedQuartic.derivative).derivative.Splits := by
    simpa only [map_add, derivative_C, zero_add] using h.derivative
  apply not_splits_of_cubicDiscr_neg_of_natDegree_le_three _
    (by rw [cubicDiscr_derivative_euler_mixedQuartic]; norm_num) hd
  rw [natDegree_derivative]
  have h := natDegree_theta_le mixedQuartic
  have hq : mixedQuartic.natDegree ≤ 4 := by
    unfold mixedQuartic
    compute_degree
  change (X * mixedQuartic.derivative).natDegree ≤ mixedQuartic.natDegree at h
  lia

/-- The quotient `((1 + X)^m - 1 - m X) / X`, as a polynomial. -/
noncomputable def binomialQuotient (m : ℕ) : ℝ[X] :=
  ((1 + X) ^ m - 1 - C (m : ℝ) * X).divX

/-- The binomial quotient has zero constant coefficient. -/
theorem coeff_zero_binomialQuotient (m : ℕ) : (binomialQuotient m).coeff 0 = 0 := by
  simp only [binomialQuotient, coeff_divX, zero_add, coeff_sub, coeff_one_add_X_pow,
    Nat.choose_one_right, coeff_one, one_ne_zero, ite_false, sub_zero, coeff_C_mul,
    coeff_X_one, mul_one, sub_self]

/-- The binomial quotient satisfies `m + Ψ + X Ψ' = m (1 + X)^(m - 1)`. -/
theorem binomialQuotient_symbol (m : ℕ) :
    C (m : ℝ) + binomialQuotient m + X * (binomialQuotient m).derivative =
      C (m : ℝ) * (1 + X) ^ (m - 1) := by
  have hzero : ((1 + X : ℝ[X]) ^ m - 1 - C (m : ℝ) * X).coeff 0 = 0 := by
    simp only [coeff_zero_eq_eval_zero, eval_sub, eval_pow, eval_add, eval_one, eval_X,
      add_zero, one_pow, sub_self, eval_mul, eval_C, mul_zero]
  have hid := X_mul_divX_add ((1 + X : ℝ[X]) ^ m - 1 - C (m : ℝ) * X)
  rw [hzero, map_zero, add_zero] at hid
  have hd := congrArg (fun q : ℝ[X] => q.derivative) hid
  simp only [derivative_mul, derivative_X, one_mul, map_sub, derivative_pow,
    map_add, derivative_one, zero_add, mul_one, derivative_C, zero_mul,
    zero_add] at hd
  change C (m : ℝ) + binomialQuotient m + X * (binomialQuotient m).derivative = _
  change binomialQuotient m + X * (binomialQuotient m).derivative =
    C (m : ℝ) * (1 + X) ^ (m - 1) - 0 - C (m : ℝ) at hd
  linear_combination hd

/-- Every binomial quotient with `m ≥ 2` gives PF-preserving exponential substitution. -/
theorem isPFPolynomial_exponentialSubstitution_binomialQuotient {m : ℕ} (hm : 2 ≤ m)
    {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (binomialQuotient m : PowerSeries ℝ) p) := by
  apply isPFPolynomial_exponentialSubstitution_mixed (coeff_zero_binomialQuotient m)
    (K := m) (α := 1) (β := 1) (by positivity) zero_le_one zero_le_one (by norm_num) _ _ hp
  · rw [map_one, one_mul, one_mul, binomialQuotient_symbol]
    apply IsPFPolynomial.const_mul (by exact_mod_cast (show 0 < m by lia))
    simpa only [add_comm, C_1] using (isPFPolynomial_X_add_C zero_le_one).pow (m - 1)
  · rw [map_one, one_mul, one_mul, binomialQuotient_symbol]
    exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (show m ≠ 0 by lia)))
      (pow_ne_zero _ (by simpa only [add_comm, C_1] using X_add_C_ne_zero (1 : ℝ)))

end RealRooted.ExponentialRows
