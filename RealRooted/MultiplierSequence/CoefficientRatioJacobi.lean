module

public import RealRooted.PFPolynomial
import RealRooted.Jacobi
import RealRooted.Jacobi.NegativeIntegerEndpoint
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Lemmas
import RealRooted.MultiplierSequence.CoefficientRatioScaling

/-!
# Paired positive hypergeometric parameters

We certify the single-pair region `b > 0`, `a ≥ d - 1 + b` from issue #2068.
The ratio `(d-k)(a+k) / ((k+1)(b+k))` identifies the sign-reflected shifted
Jacobi polynomial with parameters `b-1` and `a-b-d`. The second parameter may
be `-1`: the existing negative-integer endpoint theorem supplies this boundary.
An arbitrary real variable scale is allowed. In hypergeometric notation the
model is a positive normalization of `₂F₁(-d,a;b;-ρX)`.

This is the one-pair case of the additional region in
https://github.com/PerAlexandersson/RealRooted/issues/2068, rather than a claim
about arbitrary lists of paired parameters or the November auxiliary families.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private theorem reflected_jacobi_coeff_ratio (d k : ℕ) (a b : ℝ) :
    ((k : ℝ) + 1) * (b + k) *
        ((shiftedJacobi d (b - 1) (a - b - d)).comp (-X)).coeff (k + 1) =
      ((d : ℝ) - k) * (a + k) *
        ((shiftedJacobi d (b - 1) (a - b - d)).comp (-X)).coeff k := by
  have h := congrArg (fun q : ℝ[X] => q.coeff k)
    (reflectedJacobiOperator_shiftedJacobi_comp_neg_X d (b - 1) (a - b - d))
  rw [coeff_reflectedJacobiOperator, coeff_zero] at h
  linear_combination h

/-- The paired positive parameter region, including `a = d - 1 + b`,
certifies splitting for any real variable scale and any constant coefficient. -/
theorem splits_of_paired_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {a b : ℝ} (ρ : ℝ)
    (hb : 0 < b) (ha : (d : ℝ) - 1 + b ≤ a) (hdegree : p.natDegree ≤ d)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (b + k) * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (a + k)) * p.coeff k) : p.Splits := by
  by_cases hd : d = 0
  · exact Splits.of_natDegree_le_one (by lia)
  have halpha : -1 < b - 1 := by linarith
  let q := (shiftedJacobi d (b - 1) (a - b - d)).comp (-X)
  have hqdegree : q.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [q, coeff_comp_neg_X, coeff_shiftedJacobi,
      ite_eq_right (Nat.not_le.mpr hk), zero_mul]
  have hqzero : 0 < q.coeff 0 := by
    simp only [q, coeff_comp_neg_X, coeff_shiftedJacobi,
      ite_eq_left (Nat.zero_le d), pow_zero, one_mul, Nat.sub_zero,
      Nat.cast_zero, add_zero, Ring.choose_zero_right, mul_one]
    apply ring_choose_pos
    linarith
  have hqsplits : q.Splits := by
    rcases lt_or_eq_of_le ha with hlt | heq
    · exact (shiftedJacobi_splits d halpha (by linarith : -1 < a - b - d)).comp_neg_X
    · have hbeta : a - b - (d : ℝ) = -(1 : ℝ) := by linarith
      dsimp only [q]
      rw [hbeta]
      apply splits_of_reflectedJacobiOperator_eq_zero d 1 halpha (by lia)
      simpa only [Nat.cast_one] using
        reflectedJacobiOperator_shiftedJacobi_comp_neg_X d (b - 1) (-1)
  rw [eq_C_mul_comp_of_coeff_ratio ρ (q := q)
    (A := fun k => ((k : ℝ) + 1) * (b + k))
    (B := fun k => ((d : ℝ) - k) * (a + k))
    (fun k _ => by positivity) hdegree hqdegree hqzero.ne' hratio
    (fun k _ => reflected_jacobi_coeff_ratio d k a b)]
  exact (hqsplits.comp_of_natDegree_le_one
    ((natDegree_C_mul_le ρ X).trans natDegree_X_le)).C_mul _

/-- Nonnegative scales in the paired-positive region give PF polynomials.
This includes the Jacobi endpoint `a = d - 1 + b` and zero scale. -/
theorem isPFPolynomial_of_paired_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {a b ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : 0 < b) (ha : (d : ℝ) - 1 + b ≤ a)
    (hdegree : p.natDegree ≤ d) (hzero : 0 ≤ p.coeff 0)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (b + k) * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (a + k)) * p.coeff k) : IsPFPolynomial p := by
  have hcoeff : ∀ k ≤ d, 0 ≤ p.coeff k := by
    intro k hk
    induction k with
    | zero => exact hzero
    | succ k ih =>
        have hklt : k < d := by lia
        have hd : (1 : ℝ) ≤ d := by exact_mod_cast (by lia : 1 ≤ d)
        have ha0 : 0 < a := by linarith
        have hak : 0 ≤ a + k := by positivity
        have hdk : 0 ≤ (d : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hklt.le)
        have hright := mul_nonneg (mul_nonneg hρ (mul_nonneg hdk hak)) (ih (by lia))
        rw [← hratio k hklt] at hright
        exact nonneg_of_mul_nonneg_right hright (by positivity)
  refine IsPFPolynomial.of_realRooted_nonneg ?_
    (splits_of_paired_pochhammer_ratio ρ hb ha hdegree hratio)
  intro k
  by_cases hk : k ≤ d
  · exact hcoeff k hk
  · rw [coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < k)]

/-- In the usual hypergeometric sign convention, a positive scale gives
strictly positive roots in the paired-positive region, including its endpoint. -/
theorem isRoot_pos_of_paired_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {a b ρ x : ℝ} (hρ : 0 < ρ)
    (hb : 0 < b) (ha : (d : ℝ) - 1 + b ≤ a)
    (hdegree : p.natDegree ≤ d) (hzero : 0 < p.coeff 0)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (b + k) * p.coeff (k + 1) =
        -ρ * (((d : ℝ) - k) * (a + k)) * p.coeff k)
    (hx : p.IsRoot x) : 0 < x := by
  have hnonneg : IsPFPolynomial (p.comp (-X)) := by
    apply isPFPolynomial_of_paired_pochhammer_ratio hρ.le hb ha
      (by simpa only [natDegree_comp_neg_X] using hdegree)
      (by simpa only [coeff_comp_neg_X, pow_zero, mul_one] using hzero.le)
    intro k hk
    simp only [coeff_comp_neg_X, pow_succ]
    linear_combination -((-1 : ℝ) ^ k) * hratio k hk
  have hne : p.comp (-X) ≠ 0 := by
    intro hz
    have hcoeff := congrArg (fun q : ℝ[X] => q.coeff 0) hz
    simp only [coeff_comp_neg_X, pow_zero, mul_one, coeff_zero] at hcoeff
    exact hzero.ne' hcoeff
  have hroot : (p.comp (-X)).IsRoot (-x) := by
    simpa only [Polynomial.IsRoot.def, eval_comp, eval_neg, eval_X, neg_neg] using hx
  have hxnonneg := isRoot_nonpos_of_hasNonnegCoeffs hnonneg.hasNonnegCoeffs hne hroot
  have hxne : x ≠ 0 := by
    intro hz
    subst x
    rw [Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero] at hx
    exact hzero.ne' hx
  exact lt_of_le_of_ne (by linarith) (Ne.symm hxne)

end RealRooted
