module

public import RealRooted.MultivariateStability
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Selected-coordinate sequence maps

A sequence map replaces the power of one selected variable by the corresponding
row and leaves each spectator monomial unchanged. This supplies the explicit
selected-variable hypothesis of RealRooted #2360.
-/

@[expose] public section

open Polynomial

namespace RealRooted

noncomputable section

/-- Embed a univariate polynomial in a specified multivariate coordinate. -/
def polynomialAt {σ : Type*} (q : σ) : ℝ[X] →ₐ[ℝ] MvPolynomial σ ℝ :=
  Polynomial.aeval (MvPolynomial.X q)

/-- Apply a polynomial sequence map in one coordinate, leaving spectators
unchanged. -/
def sequenceMapAt {σ : Type*} (P : ℕ → ℝ[X]) (q : σ) :
    MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ := by
  classical
  exact (Finsupp.lsum ℝ fun d : σ →₀ ℕ =>
    LinearMap.toSpanSingleton ℝ _
      (polynomialAt q (P (d q)) * MvPolynomial.monomial (d.erase q) 1)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- The selected-coordinate action on a monomial. -/
theorem sequenceMapAt_monomial {σ : Type*} (P : ℕ → ℝ[X]) (q : σ)
    (d : σ →₀ ℕ) (a : ℝ) :
    sequenceMapAt P q (MvPolynomial.monomial d a) =
      MvPolynomial.C a * polynomialAt q (P (d q)) *
        MvPolynomial.monomial (d.erase q) 1 := by
  classical
  change (Finsupp.lsum ℝ fun e : σ →₀ ℕ =>
    LinearMap.toSpanSingleton ℝ (MvPolynomial σ ℝ)
      (polynomialAt q (P (e q)) * MvPolynomial.monomial (e.erase q) 1))
        (Finsupp.single d a) = _
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Spectator monomials commute with a selected-coordinate sequence map. -/
theorem sequenceMapAt_mul_monomial {σ : Type*} (P : ℕ → ℝ[X]) (q : σ)
    (p : MvPolynomial σ ℝ) (d : σ →₀ ℕ) (a : ℝ) (hd : d q = 0) :
    sequenceMapAt P q (p * MvPolynomial.monomial d a) =
      sequenceMapAt P q p * MvPolynomial.monomial d a := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
      rw [add_mul, map_add, hp, hr, map_add, add_mul]
  | monomial e c =>
      have he : (e + d).erase q = e.erase q + d := by
        ext i
        by_cases hi : i = q
        · subst i
          simp [hd]
        · simp [Finsupp.erase_ne hi]
      rw [MvPolynomial.monomial_mul_monomial, sequenceMapAt_monomial,
        sequenceMapAt_monomial]
      simp only [Finsupp.add_apply, hd, add_zero, he, map_mul]
      have hm : (MvPolynomial.monomial (e.erase q + d) 1 : MvPolynomial σ ℝ) =
          MvPolynomial.monomial (e.erase q) 1 * MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
      have ha : (MvPolynomial.monomial d a : MvPolynomial σ ℝ) =
          MvPolynomial.C a * MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm, ha]
      ring

/-- The selected-coordinate map on an embedded univariate polynomial is its
usual basis transform. -/
theorem sequenceMapAt_polynomialAt {σ : Type*} (P : ℕ → ℝ[X]) (q : σ) (p : ℝ[X]) :
    sequenceMapAt P q (polynomialAt q p) = polynomialAt q (basisTransform P p) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr, basisTransform_add, map_add]
  | monomial n a =>
      have hm : polynomialAt q (Polynomial.monomial n a) =
          MvPolynomial.monomial (Finsupp.single q n) a := by
        simp [polynomialAt, ← C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial]
      rw [hm, sequenceMapAt_monomial, basisTransform_monomial, map_mul]
      simp [polynomialAt]

/-- A factor independent of the selected variable commutes with the map. -/
theorem sequenceMapAt_mul {σ : Type*} (P : ℕ → ℝ[X]) (q : σ)
    (p h : MvPolynomial σ ℝ) (hh : h.degreeOf q = 0) :
    sequenceMapAt P q (p * h) = sequenceMapAt P q p * h := by
  classical
  conv_lhs => rw [h.as_sum, Finset.mul_sum, map_sum]
  conv_rhs => rw [h.as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact sequenceMapAt_mul_monomial P q p d _
    (by have := MvPolynomial.monomial_le_degreeOf q hd; lia)

/-- An embedded polynomial is independent of every other variable. -/
theorem degreeOf_polynomialAt_of_ne {σ : Type*} (q r : σ) (h : r ≠ q) (p : ℝ[X]) :
    (polynomialAt q p).degreeOf r = 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p t hp ht =>
      rw [map_add]
      apply Nat.eq_zero_of_le_zero
      simpa only [hp, ht, max_self] using
        MvPolynomial.degreeOf_add_le r (polynomialAt q p) (polynomialAt q t)
  | monomial n a =>
      have hm : polynomialAt q (Polynomial.monomial n a) =
          MvPolynomial.C a * MvPolynomial.X q ^ n := by
        simp [polynomialAt, ← C_mul_X_pow_eq_monomial]
      rw [hm]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
        (by rw [MvPolynomial.degreeOf_X_pow_of_ne n h]))

/-- Acting in one coordinate does not increase any spectator degree. -/
theorem degreeOf_sequenceMapAt_le {σ : Type*} (P : ℕ → ℝ[X]) (q r : σ) (h : r ≠ q)
    (p : MvPolynomial σ ℝ) :
    (sequenceMapAt P q p).degreeOf r ≤ p.degreeOf r := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [sequenceMapAt_monomial]
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  have hp := degreeOf_polynomialAt_of_ne q r h (P (d q))
  have hm : (MvPolynomial.monomial (d.erase q) (1 : ℝ)).degreeOf r = d r := by
    rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero, Finsupp.erase_ne h]
  have hc := MvPolynomial.degreeOf_C_mul_le (polynomialAt q (P (d q))) r (p.coeff d)
  rw [hp] at hc
  rw [hm]
  have := MvPolynomial.monomial_le_degreeOf r hd
  lia

/-- Variable renaming commutes with the embedding of a univariate polynomial. -/
theorem rename_polynomialAt {σ τ : Type*} (f : σ → τ) (q : σ) (p : ℝ[X]) :
    MvPolynomial.rename f (polynomialAt q p) = polynomialAt (f q) p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add]
  | monomial n a => simp [polynomialAt, ← C_mul_X_pow_eq_monomial]

/-- Selected-variable stability preservation through degree `N`, with arbitrary
spectator variables. The output is allowed to be zero. -/
def PreservesStabilityAt (N : ℕ) (P : ℕ → ℝ[X]) : Prop :=
  ∀ (σ : Type) (q : σ) (p : MvPolynomial σ ℝ),
    p.degreeOf q ≤ N → MvRealStable p → MvRealStableOrZero (sequenceMapAt P q p)

end
end RealRooted
