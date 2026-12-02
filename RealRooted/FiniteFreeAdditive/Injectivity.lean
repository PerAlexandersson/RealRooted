module

public import RealRooted.FiniteFreeAdditive.Stability

import RealRooted.Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Injectivity of coordinate finite free additive convolution

The coefficient `g.coeff D` multiplies the identity in the differential formula. Every other
term lowers the exponent of the selected variable. Thus a nonzero coefficient at maximal
selected-variable degree survives whenever `g.coeff D ≠ 0`, with no input degree bound and
no restriction on the variable type. Within the degree bound for stability preservation,
this removes the zero-output alternative.
-/

public section

open Polynomial
open scoped BigOperators

namespace RealRooted

/-- Coordinate convolution multiplies every coefficient at or above the selected-variable
degree by the degree-`D` coefficient of the kernel. -/
theorem coeff_finiteFreeAdditiveConvolutionAt_of_degreeOf_le
    {σ : Type*} (q : σ) (D : ℕ) (g : ℝ[X]) (p : MvPolynomial σ ℝ)
    (d : σ →₀ ℕ) (hd : p.degreeOf q ≤ d q) :
    (finiteFreeAdditiveConvolutionAt D g q p).coeff d = g.coeff D * p.coeff d := by
  classical
  unfold finiteFreeAdditiveConvolutionAt
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  rw [Finset.sum_eq_single (0 : Fin (D + 1))]
  · have hfac : (D.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D)
    simp [iteratedPDerivAt, hfac]
  · intro i _ hi
    have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    have hc : (iteratedPDerivAt q i p).coeff d = 0 := by
      rw [← iteratedPDerivAt_eq_pow, pow_apply_eq_iterate]
      apply MvPolynomial.coeff_iterate_pderiv_eq_zero_of_degreeOf_lt
      lia
    rw [hc, mul_zero]
  · simp

/-- Coordinate convolution sends zero to zero. -/
@[simp] theorem finiteFreeAdditiveConvolutionAt_zero
    {σ : Type*} (D : ℕ) (g : ℝ[X]) (q : σ) :
    finiteFreeAdditiveConvolutionAt D g q 0 = 0 := by
  simp [finiteFreeAdditiveConvolutionAt]

/-- Coordinate convolution commutes with subtraction without any input degree bound. -/
theorem finiteFreeAdditiveConvolutionAt_sub
    {σ : Type*} (D : ℕ) (g : ℝ[X]) (q : σ) (p r : MvPolynomial σ ℝ) :
    finiteFreeAdditiveConvolutionAt D g q (p - r) =
      finiteFreeAdditiveConvolutionAt D g q p - finiteFreeAdditiveConvolutionAt D g q r := by
  simp only [finiteFreeAdditiveConvolutionAt, ← iteratedPDerivAt_eq_pow,
    map_sub, mul_sub, Finset.sum_sub_distrib]

/-- A kernel with nonzero degree-`D` coefficient annihilates only the zero polynomial,
even beyond the degree bound used for stability preservation. -/
@[simp] theorem finiteFreeAdditiveConvolutionAt_eq_zero_iff
    {σ : Type*} (D : ℕ) (g : ℝ[X]) (q : σ) (hg : g.coeff D ≠ 0)
    (p : MvPolynomial σ ℝ) :
    finiteFreeAdditiveConvolutionAt D g q p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro hout
    by_contra hp
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.mpr hp) (fun d => d q)
    have hdegree : p.degreeOf q ≤ d q := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact hmax.le
    have hcoeff := coeff_finiteFreeAdditiveConvolutionAt_of_degreeOf_le q D g p d hdegree
    rw [hout, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact mul_ne_zero hg (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm
  · rintro rfl
    exact finiteFreeAdditiveConvolutionAt_zero D g q

/-- A kernel with nonzero degree-`D` coefficient sends every nonzero input to a nonzero output. -/
theorem finiteFreeAdditiveConvolutionAt_ne_zero
    {σ : Type*} (D : ℕ) (g : ℝ[X]) (q : σ) (hg : g.coeff D ≠ 0)
    {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    finiteFreeAdditiveConvolutionAt D g q p ≠ 0 :=
  mt (finiteFreeAdditiveConvolutionAt_eq_zero_iff D g q hg p).mp hp

/-- A kernel with nonzero degree-`D` coefficient gives an injective coordinate convolution
operator on the entire multivariate polynomial ring. -/
theorem finiteFreeAdditiveConvolutionAt_injective
    {σ : Type*} (D : ℕ) (g : ℝ[X]) (q : σ) (hg : g.coeff D ≠ 0) :
    Function.Injective (finiteFreeAdditiveConvolutionAt D g q) := by
  intro p r h
  apply sub_eq_zero.mp
  apply (finiteFreeAdditiveConvolutionAt_eq_zero_iff D g q hg (p - r)).mp
  rw [finiteFreeAdditiveConvolutionAt_sub, h, sub_self]

/-- Coordinate convolution by a full-degree real-rooted kernel preserves real stability
with arbitrary spectator variables; its output is nonzero. -/
theorem MvRealStable.finiteFreeAdditiveConvolutionAt
    {σ : Type*} [Finite σ] {p : MvPolynomial σ ℝ} (hp : MvRealStable p)
    (q : σ) (D : ℕ) {g : ℝ[X]} (hgs : g.Splits) (hgdeg : g.natDegree ≤ D)
    (hg : g.coeff D ≠ 0) (hpq : p.degreeOf q ≤ D) :
    MvRealStable (finiteFreeAdditiveConvolutionAt D g q p) := by
  have hg0 : g ≠ 0 := by
    intro hzero
    exact hg (by simp [hzero])
  rcases finiteFreeAdditiveConvolutionAt_realStableOrZero q D hg0 hgs hgdeg hpq hp with h | h
  · exact (finiteFreeAdditiveConvolutionAt_ne_zero D g q hg hp.ne_zero h).elim
  · exact h

end RealRooted
