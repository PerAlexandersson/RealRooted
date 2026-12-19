module

public import RealRooted.HermiteBiehler.StablePencil
import RealRooted.Multiaffine.AffineLineRestriction
import RealRooted.SamePhaseInterlacing
import RealRooted.Wronskian.WeakForward
public import RealRooted.Multiaffine.CoordinateWronskian
public import RealRooted.AffineLineRestriction

/-!
# Wronskian orientation for homogeneous stable pencils

This file extracts coordinatewise Wronskian signs from a stable affine
extension.  Homogeneity and coefficientwise nonnegativity provide the
positive leading coefficients needed to orient its univariate restrictions.
-/

public section

namespace RealRooted

open scoped BigOperators

noncomputable section

/-- Restricting the old variables of a stable affine extension along a
strictly positive direction gives a stable univariate pencil. -/
theorem MvRealStable.isUpperHalfPlaneStablePencil_realAffineLineRestriction
    {σ : Type*} {P Q : MvPolynomial σ ℝ}
    (hPQ : MvRealStable
      (MvPolynomial.rename some P + MvPolynomial.X none *
        MvPolynomial.rename some Q))
    (a b : σ → ℝ) (hb : ∀ i, 0 < b i) :
    IsUpperHalfPlaneStablePencil
      (realAffineLineRestriction a b P)
      (realAffineLineRestriction a b Q) := by
  intro z w hz hw
  have h := hPQ (fun o => o.elim w
    (fun i => (a i : ℂ) + (b i : ℂ) * z)) (by
      intro o
      cases o with
      | none => exact hw
      | some i =>
          change 0 < ((a i : ℂ) + (b i : ℂ) * z).im
          simpa using mul_pos (hb i) hz)
  unfold complexify
  have hmap : Complex.ofRealHom = algebraMap ℝ ℂ := by
    ext r
    rfl
  rw [hmap]
  rw [eval_complexify_realAffineLineRestriction,
    eval_complexify_realAffineLineRestriction]
  simpa [complexifyMv, MvPolynomial.map_rename,
    MvPolynomial.eval_rename, MvPolynomial.eval_map,
    Function.comp_def] using h

/-- The Wronskian of two affine-line restrictions is the restriction of the
corresponding weighted sum of coordinate Wronskians. -/
theorem wronskian_realAffineLineRestriction
    {σ : Type*} [Fintype σ] (a b : σ → ℝ)
    (Q P : MvPolynomial σ ℝ) :
    Polynomial.wronskian
        (realAffineLineRestriction a b Q)
        (realAffineLineRestriction a b P) =
      realAffineLineRestriction a b
        (∑ i, MvPolynomial.C (b i) *
          MvPolynomial.coordinateWronskian Q P i) := by
  rw [Polynomial.wronskian, derivative_realAffineLineRestriction,
    derivative_realAffineLineRestriction]
  unfold realAffineLineRestriction
  rw [← map_mul, ← map_mul, ← map_sub]
  congr 1
  rw [directionalPDeriv, directionalPDeriv, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [MvPolynomial.coordinateWronskian]
  ring

/-- A positive-direction restriction of a nonzero homogeneous polynomial
with nonnegative coefficients has positive leading coefficient. -/
theorem MvPolynomial.IsHomogeneous.hasPosLeadingCoeff_realAffineLineRestriction
    {σ : Type*} {P : MvPolynomial σ ℝ} {d : ℕ}
    (hhom : P.IsHomogeneous d) (hnn : P.HasNonnegCoeffs)
    (hP0 : P ≠ 0) (a b : σ → ℝ) (hb : ∀ i, 0 < b i) :
    HasPosLeadingCoeff (realAffineLineRestriction a b P) := by
  have hcoeff : 0 < (realAffineLineRestriction a b P).coeff d := by
    rw [MvPolynomial.IsHomogeneous.coeff_realAffineLineRestriction
      hhom]
    exact hnn.eval_pos hP0 hb
  have hdegree : (realAffineLineRestriction a b P).natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (MvPolynomial.IsHomogeneous.natDegree_realAffineLineRestriction_le
        hhom a b) hcoeff.ne'
  rwa [HasPosLeadingCoeff, Polynomial.leadingCoeff, hdegree]

/-- A stable homogeneous affine extension orients the Wronskian of every
strictly positive affine-line restriction of its endpoints. -/
theorem MvRealStable.wronskian_eval_realAffineLineRestriction_nonneg_of_homogeneous
    {σ : Type*} {P Q : MvPolynomial σ ℝ} {d e : ℕ}
    (hPQ : MvRealStable
      (MvPolynomial.rename some P + MvPolynomial.X none *
        MvPolynomial.rename some Q))
    (hPhom : P.IsHomogeneous d) (hQhom : Q.IsHomogeneous e)
    (hPnn : P.HasNonnegCoeffs) (hQnn : Q.HasNonnegCoeffs)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (a b : σ → ℝ) (hb : ∀ i, 0 < b i) (t : ℝ) :
    0 ≤ (Polynomial.wronskian
      (realAffineLineRestriction a b Q)
      (realAffineLineRestriction a b P)).eval t := by
  let p := realAffineLineRestriction a b P
  let q := realAffineLineRestriction a b Q
  have hp : HasPosLeadingCoeff p :=
    MvPolynomial.IsHomogeneous.hasPosLeadingCoeff_realAffineLineRestriction
      hPhom hPnn hP0 a b hb
  have hq : HasPosLeadingCoeff q :=
    MvPolynomial.IsHomogeneous.hasPosLeadingCoeff_realAffineLineRestriction
      hQhom hQnn hQ0 a b hb
  have hpencil : IsUpperHalfPlaneStablePencil p q :=
    hPQ.isUpperHalfPlaneStablePencil_realAffineLineRestriction a b hb
  have hHB : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial p q) := by
    intro z hz
    simpa using hpencil z Complex.I hz (by simp)
  exact wronskian_eval_nonneg_of_strictInterl hp hq
    (strictInterl_of_upperHalfPlaneStable_hermiteBiehler hp hq hHB) t

/-- A stable affine extension of two nonzero homogeneous polynomials with
nonnegative coefficients orients every coordinate Wronskian of its direction
against its base. -/
theorem MvRealStable.eval_coordinateWronskian_nonneg_of_homogeneous_affineExtension
    {σ : Type*} [Finite σ] {P Q : MvPolynomial σ ℝ} {d e : ℕ}
    (hPQ : MvRealStable
      (MvPolynomial.rename some P + MvPolynomial.X none *
        MvPolynomial.rename some Q))
    (hPhom : P.IsHomogeneous d) (hQhom : Q.IsHomogeneous e)
    (hPnn : P.HasNonnegCoeffs) (hQnn : Q.HasNonnegCoeffs)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    ∀ i x, 0 ≤ MvPolynomial.eval x
      (MvPolynomial.coordinateWronskian Q P i) := by
  classical
  let := Fintype.ofFinite σ
  intro i x
  let A : σ → ℝ := fun j => MvPolynomial.eval x
    (MvPolynomial.coordinateWronskian Q P j)
  have hweighted (b : σ → ℝ) (hb : ∀ j, 0 < b j) :
      0 ≤ ∑ j, b j * A j := by
    have hw :=
      hPQ.wronskian_eval_realAffineLineRestriction_nonneg_of_homogeneous
        hPhom hQhom hPnn hQnn hP0 hQ0 x b hb 0
    rw [wronskian_realAffineLineRestriction,
      eval_realAffineLineRestriction, map_sum] at hw
    simpa [A] using hw
  change 0 ≤ A i
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (|∑ j, A j| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hw := hweighted (fun j => δ + if j = i then 1 else 0) fun j =>
    add_pos_of_pos_of_nonneg hδ (by split_ifs <;> norm_num)
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum] at hw
  have h1 : δ * (|∑ j, A j| + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (∑ j, A j)) hδ.le
  linarith

end

end RealRooted
