module

public import RealRooted.Hermite.Poulain
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionSubproducts
import RealRooted.ExponentialRows.SubstitutionFactor
import RealRooted.Hermite.PoulainSymbolDerivative
import RealRooted.OperatorMatrix.Directed
import RealRooted.PFPolynomial.PreserverClosure
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.PosCombo
import Mathlib.Tactic

/-!
# Mixed Euler-symbol substitution preservers

The symbol `K + α Φ + β X Φ'` supplies an endpoint for the differential chain.
Inverse Euler positivity then places `T(Φ'(D)p)` before `Tp` and closes the
positive-factor induction. Zero roots, constant symbols, and `K = 0` are
included directly; no perturbation of the outer polynomial is necessary.

Source: the preservation proof in RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
-/

public section

open Polynomial
open RealRooted.HermitePoulain

namespace RealRooted.ExponentialRows

/-- Differentiating the input is multiplication by `X` in the differential symbol. -/
private theorem applyDifferential_derivative (q p : ℝ[X]) :
    applyAsDifferentialOperator q p.derivative =
      applyAsDifferentialOperator (X * q) p := by
  have hX : applyAsDifferentialOperator X p = p.derivative := by
    simpa only [mul_one, applyAsDifferentialOperator_one] using
      applyAsDifferentialOperator_X_mul 1 p
  rw [mul_comm X q, applyAsDifferentialOperator_mul, hX]

/-- A mixed PF symbol and preservation in the preceding degree put the
transformed derivative symbol before the seed image. -/
theorem interl_map_applyDifferential_of_mixed_symbol
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {Φ P : ℝ[X]} {K α β : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hΦ0 : Φ.coeff 0 = 0) (hΦ : HasNonnegCoeffs Φ)
    (hP : IsPFPolynomial P) (hPne : P ≠ 0)
    (hPeq : P = C K + C α * Φ + C β * (X * Φ.derivative))
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hkernel : ∀ p, T (applyAsDifferentialOperator Φ p) = (T p).derivative)
    (hstep : ∀ p, T (X * p) = X * T (applyAsDifferentialOperator Φ.derivative p))
    {D : ℕ}
    (hmap : ∀ {p}, IsPFPolynomial p → p.natDegree ≤ D → IsPFPolynomial (T p))
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D) :
    Interl (T (applyAsDifferentialOperator Φ.derivative p)) (T p) := by
  let H := T (applyAsDifferentialOperator (X * Φ.derivative) p)
  have hHnn : HasNonnegCoeffs H := hTnn _
    (hasNonnegCoeffs_applyAsDifferentialOperator hΦ.derivative.X_mul hp.hasNonnegCoeffs)
  have htheta : T (X * p.derivative) = X * H := by
    rw [hstep, applyDifferential_derivative]
  have hthetadeg : (X * p.derivative).natDegree ≤ D :=
    (natDegree_theta_le p).trans hpdeg
  have hHpf : IsPFPolynomial H := by
    have hh := hmap hp.derivative.X_mul hthetadeg
    rw [htheta] at hh
    exact hh.of_X_sub_C_mul_factor (u := 0) (by simp only [map_zero, sub_zero])
  have hHF : Interl H (T p) := by
    apply (interl_iff_interl_X_mul hHpf (hmap hp hpdeg)).mpr
    rw [← htheta]
    exact hinterl hp hp.derivative.X_mul hpdeg hthetadeg hp.interl_theta
  have hFnn := hTnn p hp.hasNonnegCoeffs
  have hRnn : HasNonnegCoeffs (X * Φ.derivative - Φ) := by
    intro j
    rw [coeff_sub, coeff_X_mul_derivative]
    cases j with
    | zero => simp only [hΦ0, mul_zero, sub_zero, le_refl]
    | succ j =>
      have := hΦ (j + 1)
      push_cast
      nlinarith
  have hHge (j : ℕ) : (T p).derivative.coeff j ≤ H.coeff j := by
    have hh : H = (T p).derivative +
        T (applyAsDifferentialOperator (X * Φ.derivative - Φ) p) := by
      dsimp only [H]
      have heq : X * Φ.derivative = Φ + (X * Φ.derivative - Φ) := by ring
      conv_lhs => rw [heq]
      rw [applyAsDifferentialOperator_add, map_add, hkernel]
    rw [hh, coeff_add]
    exact le_add_of_nonneg_right
      (hTnn _ (hasNonnegCoeffs_applyAsDifferentialOperator hRnn hp.hasNonnegCoeffs) j)
  have hendpoint : T (applyAsDifferentialOperator P p) =
      C K * T p + C α * (T p).derivative + C β * H := by
    rw [hPeq, applyAsDifferentialOperator_add, applyAsDifferentialOperator_add,
      applyAsDifferentialOperator_C, applyAsDifferentialOperator_C_mul,
      applyAsDifferentialOperator_C_mul, map_add, map_add,
      Polynomial.linearMap_C_mul, Polynomial.linearMap_C_mul,
      Polynomial.linearMap_C_mul, hkernel]
  have hend : Interl (T (applyAsDifferentialOperator P p)) (T p) := by
    rw [hendpoint]
    apply interl_add_left_of_common_right_of_nonneg
    · exact interl_add_left_of_common_right_of_nonneg
        ((hmap hp hpdeg).interl_self.C_mul_left_of_nonneg hK)
        ((hmap hp hpdeg).derivative_interl_self.C_mul_left_of_nonneg hα)
        (hasNonnegCoeffs_C_mul hK hFnn) (hasNonnegCoeffs_C_mul hα hFnn.derivative)
    · exact hHF.C_mul_left_of_nonneg hβ
    · exact (hasNonnegCoeffs_C_mul hK hFnn).add
        (hasNonnegCoeffs_C_mul hα hFnn.derivative)
    · exact hasNonnegCoeffs_C_mul hβ hHnn
  have hdeg (hz : T (applyAsDifferentialOperator P p) = 0) : (T p).natDegree = 0 := by
    apply derivative_eq_zero.mp
    ext j
    have hh := congrArg (fun q : ℝ[X] => q.coeff j) hz
    rw [hendpoint, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_zero] at hh
    have hd := hFnn.derivative j
    have hk := mul_nonneg hK (hFnn j)
    have hb := mul_le_mul_of_nonneg_left (hHge j) hβ
    have hle : (α + β) * (T p).derivative.coeff j ≤ 0 := by nlinarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hαβ) hd
  have hder : P.derivative = C (α + β) * Φ.derivative +
      C β * (X * Φ.derivative.derivative) := by
    rw [hPeq]
    simp only [map_add, derivative_C, derivative_mul, derivative_X,
      one_mul, zero_add]
    ring
  have hinv : inverseEuler (α + β) β P.derivative = Φ.derivative := by
    rw [hder]
    exact inverseEuler_C_mul_add_X_mul_derivative hαβ hβ _
  rw [← hinv]
  exact interl_map_applyDifferential_inverseEuler_derivative T hP hPne hαβ hβ
    hTnn hTc hinterl hp hp0 hpdeg hend hdeg

/-- The mixed-symbol differential comparison closes one positive linear factor. -/
private theorem strictInterl_factor_of_mixed_symbol
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {Φ P : ℝ[X]} {K α β : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hΦ0 : Φ.coeff 0 = 0) (hΦ : HasNonnegCoeffs Φ)
    (hP : IsPFPolynomial P) (hPne : P ≠ 0)
    (hPeq : P = C K + C α * Φ + C β * (X * Φ.derivative))
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hkernel : ∀ p, T (applyAsDifferentialOperator Φ p) = (T p).derivative)
    (hstep : ∀ p, T (X * p) = X * T (applyAsDifferentialOperator Φ.derivative p))
    {D : ℕ}
    (hmap : ∀ {p}, IsPFPolynomial p → p.natDegree ≤ D → IsPFPolynomial (T p))
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D)
    {r : ℝ} (hr : 0 < r) : StrictInterl (T p) (T ((X + C r) * p)) := by
  have hne : T p ≠ 0 := by
    intro hz
    have h := hp0
    rw [← hTc, hz, coeff_zero] at h
    exact (lt_irrefl 0) h
  have hnewne : T ((X + C r) * p) ≠ 0 := by
    intro hz
    have h : 0 < (T ((X + C r) * p)).coeff 0 := by
      rw [hTc, mul_coeff_zero, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
      exact mul_pos hr hp0
    rw [hz, coeff_zero] at h
    exact (lt_irrefl 0) h
  have hnn := hTnn p hp.hasNonnegCoeffs
  have hdiffnn := hTnn _ (hasNonnegCoeffs_applyAsDifferentialOperator
    hΦ.derivative hp.hasNonnegCoeffs)
  have h := interl_map_applyDifferential_of_mixed_symbol T hK hα hβ hαβ hΦ0 hΦ hP hPne
    hPeq hTnn hTc hkernel hstep hmap hinterl hp hp0 hpdeg
  have hX := interl_mul_X_of_interl h hdiffnn hnn
  have hout := interl_add_right_of_common_left_of_nonneg hX
    ((hmap hp hpdeg).interl_self.C_mul_right_of_nonneg hr.le)
    hdiffnn.X_mul (hasNonnegCoeffs_C_mul hr.le hnn)
  rw [← hstep, ← Polynomial.linearMap_C_mul, ← map_add, ← add_mul] at hout
  exact hout.toStrictInterl_of_ne hne hnewne

/-- Mixed PF symbols give PF preservation in all degrees and positive-factor
interlacing. This includes zero roots of the symbol and constant symbols. -/
theorem isPFPolynomial_map_and_strictInterl_of_mixed_symbol
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {Φ P : ℝ[X]} {K α β : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hΦ0 : Φ.coeff 0 = 0) (hΦ : HasNonnegCoeffs Φ)
    (hP : IsPFPolynomial P) (hPne : P ≠ 0)
    (hPeq : P = C K + C α * Φ + C β * (X * Φ.derivative))
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hT1 : T 1 = 1) (hTdeg : ∀ p, (T p).natDegree ≤ p.natDegree)
    (hkernel : ∀ p, T (applyAsDifferentialOperator Φ p) = (T p).derivative)
    (hstep : ∀ p, T (X * p) = X * T (applyAsDifferentialOperator Φ.derivative p)) :
    (∀ {p}, IsPFPolynomial p → IsPFPolynomial (T p)) ∧
      ∀ {p}, IsPFPolynomial p → 0 < p.coeff 0 →
        ∀ r : ℝ, 0 < r → StrictInterl (T p) (T ((X + C r) * p)) := by
  have hbounded (D : ℕ) :
      (∀ {p}, IsPFPolynomial p → p.natDegree ≤ D → IsPFPolynomial (T p)) ∧
        (∀ {p}, IsPFPolynomial p → 0 < p.coeff 0 → p.natDegree < D →
          ∀ r : ℝ, 0 < r → StrictInterl (T p) (T ((X + C r) * p))) := by
    induction D with
    | zero =>
      constructor
      · intro p hp hpdeg
        have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by lia)
        rw [hpc, ← mul_one (C (p.coeff 0)), Polynomial.linearMap_C_mul, hT1, mul_one]
        exact IsPFPolynomial.of_C_nonneg (hp.hasNonnegCoeffs 0)
      · intro p _ _ hpdeg
        lia
    | succ D ih =>
      have hlow : ∀ {f g : ℝ[X]}, IsPFPolynomial f → IsPFPolynomial g →
          f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g) :=
        fun hf hg hfd hgd hfg =>
          interl_map_of_pos_constant_factor T hTnn hTc hTdeg ih.1 ih.2 hf hg hfd hgd hfg
      have hfactor {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0)
          (hpdeg : p.natDegree < D + 1) (r : ℝ) (hr : 0 < r) :
          StrictInterl (T p) (T ((X + C r) * p)) :=
        strictInterl_factor_of_mixed_symbol T hK hα hβ hαβ hΦ0 hΦ hP hPne hPeq
          hTnn hTc hkernel hstep ih.1 hlow hp hp0 (by lia) hr
      refine ⟨?_, fun hp hp0 hpdeg r hr => hfactor hp hp0 hpdeg r hr⟩
      intro p hp hpdeg
      apply isPFPolynomial_map_of_isNegativeSimple_of_natDegree_le T _ hp hpdeg
      intro q hq hqdeg
      by_cases hsmall : q.natDegree ≤ D
      · exact ih.1 hq.isPFPolynomial hsmall
      have hqpf := hq.isPFPolynomial
      have hq0 : 0 < q.coeff 0 := by
        rw [coeff_zero_eq_eval_zero]
        exact eval_pos_of_all_roots_lt hq.1 hq.2.1 hq.2.2.2.1 hq.2.2.2.2
      obtain ⟨u, v, hu, hfac, hv, hvdeg⟩ :=
        hqpf.exists_X_sub_C_factor_of_pos_natDegree (by lia)
      have hconstant : 0 < -u * v.coeff 0 := by
        simpa only [hfac, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
          using hq0
      have hu' : 0 < -u := by
        have := hv.hasNonnegCoeffs 0
        nlinarith
      have hv0 : 0 < v.coeff 0 := by
        have := hv.hasNonnegCoeffs 0
        nlinarith
      have H := hfactor hv hv0 (by lia) (-u) hu'
      have hs : (T q).Splits := by
        have hvfac : q = (X + C (-u)) * v := by
          simpa only [sub_eq_add_neg, map_neg] using hfac
        rw [hvfac]
        exact H.2.1.2
      exact IsPFPolynomial.of_realRooted_nonneg (hTnn q hqpf.hasNonnegCoeffs) hs
  constructor
  · intro p hp
    exact (hbounded p.natDegree).1 hp le_rfl
  · intro p hp hp0 r hr
    exact (hbounded (p.natDegree + 1)).2 hp hp0 (Nat.lt_succ_self _) r hr

end RealRooted.ExponentialRows
