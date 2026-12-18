module

public import RealRooted.AffineLineRestriction
public import RealRooted.Mathlib.Algebra.MvPolynomial.Homogenize
public import RealRooted.Mathlib.Algebra.MvPolynomial.Nonnegative
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import RealRooted.RootContinuity

/-!
# Stability of the top homogeneous component

This file constructs a stable damping homotopy from a multivariate polynomial
toward its top homogeneous component. Root continuity will supply the endpoint.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace RealRooted

noncomputable section

/-- Dampen the degree-`k` homogeneous component by `δ ^ (totalDegree - k)`.
At positive `δ`, this is a nonzero scalar multiple of a positive coordinate
rescaling of the source polynomial. -/
def homogeneousTopApproximation {σ : Type*} (P : MvPolynomial σ ℝ)
    (δ : ℝ) : MvPolynomial σ ℝ :=
  ∑ k ∈ Finset.range (P.totalDegree + 1),
    MvPolynomial.C (δ ^ (P.totalDegree - k)) *
      MvPolynomial.homogeneousComponent k P

/-- Evaluating the damping homotopy is evaluation of ordinary homogenization
with the homogenizing coordinate specialized to the damping parameter. -/
theorem eval_homogeneousTopApproximation {σ : Type*}
    (P : MvPolynomial σ ℝ) (δ : ℝ) (z : σ → ℝ) :
    MvPolynomial.eval z (homogeneousTopApproximation P δ) =
      MvPolynomial.eval (fun o => Option.elim o δ z)
        (MvPolynomial.ordinaryHomogenization P P.totalDegree) := by
  rw [MvPolynomial.eval_ordinaryHomogenization]
  simp [homogeneousTopApproximation]

/-- Complexification commutes with the damping homotopy term by term. -/
theorem complexifyMv_homogeneousTopApproximation {σ : Type*}
    (P : MvPolynomial σ ℝ) (δ : ℝ) :
    complexifyMv (homogeneousTopApproximation P δ) =
      ∑ k ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.C ((δ : ℂ) ^ (P.totalDegree - k)) *
          MvPolynomial.homogeneousComponent k (complexifyMv P) := by
  unfold homogeneousTopApproximation complexifyMv
  simp [MvPolynomial.map_homogeneousComponent]

/-- At nonzero damping parameter, evaluation of the homotopy is a scalar
multiple of evaluation of the source at inversely rescaled coordinates. -/
theorem eval_complexifyMv_homogeneousTopApproximation {σ : Type*}
    (P : MvPolynomial σ ℝ) (δ : ℝ) (z : σ → ℂ) (hδ : δ ≠ 0) :
    MvPolynomial.eval z (complexifyMv (homogeneousTopApproximation P δ)) =
      (δ : ℂ) ^ P.totalDegree *
        MvPolynomial.eval (fun i => z i / (δ : ℂ)) (complexifyMv P) := by
  have htotal : (complexifyMv P).totalDegree = P.totalDegree := by
    unfold complexifyMv MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective _ Complex.ofRealHom.injective]
  rw [complexifyMv_homogeneousTopApproximation]
  simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  rw [← MvPolynomial.eval_ordinaryHomogenization]
  rw [MvPolynomial.eval_ordinaryHomogenization_eq_pow_mul_eval_div
    (complexifyMv P) (by rw [htotal]) (by exact_mod_cast hδ)]

/-- Positive damping parameters preserve multivariate real stability. -/
theorem MvRealStable.homogeneousTopApproximation
    {σ : Type*} {P : MvPolynomial σ ℝ} (hP : MvRealStable P)
    {δ : ℝ} (hδ : 0 < δ) :
    MvRealStable (homogeneousTopApproximation P δ) := by
  intro z hz
  rw [eval_complexifyMv_homogeneousTopApproximation P δ z hδ.ne']
  apply mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hδ.ne'))
  apply hP
  intro i
  change 0 < (z i / (δ : ℂ)).im
  rw [Complex.div_ofReal_im]
  exact div_pos (hz i) hδ

/-- Affine-line restriction commutes with the finite damping sum. -/
theorem realAffineLineRestriction_homogeneousTopApproximation
    {σ : Type*} (P : MvPolynomial σ ℝ) (δ : ℝ) (a b : σ → ℝ) :
    realAffineLineRestriction a b (homogeneousTopApproximation P δ) =
      ∑ k ∈ Finset.range (P.totalDegree + 1),
        Polynomial.C (δ ^ (P.totalDegree - k)) *
          realAffineLineRestriction a b
            (MvPolynomial.homogeneousComponent k P) := by
  unfold homogeneousTopApproximation realAffineLineRestriction
  simp

/-- Every damped affine restriction has the same top coefficient as the
restriction of the top homogeneous component. -/
theorem coeff_realAffineLineRestriction_homogeneousTopApproximation
    {σ : Type*} (P : MvPolynomial σ ℝ) (δ : ℝ) (a b : σ → ℝ) :
    (realAffineLineRestriction a b
      (homogeneousTopApproximation P δ)).coeff P.totalDegree =
      MvPolynomial.eval b
        (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  rw [realAffineLineRestriction_homogeneousTopApproximation,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single P.totalDegree]
  · simp only [Polynomial.coeff_C_mul, Nat.sub_self, pow_zero, one_mul]
    exact MvPolynomial.IsHomogeneous.coeff_realAffineLineRestriction
      (MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P) a b
  · intro k hk hkd
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · have hk_le : k ≤ P.totalDegree :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (MvPolynomial.IsHomogeneous.natDegree_realAffineLineRestriction_le
        (MvPolynomial.homogeneousComponent_isHomogeneous k P) a b).trans_lt
          (lt_of_le_of_ne hk_le hkd)
  · simp

/-- Damping does not increase the degree of an affine-line restriction beyond
the total degree of the source polynomial. -/
theorem natDegree_realAffineLineRestriction_homogeneousTopApproximation_le
    {σ : Type*} (P : MvPolynomial σ ℝ) (δ : ℝ) (a b : σ → ℝ) :
    (realAffineLineRestriction a b
      (homogeneousTopApproximation P δ)).natDegree ≤ P.totalDegree := by
  rw [realAffineLineRestriction_homogeneousTopApproximation]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  exact (MvPolynomial.IsHomogeneous.natDegree_realAffineLineRestriction_le
    (MvPolynomial.homogeneousComponent_isHomogeneous k P) a b).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- Along any damping parameters tending to zero, every coefficient of an
affine-line restriction tends to the corresponding coefficient of the top
homogeneous component. -/
theorem tendsto_coeff_realAffineLineRestriction_homogeneousTopApproximation
    {σ ι : Type*} {l : Filter ι} (P : MvPolynomial σ ℝ)
    (δ : ι → ℝ) (hδ : Filter.Tendsto δ l (nhds 0))
    (a b : σ → ℝ) (i : ℕ) :
    Filter.Tendsto
      (fun n => (realAffineLineRestriction a b
        (homogeneousTopApproximation P (δ n))).coeff i) l
      (nhds ((realAffineLineRestriction a b
        (MvPolynomial.homogeneousComponent P.totalDegree P)).coeff i)) := by
  have hsum : Filter.Tendsto
      (fun n => ∑ k ∈ Finset.range (P.totalDegree + 1),
        (δ n) ^ (P.totalDegree - k) *
          (realAffineLineRestriction a b
            (MvPolynomial.homogeneousComponent k P)).coeff i) l
      (nhds (∑ k ∈ Finset.range (P.totalDegree + 1),
        0 ^ (P.totalDegree - k) *
          (realAffineLineRestriction a b
            (MvPolynomial.homogeneousComponent k P)).coeff i)) :=
    tendsto_finsetSum (Finset.range (P.totalDegree + 1)) fun k _ =>
      (hδ.pow (P.totalDegree - k)).mul tendsto_const_nhds
  have hlimit :
      (∑ k ∈ Finset.range (P.totalDegree + 1),
        0 ^ (P.totalDegree - k) *
          (realAffineLineRestriction a b
            (MvPolynomial.homogeneousComponent k P)).coeff i) =
        (realAffineLineRestriction a b
          (MvPolynomial.homogeneousComponent P.totalDegree P)).coeff i := by
    rw [Finset.sum_eq_single P.totalDegree]
    · simp
    · intro k hk hkd
      have hk_le : k ≤ P.totalDegree :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : P.totalDegree - k ≠ 0 :=
        Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne hk_le hkd)
      simp [hsub]
    · simp
  convert hsum using 1
  · funext n
    rw [realAffineLineRestriction_homogeneousTopApproximation,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
  · rw [hlimit]

/-- Splitting passes to limits of degree-`≤ d` polynomials with a fixed nonzero `d`-th coeff. -/
private theorem splits_of_coeff_tendsto_of_coeff_eq {f : ℝ[X]} {q : ℕ → ℝ[X]} {d : ℕ}
    {L : ℝ} (hL : L ≠ 0) (hf : f.natDegree ≤ d) (hfd : f.coeff d = L)
    (hq : ∀ M, (q M).natDegree ≤ d) (hqd : ∀ M, (q M).coeff d = L)
    (hs : ∀ M, (q M).Splits)
    (hc : ∀ i, Filter.Tendsto (fun M => (q M).coeff i) Filter.atTop (nhds (f.coeff i))) :
    f.Splits := by
  have hn (p : ℝ[X]) (hp : p.natDegree ≤ d) (hpd : p.coeff d = L) :
      (C L⁻¹ * p).natDegree = d ∧ (C L⁻¹ * p).Monic := by
    have h := natDegree_eq_of_le_of_coeff_ne_zero hp (hpd.trans_ne hL)
    refine ⟨by rw [natDegree_C_mul (inv_ne_zero hL), h], ?_⟩
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [leadingCoeff, h, hpd, inv_mul_cancel₀ hL])
  have := (splits_of_monic_of_coeff_tendsto (g := fun M => C L⁻¹ * q M) (hn f hf hfd).2
    (fun M => (hn _ (hq M) (hqd M)).2) (fun M => (hn _ (hq M) (hqd M)).1.trans (hn f hf hfd).1.symm)
    (fun M => (hs M).C_mul L⁻¹)
    (fun i => by simpa only [coeff_C_mul] using tendsto_const_nhds.mul (hc i))).C_mul L
  rwa [← mul_assoc, ← C_mul, mul_inv_cancel₀ hL, C_1, one_mul] at this

/-- The top homogeneous component of a nonzero real stable polynomial with
nonnegative coefficients is real stable. -/
theorem MvRealStable.homogeneousComponent_totalDegree_of_hasNonnegCoeffs
    {σ : Type*} {P : MvPolynomial σ ℝ} (hst : MvRealStable P)
    (hnn : MvPolynomial.HasNonnegCoeffs P) (hP : P ≠ 0) :
    MvRealStable
      (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  refine mvRealStable_of_forall_realAffineLineRestriction fun a b hb => ?_
  have hH := MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P
  have hL := (hnn.homogeneousComponent P.totalDegree).eval_pos
    (MvPolynomial.homogeneousComponent_totalDegree_ne_zero _ hP) hb
  have hfd := MvPolynomial.IsHomogeneous.coeff_realAffineLineRestriction hH a b
  have hδ (M : ℕ) : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  refine ⟨splits_of_coeff_tendsto_of_coeff_eq hL.ne'
    (MvPolynomial.IsHomogeneous.natDegree_realAffineLineRestriction_le hH a b) hfd
    (fun M => natDegree_realAffineLineRestriction_homogeneousTopApproximation_le P _ a b)
    (fun M => coeff_realAffineLineRestriction_homogeneousTopApproximation P _ a b)
    (fun M => (MvRealStable.realAffineLineRestriction_splits_ne_zero
      (MvRealStable.homogeneousTopApproximation hst (hδ M)) a b hb).1)
    (tendsto_coeff_realAffineLineRestriction_homogeneousTopApproximation P _
      tendsto_one_div_add_atTop_nhds_zero_nat a b), fun h0 => ?_⟩
  rw [h0, coeff_zero] at hfd
  exact hL.ne hfd

end

end RealRooted
