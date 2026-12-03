module

public import RealRooted.BinomialConvolution
public import RealRooted.BinomialConvolutionCoordinate
public import RealRooted.BorceaBranden.UnivariateFiniteSymbol
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
public import RealRooted.SimpleRoots
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.BinomialConvolutionStability
import RealRooted.BinomialConvolutionStrict
import RealRooted.HermiteBiehler.Basic
import RealRooted.HermiteBiehler.StablePencil
import RealRooted.Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Real-rootedness and genuine strictness of binomial sequence maps

The selected-variable stability hypothesis gives splitting preservation and
oriented-pencil preservation. Exact-degree positive-leading rows supply
nonvanishing and a nonzero constant image. The shared constant-perturbation
argument then gives simple roots and coprimality, as requested in #2360.
-/

public section

open Polynomial Finset

namespace RealRooted

noncomputable section

private theorem eval_polynomialAt {σ : Type*} (q : σ) (p : ℝ[X]) (z : σ → ℂ) :
    MvPolynomial.eval z (complexifyMv (polynomialAt q p)) = (complexify p).eval (z q) := by
  induction p using Polynomial.induction_on' with
  | add p t hp ht =>
      simpa only [map_add, complexifyMv, complexify, Polynomial.map_add,
        MvPolynomial.eval_add, eval_add] using congrArg₂ (· + ·) hp ht
  | monomial n a =>
      simp [polynomialAt, complexifyMv, complexify, ← C_mul_X_pow_eq_monomial]

private theorem polynomialAt_stable {σ : Type*} (q : σ) {p : ℝ[X]}
    (hp : p.Splits) (hne : p ≠ 0) : MvRealStable (polynomialAt q p) := by
  intro z hz
  rw [eval_polynomialAt]
  exact eval_complexify_ne_zero_of_splits_of_im_pos hp hne (hz q)

private theorem splits_of_polynomialAt_stable {σ : Type*} (q : σ) {p : ℝ[X]}
    (hp : MvRealStable (polynomialAt q p)) : p.Splits := by
  apply IsUpperHalfPlaneStable.splits_complexify
  intro z hz
  have h := hp (fun _ => z) fun _ => hz
  rwa [eval_polynomialAt] at h

private theorem degreeOf_polynomialAt_finOne (p : ℝ[X]) :
    (polynomialAt (0 : Fin 1) p).degreeOf 0 = p.natDegree := by
  have he : polynomialAt (0 : Fin 1) p = (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm p := by
    induction p using Polynomial.induction_on' with
    | add p t hp ht => rw [map_add, map_add, hp, ht]
    | monomial n a => simp [polynomialAt, ← C_mul_X_pow_eq_monomial]
  rw [he]
  exact MvPolynomial.degreeOf_uniqueAlgEquiv_symm p

private theorem degreeOf_polynomialAt {σ : Type*} (q : σ) (p : ℝ[X]) :
    (polynomialAt q p).degreeOf q = p.natDegree := by
  have h := MvPolynomial.degreeOf_rename_of_injective
    (p := polynomialAt (0 : Fin 1) p) (f := fun _ : Fin 1 => q)
    (fun _ _ _ => Subsingleton.elim _ _) 0
  rw [rename_polynomialAt, degreeOf_polynomialAt_finOne] at h
  exact h

private theorem complexifyMv_real_pencil (f g : ℝ[X]) :
    complexifyMv (polynomialAt (0 : Fin 2) f +
      MvPolynomial.X 1 * polynomialAt 0 g) = bivariatePencil f g := by
  apply MvPolynomial.funext
  intro z
  have he : MvPolynomial.eval z (complexifyMv (polynomialAt (0 : Fin 2) f +
      MvPolynomial.X 1 * polynomialAt 0 g)) =
      MvPolynomial.eval z (complexifyMv (polynomialAt 0 f)) +
        z 1 * MvPolynomial.eval z (complexifyMv (polynomialAt 0 g)) := by
    simp [complexifyMv]
  rw [he, eval_polynomialAt, eval_polynomialAt, eval_bivariatePencil]

private theorem sequenceMapAt_real_pencil (P : ℕ → ℝ[X]) (f g : ℝ[X]) :
    sequenceMapAt P (0 : Fin 2) (polynomialAt 0 f +
      MvPolynomial.X 1 * polynomialAt 0 g) =
      polynomialAt 0 (basisTransform P f) +
        MvPolynomial.X 1 * polynomialAt 0 (basisTransform P g) := by
  rw [map_add, sequenceMapAt_polynomialAt,
    mul_comm (MvPolynomial.X 1), sequenceMapAt_mul P 0 _ _
      (by simp [MvPolynomial.degreeOf_X]), sequenceMapAt_polynomialAt, mul_comm]

/-- Selected-variable stability preservation implies bounded univariate
splitting preservation. This implication uses no degree condition on outputs. -/
theorem PreservesStabilityAt.preservesRealRootedUpTo {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : PreservesStabilityAt N P) :
    BorceaBranden.PreservesRealRootedUpTo N (basisTransformₗ P) := by
  intro p hdeg hp
  by_cases hz : p = 0
  · left
    simp [hz]
  have hs := hP (Fin 1) 0 (polynomialAt 0 p)
    (by rwa [degreeOf_polynomialAt_finOne]) (polynomialAt_stable 0 hp hz)
  rw [sequenceMapAt_polynomialAt] at hs
  rcases hs with hzero | hstable
  · left
    have he := congrArg (MvPolynomial.eval₂Hom (Polynomial.C : ℝ →+* ℝ[X]) (fun _ => X)) hzero
    simpa [polynomialAt, Polynomial.aeval_def, Polynomial.hom_eval₂] using he
  · right
    exact splits_of_polynomialAt_stable 0 hstable

/-- A degree-triangular basis with positive leading coefficients preserves
nonvanishing, exact degree, and the sign of a nonzero input's leading coefficient
through the specified finite degree bound. -/
theorem basisTransform_degree_leadingCoeff {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : ∀ k ≤ N, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    {p : ℝ[X]} (hp : p ≠ 0) (hdeg : p.natDegree ≤ N) :
    basisTransform P p ≠ 0 ∧ (basisTransform P p).natDegree = p.natDegree ∧
      (basisTransform P p).leadingCoeff = p.leadingCoeff * (P p.natDegree).leadingCoeff := by
  have hbound : (basisTransform P p).natDegree ≤ p.natDegree :=
    basisTransform_natDegree_le_of_support fun k hk =>
      (hP k ((le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)).trans hdeg)).1.le.trans
        (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk))
  have htop : (basisTransform P p).coeff p.natDegree =
      p.leadingCoeff * (P p.natDegree).leadingCoeff := by
    rw [coeff_basisTransform, Polynomial.sum_def]
    rw [sum_eq_single_of_mem p.natDegree (natDegree_mem_support_of_ne_zero hp)]
    · have hrow : (P p.natDegree).coeff p.natDegree = (P p.natDegree).leadingCoeff := by
        rw [← coeff_natDegree, (hP p.natDegree hdeg).1]
      rw [coeff_natDegree, hrow]
    · intro k hk hkn
      have hklt : k < p.natDegree :=
        lt_of_le_of_ne (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)) hkn
      have hkzero : (P k).coeff p.natDegree = 0 := coeff_eq_zero_of_natDegree_lt (by
        rw [(hP k (hklt.le.trans hdeg)).1]
        exact hklt)
      rw [hkzero, mul_zero]
  have hn : (basisTransform P p).coeff p.natDegree ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (hP p.natDegree hdeg).2.ne'
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hbound hn
  exact ⟨fun hz => hn (by rw [hz, coeff_zero]), hd, by rwa [leadingCoeff, hd]⟩

/-- Exact-degree positive-leading rows give a nonzero constant image and
therefore preserve simple real roots for all inputs in the finite degree space. -/
theorem PreservesStabilityAt.isSimpleRealRooted {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : PreservesStabilityAt N P)
    (hrows : ∀ k ≤ N, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    {p : ℝ[X]} (hp : IsSimpleRealRooted p) (hdeg : p.natDegree ≤ N) :
    IsSimpleRealRooted (basisTransform P p) := by
  have h0 := hrows 0 (Nat.zero_le N)
  have hconst : basisTransformₗ P 1 = C (P 0).leadingCoeff := by
    simp only [basisTransformₗ_apply, show (1 : ℝ[X]) = X ^ 0 by simp,
      basisTransform_X_pow]
    exact (eq_C_of_natDegree_eq_zero h0.1).trans (by rw [← coeff_natDegree, h0.1])
  have hT : BorceaBranden.PreservesRealRootedUpTo N (basisTransformₗ P) :=
    hP.preservesRealRootedUpTo
  exact hT.isSimpleRealRooted h0.2.ne' hconst
    (fun p hd hn _ => (basisTransform_degree_leadingCoeff hrows hn hd).1) hp hdeg

/-- Positive-leading degree-triangular selected-variable preservers preserve
oriented weak interlacing in both degree types, including constants. -/
theorem PreservesStabilityAt.strictInterl {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : PreservesStabilityAt N P)
    (hrows : ∀ k ≤ N, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hfdeg : f.natDegree ≤ N) (hgdeg : g.natDegree ≤ N) :
    StrictInterl (basisTransform P f) (basisTransform P g) := by
  have hF := basisTransform_degree_leadingCoeff hrows hf.ne_zero hfdeg
  have hG := basisTransform_degree_leadingCoeff hrows hg.ne_zero hgdeg
  have hFpos : HasPosLeadingCoeff (basisTransform P f) := by
    rw [HasPosLeadingCoeff, hF.2.2]
    exact mul_pos hf (hrows f.natDegree hfdeg).2
  have hGpos : HasPosLeadingCoeff (basisTransform P g) := by
    rw [HasPosLeadingCoeff, hG.2.2]
    exact mul_pos hg (hrows g.natDegree hgdeg).2
  by_cases hgzero : (basisTransform P g).natDegree = 0
  · have hfzero : (basisTransform P f).natDegree = 0 := by
      have := hfg.natDegree_le
      rw [hG.2.1] at hgzero
      rw [hF.2.1]
      lia
    have hfc : (basisTransform P f).coeff 0 ≠ 0 := by
      rw [← hfzero, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hF.1
    have hgc : (basisTransform P g).coeff 0 ≠ 0 := by
      rw [← hgzero, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hG.1
    rw [eq_C_of_natDegree_eq_zero hfzero, eq_C_of_natDegree_eq_zero hgzero]
    simpa only [mul_one] using
      ((StrictInterl.refl (f := (1 : ℝ[X])) one_ne_zero Splits.one).C_mul_left hfc).C_mul_right hgc
  have hs : MvRealStable (polynomialAt (0 : Fin 2) g +
      MvPolynomial.X 1 * polynomialAt 0 f) := by
    rw [MvRealStable, complexifyMv_real_pencil]
    exact mvUpperHalfPlaneStable_bivariatePencil_iff.mpr
      (isUpperHalfPlaneStablePencil_of_strictInterl hg hf hfg)
  have hd : (polynomialAt (0 : Fin 2) g +
      MvPolynomial.X 1 * polynomialAt 0 f).degreeOf 0 ≤ N := by
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le
    · rwa [degreeOf_polynomialAt]
    · apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
      simpa only [degreeOf_polynomialAt,
        MvPolynomial.degreeOf_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add] using hfdeg
  have hout := hP (Fin 2) 0 _ hd hs
  rw [sequenceMapAt_real_pencil, mvRealStableOrZero_iff_complexifyMv,
    complexifyMv_real_pencil] at hout
  have hpencil := hout.eq_zero_pair_or_stablePencil
  rcases hpencil with hz | hpencil
  · exact (hG.1 hz.1).elim
  · exact (isUpperHalfPlaneStablePencil_iff_strictInterl hGpos hFpos hgzero).mp hpencil

/-- Genuine strictness: selected-variable sequence maps with positive exact-degree
rows send positive-leading coprime interlacing pairs to directed coprime pairs. -/
theorem PreservesStabilityAt.strictInterl_isCoprime {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : PreservesStabilityAt N P)
    (hrows : ∀ k ≤ N, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    {f g : ℝ[X]} (hfg : StrictInterl f g) (hcop : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hfdeg : f.natDegree ≤ N) (hgdeg : g.natDegree ≤ N) :
    StrictInterl (basisTransform P f) (basisTransform P g) ∧
      IsCoprime (basisTransform P f) (basisTransform P g) := by
  refine ⟨hP.strictInterl hrows hfg hf hg hfdeg hgdeg, ?_⟩
  have h0 := hrows 0 (Nat.zero_le N)
  have hconst : basisTransformₗ P 1 = C (P 0).leadingCoeff := by
    simp only [basisTransformₗ_apply, show (1 : ℝ[X]) = X ^ 0 by simp,
      basisTransform_X_pow]
    exact (eq_C_of_natDegree_eq_zero h0.1).trans (by rw [← coeff_natDegree, h0.1])
  have hT : BorceaBranden.PreservesRealRootedUpTo N (basisTransformₗ P) :=
    hP.preservesRealRootedUpTo
  exact hT.isCoprime h0.2.ne' hconst
    (fun p hd hn _ => (basisTransform_degree_leadingCoeff hrows hn hd).1)
    hfg hcop hf hg hfdeg hgdeg

/-- Positive binomial convolution of selected-variable preservers with exact-degree
positive-leading rows preserves simple real roots in the whole finite degree space. -/
theorem IsSimpleRealRooted.binomialConvolution {N : ℕ} {P Q : ℕ → ℝ[X]}
    {p : ℝ[X]} (hp : IsSimpleRealRooted p) (hdeg : p.natDegree ≤ N)
    (hP : PreservesStabilityAt N P) (hQ : PreservesStabilityAt N Q)
    (hProws : ∀ k ≤ N, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    (hQrows : ∀ k ≤ N, (Q k).natDegree = k ∧ HasPosLeadingCoeff (Q k))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSimpleRealRooted (basisTransform (binomialConvolution P Q a b) p) := by
  apply (hP.binomialConvolution hQ ha hb).isSimpleRealRooted ?_ hp hdeg
  intro k hk
  exact binomialConvolution_degree_leadingCoeff ha hb k
    (fun j hj => hProws j (hj.trans hk)) (fun j hj => hQrows j (hj.trans hk))

/-- Genuine strict-pair preservation for positive binomial convolution: both
allowed interlacing degree types and the constant boundary cases are included. -/
theorem StrictInterl.binomialConvolution {N : ℕ} {P Q : ℕ → ℝ[X]}
    {f g : ℝ[X]} (hfg : StrictInterl f g) (hcop : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hfdeg : f.natDegree ≤ N) (hgdeg : g.natDegree ≤ N)
    (hP : PreservesStabilityAt N P) (hQ : PreservesStabilityAt N Q)
    (hProws : ∀ k ≤ N, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    (hQrows : ∀ k ≤ N, (Q k).natDegree = k ∧ HasPosLeadingCoeff (Q k))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictInterl (basisTransform (binomialConvolution P Q a b) f)
        (basisTransform (binomialConvolution P Q a b) g) ∧
      IsCoprime (basisTransform (binomialConvolution P Q a b) f)
        (basisTransform (binomialConvolution P Q a b) g) := by
  apply (hP.binomialConvolution hQ ha hb).strictInterl_isCoprime ?_
    hfg hcop hf hg hfdeg hgdeg
  intro k hk
  exact binomialConvolution_degree_leadingCoeff ha hb k
    (fun j hj => hProws j (hj.trans hk)) (fun j hj => hQrows j (hj.trans hk))

end
end RealRooted
