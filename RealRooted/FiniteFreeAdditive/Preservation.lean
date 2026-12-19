module

import RealRooted.FiniteFreeAdditive.Identity
import RealRooted.HermiteBiehler.Basic
import RealRooted.LiebSokal
public import RealRooted.FiniteFreeAdditive

/-!
# Finite-free additive convolution preservation

This module turns the algebraic differential identity for finite-free
additive convolution into a bounded-degree splitness theorem.  It is
zero-aware: inputs of degree smaller than the ambient degree may yield zero.
-/

public section

open Polynomial

namespace RealRooted

noncomputable section

/-- The degree-boxed finite-free additive convolution of split real
polynomials is split.  The output may be zero when an input degree is smaller
than the ambient degree. -/
theorem splits_finiteFreeAdditiveConvolution
    (d : ℕ) {p q : ℝ[X]}
    (hp : p.Splits) (hq : q.Splits)
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d) :
    (finiteFreeAdditiveConvolution d p q).Splits := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [finiteFreeAdditiveConvolution, finiteFreeAdditiveConvolutionCoeff]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [finiteFreeAdditiveConvolution, finiteFreeAdditiveConvolutionCoeff]
  have hdeg (r : ℝ[X]) (h : r.natDegree ≤ d) : (complexify r).natDegree ≤ d := by
    rwa [complexify, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hFstable : MvUpperHalfPlaneStable
      (signedMultiaffineReciprocal (polarization d (complexify p))) :=
    MvUpperHalfPlaneStable.signedMultiaffineReciprocal
      (mvUpperHalfPlaneStable_polarization (hdeg p hpdeg)
        (isUpperHalfPlaneStable_complexify_of_splits hp hp0))
      (isMultiaffine_polarization d _)
  have hGstable : MvUpperHalfPlaneStable (polarization d (complexify q)) :=
    mvUpperHalfPlaneStable_polarization (hdeg q hqdeg)
      (isUpperHalfPlaneStable_complexify_of_splits hq hq0)
  rcases hFstable.liebSokal_multiaffine hGstable
      (isMultiaffine_signedMultiaffineReciprocal _)
      (isMultiaffine_polarization d _) with hzero | hstable
  · have hdiagzero := congrArg (diagonalProjection d) hzero
    rw [complexify, complexify, map_zero, diagonal_applyNegDifferential_signedPolarization]
      at hdiagzero
    have hmapzero : (finiteFreeAdditiveConvolution d p q).map Complex.ofRealHom = 0 :=
      (mul_eq_zero.mp hdiagzero).resolve_left
        (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    simp [(Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp hmapzero]
  · have hdiag : IsUpperHalfPlaneStable (diagonalProjection d (applyNegDifferential
        (signedMultiaffineReciprocal (polarization d (complexify p)))
        (polarization d (complexify q)))) := fun z hz => by
      rw [eval_diagonalProjection]
      exact hstable (fun _ => z) fun _ => hz
    rw [complexify, complexify, diagonal_applyNegDifferential_signedPolarization] at hdiag
    exact IsUpperHalfPlaneStable.splits_complexify fun z hz hzero =>
      hdiag z hz (by rw [complexify] at hzero; simp [hzero])

end

end RealRooted
