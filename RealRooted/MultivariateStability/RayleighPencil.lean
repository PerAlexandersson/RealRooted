module

import RealRooted.HermiteBiehler.OrientedPencil
public import RealRooted.Multiaffine.AffineCoordinateExtension
import RealRooted.Multiaffine.AffineLineRestriction
import RealRooted.MultivariateStability.AllComboAffineLine
import RealRooted.MultivariateStability.Rayleigh
public import RealRooted.MultivariateStability.AllCombo

/-!
# Rayleigh coordinate pencils

This module glues a multiaffine polynomial from its zero-specialization and
one partial derivative.  A weakly stable span of those two pieces, together
with the Rayleigh Wronskian sign, gives stability of the original polynomial
up to the zero polynomial.
-/

public section

namespace RealRooted

noncomputable section

/-- An all-combinations stable span of multiaffine polynomials has
nonpositive affine Rayleigh discriminants.  Thus a fresh-coordinate
extension of the pair needs only the oriented Wronskian condition in
addition to the span certificate. -/
theorem AllComboMvRealStableOrZero.eval_affineRayleighDiscriminant_nonpos
    {σ : Type*} {F G : MvPolynomial σ ℝ}
    (hall : AllComboMvRealStableOrZero F G)
    (hF : MvPolynomial.IsMultiaffine F)
    (hG : MvPolynomial.IsMultiaffine G) :
    ∀ i j x, MvPolynomial.eval x
      (MvPolynomial.affineRayleighDiscriminant F G i j) ≤ 0 := by
  intro i j x
  have hquad (t : ℝ) :
      0 ≤ MvPolynomial.eval x (MvPolynomial.rayleighDifference G i j) *
          (t * t) +
        MvPolynomial.eval x
            (MvPolynomial.mixedRayleighDifference F G i j) * t +
          MvPolynomial.eval x (MvPolynomial.rayleighDifference F i j) := by
    have hstable : MvRealStableOrZero
        (F + MvPolynomial.C t * G) := by
      simpa using hall 1 t
    have hrayleigh := hstable.isRayleigh_of_isMultiaffine
      (hF.add (hG.C_mul t))
    have h := hrayleigh i j x
    rw [MvPolynomial.rayleighDifference_add,
      MvPolynomial.mixedRayleighDifference_C_mul_right,
      MvPolynomial.rayleighDifference_C_mul] at h
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C] at h
    linarith
  simpa [MvPolynomial.affineRayleighDiscriminant, discrim] using
    (discrim_le_zero hquad)

/-- A multiaffine Rayleigh polynomial is weakly real stable once the span of
one zero-specialization and the corresponding partial derivative is weakly
stable.  This is the one-coordinate gluing step for the Rayleigh converse. -/
theorem MvPolynomial.IsRayleigh.mvRealStableOrZero_of_allCombo_specializeZero_pderiv
    {σ : Type*} [Finite σ] {P : MvPolynomial σ ℝ}
    (hP : P.IsRayleigh) (hma : P.IsMultiaffine) (i : σ)
    (hall : AllComboMvRealStableOrZero
      (MvPolynomial.specializeZero i P) (MvPolynomial.pderiv i P)) :
    MvRealStableOrZero P := by
  classical
  refine (eq_or_ne P 0).imp_right fun hP0 z hz => ?_
  let a : σ → ℝ := fun j => (z j).re
  let b : σ → ℝ := fun j => (z j).im
  have hb : ∀ j, 0 < b j := hz
  have hb0 : (0 : σ → ℝ) ≤ Function.update b i 0 :=
    le_update_iff.2 ⟨le_rfl, fun j _ => (hb j).le⟩
  rcases eq_zero_pair_or_isUpperHalfPlaneStablePencil_of_allComboRealRooted_of_wronskian_nonneg
      (hall.allComboRealRooted_realAffineLineRestriction a b hb) (fun t => by
        rw [realAffineLineRestriction_specializeZero a b P i,
          MvPolynomial.IsMultiaffine.realAffineLineRestriction_pderiv_update_zero hma a b i]
        exact MvPolynomial.IsRayleigh.wronskian_eval_realAffineLineRestriction_pderiv_nonneg
          hP _ _ hb0 i t) with
    ⟨hf0, hg0⟩ | hstable
  · exact (hP0 (by
      rw [MvPolynomial.IsMultiaffine.eq_specializeZero_add_X_mul_pderiv hma i]
      simp [hall.left.resolve_right fun h =>
        (h.realAffineLineRestriction_splits_ne_zero a b hb).2 hf0, hall.right.resolve_right
        fun h => (h.realAffineLineRestriction_splits_ne_zero a b hb).2 hg0])).elim
  · intro hzero
    apply hstable Complex.I (z i) (by simp) (hz i)
    have haz : (fun j => (a j : ℂ) + (b j : ℂ) * Complex.I) = z :=
      funext fun j => Complex.re_add_im (z j)
    have he : ∀ Q, (complexify (realAffineLineRestriction a b Q)).eval Complex.I =
        MvPolynomial.eval z (complexifyMv Q) := fun Q =>
      haz ▸ eval_complexify_realAffineLineRestriction a b Q Complex.I
    rw [he (MvPolynomial.specializeZero i P), he (MvPolynomial.pderiv i P)]
    rw [MvPolynomial.IsMultiaffine.eq_specializeZero_add_X_mul_pderiv hma i] at hzero
    simpa [complexifyMv] using hzero

/-- For a finite multiaffine stable span, the oriented coordinate-Wronskian
sign is sufficient to make the corresponding fresh-coordinate affine
extension weakly real stable. -/
theorem AllComboMvRealStableOrZero.affineExtension_zero_or_of_wronskian
    {σ : Type*} [Finite σ] {F G : MvPolynomial σ ℝ}
    (hall : AllComboMvRealStableOrZero F G)
    (hF : MvPolynomial.IsMultiaffine F)
    (hG : MvPolynomial.IsMultiaffine G)
    (hcross : ∀ i x, 0 ≤ MvPolynomial.eval x
      (MvPolynomial.coordinateWronskian G F i)) :
    MvRealStableOrZero
      (MvPolynomial.rename some F + MvPolynomial.X none *
        MvPolynomial.rename some G) := by
  have fresh (R : MvPolynomial σ ℝ) : none ∉ (MvPolynomial.rename some R).vars := by
    intro h
    obtain ⟨i, -, hi⟩ := MvPolynomial.mem_vars_rename some R h
    exact Option.some_ne_none i hi
  have hinj := Option.some_injective σ
  have hP := hF.rename hinj
  have hQ := hG.rename hinj
  have hr := (hall.left.isRayleigh_of_isMultiaffine hF).rename some hinj
  have hs := (hall.right.isRayleigh_of_isMultiaffine hG).rename some hinj
  have hdF := MvPolynomial.pderiv_eq_zero_of_notMem_vars (fresh F)
  have hdG := MvPolynomial.pderiv_eq_zero_of_notMem_vars (fresh G)
  refine MvPolynomial.IsRayleigh.mvRealStableOrZero_of_allCombo_specializeZero_pderiv
    (hr.add_X_mul_of_fresh hs hP hQ (fresh F) (fresh G) ?_ ?_)
    (hP.add (hQ.X_mul_of_notMem_vars (fresh G))) none ?_
  · rintro (_ | i) x
    · simp [MvPolynomial.coordinateWronskian, hdF, hdG]
    · rw [MvPolynomial.coordinateWronskian_rename some hinj, MvPolynomial.eval_rename]
      exact hcross i (x ∘ some)
  · rintro (_ | i) (_ | j) x hi hj
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact (hj rfl).elim
    rw [MvPolynomial.affineRayleighDiscriminant_rename some hinj, MvPolynomial.eval_rename]
    exact hall.eval_affineRayleighDiscriminant_nonpos hF hG i j (x ∘ some)
  · rw [MvPolynomial.specializeZero_add, MvPolynomial.specializeZero_mul,
      MvPolynomial.specializeZero_eq_self_of_notMem_vars _ _ (fresh F),
      MvPolynomial.specializeZero_X_self]
    simpa [hdF, hdG] using hall.rename some

end

end RealRooted
