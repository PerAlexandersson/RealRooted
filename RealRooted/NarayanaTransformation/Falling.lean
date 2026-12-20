module

public import RealRooted.NarayanaTransformation.Basis
public import RealRooted.NarayanaTransformation.RootGeometry
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Falling-factorial inverse transform.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted

/-- Brenti's falling-factorial inverse transform: if the falling-factorial
transform of `p` has only nonpositive roots, then so does `p`.  The proof
inverts the transform with the Touchard transform, which preserves PF
polynomials. -/
theorem brentiFallingFactorial :
    ∀ {p : ℝ[X]},
      HasOnlyNonposRoots (basisTransform fallingFactorialPolynomial p) →
        HasOnlyNonposRoots p := by
  intro p h
  have hinv := basisTransform_touchard_fallingFactorial_leftInverse p
  generalize basisTransform fallingFactorialPolynomial p = q at h hinv
  rcases eq_or_ne q 0 with rfl | hq0
  · exact Or.inl (by simp [← hinv])
  obtain ⟨hs, hr⟩ := h.resolve_left hq0
  have key (s : ℝ[X]) (hp : HasPosLeadingCoeff s) (hs : s.Splits) (hr : ∀ r ∈ s.roots, r ≤ 0) :
      HasOnlyNonposRoots (basisTransform touchard s) :=
    (touchardTransformPreservesPF (IsPFPolynomial.of_realRooted_nonneg
      ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hs).mpr ⟨hp, hr⟩).1
      hs)).hasOnlyNonposRoots
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hq0) with hneg | hpos
  · have := key (-q) (hasPosLeadingCoeff_neg hneg) hs.neg (by simpa [roots_neg] using hr)
    rw [show (-q : ℝ[X]) = (-1 : ℝ) • q by simp, basisTransform_smul, hinv] at this
    exact .of_neg (by simpa using this)
  · exact hinv ▸ key q hpos hs hr


end RealRooted

open Polynomial

namespace RealRooted

/-- **Brenti's falling-factorial theorem** (Brenti 1989, Theorem 2.4.2).  If the
falling-factorial transform of `p` has only nonpositive roots, then so does `p`. -/
theorem HasOnlyNonposRoots.of_basisTransform_fallingFactorial {p : ℝ[X]}
    (h : HasOnlyNonposRoots (basisTransform fallingFactorialPolynomial p)) :
    HasOnlyNonposRoots p :=
  brentiFallingFactorial h

end RealRooted
