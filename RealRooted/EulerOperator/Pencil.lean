module

public import RealRooted.EulerOperator
import RealRooted.WagnerX.ProperPosition
import RealRooted.WagnerRightSum
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Derivative.Interlacing
import RealRooted.Derivative.Algebra

/-!
# Positive Euler pencils

Interlacing comparisons for positive shifts of the Euler operator
`theta p = X * p'` on polynomial PF families.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A positive Euler pencil lies in an interlacing relation with `X * f` for a
nonconstant polynomial-PF `f`. -/
theorem strictInterl_thetac_X_mul {f : ℝ[X]} (hf : IsPFPolynomial f)
    (hdeg : 1 ≤ f.natDegree) {c : ℝ} (hc : 0 < c) :
    StrictInterl (X * f.derivative + C c * f) (X * f) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hfs := (hf.ne_zero_and_splits hf0).2
  have hnn : HasNonnegCoeffs f := hf.hasNonnegCoeffs
  exact StrictInterl.add_of_right_of_posLeadingCoeff
    (by simpa using
      (derivative_interlaces_of_natDegree_ne_zero hfs (by lia)).toStrictInterl.mul_X_sub_C_both 0)
    (StrictInterl.C_mul_left (strictInterl_self_X_mul_of_nonneg hf0 hfs hnn) hc.ne')
    (hnn.derivative.X_mul.pos_leadingCoeff
      (mul_ne_zero X_ne_zero (derivative_ne_zero.mpr (by lia))))
    ((hasNonnegCoeffs_C_mul hc.le hnn).pos_leadingCoeff
      (mul_ne_zero (C_ne_zero.mpr hc.ne') hf0))

/-- A polynomial-PF `f` precedes every positive Euler pencil of `f` when its
degree is positive. -/
theorem strictInterl_self_thetac {f : ℝ[X]} (hf : IsPFPolynomial f)
    (hdeg : 1 ≤ f.natDegree) {c : ℝ} (hc : 0 < c) :
    StrictInterl f (X * f.derivative + C c * f) := by
  have hnn : HasNonnegCoeffs f := hf.hasNonnegCoeffs
  have hnn_thc : HasNonnegCoeffs (X * f.derivative + C c * f) :=
    HasNonnegCoeffs.add hnn.derivative.X_mul (hasNonnegCoeffs_C_mul hc.le hnn)
  exact strictInterl_of_strictInterl_X_mul_of_nonneg
    (strictInterl_thetac_X_mul hf hdeg hc) hnn hnn_thc

/-- A nonconstant polynomial PF member precedes its `thetaPlusOne` image. -/
theorem strictInterl_self_thetaPlusOne {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hdeg : 1 ≤ p.natDegree) : StrictInterl p (thetaPlusOne p) := by
  simpa [thetaPlusOne, theta] using strictInterl_self_thetac hp hdeg (c := 1) one_pos

/-- Positive Euler pencils are ordered by the scalar shift. -/
theorem strictInterl_thetaa_thetab {f : ℝ[X]} (hf : IsPFPolynomial f)
    (hdeg : 1 ≤ f.natDegree) {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    StrictInterl (X * f.derivative + C a * f) (X * f.derivative + C b * f) := by
  have hf0 : f ≠ 0 := by
    intro hzero
    simp_all
  have hnn : HasNonnegCoeffs f := hf.hasNonnegCoeffs
  set g := X * f.derivative + C b * f with hg
  have hfg : StrictInterl f g := strictInterl_self_thetac hf hdeg hb
  have hab0 : (0 : ℝ) < a - b := by linarith
  have hsum : StrictInterl (C (a - b) * f + g) g :=
    StrictInterl.add_of_right_of_posLeadingCoeff (StrictInterl.C_mul_left hfg hab0.ne')
      (StrictInterl.refl hfg.2.1.1 hfg.2.1.2)
      ((hasNonnegCoeffs_C_mul hab0.le hnn).pos_leadingCoeff
        (mul_ne_zero (C_ne_zero.mpr hab0.ne') hf0))
      ((HasNonnegCoeffs.add hnn.derivative.X_mul (hasNonnegCoeffs_C_mul hb.le hnn)).pos_leadingCoeff
        hfg.2.1.1)
  grind

/-- A nonconstant polynomial PF member lies to the left of its Euler
derivative. This includes the degree-one boundary case. -/
theorem strictInterl_self_theta_of_natDegree_ne_zero {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hdeg : p.natDegree ≠ 0) : StrictInterl p (theta p) := by
  have hp_ne : p ≠ 0 := by
    intro hzero
    simp_all
  have hp_splits : p.Splits := (hp.ne_zero_and_splits hp_ne).2
  have hp_pos : HasPosLeadingCoeff p :=
    hp.hasNonnegCoeffs.pos_leadingCoeff hp_ne
  have hder : StrictInterl p.derivative p :=
    (interlaces_derivative_of_pos_natDegree hp_ne hp_splits hp_pos (by lia)).toStrictInterl
  have hmul := strictInterl_mul_X_of_strictInterl_of_nonneg
    hder hp.hasNonnegCoeffs.derivative hp.hasNonnegCoeffs
  simpa [theta] using hmul

/-- A polynomial PF member lies to the left of its Euler derivative when its
degree is positive. -/
theorem strictInterl_self_theta {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hdeg : 1 ≤ p.natDegree) : StrictInterl p (theta p) := by
  exact strictInterl_self_theta_of_natDegree_ne_zero hp (by lia)

end RealRooted
