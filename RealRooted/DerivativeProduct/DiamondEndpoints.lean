module

import RealRooted.DerivativeProduct.BetaCorners
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaEndpoints
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
import Mathlib.Tactic

/-!
# The diamond endpoint identity

Multiplication of both inputs by `X + 1`, followed by multiplication of the output by `X`,
agrees with multiplication of both inputs by `X`, followed by multiplication by `X + 1`.
We specialize the generalized endpoint identity and affine-corner comparison at `β = 1`.

Source: RealRooted issue #2368, Lemma 1.
-/

public section

open Polynomial Finset Set

namespace RealRooted

/-- The diamond endpoint identity, valid for arbitrary polynomials (issue #2368, Lemma 1). -/
theorem X_mul_betaProduct_one_X_add_one_mul (u v : ℝ[X]) :
    X * betaProduct 1 ((X + 1) * u) ((X + 1) * v) =
      (X + 1) * betaProduct 1 (X * u) (X * v) := by
  have h0 := betaProduct_endpoint_mul (β := 1) (e := 0) zero_lt_one (Or.inl rfl) u v
  have h1 := betaProduct_endpoint_mul (β := 1) (e := 1) zero_lt_one (Or.inr rfl) u v
  norm_num at h0 h1
  rw [h0, h1]
  ring

/-- Positive leading coefficients are preserved by diamond multiplication. -/
theorem HasPosLeadingCoeff.betaProduct_one {u v : ℝ[X]}
    (hu : HasPosLeadingCoeff u) (hv : HasPosLeadingCoeff v) :
    HasPosLeadingCoeff (betaProduct 1 u v) :=
  hu.betaProduct zero_lt_one hv

/-- Moving one root in each input to zero gives a common upper interlacer for all four
corners and their convex combinations (issue #2368, Lemma 2). -/
theorem strictInterl_betaProduct_one_affine_mul_X_mul {u v : ℝ[X]} {a b : ℝ}
    (hu : IsRealRootedIn (Icc (-1) 0) u) (hv : IsRealRootedIn (Icc (-1) 0) v)
    (hupos : HasPosLeadingCoeff u) (hvpos : HasPosLeadingCoeff v)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictInterl (betaProduct 1 ((X + C a) * u) ((X + C b) * v))
      (betaProduct 1 (X * u) (X * v)) := by
  exact strictInterl_betaProduct_affine_mul_X_mul zero_lt_one le_rfl hu hv hupos hvpos ha hb

end RealRooted
