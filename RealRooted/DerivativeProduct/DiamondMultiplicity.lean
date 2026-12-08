module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.DiamondEndpointCharacters
import RealRooted.DerivativeProduct.BetaMultiplicity
import RealRooted.Derivative.Algebra
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic

/-!
# The multiplicity at zero of a diamond product

For polynomials with nonnegative coefficients, the least nonzero term of their diamond
product has exponent the maximum of the two least exponents. Sign normalization extends
this to any two kernels rooted in `[-1, 0]`. Both input root hypotheses are essential.
The proofs specialize the general parameter-dependent results in `BetaMultiplicity`.

Source: endpoint multiplicity consequence of the diamond formula, RealRooted issue #2363.
-/

public section

open Polynomial Finset Set

namespace RealRooted

/-- With nonnegative coefficients, zero has the maximum of the input multiplicities in a
nonzero diamond product. No splitting hypothesis is needed. -/
theorem HasNonnegCoeffs.rootMultiplicity_betaProduct_one_zero {f g : ℝ[X]}
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (betaProduct 1 f g).rootMultiplicity 0 = max (f.rootMultiplicity 0) (g.rootMultiplicity 0) :=
  hf.rootMultiplicity_betaProduct_zero one_pos hg hf0 hg0

/-- For nonzero split inputs with nonpositive roots, the diamond product has the maximum
input multiplicity at zero. Leading signs are arbitrary. -/
theorem rootMultiplicity_betaProduct_one_zero {f g : ℝ[X]}
    (hf : IsRealRootedIn (Iic 0) f) (hg : IsRealRootedIn (Iic 0) g) :
    (betaProduct 1 f g).rootMultiplicity 0 = max (f.rootMultiplicity 0) (g.rootMultiplicity 0) :=
  rootMultiplicity_betaProduct_zero one_pos hf hg

/-- Reflection about the midpoint of `[-1, 0]` commutes with the diamond product. -/
theorem betaProduct_one_comp_neg_X_sub_one (f g : ℝ[X]) :
    (betaProduct 1 f g).comp (C (-1) * X + C (-1)) =
      betaProduct 1 (f.comp (C (-1) * X + C (-1)))
        (g.comp (C (-1) * X + C (-1))) :=
  betaProduct_comp_neg_X_sub_one 1 f g

/-- At the left endpoint of `[-1, 0]`, a diamond product has the maximum input multiplicity.
Both inputs are assumed rooted in the interval, and either leading sign is allowed. -/
theorem rootMultiplicity_betaProduct_one_neg_one {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1) 0) f) (hg : IsRealRootedIn (Icc (-1) 0) g) :
    (betaProduct 1 f g).rootMultiplicity (-1) =
      max (f.rootMultiplicity (-1)) (g.rootMultiplicity (-1)) :=
  rootMultiplicity_betaProduct_neg_one one_pos hf hg

end RealRooted
