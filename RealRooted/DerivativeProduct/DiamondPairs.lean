module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.WeightedSum
import RealRooted.DerivativeProduct.BetaPairs

/-!
# Diamond products of two interlacing pairs

The diamond product is the generalized diamond product at `β = 1`, so the two-pair theorem
of `BetaPairs`, proved there from the endpoint-replacement expansion, specializes to it.

Source: RealRooted issue #2368, Theorem 3 and formula (4).
-/

public section

open Polynomial Set

namespace RealRooted

/-- Diamond multiplication distributes over a weighted sum in the right input. -/
theorem betaProduct_one_weightedSum_right (f : ℝ[X]) (l : List (ℝ × ℝ[X])) :
    betaProduct 1 f (weightedSum l) =
      weightedSum (l.map fun ap => (ap.1, betaProduct 1 f ap.2)) :=
  betaProduct_weightedSum_right 1 f l

/-- Diamond multiplication distributes over a weighted sum in the left input. -/
theorem betaProduct_one_weightedSum_left (l : List (ℝ × ℝ[X])) (p : ℝ[X]) :
    betaProduct 1 (weightedSum l) p =
      weightedSum (l.map fun ap => (ap.1, betaProduct 1 ap.2 p)) :=
  betaProduct_weightedSum_left 1 l p

/-- Diamond products preserve two equal-degree interlacing pairs rooted in `[-1, 0]`.
The two pairs may have different degrees, including zero; repeated and endpoint roots
are allowed (issue #2368, Theorem 3). -/
theorem StrictInterl.betaProduct_one_of_two_pairs {f h p q : ℝ[X]}
    (hfh : StrictInterl f h) (hpq : StrictInterl p q)
    (hdeg : f.natDegree = h.natDegree) (hpdeg : p.natDegree = q.natDegree)
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hq : IsRealRootedIn (Icc (-1 : ℝ) 0) q)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hppos : HasPosLeadingCoeff p) (hqpos : HasPosLeadingCoeff q) :
    StrictInterl (betaProduct 1 f p) (betaProduct 1 h q) :=
  hfh.betaProduct_of_two_pairs one_pos le_rfl hpq hdeg hpdeg hf hh hp hq hfpos hhpos hppos hqpos

end RealRooted
