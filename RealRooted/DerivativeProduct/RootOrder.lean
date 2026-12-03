module

public import RealRooted.FiniteFreeRootCount
import RealRooted.RootOrder
public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import RealRooted.DerivativeProduct.DiamondInterlacing
import RealRooted.DerivativeProduct.DiamondRecurrence

/-!
# Fixed-factor root monotonicity for Poisson and diamond products

The output degree is the sum of the factor degrees, independently of the source degree.
These are the fixed-factor monotonicity statements of RealRooted issue #2367.
-/

public section

open Polynomial Set

namespace RealRooted

/-- A fixed admissible Poisson factor preserves coordinatewise root order, including
constant sources and repeated roots. -/
theorem RootwiseLE.starC {c : ℝ} {p f h : ℝ[X]} (hfh : RootwiseLE f h)
    (hp : Poisson.IsAdmissible c p) (hf : f ≠ 0) (hh : h ≠ 0)
    (hfs : f.Splits) (hhs : h.Splits) :
    RootwiseLE (Poisson.starC c p f) (Poisson.starC c p h) := by
  apply hfh.map_of_degree hf hh hfs hhs rfl
    (n := p.natDegree + f.natDegree)
  · intro q hq hqd
    rw [Poisson.natDegree_starC hp.1 hq, hqd]
  · intro q r _ _ hqr
    exact hp.strictInterl_starC hqr
  · intro a q
    exact Poisson.starC_C_mul_right c a p q

/-- A fixed interval-rooted diamond factor preserves coordinatewise root order.
No positivity or simplicity assumption on the source roots is required. -/
theorem RootwiseLE.betaProduct_one {p f h : ℝ[X]} (hfh : RootwiseLE f h)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hf : f ≠ 0) (hh : h ≠ 0)
    (hfs : f.Splits) (hhs : h.Splits) :
    RootwiseLE (betaProduct 1 p f) (betaProduct 1 p h) := by
  apply hfh.map_of_degree hf hh hfs hhs rfl
    (n := p.natDegree + f.natDegree)
  · intro q hq hqd
    rw [natDegree_betaProduct_one hp.ne_zero hq, hqd]
  · intro q r _ _ hqr
    exact hqr.betaProduct_one hp
  · intro a q
    exact betaProduct_C_mul_right 1 a p q

end RealRooted
