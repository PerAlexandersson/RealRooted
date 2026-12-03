module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.Basic.Coefficients
import RealRooted.DerivativeProduct.ProductPowerCriticalPoints
import RealRooted.DerivativeProduct.ProductPowerNegation
import Mathlib.Tactic

import Mathlib.Algebra.Polynomial.Roots
/-!
# The negative-leading critical-point criterion

Negation of the kernel and source gives the other leading sign in the critical-point
refinement of
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
unpublished manuscript.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The degree-two critical-point criterion for negative-leading kernels. In odd degree the
endpoint levels have the reversed order; even degree has no endpoint-order restriction. -/
theorem derivProductPowMap_realRooted_iff_critical_points_neg
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.leadingCoeff < 0) (hd : 2 ≤ g.natDegree)
    (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v)
    (hcrit : ∀ x ∈ g.derivative.roots, x ∈ Icc u v)
    (hpar : Even g.natDegree ∨ (Odd g.natDegree ∧ g.eval v ≤ g.eval u)) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  have hpos : HasPosLeadingCoeff (-g) := by
    change 0 < (-g).leadingCoeff
    rwa [leadingCoeff_neg, neg_pos]
  have hi := derivProductPowMap_realRooted_iff_critical_points ha hw hA hpos
    (by simpa only [natDegree_neg] using hd)
    (hJ.preimage_anti (fun _ _ h ↦ neg_le_neg h)) huv hW
    (fun x hx ↦ hcrit x (by simpa only [derivative_neg, roots_neg] using hx))
    (by simpa only [natDegree_neg, eval_neg, neg_le_neg_iff] using hpar)
  rw [derivProductPowMap_realRooted_neg_iff,
    derivProductPowMap_realRooted_neg_degree_iff] at hi
  exact hi

end RealRooted
