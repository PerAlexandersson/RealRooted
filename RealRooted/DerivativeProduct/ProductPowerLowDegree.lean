module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.DerivativeProduct.Basic
import Mathlib.Algebra.Polynomial.Roots
/-!
# Universal source-root tests and their explicit polynomials

The bounded-degree tests are equivalent to universal tests over source-root multisets of
the prescribed cardinality, counting repetitions. The quadratic and cubic images have the
parameterized formulas used by a later exact quantifier-elimination interface; no sampled
test or numerical root calculation is involved.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
algebraic decision procedure.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Bounded-degree preservation is equivalent to universal tests on monic products of
linear factors, retaining repeated source roots as multiset occurrences. -/
theorem derivProductPowMap_degree_tests_iff {w g : ℝ[X]} {c : ℕ → ℝ}
    {J : Set ℝ} (n : ℕ) :
    (∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ n →
      IsRealRootedIn univ (derivProductPowMap w c g p)) ↔
    ∀ m : Multiset ℝ, (∀ r ∈ m, r ∈ J) → m.card ≤ n → IsRealRootedIn univ
      (derivProductPowMap w c g (m.map fun r ↦ X - C r).prod) := by
  constructor
  · intro h m hm hcard
    exact h _ (IsRealRootedIn.multiset_prod_X_sub_C hm)
      (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])
  · intro h p hp hpd
    rw [hp.splits.eq_prod_roots, linearMap_C_mul]
    exact (h p.roots (fun r hr ↦ hp.mem_of_mem_roots hr)
      (by rwa [← hp.splits.natDegree_eq_card_roots])).C_mul
      (leadingCoeff_ne_zero.mpr hp.ne_zero)

/-- The parameterized quadratic image is `G₂ - (r+s)g + rs`. -/
theorem assocProduct_levels_eq (a : ℝ) (w g : ℝ[X]) (r s : ℝ) :
    assocProduct a w (g - C r) (g - C s) = assocProduct a w g g -
      C (r + s) * g + C (r * s) := by
  have hp : (X - C r) * (X - C s) =
      (X ^ 2 - C (r + s) * X + C (r * s) : ℝ[X]) := by
    simp only [map_add, map_mul]
    ring
  have hX : derivProductPowMap w (assocCoeff a (w.coeff 2)) g X = g := by
    simpa only [pow_one, derivProductPow_one (assocCoeff_zero _ _)] using
      (derivProductPowMap_X_pow (w := w) (c := assocCoeff a (w.coeff 2)) (g := g) 1)
  have hi := congrArg (derivProductPowMap w (assocCoeff a (w.coeff 2)) g) hp
  simpa only [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _),
    map_add (derivProductPowMap w (assocCoeff a (w.coeff 2)) g),
    map_sub (derivProductPowMap w (assocCoeff a (w.coeff 2)) g),
    linearMap_C_mul, derivProductPowMap_C, derivProductPowMap_X_pow,
    derivProductPow_succ, derivProductPow_one (assocCoeff_zero _ _),
    derivProductPow_zero, derivProduct_one_right_of_zero_eq_one (assocCoeff_zero _ _),
    hX, assocProduct] using hi

/-- The parameterized cubic image is
`G₃ - (r+s+t)G₂ + (rs+rt+st)g - rst`. -/
theorem assocProduct_three_levels_eq (a : ℝ) (w g : ℝ[X]) (r s t : ℝ) :
    assocProduct a w (g - C r) (assocProduct a w (g - C s) (g - C t)) =
      assocProduct a w g (assocProduct a w g g) -
        C (r + s + t) * assocProduct a w g g + C (r * s + r * t + s * t) * g -
        C (r * s * t) := by
  have hp : (X - C r) * ((X - C s) * (X - C t)) =
      (X ^ 3 - C (r + s + t) * X ^ 2 + C (r * s + r * t + s * t) * X -
        C (r * s * t) : ℝ[X]) := by
    simp only [map_add, map_mul]
    ring
  have hX : derivProductPowMap w (assocCoeff a (w.coeff 2)) g X = g := by
    simpa only [pow_one, derivProductPow_one (assocCoeff_zero _ _)] using
      (derivProductPowMap_X_pow (w := w) (c := assocCoeff a (w.coeff 2)) (g := g) 1)
  have hi := congrArg (derivProductPowMap w (assocCoeff a (w.coeff 2)) g) hp
  simpa only [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _),
    map_add (derivProductPowMap w (assocCoeff a (w.coeff 2)) g),
    map_sub (derivProductPowMap w (assocCoeff a (w.coeff 2)) g),
    linearMap_C_mul, derivProductPowMap_C, derivProductPowMap_X_pow,
    derivProductPow_succ, derivProductPow_one (assocCoeff_zero _ _),
    derivProductPow_zero, derivProduct_one_right_of_zero_eq_one (assocCoeff_zero _ _),
    hX, assocProduct] using hi

end RealRooted
