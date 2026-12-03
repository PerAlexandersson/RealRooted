module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerPairing
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
/-!
# Adjoining individually admissible source levels

A source class whose individual images are admissible can be removed before pairing the
remaining classes. This is the reduction used in the critical-point refinement of
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
unpublished manuscript.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Adjoining source levels whose images are admissible fixed factors preserves the
all-degree property. The remaining source need not be an interval. -/
theorem isRealRootedIn_derivProductPowMap_of_admissible_levels
    {a : ℝ} {w g : ℝ[X]} {J K : Set ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hgood : ∀ r ∈ J, r ∉ K → IsRealRootedIn {x | w.eval x ≤ 0} (g - C r))
    (hrest : ∀ p : ℝ[X], IsRealRootedIn K p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  have h : ∀ q : ℝ[X], IsRealRootedIn K q → IsRealRootedIn univ
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (p * q)) := by
    refine IsRealRootedIn.induction_on_X_sub_C (P := fun f ↦
      ∀ q : ℝ[X], IsRealRootedIn K q → IsRealRootedIn univ
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (f * q))) ?_ ?_ hp
    · intro b hb q hq
      rw [linearMap_C_mul]
      exact (hrest q hq).C_mul hb
    · intro r hr p _ ih q hq
      by_cases hrK : r ∈ K
      · rw [mul_assoc, mul_left_comm (X - C r) p q]
        exact ih _ ((IsRealRootedIn.X_sub_C hrK).mul hq)
      · rw [mul_assoc, derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _)]
        exact assocProduct_isRealRootedIn_univ ha hw hA (hgood r hr hrK) (ih q hq)
  simpa only [mul_one] using h 1 IsRealRootedIn.one

/-- Two remaining source classes suffice for degree-two tests after adjoining any number
of individually admissible levels. -/
theorem isRealRootedIn_derivProductPowMap_of_two_classes
    {a : ℝ} {w g : ℝ[X]} {J K : Set ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hK : K ⊆ J) (color : ℝ → Fin 2)
    (hgood : ∀ r ∈ J, r ∉ K → IsRealRootedIn {x | w.eval x ≤ 0} (g - C r))
    (hpair : ∀ r ∈ K, ∀ s ∈ K, color r = color s →
      IsRealRootedIn {x | w.eval x ≤ 0} (assocProduct a w (g - C r) (g - C s)))
    (htest : ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) :=
  isRealRootedIn_derivProductPowMap_of_admissible_levels ha hw hA hgood
    (fun _ hq ↦ isRealRootedIn_derivProductPowMap_of_finite_partition ha hw hA color hpair
      (fun f hf hfd ↦ htest f (hf.mono hK) hfd) hq) hp

end RealRooted
