module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# Negating the kernel and the source

Negation of the kernel is the same as precomposition of the source polynomial by `-X`.
This transports interval criteria between the two leading signs, as used in the
critical-point refinement of
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
unpublished manuscript.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Negating the kernel precomposes the input by `-X`. -/
theorem derivProductPowMap_neg {w g : ℝ[X]} {c : ℕ → ℝ} (p : ℝ[X]) :
    derivProductPowMap w c (-g) p = derivProductPowMap w c g (p.comp (-X)) := by
  have heq : derivProductLinearMap w c (-g) = -derivProductLinearMap w c g := by
    apply LinearMap.ext
    intro q
    change derivProduct w c (-g) q = -derivProduct w c g q
    rw [show -g = C (-1) * g by simp, derivProduct_C_mul_left]
    simp only [map_neg, map_one, neg_one_mul]
  rw [derivProductPowMap_eq_aeval, derivProductPowMap_eq_aeval,
    aeval_comp, aeval_neg, aeval_X, heq]

/-- The all-degree preservation property is invariant under simultaneously negating the
kernel and the source interval. -/
theorem derivProductPowMap_realRooted_neg_iff {w g : ℝ[X]} {c : ℕ → ℝ} {J : Set ℝ} :
    (∀ p : ℝ[X], IsRealRootedIn ((fun x ↦ -x) ⁻¹' J) p →
      IsRealRootedIn univ (derivProductPowMap w c (-g) p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → IsRealRootedIn univ (derivProductPowMap w c g p) := by
  constructor
  · intro h p hp
    have hi := h _ hp.comp_neg_X
    rw [derivProductPowMap_neg, comp_assoc, neg_comp, X_comp, neg_neg, comp_X] at hi
    exact hi
  · intro h p hp
    rw [derivProductPowMap_neg]
    apply h
    have hi := hp.comp_neg_X
    exact hi.mono fun x hx ↦ by simpa only [mem_preimage, neg_neg] using hx

/-- Negating the kernel and source preserves each bounded-degree test. -/
theorem derivProductPowMap_realRooted_neg_degree_iff
    {w g : ℝ[X]} {c : ℕ → ℝ} {J : Set ℝ} (n : ℕ) :
    (∀ p : ℝ[X], IsRealRootedIn ((fun x ↦ -x) ⁻¹' J) p → p.natDegree ≤ n →
      IsRealRootedIn univ (derivProductPowMap w c (-g) p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ n →
      IsRealRootedIn univ (derivProductPowMap w c g p) := by
  have hd (p : ℝ[X]) : (p.comp (-X)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  constructor
  · intro h p hp hpd
    have hi := h _ hp.comp_neg_X (by rw [hd]; exact hpd)
    rwa [derivProductPowMap_neg, comp_assoc, neg_comp, X_comp, neg_neg, comp_X] at hi
  · intro h p hp hpd
    rw [derivProductPowMap_neg]
    apply h _ (hp.comp_neg_X.mono fun x hx ↦ by
      simpa only [mem_preimage, neg_neg] using hx)
    rwa [hd]

end RealRooted
