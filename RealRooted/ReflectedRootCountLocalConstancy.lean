module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.RootContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Root-count local constancy through degree drops

Along a split affine family `f + C η * g`, `η ∈ [0, μ]`, whose members never vanish at the
endpoints of a bounded open interval, the number of roots in that interval is constant, even
if the degree of the family drops.  This is the Rouché disc count
`Polynomial.card_roots_filter_Ioo_eq_of_preconnectedSpace`: a disc count does not see roots
escaping to infinity, so no reflection or constant-degree normalization is needed.
-/

public section

open Polynomial

namespace RealRooted

/-- Root counts in any bounded open interval are constant along a split affine
family whose interval endpoints stay root-free, even if its degree drops. -/
theorem rightFamily_card_roots_Ioo_eq_zero_param_of_degree_bound
    {f g : ℝ[X]} {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ) {N : ℕ}
    (hN : ∀ η ∈ Set.Icc (0 : ℝ) μ, (f + C η * g).natDegree ≤ N)
    (haroot : ∀ η ∈ Set.Icc (0 : ℝ) μ, ¬ (f + C η * g).IsRoot a)
    (hsplit : ∀ η ∈ Set.Icc (0 : ℝ) μ, (f + C η * g).Splits)
    (hbroot : ∀ η ∈ Set.Icc (0 : ℝ) μ, ¬ (f + C η * g).IsRoot b) :
    ((f + C μ * g).roots.filter (fun r ↦ a < r ∧ r < b)).card =
      (f.roots.filter (fun r ↦ a < r ∧ r < b)).card := by
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := μ))
  simpa using card_roots_filter_Ioo_eq_of_preconnectedSpace
    (p := fun η : Set.Icc (0 : ℝ) μ => f + C (η : ℝ) * g) (fun η => hN η η.2)
    (fun k => by simpa using (by fun_prop : Continuous fun η : Set.Icc (0 : ℝ) μ =>
      f.coeff k + η * g.coeff k))
    (fun η => hsplit η η.2) hab.le (fun η => haroot η η.2) (fun η => hbroot η η.2)
    ⟨μ, hμ.le, le_rfl⟩ ⟨0, le_rfl, hμ.le⟩

/-- Root counts in `(0, b)` are constant along a split affine family when the
family stays nonzero at both interval endpoints, even if its degree drops. -/
theorem rightFamily_card_roots_Ioo_zero_eq_zero_param_of_degree_bound
    {f g : ℝ[X]} {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) {N : ℕ}
    (hN : ∀ η ∈ Set.Icc (0 : ℝ) μ, (f + C η * g).natDegree ≤ N)
    (hzero : ∀ η ∈ Set.Icc (0 : ℝ) μ, (f + C η * g).coeff 0 ≠ 0)
    (hsplit : ∀ η ∈ Set.Icc (0 : ℝ) μ, (f + C η * g).Splits)
    (hbroot : ∀ η ∈ Set.Icc (0 : ℝ) μ, ¬ (f + C η * g).IsRoot b) :
    ((f + C μ * g).roots.filter (fun r ↦ 0 < r ∧ r < b)).card =
      (f.roots.filter (fun r ↦ 0 < r ∧ r < b)).card :=
  rightFamily_card_roots_Ioo_eq_zero_param_of_degree_bound hb hμ hN
    (fun η hη h => hzero η hη (by rwa [coeff_zero_eq_eval_zero])) hsplit hbroot

/-- Root counts in a bounded open interval are constant along a split affine
family whose endpoints stay root-free, with the common degree bound inferred
from the two endpoint polynomials. -/
theorem rightFamily_card_roots_Ioo_eq_zero_param
    {f g : ℝ[X]} {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ)
    (haroot : ∀ η ∈ Set.Icc (0 : ℝ) μ, ¬ (f + C η * g).IsRoot a)
    (hsplit : ∀ η ∈ Set.Icc (0 : ℝ) μ, (f + C η * g).Splits)
    (hbroot : ∀ η ∈ Set.Icc (0 : ℝ) μ, ¬ (f + C η * g).IsRoot b) :
    ((f + C μ * g).roots.filter (fun r ↦ a < r ∧ r < b)).card =
      (f.roots.filter (fun r ↦ a < r ∧ r < b)).card := by
  refine rightFamily_card_roots_Ioo_eq_zero_param_of_degree_bound
    (N := max f.natDegree g.natDegree) hab hμ (fun η _ => ?_) haroot hsplit hbroot
  exact Polynomial.natDegree_add_le_of_degree_le (le_max_left _ _)
    ((Polynomial.natDegree_C_mul_le _ _).trans (le_max_right _ _))

end RealRooted
