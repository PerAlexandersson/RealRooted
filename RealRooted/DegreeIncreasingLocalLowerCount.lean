module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import RealRooted.RootContinuity
import Mathlib.Tactic

/-!
# Issue #42: degree-increasing per-root multiplicity lower counts

This file proves the honest degree-*increasing* analytic input for the issue #42
count-equality route.

For `f g : ℝ[X]` with `f.Splits` and `f.natDegree < g.natDegree`, and every
`ρ > 0`, there is a threshold `δ > 0` such that for all `0 < μ < δ` for which
`f + C μ * g` splits, every root `a` of `f`, counted with multiplicity, has at
least that many roots of `f + C μ * g` within `ρ` of `a`.

Although the degree jumps across the endpoint `μ = 0`, this is an instance of the
Rouché disc count
`Polynomial.eventually_forall_count_roots_le_card_filter_abs_sub_lt_of_tendsto_coeff`:
a disc count around a root of `f` does not see the roots of `f + C μ * g` that
escape to infinity as `μ → 0`.
-/

public section

open Polynomial

namespace RealRooted

/-- **Degree-increasing per-root multiplicity lower counts.**

For `f.Splits` and `f.natDegree < g.natDegree`, every root `a` of `f`, counted
with multiplicity, is eventually accounted for by at least that many roots of
`f + C μ * g` within `ρ` of `a`, for all small positive `μ` making the member
split. -/
theorem degreeIncreasing_local_lower_count {f g : ℝ[X]}
    (hf : f.Splits) (hlt : f.natDegree < g.natDegree)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ → μ < δ → (f + C μ * g).Splits →
      ∀ a ∈ f.roots.toFinset,
        f.roots.count a ≤
          ((f + C μ * g).roots.filter (fun q => |q - a| < ρ)).card := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_count_roots_le_card_filter_abs_sub_lt_of_tendsto_coeff
      (p := fun μ => f + C μ * g) (l := nhds 0)
      (fun μ => natDegree_add_le_of_degree_le hlt.le (natDegree_C_mul_le _ _)) hlt.le
      (fun k => by simpa using
        (by fun_prop : Continuous fun μ : ℝ => f.coeff k + μ * g.coeff k).tendsto 0)
      hf hρ)
  exact ⟨δ, hδ, fun μ hμ hμδ => h (by rwa [Real.dist_eq, sub_zero, abs_of_pos hμ])⟩

end RealRooted
