module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
import RealRooted.RootContinuity
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

/-!
# Same-degree per-root multiplicity lower counts

This file proves a *multiplicity-aware* root-continuity input for the issue #42
route.  For a real polynomial family member `p0 = f + C μ0 * g` that splits and
nearby members `pnu = f + C ν * g` that split, every root `a` of `p0`, counted
with multiplicity, is eventually accounted for by at least that many roots of
`pnu` in a small ball around `a`.

The main theorems are
`RealRooted.eventually_forall_root_count_le_card_filter_near_of_continuous_coeff`
and `RealRooted.exists_eps_forall_root_count_le_card_filter_near`, whose
conclusion is exactly the per-root lower-count hypothesis consumed by
`Multiset.card_filter_gt_eq_of_forall_le_count_and_card_eq`.  Both are
instances of the Rouché disc count
`Polynomial.eventually_forall_count_roots_le_card_filter_abs_sub_lt_of_tendsto_coeff`,
which needs no same-degree hypothesis: a disc count ignores roots escaping to
infinity.

## Harvesting into the matching bridge

To feed the finite matching step, instantiate
`Multiset.card_filter_gt_eq_of_forall_le_count_and_card_eq` with
`s := (f + C μ0 * g).roots`, `t := (f + C ν * g).roots`, and `δ := ρ`; the
`hcount` hypothesis is then supplied verbatim by the conclusion of
`exists_eps_forall_root_count_le_card_filter_near` (after shrinking `ρ` to the
separation radius from `Multiset.exists_pos_lt_and_two_mul_le_abs_sub_toFinset`).
The remaining `hcard` and separation hypotheses are purely finite.

The file also keeps the explicit Taylor-coefficient formula
`RealRooted.coeff_taylor_eq_sum_range_of_natDegree_le`.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace RealRooted

noncomputable section

/-! ### Taylor coefficients -/

/-- A bounded-degree Taylor coefficient as an explicit finite linear
combination of the original coefficients. -/
lemma coeff_taylor_eq_sum_range_of_natDegree_le
    (p : ℝ[X]) (a : ℝ) (j n : ℕ) (hp : p.natDegree ≤ n) :
    (taylor a p).coeff j =
      ∑ k ∈ Finset.range (n + 1),
        (k.choose j : ℝ) * p.coeff k * a ^ (k - j) := by
  rw [taylor_coeff, hasseDeriv_apply, sum_def, eval_finsetSum]
  simp only [eval_monomial]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr ?_) fun k _ hk ↦ ?_
  · exact Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hp)
  · simp [notMem_support_iff.mp hk]

/-! ### Per-root lower counts -/

/-- **Per-root multiplicity lower counts for a continuous fixed-degree family.**

Suppose that `p` has coefficientwise-continuous coefficients, is uniformly
bounded by the base degree, and the base member splits. Then every base root, counted with
multiplicity, is represented by at least that many roots of every sufficiently
nearby splitting member in any prescribed neighborhood.

This form is useful at compactified parameter endpoints: after a fixed-degree
reflection, roots escaping to infinity become an ordinary multiple root at
zero, so no separate simple-root hypothesis is needed. -/
theorem eventually_forall_root_count_le_card_filter_near_of_continuous_coeff
    {T : Type*} [TopologicalSpace T] (p : T → ℝ[X]) {t : T} {n : ℕ}
    (hdegree : ∀ u, (p u).natDegree ≤ n)
    (hp0degree : (p t).natDegree = n)
    (hcoeff : ∀ i, Continuous fun u => (p u).coeff i)
    (hp0_split : (p t).Splits) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ u in 𝓝 t, (p u).Splits →
      ∀ a ∈ (p t).roots.toFinset,
        (p t).roots.count a ≤
          ((p u).roots.filter (fun q => |q - a| < ρ)).card :=
  eventually_forall_count_roots_le_card_filter_abs_sub_lt_of_tendsto_coeff hdegree hp0degree.le
    (fun i => (hcoeff i).tendsto t) hp0_split hρ

/-- **Per-root multiplicity lower counts for a same-degree family.**

Let `p0 = f + C μ0 * g` with `p0` splitting.  For every `ρ > 0` there
is an `ε > 0` such that for every `ν` with `|ν - μ0| < ε` for which
`pnu = f + C ν * g` splits and has the same `natDegree` as `p0`, every root `a`
of `p0`, counted with multiplicity, has at least that many roots of `pnu` within
`ρ` of `a`.  (The degree condition is not needed by the proof.)

The base parameter `μ0` is completely unconstrained.  The live #42 route uses
this same-degree theorem on positive parameter intervals via
`positiveParameter_local_lower_count`; the jumping endpoint is handled
separately by `degreeIncreasing_local_lower_count`. -/
theorem exists_eps_forall_root_count_le_card_filter_near
    {f g : ℝ[X]} {μ0 : ℝ}
    (hp0_split : (f + C μ0 * g).Splits)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℝ, |ν - μ0| < ε →
      (f + C ν * g).Splits →
      (f + C ν * g).natDegree = (f + C μ0 * g).natDegree →
      ∀ a ∈ (f + C μ0 * g).roots.toFinset,
        (f + C μ0 * g).roots.count a ≤
          ((f + C ν * g).roots.filter (fun q => |q - a| < ρ)).card := by
  have hdeg (ν : ℝ) : (f + C ν * g).natDegree ≤ max f.natDegree g.natDegree :=
    natDegree_add_le_of_degree_le (le_max_left _ _)
      ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_count_roots_le_card_filter_abs_sub_lt_of_tendsto_coeff hdeg (hdeg μ0)
      (fun k => by simpa using
        (by fun_prop : Continuous fun ν : ℝ => f.coeff k + ν * g.coeff k).tendsto μ0)
      hp0_split hρ)
  exact ⟨ε, hε, fun ν hν hsplit _ => h (by rwa [Real.dist_eq]) hsplit⟩

end

end RealRooted
