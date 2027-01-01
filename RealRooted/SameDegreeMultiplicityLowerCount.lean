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

The file also keeps Taylor-shift and coefficient-division bookkeeping lemmas
from an earlier coefficient-bound proof of these results.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace RealRooted

noncomputable section

/-! ### Shift (Taylor) bookkeeping -/

/-
Shifting the variable by `a` shifts every root of `p` by `-a`.
-/
lemma roots_taylor (a : ℝ) (p : ℝ[X]) :
    (taylor a p).roots = p.roots.map (fun r => r - a) := by
  simpa [taylor_apply] using roots_comp_C_mul_X_add_C p 1 a isUnit_one

/-- The number of roots of `p` within `ρ` of `a` equals the number of roots of
the shifted polynomial `taylor a p` within `ρ` of `0`. -/
lemma card_filter_roots_near_eq_taylor (a ρ : ℝ) (p : ℝ[X]) :
    ((taylor a p).roots.filter (fun r => |r| < ρ)).card =
      (p.roots.filter (fun q => |q - a| < ρ)).card := by
  rw [roots_taylor, Multiset.filter_map, Multiset.card_map]
  rfl

/-! ### Coefficient division recursion -/

/-
**Coefficient division bound.**  If `R = N * F` with `|F.coeff 0| ≥ φ > 0`
and every coefficient of `F` bounded by `CF`, then the coefficients of `N` up to
its degree are controlled by a uniform bound in the coefficients of `R`.  This
is the quantitative heart of the multiplicity argument.
-/
lemma abs_coeff_le_of_mul {F N : ℝ[X]} {CF δ φ : ℝ}
    (hφ : 0 < φ) (hF0 : φ ≤ |F.coeff 0|)
    (hCF : ∀ j, |F.coeff j| ≤ CF)
    (hR : ∀ j, j ≤ N.natDegree → |(N * F).coeff j| ≤ δ) :
    ∀ k, k ≤ N.natDegree → |N.coeff k| ≤ (δ / φ) * (1 + CF / φ) ^ k := by
  have hCF0 : 0 ≤ CF := (hφ.trans_le (hF0.trans (hCF 0))).le
  have hN : ∀ k, k ≤ N.natDegree →
      φ * |N.coeff k| ≤ δ + CF * ∑ i ∈ Finset.range k, |N.coeff i| := by
    intro k hk
    have hexpand : (N * F).coeff k - ∑ i ∈ Finset.range k, N.coeff i * F.coeff (k - i) =
        N.coeff k * F.coeff 0 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ]
    have h3 : |N.coeff k * F.coeff 0| ≤ δ + CF * ∑ i ∈ Finset.range k, |N.coeff i| := by
      rw [← hexpand, Finset.mul_sum]
      refine (abs_sub _ _).trans (add_le_add (hR k hk) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hCF _) (abs_nonneg _)
    rw [abs_mul] at h3; nlinarith [abs_nonneg (N.coeff k)]
  have hU : ∀ k, k ≤ N.natDegree →
      δ + CF * ∑ i ∈ Finset.range k, |N.coeff i| ≤ δ * (1 + CF / φ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h2 : CF * |N.coeff k| ≤ CF / φ * (δ + CF * ∑ i ∈ Finset.range k, |N.coeff i|) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hφ]
        nlinarith [hN k (by lia)]
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right (ih (by lia)) (by positivity : 0 ≤ 1 + CF / φ)]
  intro k hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hφ]
  nlinarith [hN k hk, hU k hk]

lemma abs_coeff_zero_prod_X_sub_C (s : Multiset ℝ) :
    |((s.map (fun w => X - C w)).prod).coeff 0| = (s.map (fun w => |w|)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_coeff_zero, abs_mul, ih,
        Multiset.map_cons, Multiset.prod_cons]
      congr 1
      rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_neg]

lemma pow_card_le_prod_abs (s : Multiset ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ w ∈ s, b ≤ |w|) :
    b ^ s.card ≤ (s.map (fun w => |w|)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a t))
        (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)) (pow_nonneg hb _)
        (abs_nonneg a)

/-
Coefficients of the Taylor shift of `f + C ν * g` are affine in `ν`.
-/
lemma coeff_taylor_add_C_mul (a ν : ℝ) (f g : ℝ[X]) (j : ℕ) :
    (taylor a (f + C ν * g)).coeff j
      = (taylor a f).coeff j + ν * (taylor a g).coeff j := by
  rw [taylor_apply, taylor_apply, taylor_apply, add_comp, mul_comp, C_comp, coeff_add,
    coeff_C_mul]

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

/-- Taylor coefficients vary continuously in every coefficientwise-continuous
uniformly bounded-degree polynomial family. -/
theorem continuousAt_coeff_taylor_of_continuousAt_coeff
    {T : Type*} [TopologicalSpace T] (p : T → ℝ[X]) {t : T} {n : ℕ}
    (hdegree : ∀ u, (p u).natDegree ≤ n)
    (hcoeff : ∀ i, ContinuousAt (fun u => (p u).coeff i) t)
    (a : ℝ) (j : ℕ) :
    ContinuousAt (fun u => (taylor a (p u)).coeff j) t := by
  simp_rw [coeff_taylor_eq_sum_range_of_natDegree_le _ a j n (hdegree _)]
  exact tendsto_finsetSum _ fun k _ => (continuousAt_const.mul (hcoeff k)).mul continuousAt_const

/-
If `j` is below the multiplicity of `a` as a root of `p ≠ 0`, then the
`j`-th coefficient of the Taylor shift `taylor a p` vanishes.  (Equivalently,
`X ^ (count a) ∣ taylor a p`.)
-/
lemma coeff_taylor_eq_zero_of_lt_count {p : ℝ[X]} {a : ℝ} {j : ℕ}
    (hj : j < p.roots.count a) : (taylor a p).coeff j = 0 := by
  set m := p.roots.count a with hm
  have h_div : (X - C a) ^ m ∣ p := by rw [hm, count_roots]; exact pow_rootMultiplicity_dvd p a
  obtain ⟨q, hq⟩ := h_div
  have hXa : (X - C a).comp (X + C a) = (X : ℝ[X]) := by rw [sub_comp, X_comp, C_comp]; ring
  have htay : taylor a p = X ^ m * taylor a q := by
    conv_lhs => rw [hq]
    rw [taylor_apply, taylor_apply, mul_comp, pow_comp, hXa]
  rw [htay, coeff_X_pow_mul', ite_eq_right (not_le.mpr hj)]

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
