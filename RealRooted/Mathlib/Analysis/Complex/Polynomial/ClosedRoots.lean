/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Closed conditions on roots of polynomial limits

Pointwise limits of complex polynomials of bounded degree preserve any closed
condition satisfied by all roots of the approximating polynomials
(`Polynomial.roots_mem_of_eventually_of_tendsto_eval`, along any nontrivial filter).
Coefficientwise convergence in bounded degree gives such pointwise convergence
(`Polynomial.tendsto_eval_of_tendsto_coeff`), also for derivatives
(`Polynomial.tendsto_coeff_derivative`) and Wronskians
(`Polynomial.tendsto_eval_wronskian_of_tendsto_coeff`), and bounds the degree of the limit
(`Polynomial.natDegree_le_of_tendsto_coeff`).  The real-rooted corollaries are in
`RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real`.
-/

public section

open Filter Topology

namespace Polynomial

variable {ι : Type*} {l : Filter ι}

/-! ### Coefficientwise convergence in bounded degree -/

/-- Coefficientwise limits of polynomials of degree at most `N` have degree at most `N`. -/
theorem natDegree_le_of_tendsto_coeff {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R]
    [l.NeBot] {p : ι → R[X]} {f : R[X]} {N : ℕ} (hpdeg : ∀ i, (p i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) :
    f.natDegree ≤ N := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => tendsto_nhds_unique (hp k) ?_
  exact tendsto_const_nhds.congr fun i =>
    (coeff_eq_zero_of_natDegree_lt ((hpdeg i).trans_lt hk)).symm

/-- In bounded degree, coefficientwise convergence gives convergence of evaluations. -/
theorem tendsto_eval_of_tendsto_coeff {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {p : ι → R[X]} {f : R[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hfdeg : f.natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (x : R) :
    Tendsto (fun i => (p i).eval x) l (𝓝 (f.eval x)) := by
  have hsum : (fun i => (p i).eval x) =
      fun i => ∑ k ∈ Finset.range (N + 1), (p i).coeff k * x ^ k :=
    _root_.funext fun i => eval_eq_sum_range' (Nat.lt_succ_of_le (hpdeg i)) x
  rw [hsum, eval_eq_sum_range' (Nat.lt_succ_of_le hfdeg) x]
  exact tendsto_finsetSum _ fun k _ => (hp k).mul_const _

/-- Coefficientwise convergence passes to derivatives. -/
theorem tendsto_coeff_derivative {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {p : ι → R[X]} {f : R[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (k : ℕ) :
    Tendsto (fun i => (derivative (p i)).coeff k) l (𝓝 ((derivative f).coeff k)) := by
  simpa only [coeff_derivative] using (hp (k + 1)).mul_const ((k : R) + 1)

/-- In bounded degree, coefficientwise convergence gives convergence of the evaluations of the
Wronskians. -/
theorem tendsto_eval_wronskian_of_tendsto_coeff [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]}
    {N : ℕ} (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k))) (x : ℝ) :
    Tendsto (fun i => (wronskian (p i) (q i)).eval x) l (𝓝 ((wronskian f g).eval x)) := by
  have hfdeg := natDegree_le_of_tendsto_coeff hpdeg hp
  have hgdeg := natDegree_le_of_tendsto_coeff hqdeg hq
  have hd {r : ℝ[X]} (hr : r.natDegree ≤ N) : (derivative r).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by lia)
  simp only [wronskian, eval_sub, eval_mul]
  exact ((tendsto_eval_of_tendsto_coeff hpdeg hfdeg hp x).mul
    (tendsto_eval_of_tendsto_coeff (fun i => hd (hqdeg i)) (hd hgdeg)
      (tendsto_coeff_derivative hq) x)).sub
    ((tendsto_eval_of_tendsto_coeff (fun i => hd (hpdeg i)) (hd hfdeg)
      (tendsto_coeff_derivative hp) x).mul (tendsto_eval_of_tendsto_coeff hqdeg hgdeg hq x))

/-! ### Closed root conditions -/

/-- Linear factors avoiding a ball around `μ` keep the evaluation there large. -/
private lemma le_norm_eval_multiset (μ : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, ε ≤ ‖μ - r‖) →
      ε ^ Multiset.card s ≤ ‖(s.map fun r => (X : ℂ[X]) - C r).prod.eval μ‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro hfar
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul,
      Multiset.card_cons, pow_succ']
    exact mul_le_mul (by simpa using hfar a (Multiset.mem_cons_self a s))
      (ih fun r hr => hfar r (Multiset.mem_cons_of_mem hr)) (pow_nonneg hε _) (norm_nonneg _)

/-- A monic complex polynomial whose roots all stay at distance at least `ε`
from `μ` satisfies `ε ^ natDegree ≤ ‖p.eval μ‖`. -/
theorem le_norm_eval_of_forall_le_norm_sub {p : ℂ[X]} (hm : p.Monic) {μ : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hfar : ∀ r ∈ p.roots, ε ≤ ‖μ - r‖) :
    ε ^ p.natDegree ≤ ‖p.eval μ‖ := by
  have hcard : Multiset.card p.roots = p.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hfact := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  calc ε ^ p.natDegree = ε ^ Multiset.card p.roots := by rw [hcard]
    _ ≤ ‖(p.roots.map fun r => (X : ℂ[X]) - C r).prod.eval μ‖ :=
        le_norm_eval_multiset μ hε p.roots hfar
    _ = ‖p.eval μ‖ := by rw [hfact]

/-- If all roots avoid an `ε`-ball around `μ`, evaluations at any two points
are related by a bound depending only on an upper bound for the degree. -/
theorem norm_eval_le_pow_mul_norm_eval_of_forall_le_norm_sub
    {p : ℂ[X]} {μ t : ℂ} {ε : ℝ} {N : ℕ}
    (hε : 0 < ε) (hdeg : p.natDegree ≤ N)
    (hfar : ∀ r ∈ p.roots, ε ≤ ‖μ - r‖) :
    ‖p.eval t‖ ≤ (1 + ‖t - μ‖ / ε) ^ N * ‖p.eval μ‖ := by
  generalize hCdef : 1 + ‖t - μ‖ / ε = C
  have hC : 1 ≤ C := hCdef ▸ le_add_of_nonneg_right (by positivity)
  have hfactor (r : ℂ) (hr : r ∈ p.roots) : ‖t - r‖ ≤ C * ‖μ - r‖ := by
    have h := mul_le_mul_of_nonneg_left (hfar r hr) (div_nonneg (norm_nonneg (t - μ)) hε.le)
    rw [div_mul_cancel₀ _ hε.ne'] at h
    have := norm_sub_le_norm_sub_add_norm_sub t μ r
    rw [← hCdef]
    linarith
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card ≤ N := by rwa [← hsplits.natDegree_eq_card_roots]
  have hnorm (x : ℂ) :
      ‖(p.roots.map (x - ·)).prod‖ = (p.roots.map fun r => ‖x - r‖).prod := by simp
  have hprod : (p.roots.map fun r => ‖t - r‖).prod ≤ C ^ N * (p.roots.map fun r => ‖μ - r‖).prod :=
    calc _ ≤ (p.roots.map fun r => C * ‖μ - r‖).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) hfactor
      _ = C ^ p.roots.card * _ := by simp [Multiset.prod_map_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard)
          (Multiset.prod_map_nonneg fun _ _ => norm_nonneg _)
  rw [hsplits.eval_eq_prod_roots, hsplits.eval_eq_prod_roots, norm_mul, norm_mul, hnorm, hnorm]
  calc _ ≤ ‖p.leadingCoeff‖ * (C ^ N * _) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := by ring

/-- Roots of a pointwise limit of complex polynomials of bounded degree stay in a closed set that
eventually contains all roots, along any nontrivial filter (Hurwitz). -/
theorem roots_mem_of_eventually_of_tendsto_eval [l.NeBot] {S : Set ℂ} (hS : IsClosed S)
    {p : ι → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ} (hdeg : ∀ i, (p i).natDegree ≤ N)
    (hroots : ∀ᶠ i in l, ∀ r ∈ (p i).roots, r ∈ S)
    (heval : ∀ μ : ℂ, Tendsto (fun i => (p i).eval μ) l (𝓝 (p₀.eval μ))) :
    ∀ μ ∈ p₀.roots, μ ∈ S := by
  refine fun μ hμ => by_contra fun hμS => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl μ hμS
  have hfar : ∀ᶠ i in l, ∀ r ∈ (p i).roots, ε ≤ ‖μ - r‖ :=
    hroots.mono fun i hi r hr => le_of_not_gt fun hlt =>
      hball (Metric.mem_ball'.2 (by rwa [dist_eq_norm])) (hi r hr)
  obtain ⟨hp₀ne, h0⟩ := mem_roots'.mp hμ
  refine hp₀ne (Polynomial.funext fun t => (norm_eq_zero.mp (tendsto_nhds_unique
    (heval t).norm (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hfar.mono fun i hi => norm_eval_le_pow_mul_norm_eval_of_forall_le_norm_sub hε (hdeg i) hi)
    (by simpa [h0.eq_zero] using (heval μ).norm.const_mul ((1 + ‖t - μ‖ / ε) ^ N))))).trans
      eval_zero.symm)

/-- Roots of a limit polynomial stay in any closed set that contains the roots
along a sequence of uniformly bounded degree, provided evaluations converge
pointwise. -/
theorem roots_mem_of_tendsto_eval_of_natDegree_le
    {S : Set ℂ} (hS : IsClosed S)
    {p : ℕ → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hdeg : ∀ k, (p k).natDegree ≤ N)
    (hroots : ∀ k, ∀ r ∈ (p k).roots, r ∈ S)
    (heval : ∀ μ : ℂ, Tendsto (fun k => (p k).eval μ) atTop (𝓝 (p₀.eval μ))) :
    ∀ μ ∈ p₀.roots, μ ∈ S :=
  roots_mem_of_eventually_of_tendsto_eval hS hdeg (.of_forall hroots) heval

/-- Compatibility form for fixed-degree monic sequences. -/
theorem roots_mem_of_tendsto_eval {S : Set ℂ} (hS : IsClosed S)
    {p : ℕ → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hm : ∀ k, (p k).Monic) (hdeg : ∀ k, (p k).natDegree = N)
    (hroots : ∀ k, ∀ r ∈ (p k).roots, r ∈ S)
    (heval : ∀ μ : ℂ, Tendsto (fun k => (p k).eval μ) atTop (𝓝 (p₀.eval μ))) :
    ∀ μ ∈ p₀.roots, μ ∈ S :=
  roots_mem_of_tendsto_eval_of_natDegree_le hS
    (fun k => by
      by_cases hp : p k = 0
      · exact ((hm k).ne_zero hp).elim
      · exact (hdeg k).le)
    hroots heval

end Polynomial
