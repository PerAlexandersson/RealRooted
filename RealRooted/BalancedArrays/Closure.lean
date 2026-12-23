/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import RealRooted.AllCombo
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.Multiplicity
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.Wronskian.Converse
import RealRooted.Wronskian.WeakForward

/-!
# Interlacing is closed under coefficientwise limits

Let `p q : ι → ℝ[X]` be families of uniformly bounded degree converging coefficientwise along a
nontrivial filter `l` to `f` and `g`.

* `splits_of_tendsto_coeff`: if `p i` eventually splits, then `f` splits.
* `allComboRealRooted_of_tendsto_coeff`: `AllComboRealRooted` passes to the limit.
* `strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff`: if eventually `p i ≪ q i` with
  positive leading coefficients, `f` and `g` have positive leading coefficients and
  `deg g - deg f ∈ {0, 1}`, then `f ≪ g`.
* `strictInterl_of_tendsto_coeff`: the same with eventually nonnegative coefficients of `p i`
  and `q i` and nonzero limits instead of the leading-coefficient hypotheses.

The splitting half uses the closed-root-set argument of
`Polynomial.roots_mem_of_tendsto_eval_of_natDegree_le`, here redone for a general filter.  For
the interlacing half, `AllComboRealRooted f g` and the converse of Hermite–Kakeya–Obreschkoff
give one of the two orders, hence the multiplicity bound; the Wronskian `W(f, g)` is a limit of
nonnegative Wronskians, so the Wronskian converse fixes the order `f ≪ g`.
-/

@[expose] public section

open Filter Topology Polynomial

noncomputable section

namespace RealRooted.BalancedArrays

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
    funext fun i => eval_eq_sum_range' (Nat.lt_succ_of_le (hpdeg i)) x
  rw [hsum, eval_eq_sum_range' (Nat.lt_succ_of_le hfdeg) x]
  exact tendsto_finsetSum _ fun k _ => (hp k).mul_const _

/-- Coefficientwise convergence of real polynomials gives convergence of the complexified
evaluations at every complex point, in bounded degree. -/
theorem tendsto_eval_map_ofReal_of_tendsto_coeff {p : ι → ℝ[X]} {f : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hfdeg : f.natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (z : ℂ) :
    Tendsto (fun i => ((p i).map Complex.ofRealHom).eval z) l
      (𝓝 ((f.map Complex.ofRealHom).eval z)) :=
  tendsto_eval_of_tendsto_coeff (fun i => natDegree_map_le.trans (hpdeg i))
    (natDegree_map_le.trans hfdeg)
    (fun k => by
      simpa [coeff_map, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto _).comp (hp k)) z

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
  have hder : ∀ {r : ι → ℝ[X]}, (∀ i, (r i).natDegree ≤ N) →
      ∀ i, (derivative (r i)).natDegree ≤ N := fun hr i =>
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hr i))
  have hfder : (derivative f).natDegree ≤ N :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hfdeg)
  have hgder : (derivative g).natDegree ≤ N :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hgdeg)
  simp only [wronskian, eval_sub, eval_mul]
  exact ((tendsto_eval_of_tendsto_coeff hpdeg hfdeg hp x).mul
    (tendsto_eval_of_tendsto_coeff (hder hqdeg) hgder (tendsto_coeff_derivative hq) x)).sub
    ((tendsto_eval_of_tendsto_coeff (hder hpdeg) hfder (tendsto_coeff_derivative hp) x).mul
      (tendsto_eval_of_tendsto_coeff hqdeg hgdeg hq x))

/-! ### Splitting of limits -/

/-- Filter version of `Polynomial.roots_mem_of_tendsto_eval_of_natDegree_le`: roots of a
pointwise limit of complex polynomials of bounded degree stay in a closed set that eventually
contains all roots. -/
theorem roots_mem_of_eventually_of_tendsto_eval [l.NeBot] {S : Set ℂ} (hS : IsClosed S)
    {p : ι → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ} (hdeg : ∀ i, (p i).natDegree ≤ N)
    (hroots : ∀ᶠ i in l, ∀ r ∈ (p i).roots, r ∈ S)
    (heval : ∀ μ : ℂ, Tendsto (fun i => (p i).eval μ) l (𝓝 (p₀.eval μ))) :
    ∀ μ ∈ p₀.roots, μ ∈ S := by
  intro μ hμ
  by_contra hμS
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball μ ε ⊆ Sᶜ :=
    Metric.isOpen_iff.mp hS.isOpen_compl μ hμS
  have hfar : ∀ᶠ i in l, ∀ r ∈ (p i).roots, ε ≤ ‖μ - r‖ := hroots.mono fun i hi r hr => by
    by_contra hlt
    exact hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact lt_of_not_ge hlt)
      (hi r hr)
  obtain ⟨hp₀ne, h0⟩ := mem_roots'.mp hμ
  obtain ⟨t, ht⟩ := not_forall.mp fun h : ∀ t, p₀.eval t = 0 =>
    hp₀ne (Polynomial.funext fun x => by simpa using h x)
  have hlimμ : Tendsto (fun i => ‖(p i).eval μ‖) l (𝓝 0) := by
    simpa [h0.eq_zero] using (heval μ).norm
  exact ht (norm_eq_zero.mp (tendsto_nhds_unique (heval t).norm (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    (hfar.mono fun i hi => norm_eval_le_pow_mul_norm_eval_of_forall_le_norm_sub hε (hdeg i) hi)
    (by simpa using hlimμ.const_mul ((1 + ‖t - μ‖ / ε) ^ N)))))

/-- **Limits of real-rooted polynomials.** A coefficientwise limit of eventually split real
polynomials of uniformly bounded degree splits. -/
theorem splits_of_tendsto_coeff [l.NeBot] {p : ι → ℝ[X]} {f : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hsplit : ∀ᶠ i in l, (p i).Splits) :
    f.Splits := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact Splits.zero
  refine splits_of_all_roots_real fun z hz => ?_
  refine roots_mem_of_eventually_of_tendsto_eval (S := {w : ℂ | w.im = 0})
    (isClosed_eq Complex.continuous_im continuous_const)
    (fun i => natDegree_map_le.trans (hpdeg i)) (hsplit.mono fun i h r hr => ?_)
    (tendsto_eval_map_ofReal_of_tendsto_coeff hpdeg (natDegree_le_of_tendsto_coeff hpdeg hp) hp)
    z ((mem_roots (Polynomial.map_ne_zero hf)).mpr hz)
  rw [h.roots_map Complex.ofRealHom, Multiset.mem_map] at hr
  obtain ⟨s, -, rfl⟩ := hr
  simp

/-- `AllComboRealRooted` is closed under coefficientwise limits in bounded degree. -/
theorem allComboRealRooted_of_tendsto_coeff [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hall : ∀ᶠ i in l, AllComboRealRooted (p i) (q i)) :
    AllComboRealRooted f g := fun α β =>
  splits_of_tendsto_coeff (p := fun i => C α * p i + C β * q i) (N := N)
    (fun i => (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hpdeg i))
      ((natDegree_C_mul_le _ _).trans (hqdeg i))))
    (fun k => by
      simpa only [coeff_add, coeff_C_mul] using ((hp k).const_mul α).add ((hq k).const_mul β))
    (hall.mono fun _ h => h α β)

/-! ### Interlacing of limits -/

/-- **Interlacing is closed under coefficientwise limits.** If eventually `p i ≪ q i` with
positive leading coefficients, the families have uniformly bounded degree and converge
coefficientwise to `f` and `g` with positive leading coefficients and
`deg g - deg f ∈ {0, 1}`, then `f ≪ g`. -/
theorem strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff [l.NeBot] {p q : ι → ℝ[X]}
    {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hpq : ∀ᶠ i in l, StrictInterl (p i) (q i))
    (hppos : ∀ᶠ i in l, HasPosLeadingCoeff (p i))
    (hqpos : ∀ᶠ i in l, HasPosLeadingCoeff (q i))
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1) :
    StrictInterl f g := by
  have hall := allComboRealRooted_of_tendsto_coeff hpdeg hqdeg hp hq
    (hpq.mono fun _ h => allComboRealRooted_of_strictInterl h)
  have hfs := hall.left_splits
  have hgs := hall.right_splits
  have hmult : ∀ r, g.rootMultiplicity r ≤ f.rootMultiplicity r + 1 := fun r =>
    (strictInterl_of_allComboRealRooted hf.ne_zero hfs hg.ne_zero hgs hall (by lia)).elim
      (fun h => (h.rootMultiplicity_le_add_one r).1)
      (fun h => (h.rootMultiplicity_le_add_one r).2)
  have hW : ∀ t, 0 ≤ (wronskian f g).eval t := fun t =>
    ge_of_tendsto (tendsto_eval_wronskian_of_tendsto_coeff hpdeg hqdeg hp hq t)
      ((hpq.and (hppos.and hqpos)).mono fun _ h =>
        wronskian_eval_nonneg_of_strictInterl h.2.2 h.2.1 h.1 t)
  exact strictInterl_of_wronskian_eval_nonneg hg hf hgs hfs (by lia) (by lia) hmult hW

/-- Nonnegative coefficients pass to coefficientwise limits. -/
theorem hasNonnegCoeffs_of_tendsto_coeff [l.NeBot] {p : ι → ℝ[X]} {f : ℝ[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hpnn : ∀ᶠ i in l, HasNonnegCoeffs (p i)) :
    HasNonnegCoeffs f := fun k =>
  ge_of_tendsto (hp k) (hpnn.mono fun _ h => h k)

/-- **Interlacing is closed under coefficientwise limits** (nonnegative coefficients).  If
eventually `p i ≪ q i` with nonnegative coefficients, the families have uniformly bounded
degree and converge coefficientwise to nonzero `f` and `g` with `deg g - deg f ∈ {0, 1}`, then
`f ≪ g`. -/
theorem strictInterl_of_tendsto_coeff [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hpq : ∀ᶠ i in l, StrictInterl (p i) (q i))
    (hpnn : ∀ᶠ i in l, HasNonnegCoeffs (p i)) (hqnn : ∀ᶠ i in l, HasNonnegCoeffs (q i))
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1) :
    StrictInterl f g :=
  strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff hpdeg hqdeg hp hq hpq
    ((hpq.and hpnn).mono fun _ h => h.2.pos_leadingCoeff h.1.1.1)
    ((hpq.and hqnn).mono fun _ h => h.2.pos_leadingCoeff h.1.2.1.1)
    ((hasNonnegCoeffs_of_tendsto_coeff hp hpnn).pos_leadingCoeff hf)
    ((hasNonnegCoeffs_of_tendsto_coeff hq hqnn).pos_leadingCoeff hg) hdeg

end RealRooted.BalancedArrays
