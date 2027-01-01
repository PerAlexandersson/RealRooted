/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Limits of real-rooted polynomials

Limits of real polynomials that split with all roots in a closed set `S ⊆ ℝ`, with uniformly
bounded degree, again split with all roots in `S`.  The proof applies the closed-root-set result
of `RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots` to the closed set
`{z | z.re ∈ S ∧ z.im = 0}` and `Polynomial.splits_of_all_roots_real`.

## Main statements

* `Polynomial.splits_and_roots_mem_of_tendsto_eval`: if eventually `p i` splits with roots in
  the closed set `S`, `(p i).natDegree ≤ N`, and the complexified evaluations converge pointwise
  to those of `f` along a nontrivial filter, then `f` splits with roots in `S`.
* `Polynomial.splits_and_roots_mem_of_tendsto_coeff`: the same for coefficientwise convergence in
  bounded degree; predicate-specific versions (real-rootedness in a closed set, only nonnegative
  roots, splitting without monic normalization, ...) are one-line corollaries.
* `Polynomial.splits_of_tendsto_coeff`: coefficientwise limits of split polynomials split.
* `Polynomial.eq_zero_or_splits_of_tendsto_eval_of_natDegree_le`: the sequential case `S = ℝ`.
-/

public section

noncomputable section

open Filter Topology

namespace Polynomial

variable {ι : Type*} {l : Filter ι}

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

/-- **Closed real root conditions pass to limits.**  Let `S ⊆ ℝ` be closed.  If eventually `p i`
splits with all roots in `S`, the degrees are uniformly bounded and the complexified evaluations
converge pointwise to those of `f`, then `f` splits with all roots in `S`.  The zero limit is
allowed. -/
theorem splits_and_roots_mem_of_tendsto_eval [l.NeBot] {S : Set ℝ} (hS : IsClosed S)
    {p : ι → ℝ[X]} {f : ℝ[X]} {N : ℕ} (hpdeg : ∀ i, (p i).natDegree ≤ N)
    (hroots : ∀ᶠ i in l, (p i).Splits ∧ ∀ r ∈ (p i).roots, r ∈ S)
    (heval : ∀ z : ℂ, Tendsto (fun i => ((p i).map Complex.ofRealHom).eval z) l
      (𝓝 ((f.map Complex.ofRealHom).eval z))) :
    f.Splits ∧ ∀ r ∈ f.roots, r ∈ S := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hmem := roots_mem_of_eventually_of_tendsto_eval (S := Complex.re ⁻¹' S ∩ {w | w.im = 0})
    ((hS.preimage Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const))
    (fun i => natDegree_map_le.trans (hpdeg i))
    (hroots.mono fun i h z hz => by
      rw [h.1.roots_map Complex.ofRealHom, Multiset.mem_map] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨by simpa using h.2 s hs, by simp⟩) heval
  have hs : f.Splits := splits_of_all_roots_real fun z hz =>
    (hmem z ((mem_roots (Polynomial.map_ne_zero hf)).mpr hz)).2
  exact ⟨hs, fun r hr => (hmem r (hs.roots_map Complex.ofRealHom ▸
    Multiset.mem_map_of_mem _ hr)).1⟩

/-- Coefficientwise form of `Polynomial.splits_and_roots_mem_of_tendsto_eval`. -/
theorem splits_and_roots_mem_of_tendsto_coeff [l.NeBot] {S : Set ℝ} (hS : IsClosed S)
    {p : ι → ℝ[X]} {f : ℝ[X]} {N : ℕ} (hpdeg : ∀ i, (p i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hroots : ∀ᶠ i in l, (p i).Splits ∧ ∀ r ∈ (p i).roots, r ∈ S) :
    f.Splits ∧ ∀ r ∈ f.roots, r ∈ S :=
  splits_and_roots_mem_of_tendsto_eval hS hpdeg hroots
    (tendsto_eval_map_ofReal_of_tendsto_coeff hpdeg (natDegree_le_of_tendsto_coeff hpdeg hp) hp)

/-- **Limits of real-rooted polynomials.** A coefficientwise limit of eventually split real
polynomials of uniformly bounded degree splits. -/
theorem splits_of_tendsto_coeff [l.NeBot] {p : ι → ℝ[X]} {f : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hsplit : ∀ᶠ i in l, (p i).Splits) :
    f.Splits :=
  (splits_and_roots_mem_of_tendsto_coeff isClosed_univ hpdeg hp
    (hsplit.mono fun _ h => ⟨h, fun _ _ => trivial⟩)).1

/-- Pointwise limits of real splitting polynomials with uniformly bounded
degree are zero or split. -/
theorem eq_zero_or_splits_of_tendsto_eval_of_natDegree_le
    {p : ℕ → ℝ[X]} {p₀ : ℝ[X]} {N : ℕ}
    (hdeg : ∀ n, (p n).natDegree ≤ N)
    (hsplit : ∀ n, p n = 0 ∨ (p n).Splits)
    (heval : ∀ z : ℂ, Tendsto
      (fun n => ((p n).map Complex.ofRealHom).eval z) atTop
        (𝓝 ((p₀.map Complex.ofRealHom).eval z))) :
    p₀ = 0 ∨ p₀.Splits :=
  .inr (splits_and_roots_mem_of_tendsto_eval isClosed_univ hdeg
    (.of_forall fun n => ⟨(hsplit n).elim (fun h => h ▸ .zero) id, fun _ _ => trivial⟩) heval).1

end Polynomial
