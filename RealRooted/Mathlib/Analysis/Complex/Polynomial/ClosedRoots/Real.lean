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

Pointwise limits (on `ℂ`) of real polynomials that are zero or split, with uniformly bounded
degree, are again zero or split. The proof applies the closed-root-set result of
`RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots` to the closed set `{z | z.im = 0}`
and `Polynomial.splits_of_all_roots_real`.

## Main statements

* `Polynomial.eq_zero_or_splits_of_tendsto_eval_of_natDegree_le`: if `p n` is zero or splits,
  `(p n).natDegree ≤ N`, and the complexified evaluations converge pointwise to those of `p₀`,
  then `p₀ = 0 ∨ p₀.Splits`.
-/

public section

noncomputable section

open Filter Topology

namespace Polynomial

/-- Pointwise limits of real splitting polynomials with uniformly bounded
degree are zero or split. -/
theorem eq_zero_or_splits_of_tendsto_eval_of_natDegree_le
    {p : ℕ → ℝ[X]} {p₀ : ℝ[X]} {N : ℕ}
    (hdeg : ∀ n, (p n).natDegree ≤ N)
    (hsplit : ∀ n, p n = 0 ∨ (p n).Splits)
    (heval : ∀ z : ℂ, Tendsto
      (fun n => ((p n).map Complex.ofRealHom).eval z) atTop
        (𝓝 ((p₀.map Complex.ofRealHom).eval z))) :
    p₀ = 0 ∨ p₀.Splits := by
  refine (eq_or_ne p₀ 0).imp_right fun hp₀ => splits_of_all_roots_real fun z hz => ?_
  refine roots_mem_of_tendsto_eval_of_natDegree_le
    (isClosed_eq Complex.continuous_im continuous_const)
    (fun n => by
      simpa only [natDegree_map_eq_of_injective Complex.ofRealHom.injective] using hdeg n)
    (fun n r hr => ?_) heval z ((mem_roots (Polynomial.map_ne_zero hp₀)).mpr hz)
  rcases hsplit n with h | h
  · simp [h] at hr
  · rw [h.roots_map Complex.ofRealHom, Multiset.mem_map] at hr
    obtain ⟨s, -, rfl⟩ := hr
    simp

end Polynomial
