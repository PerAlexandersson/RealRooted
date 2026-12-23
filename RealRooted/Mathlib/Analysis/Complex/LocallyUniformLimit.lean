/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Laguerre forms of locally uniform limits

This upstream-shaped shim transports nonnegativity of the real Laguerre form
through locally uniform limits of entire functions.
-/

public section

open Filter Topology

/-- The real Laguerre form is nonnegative for a locally uniform limit of entire functions whose
Laguerre forms are eventually nonnegative on the real axis. -/
theorem TendstoLocallyUniformly.laguerre_form_nonneg
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformly F f l)
    (hdiff : ∀ᶠ n in l, Differentiable ℂ (F n))
    (hineq : ∀ᶠ n in l, ∀ x : ℝ,
      0 ≤ (deriv (F n) (x : ℂ)).re ^ 2 - (F n (x : ℂ)).re *
        (deriv (deriv (F n)) (x : ℂ)).re)
    (x : ℝ) :
    0 ≤ (deriv f (x : ℂ)).re ^ 2 - (f (x : ℂ)).re *
      (deriv (deriv f) (x : ℂ)).re := by
  have h0 := tendstoLocallyUniformlyOn_univ.2 hF
  have h1 := h0.deriv (hdiff.mono fun _ h => h.differentiableOn) isOpen_univ
  have h2 := h1.deriv (hdiff.mono fun _ h => h.differentiableOn.deriv isOpen_univ) isOpen_univ
  have hre := fun {u : ℂ → ℂ} {G : ι → ℂ → ℂ} (h : TendstoLocallyUniformlyOn G u l Set.univ) =>
    (Complex.continuous_re.tendsto _).comp (h.tendsto_at (Set.mem_univ (x : ℂ)))
  exact ge_of_tendsto ((hre h1).pow 2 |>.sub ((hre h0).mul (hre h2))) (hineq.mono fun _ h => h x)
