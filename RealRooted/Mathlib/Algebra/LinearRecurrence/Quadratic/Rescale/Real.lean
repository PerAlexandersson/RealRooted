/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Rescale
public import Mathlib.Analysis.Real.Sqrt

/-!
# Real square-root normalization of quadratic recurrences

This opt-in specialization of `quadraticRescale_isSolution` records the
algebraic normalization used for the A272471 recurrence.  It does not provide
Chebyshev closed forms, trigonometric identities, or analytic estimates.
-/

public section

namespace LinearRecurrence

/-- A positive real constant term can be normalized to `-1` by rescaling with
its positive square root. -/
theorem quadraticRescale_sqrt_isSolution {p w : ℝ} {D : ℕ → ℝ} (hw : 0 < w)
    (hD : (quadratic p (-w)).IsSolution D) :
    (quadratic (p / Real.sqrt w) (-1)).IsSolution
      (quadraticRescale (Real.sqrt w) D) := by
  have h := quadraticRescale_isSolution (p := p) (q := -w) (s := Real.sqrt w)
    (Real.sqrt_pos.mpr hw).ne' hD
  rwa [pow_two, Real.mul_self_sqrt hw.le, neg_div, div_self hw.ne'] at h

end LinearRecurrence
