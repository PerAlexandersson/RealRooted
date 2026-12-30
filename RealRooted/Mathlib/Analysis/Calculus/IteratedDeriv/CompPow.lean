/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Taylor coefficients after a power substitution

Substitution of `z ^ m` multiplies Taylor exponents by `m`. This gives the factorial
normalization of the iterated derivatives of the composite at zero.
-/

public section

/-- The Taylor coefficient of degree `m * k` after substituting `z ^ m` is the
original coefficient of degree `k`. -/
theorem iteratedDeriv_comp_pow_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0)
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    iteratedDeriv (m * k) (fun z => f (z ^ m)) 0 =
      ((m * k).factorial : 𝕜) * (iteratedDeriv k f 0 / k.factorial) := by
  obtain ⟨r, hr⟩ := hf.hasFPowerSeriesAt
  have h := ((hr.mono (lt_min hr.r_pos zero_lt_one) (min_le_left r 1)).comp_pow_ofScalars
    (min_le_right r 1) hm).factorial_smul (1 : 𝕜) (m * k)
  simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    Nat.mul_div_cancel_left _ hm, ← iteratedDeriv_eq_iteratedFDeriv] at h
  exact h.symm
