/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Rescaled falling-factorial and binomial-coefficient limits

These Mathlib-shaped lemmas are the fixed-degree asymptotics used by rescaled
Jensen polynomials.
-/

public section

open Asymptotics Filter Nat Topology

noncomputable section

namespace Nat

/-- For fixed `k`, `n.descFactorial k / n^k` tends to `1`. -/
theorem tendsto_descFactorial_div_pow_atTop (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun n hn => pow_ne_zero _ (by exact_mod_cast (by lia : n ≠ 0))⟩
  exact (isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)

/-- For fixed `k`, `choose n k / n^k` tends to `1 / k!`. -/
theorem tendsto_choose_mul_inv_pow_atTop (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * ((n : ℝ)⁻¹) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  refine ((isEquivalent_choose k).mul
    (IsEquivalent.refl (u := fun n : ℕ => ((n : ℝ)⁻¹) ^ k))).symm.tendsto_nhds ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp [div_mul_eq_mul_div, this]

/-- The rescaled fixed-degree binomial coefficient is bounded by `1 / k!`. -/
theorem norm_choose_mul_inv_pow_le (n k : ℕ) :
    ‖(n.choose k : ℝ) * ((n : ℝ)⁻¹) ^ k‖ ≤ 1 / (k.factorial : ℝ) := by
  rw [Real.norm_of_nonneg (by positivity), inv_pow, ← div_eq_mul_inv]
  rcases n.eq_zero_or_pos with rfl | hn
  · cases k <;> norm_num
  · calc
      _ ≤ ((n : ℝ) ^ k / k.factorial) / (n : ℝ) ^ k := by
        gcongr
        exact Nat.choose_le_pow_div k n
      _ = _ := by field_simp

end Nat
