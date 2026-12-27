/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponentials of continuous linear endomorphisms

This file records the injectivity of the exponential of a bounded linear
endomorphism, which is the nonvanishing step in finite-dimensional semigroup
arguments, and the action of the exponential on an eigenvector.
-/

public section

noncomputable section

namespace ContinuousLinearMap

/-- The exponential of a continuous linear endomorphism is injective. -/
theorem injective_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) :
    Function.Injective (fun x => NormedSpace.exp T x) := by
  obtain ⟨b, hb⟩ := (NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℝ)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top T 0)).exists_left_inv
  intro x y hxy
  simpa [← mul_apply_eq_comp, hb] using congrArg b hxy

/-- The exponential of a continuous linear endomorphism acts on an eigenvector `x` with eigenvalue
`c` by the scalar `Real.exp c`. -/
theorem exp_apply_of_eigenvector {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (x : E) (c : ℝ) (hx : T x = c • x) :
    NormedSpace.exp T x = Real.exp c • x := by
  have hpow (n : ℕ) : (T ^ n) x = c ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', ih, hx, smul_smul, mul_comm]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ E x)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const x
  rw [← Real.exp_eq_exp_ℝ] at h2
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_smul, smul_eq_mul] at h1 h2
  exact h1.unique h2

end ContinuousLinearMap
