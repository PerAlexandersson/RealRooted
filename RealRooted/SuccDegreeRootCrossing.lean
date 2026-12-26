module

public import RealRooted.Basic
public import RealRooted.RootOrderBridge
public import Mathlib.Tactic
public import RealRooted.Basic.ProperPosition

/-!
# Succ-degree root crossing

This module records a small checked base case for the succ-degree
root-crossing target and a concrete warning example for the stronger fixed
orientation route.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Degree-one analytic core of the succ-degree root-crossing target.

For a linear factor with root `α` and a quadratic with ordered roots
`γ ≤ β`, if every strictly positive linear combination is real-rooted, then
the smaller quadratic root lies to the left of the linear root. -/
theorem root_le_of_posCombo_deg1
    {α β γ : ℝ} (hβγ : γ ≤ β)
    (hsplit : ∀ lam μ : ℝ, 0 < lam → 0 < μ →
      (C lam * (X - C α) + C μ * ((X - C β) * (X - C γ))).Splits) :
    γ ≤ α := by
  contrapose! hsplit
  refine ⟨β + γ - 2 * α, 1, by linarith, one_pos, fun hs => ?_⟩
  have hd : (C (β + γ - 2 * α) * (X - C α) + C 1 * ((X - C β) * (X - C γ))).degree = 2 := by
    compute_degree!
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by rw [hd]; norm_num)
  simp at hx
  nlinarith [sq_nonneg (x - α), mul_pos (sub_pos.2 (hsplit.trans_le hβγ)) (sub_pos.2 hsplit)]

/-- Every strictly positive combination of `f = 2 * X + 1` and
`g = (X + 1) * (X + 2)` is real-rooted.

The example is useful because the root `-1 / 2` of `f` lies to the right of
both roots of `g`; positive-combination real-rootedness alone does not force
the fixed succ-degree orientation `StrictInterl f g`. -/
theorem posCombo_deg1_all_splits :
    ∀ lam μ : ℝ, 0 < lam → 0 < μ →
      (C lam * (C 2 * X + C 1) + C μ * ((X + C 1) * (X + C 2))).Splits := by
  intro lam μ hlam hμ
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = (2 * lam + 3 * μ) ^ 2 - 4 * μ * (lam + 2 * μ) :=
    ⟨_, Real.sq_sqrt (by nlinarith)⟩
  have h : C lam * (C 2 * X + C 1) + C μ * ((X + C 1) * (X + C 2)) =
      C μ * ((X - C ((-(2 * lam + 3 * μ) + s) / (2 * μ))) *
        (X - C ((-(2 * lam + 3 * μ) - s) / (2 * μ)))) := by
    refine Polynomial.funext fun x ↦ ?_
    norm_num
    grind
  rw [h]
  exact (Splits.C μ).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))

private lemma roots_X_add_one_mul_X_add_two_le_neg_one :
    ∀ r ∈ (((X + C 1) * (X + C 2) : ℝ[X]).roots), r ≤ -1 := by
  intro r hr
  rw [Polynomial.mem_roots] at hr
  · norm_num at hr ⊢
    grind
  · simp_all

private lemma neg_half_mem_roots_two_mul_X_add_one :
    (-1 / 2 : ℝ) ∈ ((C 2 * X + C 1 : ℝ[X]).roots) := by
  rw [Polynomial.mem_roots]
  · norm_num
  · intro h
    have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
    norm_num [Polynomial.coeff_one] at hc

/-- The explicit positive-combination example is not in the fixed succ-degree
orientation `StrictInterl f g`. -/
theorem not_strictInterl_deg1_example :
    ¬ StrictInterl (C 2 * X + C 1 : ℝ[X]) ((X + C 1) * (X + C 2)) := by
  intro hstrictInterl
  have hle : (-1 / 2 : ℝ) ≤ -1 :=
    hstrictInterl.roots_le_of_right roots_X_add_one_mul_X_add_two_le_neg_one
      (-1 / 2) neg_half_mem_roots_two_mul_X_add_one
  linarith

end RealRooted
