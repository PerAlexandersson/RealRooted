module

import Mathlib.Analysis.Polynomial.Basic
public import RealRooted.Wronskian.Successor.Gap
import RealRooted.Bezoutian.RootEvaluation
public import RealRooted.Basic.Coefficients

/-!
# Successor-degree Wronskian signs

These sign and root-location lemmas supply the lower-to-higher splitness
transfer for a strict successor-degree Wronskian sign.
-/

public section

open Polynomial

namespace RealRooted

/-- A negative derivative-times-value product at the roots of `f` determines the alternating
signs of `g` at the simple, ordered roots of `f`. -/
lemma eval_mul_neg_one_pow_neg_of_derivative_mul_neg {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f)
    (hf_deg : f.natDegree = n + 1)
    (hW : ∀ t : ℝ, f.IsRoot t → f.derivative.eval t * g.eval t < 0)
    (s : Fin (n + 1) → ℝ) (hs_mono : StrictMono s)
    (hs_roots : ∀ k, f.IsRoot (s k)) :
    ∀ k : Fin (n + 1), g.eval (s k) * (-1) ^ (n - k.val) < 0 := fun k ↦ by
  simpa using sign_p_at_root_of_derivative_mul_pos (p := -g) hf_pos hf_deg
    (fun t ht ↦ by simpa using hW t ht) s hs_mono hs_roots k

/-- A negative Wronskian determines the alternating signs of the
higher-degree polynomial at the simple, ordered roots of its companion. -/
lemma wronskian_sign_at_roots_of_neg_succ {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f)
    (hf_deg : f.natDegree = n + 1)
    (hW : ∀ t : ℝ, f.derivative.eval t * g.eval t - f.eval t * g.derivative.eval t < 0)
    (s : Fin (n + 1) → ℝ) (hs_mono : StrictMono s)
    (hs_roots : ∀ k, f.IsRoot (s k)) :
    ∀ k : Fin (n + 1), g.eval (s k) * (-1) ^ (n - k.val) < 0 :=
  eval_mul_neg_one_pow_neg_of_derivative_mul_neg hf_pos hf_deg
    (fun t ht ↦ by simpa [ht.eq_zero] using hW t) s hs_mono hs_roots

/-- A positive-leading polynomial of degree `n + 2` has a root below `s₀`
when its signed value there is negative. -/
lemma exists_root_lt_of_posLeadingCoeff_eval_mul_negOnePow_neg {n : ℕ} {g : ℝ[X]}
    (hg_pos : HasPosLeadingCoeff g) (hg_deg : g.natDegree = n + 2)
    (s0 : ℝ) (hsign : g.eval s0 * (-1 : ℝ) ^ n < 0) :
    ∃ x, x < s0 ∧ g.IsRoot x := by
  set h : ℝ[X] := C ((-1 : ℝ) ^ n) * g.comp (-X) with hh
  have hpow : (-1 : ℝ) ^ n * (-1) ^ (n + 2) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨n + 1, by ring⟩
  have hnd : h.natDegree = n + 2 := by
    rw [hh, natDegree_C_mul (by positivity), natDegree_comp]
    simp [hg_deg]
  have hlc : h.leadingCoeff = g.leadingCoeff := by
    simp [h, hg_deg, ← mul_assoc, hpow]
  have htop : Filter.Tendsto (fun t ↦ h.eval t) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (by lia)) (hlc ▸ hg_pos.le)
  obtain ⟨x, hx, hxp⟩ :=
    ((Filter.eventually_gt_atTop (-s0)).and (htop.eventually_gt_atTop 0)).exists
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hx.le h.continuous.continuousOn
    ⟨by simpa [h, mul_comm] using hsign, hxp⟩
  exact ⟨-c, by linarith [hc.1], by simpa [h] using hc0⟩

/-- A positive-leading polynomial with a negative value has a root above that
point. -/
lemma exists_root_gt_of_posLeadingCoeff_eval_neg {n : ℕ} {g : ℝ[X]}
    (hg_pos : HasPosLeadingCoeff g) (hg_deg : g.natDegree = n + 2)
    (s : ℝ) (hsign : g.eval s < 0) :
    ∃ x, s < x ∧ g.IsRoot x := by
  have hnd_pos : 0 < g.natDegree := by simp_all
  have h_tendsto_top : Filter.Tendsto (fun t ↦ g.eval t) Filter.atTop Filter.atTop := by
    rw [Polynomial.tendsto_atTop_iff_leadingCoeff_nonneg]
    exact ⟨Polynomial.natDegree_pos_iff_degree_pos.mp hnd_pos, hg_pos.le⟩
  have h_ex : ∃ x : ℝ, s < x ∧ 0 < g.eval x :=
    (Filter.Eventually.and (Filter.eventually_gt_atTop s)
      (h_tendsto_top.eventually_gt_atTop 0)).exists
  obtain ⟨x, hx_gt, hx_pos⟩ := h_ex
  have h_cont : ContinuousOn (fun t ↦ g.eval t) (Set.Icc s x) :=
    g.continuous.continuousOn
  have h_ivt : ∃ c ∈ Set.Ioo s x, g.eval c = 0 :=
    intermediate_value_Ioo hx_gt.le h_cont ⟨hsign, hx_pos⟩
  obtain ⟨c, hc, hc0⟩ := h_ivt
  exact ⟨c, hc.1, hc0⟩

/-- Opposite negative-to-positive endpoint evaluations force a polynomial
root strictly between the endpoints. -/
lemma exists_root_between_of_eval_neg_pos {g : ℝ[X]}
    (a b : ℝ) (hab : a < b) (hga : g.eval a < 0) (hgb : 0 < g.eval b) :
    ∃ x, a < x ∧ x < b ∧ g.IsRoot x := by
  have h_cont : ContinuousOn (fun t ↦ g.eval t) (Set.Icc a b) :=
    g.continuous.continuousOn
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Set.Ioo a b, g.eval c = 0 :=
    intermediate_value_Ioo hab.le h_cont ⟨hga, hgb⟩
  exact ⟨c, hc.1, hc.2, hc0⟩

/-- Opposite positive-to-negative endpoint evaluations force a polynomial
root strictly between the endpoints. -/
lemma exists_root_between_of_eval_pos_neg {g : ℝ[X]}
    (a b : ℝ) (hab : a < b) (hga : 0 < g.eval a) (hgb : g.eval b < 0) :
    ∃ x, a < x ∧ x < b ∧ g.IsRoot x := by
  have h_cont : ContinuousOn (fun t ↦ g.eval t) (Set.Icc a b) :=
    g.continuous.continuousOn
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Set.Ioo a b, g.eval c = 0 :=
    intermediate_value_Ioo' hab.le h_cont ⟨hgb, hga⟩
  exact ⟨c, hc.1, hc.2, hc0⟩

end RealRooted
