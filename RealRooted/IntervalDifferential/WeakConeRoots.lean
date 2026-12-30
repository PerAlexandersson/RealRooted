/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.EndpointWeight
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.IntervalDifferential.DiagonalNecessity
import RealRooted.IntervalDifferential.WeakCone
import Mathlib.Tactic

/-!
# Root location in the weak interval cone

For `T = (X² - 1) ∂ + c X - a` with `|a| ≤ c`, every positive-leading real-rooted `F` with
roots in `[-1, 1]` has `T F = 0` or `T F` positive-leading, real-rooted and rooted in
`[-1, 1]` (`intervalLinearFactor_roots_mem_Icc`). Hence every nonzero output of the weak-cone
theorem `intervalLinearFactor_interl_of_matched_shift` has positive leading coefficient and all
roots in `[-1, 1]` (`intervalLinearFactor_interl_roots_of_matched_shift`), as stated in the
closed-interval extension of RealRooted issue #2669.

Real-rootedness of `T F` comes from the weak-cone theorem applied to the pair `F ≪ F` with
`k = 0`. Outside `[-1, 1]` the logarithmic derivative `F'/F = ∑ 1/(x - z)` and the affine weight
`c x - a` have the same strict sign, so `T F` has no root there.
-/

public noncomputable section

open Polynomial

namespace RealRooted.IntervalDifferential

/-- A sum of positive terms over a nonempty multiset is positive. -/
private theorem multiset_sum_map_pos {s : Multiset ℝ} {f : ℝ → ℝ} (hf : ∀ z ∈ s, 0 < f z)
    (hs : s ≠ 0) : 0 < (s.map f).sum := by
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hs
  rw [← Multiset.cons_erase hz, Multiset.map_cons, Multiset.sum_cons]
  refine add_pos_of_pos_of_nonneg (hf z hz) (Multiset.sum_nonneg fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  exact (hf x (Multiset.mem_of_mem_erase hx)).le

/-- To the right of every root the logarithmic derivative is positive. -/
private theorem sum_one_div_sub_pos {s : Multiset ℝ} {x : ℝ} (hs : s ≠ 0)
    (h : ∀ z ∈ s, z < x) : 0 < (s.map fun z => 1 / (x - z)).sum :=
  multiset_sum_map_pos (fun z hz => one_div_pos.2 (sub_pos.2 (h z hz))) hs

/-- To the left of every root the logarithmic derivative is negative. -/
private theorem sum_one_div_sub_neg {s : Multiset ℝ} {x : ℝ} (hs : s ≠ 0)
    (h : ∀ z ∈ s, x < z) : (s.map fun z => 1 / (x - z)).sum < 0 := by
  have hpos := multiset_sum_map_pos (f := fun z => -(1 / (x - z)))
    (fun z hz => neg_pos.2 (one_div_neg.2 (sub_neg.2 (h z hz)))) hs
  rw [Multiset.sum_map_neg] at hpos
  linarith

/-- **Root location for a linear insertion.** If `|a| ≤ c` and `F` is positive-leading and
real-rooted with roots in `[-1, 1]`, then `T F = (X² - 1) F' + (c X - a) F` is zero or is
positive-leading and real-rooted with all roots in `[-1, 1]`. -/
theorem intervalLinearFactor_roots_mem_Icc (c a : ℝ) (ha : |a| ≤ c) {F : ℝ[X]}
    (hFpos : HasPosLeadingCoeff F) (hF : F.Splits) (hFi : ∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1)
    (hT : intervalLinearFactor c a F ≠ 0) :
    HasPosLeadingCoeff (intervalLinearFactor c a F) ∧ (intervalLinearFactor c a F).Splits ∧
      ∀ r ∈ (intervalLinearFactor c a F).roots, -1 ≤ r ∧ r ≤ 1 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  have hc : 0 ≤ c := by linarith
  have hzero (hn : F.natDegree = 0) (hc0 : c = 0) : False := by
    refine hT ?_
    rw [eq_C_of_natDegree_eq_zero hn, hc0, show a = 0 by linarith]
    simp [intervalLinearFactor]
  refine ⟨intervalLinearFactor_hasPosLeadingCoeff_of_pos c a hFpos ?_, ?_, fun r hr => ?_⟩
  · by_contra h
    have hn : (F.natDegree : ℝ) = 0 := by linarith [(Nat.cast_nonneg F.natDegree : (0 : ℝ) ≤ _)]
    exact hzero (by exact_mod_cast hn) (by linarith [(Nat.cast_nonneg F.natDegree : (0 : ℝ) ≤ _)])
  · have h := intervalLinearFactor_interl_of_matched_shift c a 0 ha ⟨le_rfl, zero_le_one⟩
      (StrictInterl.refl hFpos.ne_zero hF) hFpos hFpos hFi hFi
    rw [add_zero, sub_zero] at h
    rcases h with h | h | h
    · exact absurd h hT
    · exact absurd h hT
    · exact h.1.2
  · have hTr : (intervalLinearFactor c a F).eval r = 0 := (mem_roots hT).1 hr
    by_contra hout
    have hout' : 1 < r ∨ r < -1 := by
      by_contra h
      push Not at h hout
      exact absurd (hout h.2) (not_lt.2 h.1)
    have hFr : F.eval r ≠ 0 := fun h => by
      have := hFi r ((mem_roots hFpos.ne_zero).2 h)
      rcases hout' with h' | h' <;> linarith
    set S := (F.roots.map fun z => 1 / (r - z)).sum with hS
    have hkey : (r ^ 2 - 1) * S + (c * r - a) = 0 := by
      rw [intervalLinearFactor_eval, hF.eval_derivative_eq_eval_mul_sum hFr] at hTr
      have h : F.eval r * ((r ^ 2 - 1) * S + (c * r - a)) = 0 := by linear_combination hTr
      exact (mul_eq_zero.1 h).resolve_left hFr
    by_cases hroots : F.roots = 0
    · have hn : F.natDegree = 0 := by
        rw [← splits_iff_card_roots.mp hF, hroots, Multiset.card_zero]
      rw [hS, hroots, Multiset.map_zero, Multiset.sum_zero, mul_zero, zero_add] at hkey
      refine hzero hn ?_
      rcases hout' with h | h <;> nlinarith
    · rcases hout' with h | h
      · have hSpos := sum_one_div_sub_pos hroots fun z hz => (hFi z hz).2.trans_lt h
        nlinarith [mul_pos (show 0 < r ^ 2 - 1 by nlinarith) hSpos,
          mul_nonneg hc (show 0 ≤ r - 1 by linarith)]
      · have hSneg := sum_one_div_sub_neg hroots fun z hz => h.trans_le (hFi z hz).1
        nlinarith [mul_neg_of_pos_of_neg (show 0 < r ^ 2 - 1 by nlinarith) hSneg,
          mul_nonneg hc (show 0 ≤ -1 - r by linarith)]

/-- **Root location in the weak interval cone (RealRooted issue #2669).** Under the
hypotheses of the weak-cone theorem `intervalLinearFactor_interl_of_matched_shift`, the two
outputs `T F` and `R E`, with `T = (X² - 1) ∂ + (d + k) X - (b - k)` and
`R = (X² - 1) ∂ + d X - b`, interlace in the zero-aware sense, and each nonzero output has
positive leading coefficient, splits, and has all roots in `[-1, 1]`. -/
theorem intervalLinearFactor_interl_roots_of_matched_shift (d b k : ℝ) {F E : ℝ[X]}
    (hb : |b| ≤ d) (hk : 0 ≤ k ∧ k ≤ 1) (hFE : StrictInterl F E)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) (hEi : ∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) :
    Interl (intervalLinearFactor (d + k) (b - k) F) (intervalLinearFactor d b E) ∧
      (intervalLinearFactor (d + k) (b - k) F ≠ 0 →
        HasPosLeadingCoeff (intervalLinearFactor (d + k) (b - k) F) ∧
          (intervalLinearFactor (d + k) (b - k) F).Splits ∧
          ∀ r ∈ (intervalLinearFactor (d + k) (b - k) F).roots, -1 ≤ r ∧ r ≤ 1) ∧
      (intervalLinearFactor d b E ≠ 0 →
        HasPosLeadingCoeff (intervalLinearFactor d b E) ∧ (intervalLinearFactor d b E).Splits ∧
          ∀ r ∈ (intervalLinearFactor d b E).roots, -1 ≤ r ∧ r ≤ 1) := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have hb' : |b - k| ≤ d + k := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨intervalLinearFactor_interl_of_matched_shift d b k hb hk hFE hFpos hEpos hFi hEi,
    intervalLinearFactor_roots_mem_Icc (d + k) (b - k) hb' hFpos hFE.1.2 hFi,
    intervalLinearFactor_roots_mem_Icc d b hb hEpos hFE.2.1.2 hEi⟩

end RealRooted.IntervalDifferential
