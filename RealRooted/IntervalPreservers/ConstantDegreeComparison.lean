module

public import RealRooted.IntervalPreservers.PairNormalization
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Phase comparison when the degree is already fixed

The pole transform supplies constant degree directly. We reuse the
real-monic coordinate argument of `lem:normalize` without a compact
target or any closure of that target.
-/

open Polynomial Set
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The nonvanishing comparison path needs only its fixed degree and
reality of its monic parts (`lem:normalize`). -/
theorem positive_leadingCoeff_ratio_of_constant_degree (J : Set ℝ)
    (P : ℝ → ℂ[X]) (D : ℕ) (p q : ℂ[X]) (h0 : P 0 = p) (h1 : P 1 = q)
    (hexact : ∀ t ∈ Icc (0 : ℝ) 1, (P t).natDegree = D)
    (hadm : ∀ t ∈ Icc (0 : ℝ) 1, Admissible J (P t))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, P t ≠ 0)
    (hcoeff : ∀ k, ContinuousOn (fun t => (P t).coeff k) (Icc (0 : ℝ) 1))
    (hind : ¬ ∃ c : ℂ, p = c • q)
    (hspan : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a : ℂ, ∃ b : ℝ,
      0 < b ∧ P t = a • p + (b : ℂ) • q) :
    p.natDegree = q.natDegree ∧
      ∃ c : ℝ, 0 < c ∧ p.leadingCoeff = (c : ℂ) * q.leadingCoeff := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hqd : q.natDegree = D := by simpa only [h1] using hexact 1 hone
  have hdegrees (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (P t).natDegree = q.natDegree := (hexact t ht).trans hqd.symm
  have hp0 : p ≠ 0 := by simpa only [h0] using hne 0 hzero
  have hq0 : q ≠ 0 := by simpa only [h1] using hne 1 hone
  have hpq : p.natDegree = q.natDegree := by simpa only [h0] using hdegrees 0 hzero
  let f : ℝ → ℂ := fun t => (P t).coeff q.natDegree / q.leadingCoeff
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (hcoeff q.natDegree).div_const q.leadingCoeff
  have hfne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    dsimp only [f]
    rw [← hdegrees t ht, coeff_natDegree]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr (hne t ht))
      (leadingCoeff_ne_zero.mpr hq0)
  have hfreal : EqOn (fun t => (f t).im) (fun _ => 0) (Ioo (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨a, b, hb, heq⟩ := hspan t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    dsimp only [f]
    rw [← hdegrees t ht', coeff_natDegree]
    exact leadingCoeff_ratio_im_eq_zero (by simpa only [h0] using hadm 0 hzero)
      (by simpa only [h1] using hadm 1 hone) (hadm t ht') hp0 hq0 (hne t ht')
      hind q.natDegree hpq rfl (hdegrees t ht') a b hb.ne' heq
  have hfreal' : EqOn (fun t => (f t).im) (fun _ => 0) (Icc (0 : ℝ) 1) := by
    apply hfreal.of_subset_closure (Complex.continuous_im.comp_continuousOn hf)
      continuousOn_const Ioo_subset_Icc_self
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hf1 : f 1 = 1 := by simp [f, h1, leadingCoeff_ne_zero.mpr hq0]
  have hpos : 0 < (f 0).re := by
    by_contra h
    have hle : (f 0).re ≤ 0 := le_of_not_gt h
    obtain ⟨t, ht, htre⟩ := intermediate_value_Icc zero_le_one
      (Complex.continuous_re.comp_continuousOn hf)
      (show (0 : ℝ) ∈ Icc (f 0).re (f 1).re by simp [hf1, hle])
    apply hfne t ht
    apply Complex.ext
    · simpa using htre
    · exact hfreal' ht
  refine ⟨hpq, (f 0).re, hpos, ?_⟩
  have hf0 : f 0 = ((f 0).re : ℂ) := by
    apply Complex.ext <;> simp [hfreal' hzero]
  have h : p.leadingCoeff / q.leadingCoeff = ((f 0).re : ℂ) := by
    simpa only [f, h0, ← hpq, coeff_natDegree] using hf0
  exact (div_eq_iff (leadingCoeff_ne_zero.mpr hq0)).mp h

end

end

end RealRooted.IntervalPreservers
