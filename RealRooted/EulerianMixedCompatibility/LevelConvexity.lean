module

public import RealRooted.EulerianMixedCompatibility.AnchoredCapacity
public import RealRooted.SimpleRoots
import RealRooted.LaguerreInequalities
import RealRooted.LaguerreInequalities.CriticalPoint
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.CriticalValueContinuation
import RealRooted.SequenceClosure
import RealRooted.Derivative.Algebra
import RealRooted.Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Constant shifts of real-rooted polynomials: convexity and critical values

For a real polynomial `p` we study the set of levels `s` for which `p - s` splits over `ℝ`.

* **Convexity.** The set is an interval: if `p - a` and `p - b` split, then so does `p - s`
  for every `a ≤ s ≤ b` (`RealRooted.splits_sub_C_of_le_of_le`). Repeated roots and constant
  polynomials are allowed. The proof uses the Laguerre-form characterization
  `RealRooted.splits_iff_splits_derivative_and_forms_nonneg`: subtracting `s` leaves `p'`
  unchanged and moves both Laguerre forms affinely in `s`. In the language of anchored Euler
  capacities, `LevelCapacity a b p` holds as soon as both endpoint shifts split
  (`RealRooted.levelCapacity_iff_splits_endpoints`).
* **Critical values.** If `p` splits with simple roots and has positive degree, then `p - c`
  splits if and only if `c` is at most every positive critical value of `p` and at least every
  negative one (`RealRooted.splits_sub_C_iff_critical`). For `c ≥ 0` only the positive local
  maxima matter (`RealRooted.splits_sub_C_iff_le_critical_values`).

These are the general root-count lemmas behind the A157012 and A366159 reductions of
RealRooted issue #2515.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- **Constant shifts form an interval.** If `p - a` and `p - b` split, then `p - s` splits
for every level `a ≤ s ≤ b`. No degree or simple-root hypothesis is needed. -/
theorem splits_sub_C_of_le_of_le {p : ℝ[X]} {a b s : ℝ} (ha : (p - C a).Splits)
    (hb : (p - C b).Splits) (has : a ≤ s) (hsb : s ≤ b) : (p - C s).Splits := by
  rw [splits_iff_splits_derivative_and_forms_nonneg] at ha hb ⊢
  refine ⟨by simpa using ha.1, fun t => ?_⟩
  obtain ⟨ha1, ha2⟩ := ha.2 t
  obtain ⟨hb1, hb2⟩ := hb.2 t
  simp only [eval_laguerreForm, eval_secondLaguerreForm, derivative_sub, derivative_C,
    sub_zero, eval_sub, eval_C] at ha1 ha2 hb1 hb2 ⊢
  have hs1 : 0 ≤ s - a := sub_nonneg.2 has
  have hs2 : 0 ≤ b - s := sub_nonneg.2 hsb
  constructor
  · rcases le_total 0 ((derivative (derivative p)).eval t) with h | h
    · nlinarith [mul_nonneg hs1 h]
    · nlinarith [mul_nonneg hs2 (neg_nonneg.2 h)]
  · rcases le_total 0 ((derivative (derivative (derivative (derivative p)))).eval t) with h | h
    · nlinarith [mul_nonneg hs2 h]
    · nlinarith [mul_nonneg hs1 (neg_nonneg.2 h)]

/-- A level capacity is determined by its two endpoints: for `a ≤ b`, every shift in `[a, b]`
splits as soon as the two endpoint shifts split. -/
theorem levelCapacity_iff_splits_endpoints {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b) :
    LevelCapacity a b p ↔ (p - C a).Splits ∧ (p - C b).Splits :=
  ⟨fun h => ⟨h a le_rfl hab, h b hab le_rfl⟩, fun h _ hs ht =>
    splits_sub_C_of_le_of_le h.1 h.2 hs ht⟩

/-- **Laguerre sign at a critical point.** If `p` splits and has positive degree, then at a
critical point `ξ` with `p ξ ≠ 0` we have `p ξ * p'' ξ < 0`. -/
theorem eval_mul_eval_derivative_derivative_neg_of_splits {p : ℝ[X]} (hp : p.Splits)
    (hd : p.natDegree ≠ 0) {ξ : ℝ} (hξ : p.derivative.IsRoot ξ) (hpξ : p.eval ξ ≠ 0) :
    p.eval ξ * (derivative (derivative p)).eval ξ < 0 :=
  eval_mul_eval_derivative_derivative_neg_of_forms_nonneg (derivative_ne_zero.mpr hd)
    (fun t => (laguerreForm_eval_nonneg_and_secondLaguerreForm_eval_nonneg hp t).1)
    (fun t => (laguerreForm_eval_nonneg_and_secondLaguerreForm_eval_nonneg hp t).2) hξ hpξ

/-- Positive leading coefficient is unchanged by subtracting a constant at positive degree. -/
private lemma posLeading_sub_const {p : ℝ[X]} (hp : HasPosLeadingCoeff p)
    (hd : p.natDegree ≠ 0) (s : ℝ) : HasPosLeadingCoeff (p - C s) := by
  change 0 < (p - C s).leadingCoeff
  rwa [leadingCoeff, natDegree_sub_C, coeff_sub, coeff_C, ite_eq_right hd, sub_zero]

/-- The two-sided critical-value condition on a level `c`. -/
private lemma sub_C_mul_nonpos_of_critical {p : ℝ[X]} (hp : p.Splits) (hs : HasSimpleRoots p)
    (hd : p.natDegree ≠ 0) {c ξ : ℝ} (hξ : p.derivative.IsRoot ξ)
    (hc : (0 < p.eval ξ → c ≤ p.eval ξ) ∧ (p.eval ξ < 0 → p.eval ξ ≤ c)) :
    (p.eval ξ - c) * (derivative (derivative p)).eval ξ ≤ 0 := by
  have hpξ : p.eval ξ ≠ 0 := fun h => hs.eval_derivative_ne_zero h hξ
  have hl := eval_mul_eval_derivative_derivative_neg_of_splits hp hd hξ hpξ
  rcases lt_or_gt_of_ne hpξ with hneg | hpos
  · have h2 : 0 < (derivative (derivative p)).eval ξ := by nlinarith
    nlinarith [hc.2 hneg]
  · have h2 : (derivative (derivative p)).eval ξ < 0 := by nlinarith
    nlinarith [hc.1 hpos]

/-- The sufficiency direction of the critical-value test for a positive leading coefficient. -/
private lemma splits_sub_C_of_critical_of_pos {p : ℝ[X]} (hpos : HasPosLeadingCoeff p)
    (hp : p.Splits) (hs : HasSimpleRoots p) (hd : p.natDegree ≠ 0) {c : ℝ}
    (hc : ∀ ξ, p.derivative.IsRoot ξ →
      (0 < p.eval ξ → c ≤ p.eval ξ) ∧ (p.eval ξ < 0 → p.eval ξ ≤ c)) :
    (p - C c).Splits := by
  have hdeg : (p - C c).natDegree = p.derivative.natDegree + 1 := by
    rw [natDegree_sub_C, natDegree_derivative]
    lia
  refine right_splits_of_strictInterl (strictInterl_of_eval_mul_derivative_nonpos
    (hpos.derivative hd) hp.derivative (hs.derivative_of_splits hp hd).roots_nodup
    (posLeading_sub_const hpos hd c) (by lia) hdeg.le fun ξ hξ => ?_)
  simpa using sub_C_mul_nonpos_of_critical hp hs hd hξ (hc ξ hξ)

/-- **Critical-value test for constant shifts.** Let `p` split with simple roots and positive
degree. Then `p - c` splits if and only if `c ≤ p ξ` at every critical point `ξ` with
`p ξ > 0` and `p ξ ≤ c` at every critical point with `p ξ < 0`. -/
theorem splits_sub_C_iff_critical {p : ℝ[X]} (hp : p.Splits) (hs : HasSimpleRoots p)
    (hd : p.natDegree ≠ 0) (c : ℝ) :
    (p - C c).Splits ↔ ∀ ξ, p.derivative.IsRoot ξ →
      (0 < p.eval ξ → c ≤ p.eval ξ) ∧ (p.eval ξ < 0 → p.eval ξ ≤ c) := by
  constructor
  · intro hc ξ hξ
    by_cases hcξ : p.eval ξ = c
    · exact ⟨fun _ => hcξ.ge, fun _ => hcξ.le⟩
    have hpξ : p.eval ξ ≠ 0 := fun h => hs.eval_derivative_ne_zero h hξ
    have h1 := eval_mul_eval_derivative_derivative_neg_of_splits hp hd hξ hpξ
    have h2 := eval_mul_eval_derivative_derivative_neg_of_splits hc
      (by rwa [natDegree_sub_C]) (by simpa using hξ)
      (by simpa [sub_eq_zero] using hcξ)
    simp only [derivative_sub, derivative_C, sub_zero, eval_sub, eval_C] at h2
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩
    · have h3 : (derivative (derivative p)).eval ξ < 0 := by nlinarith
      nlinarith
    · have h3 : 0 < (derivative (derivative p)).eval ξ := by nlinarith
      nlinarith
  · intro hc
    rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hs.ne_zero) with hneg | hpos
    · have hmain := splits_sub_C_of_critical_of_pos (p := -p) (c := -c)
        (by simpa [HasPosLeadingCoeff] using hneg) hp.neg
        (by simpa using hs.C_mul (c := -1) (by norm_num)) (by rwa [natDegree_neg])
        fun ξ hξ => by
          have h := hc ξ (by simpa using hξ)
          simp only [eval_neg, neg_pos, neg_lt_zero, neg_le_neg_iff]
          exact ⟨h.2, h.1⟩
      simpa [sub_eq_add_neg, add_comm] using hmain.neg
    · exact splits_sub_C_of_critical_of_pos hpos hp hs hd hc

/-- **Nonnegative levels.** Let `p` split with simple roots and positive degree, and let
`c ≥ 0`. Then `p - c` splits if and only if `c ≤ p ξ` at every critical point `ξ` with
`p ξ > 0`, i.e. at every positive local maximum of `p`. -/
theorem splits_sub_C_iff_le_critical_values {p : ℝ[X]} (hp : p.Splits)
    (hs : HasSimpleRoots p) (hd : p.natDegree ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    (p - C c).Splits ↔ ∀ ξ, p.derivative.IsRoot ξ → 0 < p.eval ξ → c ≤ p.eval ξ := by
  rw [splits_sub_C_iff_critical hp hs hd]
  exact forall₂_congr fun ξ _ => ⟨fun h => h.1, fun h => ⟨h, fun hneg => by linarith⟩⟩

end RealRooted
