module

public import RealRooted.IntervalPreservers.ConstantDegreeComparison
public import RealRooted.IntervalPreservers.BlockNormalization
import Mathlib.Tactic.Positivity

/-!
# Fixed-degree comparisons across proportional blocks

We keep the prescribed target itself in `lem:normalize`. The pole
transformation supplies the exact degree on each nonvanishing path.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem fixed_combo_ne_zero {p q : ℂ[X]} (hq : q ≠ 0)
    (hind : ¬ ∃ c : ℂ, p = c • q) (a b : ℂ) (hb : b ≠ 0) :
    a • p + b • q ≠ 0 := by
  intro h
  by_cases ha : a = 0
  · have h' : b • q = 0 := by simpa [ha] using h
    exact (smul_ne_zero hb hq) h'
  · have h' := congrArg (fun s : ℂ[X] => a⁻¹ • s) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] at h'
    apply hind
    exact ⟨-(a⁻¹ * b), by simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h'⟩

/-- The comparisons needed for the finite block argument follow from the tested
paths themselves (`lem:normalize`). -/
theorem column_block_comparison_fixed_degree (C : ℕ → ℂ[X]) (n D : ℕ) (J : Set ℝ)
    (hexact : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      columnPath C i j t ≠ 0 → (columnPath C i j t).natDegree = D)
    (hadm : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      Admissible J (columnPath C i j t))
    (i j : ℕ) (hij : i < j) (hjn : j ≤ n) (hi0 : C i ≠ 0) (hj0 : C j ≠ 0)
    (hind : ¬ ∃ c : ℂ, C i = c • C j)
    (hprop : (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i) ∨
      (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)) :
    SameLeadingRay (C i) (C j) := by
  have hends (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hspan : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a : ℂ, ∃ b : ℝ,
        0 < b ∧ columnPath C i j t = a • C i + (b : ℂ) • C j) :
      columnPath C i j t ≠ 0 := by
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · simpa [← h0] using hi0
    rcases eq_or_lt_of_le ht.2 with h1 | hlt
    · simpa [h1, columnPath_one C i j hij.le] using hj0
    obtain ⟨a, b, hb, heq⟩ := hspan t ⟨hpos, hlt⟩
    rw [heq]
    exact fixed_combo_ne_zero hj0 hind a b (Complex.ofReal_ne_zero.mpr hb.ne')
  rcases hprop with hleft | hright
  · have hspan := columnPath_span_left C i j hij hleft
    exact positive_leadingCoeff_ratio_of_constant_degree J (columnPath C i j) D (C i) (C j)
      (columnPath_zero C i j) (columnPath_one C i j hij.le)
      (fun t ht => hexact i j hij.le hjn t ht (hends t ht hspan))
      (hadm i j hij.le hjn)
      (fun t ht => hends t ht hspan)
      (fun k => (continuous_columnPath_coeff C i j k).continuousOn) hind hspan
  · have hind' : ¬ ∃ c : ℂ, C j = c • C i := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0
        exact hj0 (by simpa [h0] using hc)
      apply hind
      refine ⟨c⁻¹, ?_⟩
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hspan := columnPath_span_right C i j hij hright
    have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : columnPath C i j t ≠ 0 := by
      rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · simpa [← h0] using hi0
      rcases eq_or_lt_of_le ht.2 with h1 | hlt
      · simpa [h1, columnPath_one C i j hij.le] using hj0
      obtain ⟨a, b, hb, heq⟩ := hspan t ⟨hpos, hlt⟩
      rw [heq]
      exact fixed_combo_ne_zero hi0 hind' a b (Complex.ofReal_ne_zero.mpr hb.ne')
    have hrev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have h := positive_leadingCoeff_ratio_of_constant_degree J (fun t => columnPath C i j (1 - t))
      D (C j) (C i) (by simpa using columnPath_one C i j hij.le) (by simp)
      (fun t ht => hexact i j hij.le hjn (1 - t) (hrev t ht) (hne _ (hrev t ht)))
      (fun t ht => hadm i j hij.le hjn (1 - t) (hrev t ht))
      (fun t ht => hne (1 - t) (hrev t ht))
      (fun k => ((continuous_columnPath_coeff C i j k).comp
        (continuous_const.sub continuous_id)).continuousOn) hind'
      (fun t ht => hspan (1 - t) (by constructor <;> linarith [ht.1, ht.2]))
    exact SameLeadingRay.symm h

end

end

end RealRooted.IntervalPreservers
