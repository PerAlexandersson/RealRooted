module

public import RealRooted.IntervalPreservers.ColumnBlocks
import Mathlib.Tactic.Positivity

/-!
# Comparisons across a proportional block

We apply the two-column argument and its reversal to the paths `e:path`
in the proof of `l:sign` in the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem sum_proportional (s : Finset ℕ) (C : ℕ → ℂ[X]) (w : ℕ → ℂ)
    (p : ℂ[X]) (h : ∀ k ∈ s, ∃ c : ℂ, C k = c • p) :
    ∃ c : ℂ, (∑ k ∈ s, w k • C k) = c • p := by
  have hmem : (∑ k ∈ s, w k • C k) ∈ Submodule.span ℂ {p} := by
    apply Submodule.sum_mem
    intro k hk
    obtain ⟨c, hc⟩ := h k hk
    rw [hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc.symm⟩

/-- When intermediate columns are proportional to the left endpoint, the path
has two coordinates with a positive right coordinate (`l:sign`). -/
theorem columnPath_span_left (C : ℕ → ℂ[X]) (i j : ℕ) (hij : i < j)
    (hprop : ∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ a : ℂ, ∃ b : ℝ, 0 < b ∧ columnPath C i j t = a • C i + (b : ℂ) • C j := by
  have hfirst : ∀ h ∈ range (j - i), ∃ c : ℂ, C (i + h) = c • C i := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hhpos
    · exact ⟨1, by simp⟩
    · apply hprop <;> have := mem_range.mp hh <;> lia
  obtain ⟨a, ha⟩ := sum_proportional (range (j - i)) (fun h => C (i + h))
    (fun h => (pathWeight (j - i) h t : ℂ)) (C i) hfirst
  refine ⟨a, t ^ (j - i), pow_pos ht.1 _, ?_⟩
  rw [columnPath, sum_range_succ, ha]
  simp [pathWeight, Nat.add_sub_of_le hij.le]

/-- The reversed path has a positive coordinate at the left endpoint when
intermediate columns are proportional to the right endpoint (`l:sign`). -/
theorem columnPath_span_right (C : ℕ → ℂ[X]) (i j : ℕ) (hij : i < j)
    (hprop : ∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ a : ℂ, ∃ b : ℝ, 0 < b ∧ columnPath C i j t = a • C j + (b : ℂ) • C i := by
  let s := (range (j - i + 1)).erase 0
  have hrest : ∀ h ∈ s, ∃ c : ℂ, C (i + h) = c • C j := by
    intro h hh
    have hh0 : h ≠ 0 := (mem_erase.mp hh).1
    have hhle : h ≤ j - i := Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hh).2)
    rcases hhle.eq_or_lt with heq | hlt
    · exact ⟨1, by simp [heq, Nat.add_sub_of_le hij.le]⟩
    · apply hprop <;> lia
  obtain ⟨a, ha⟩ := sum_proportional s (fun h => C (i + h))
    (fun h => (pathWeight (j - i) h t : ℂ)) (C j) hrest
  refine ⟨a, (1 - t) ^ (j - i), pow_pos (sub_pos.mpr ht.2) _, ?_⟩
  rw [columnPath, ← Finset.sum_erase_add _ _ (show 0 ∈ range (j - i + 1) by simp)]
  rw [show (∑ h ∈ (range (j - i + 1)).erase 0,
      (pathWeight (j - i) h t : ℂ) • C (i + h)) = a • C j from ha]
  simp [pathWeight]

private theorem combo_ne_zero {p q : ℂ[X]} (hq : q ≠ 0)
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
paths themselves (`l:sign`). -/
theorem column_block_comparison (C : ℕ → ℂ[X]) (n : ℕ) (J : Set ℝ)
    (hJ : IsCompact J)
    (hadm : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      Admissible J (columnPath C i j t))
    (i j : ℕ) (hij : i < j) (hjn : j ≤ n) (hi0 : C i ≠ 0) (hj0 : C j ≠ 0)
    (hind : ¬ ∃ c : ℂ, C i = c • C j)
    (hprop : (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i) ∨
      (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)) :
    SameLeadingRay (C i) (C j) := by
  let D := (range (n + 1)).sup fun k => (C k).natDegree
  have hbound : ∀ t : ℝ, (columnPath C i j t).natDegree ≤ D := by
    intro t
    apply columnPath_natDegree_le C i j D ?_ hij.le t
    intro k _ hkj
    exact Finset.le_sup (f := fun k => (C k).natDegree) (mem_range.mpr (by lia))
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
    exact combo_ne_zero hj0 hind a b (Complex.ofReal_ne_zero.mpr hb.ne')
  rcases hprop with hleft | hright
  · have hspan := columnPath_span_left C i j hij hleft
    exact positive_leadingCoeff_ratio_on_path J hJ (columnPath C i j) D (C i) (C j)
      (columnPath_zero C i j) (columnPath_one C i j hij.le)
      (fun t _ => hbound t) (hadm i j hij.le hjn)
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
      exact combo_ne_zero hi0 hind' a b (Complex.ofReal_ne_zero.mpr hb.ne')
    have hrev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have h := positive_leadingCoeff_ratio_on_path J hJ (fun t => columnPath C i j (1 - t))
      D (C j) (C i) (by simpa using columnPath_one C i j hij.le) (by simp)
      (fun t _ => hbound (1 - t)) (fun t ht => hadm i j hij.le hjn (1 - t) (hrev t ht))
      (fun t ht => hne (1 - t) (hrev t ht))
      (fun k => ((continuous_columnPath_coeff C i j k).comp
        (continuous_const.sub continuous_id)).continuousOn) hind'
      (fun t ht => hspan (1 - t) (by constructor <;> linarith [ht.1, ht.2]))
    exact SameLeadingRay.symm h

end

end

end RealRooted.IntervalPreservers
