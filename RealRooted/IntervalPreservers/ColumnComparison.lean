module

public import RealRooted.IntervalPreservers.ColumnBlocks
import Mathlib.Tactic.Positivity

/-!
# Comparisons across a proportional block

We apply the two-column argument and its reversal to the paths `e:path`
in the proof of `l:sign` in the interval-preserver manuscript. The argument needs
only a constant degree along each nonvanishing path; this comes from compactness
of the target in `l:sign` and is prescribed in the fixed-degree version of
`lem:normalize`.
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
  obtain ⟨a, ha⟩ := sum_proportional (range (j - i)) (fun h => C (i + (h + 1)))
    (fun h => (pathWeight (j - i) (h + 1) t : ℂ)) (C j) fun h hh => by
    rcases (Nat.add_one_le_iff.mpr (mem_range.mp hh)).eq_or_lt with heq | hlt
    · exact ⟨1, by simp [show i + (h + 1) = j by rw [heq, Nat.add_sub_of_le hij.le]]⟩
    · exact hprop _ (by lia) (by lia)
  refine ⟨a, (1 - t) ^ (j - i), pow_pos (sub_pos.mpr ht.2) _, ?_⟩
  rw [columnPath, sum_range_succ', ha]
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

/-- A path whose interior points are positive real combinations `a • p + b • q`, with
`q ≠ 0` and `p` not a multiple of `q`, vanishes nowhere on `[0,1]` (`l:sign`). -/
private theorem columnPath_ne_zero (C : ℕ → ℂ[X]) (i j : ℕ) (hij : i ≤ j)
    (hi0 : C i ≠ 0) (hj0 : C j ≠ 0) {p q : ℂ[X]} (hq : q ≠ 0)
    (hind : ¬ ∃ c : ℂ, p = c • q)
    (hspan : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a : ℂ, ∃ b : ℝ,
      0 < b ∧ columnPath C i j t = a • p + (b : ℂ) • q)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : columnPath C i j t ≠ 0 := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · simpa [← h0] using hi0
  rcases eq_or_lt_of_le ht.2 with h1 | hlt
  · simpa [h1, columnPath_one C i j hij] using hj0
  obtain ⟨a, b, hb, heq⟩ := hspan t ⟨hpos, hlt⟩
  rw [heq]
  exact combo_ne_zero hq hind a b (Complex.ofReal_ne_zero.mpr hb.ne')

/-- The block comparison for one tested path, once a nonvanishing path is known
to have constant degree `D` (`l:sign`, `lem:normalize`). The second alternative
is reduced to the first by reversing the path. -/
private theorem column_block_comparison_of_degree (C : ℕ → ℂ[X]) (J : Set ℝ) (D i j : ℕ)
    (hij : i < j) (hadm : ∀ t ∈ Icc (0 : ℝ) 1, Admissible J (columnPath C i j t))
    (hdeg : (∀ t ∈ Icc (0 : ℝ) 1, columnPath C i j t ≠ 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, (columnPath C i j t).natDegree = D)
    (hi0 : C i ≠ 0) (hj0 : C j ≠ 0) (hind : ¬ ∃ c : ℂ, C i = c • C j)
    (hprop : (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i) ∨
      (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)) :
    SameLeadingRay (C i) (C j) := by
  have hcoeff (k : ℕ) := continuous_columnPath_coeff C i j k
  rcases hprop with hleft | hright
  · have hspan := columnPath_span_left C i j hij hleft
    have hne := columnPath_ne_zero C i j hij.le hi0 hj0 hj0 hind hspan
    exact positive_leadingCoeff_ratio_of_constant_degree J (columnPath C i j) D (C i) (C j)
      (columnPath_zero C i j) (columnPath_one C i j hij.le) (hdeg hne) hadm hne
      (fun k => (hcoeff k).continuousOn) hind hspan
  · have hind' : ¬ ∃ c : ℂ, C j = c • C i := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0
        exact hj0 (by simpa [h0] using hc)
      apply hind
      refine ⟨c⁻¹, ?_⟩
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hspan := columnPath_span_right C i j hij hright
    have hne := columnPath_ne_zero C i j hij.le hi0 hj0 hi0 hind' hspan
    have hrev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    exact SameLeadingRay.symm <| positive_leadingCoeff_ratio_of_constant_degree J
      (fun t => columnPath C i j (1 - t)) D (C j) (C i)
      (by simpa using columnPath_one C i j hij.le) (by simp)
      (fun t ht => hdeg hne (1 - t) (hrev t ht)) (fun t ht => hadm (1 - t) (hrev t ht))
      (fun t ht => hne (1 - t) (hrev t ht))
      (fun k => ((hcoeff k).comp (continuous_const.sub continuous_id)).continuousOn) hind'
      (fun t ht => hspan (1 - t) (by constructor <;> linarith [ht.1, ht.2]))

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
  have hbound (t : ℝ) : (columnPath C i j t).natDegree ≤ D :=
    columnPath_natDegree_le C i j D (fun k _ hkj =>
      Finset.le_sup (f := fun k => (C k).natDegree) (mem_range.mpr (by lia))) hij.le t
  refine column_block_comparison_of_degree C J (C j).natDegree i j hij (hadm i j hij.le hjn)
    (fun hne t ht => ?_) hi0 hj0 hind hprop
  simpa only [columnPath_one C i j hij.le] using natDegree_eq_on_path (Icc (0 : ℝ) 1)
    isPreconnected_Icc (columnPath C i j) D J hJ (fun t _ => hbound t) (hadm i j hij.le hjn)
    hne (fun k => (continuous_columnPath_coeff C i j k).continuousOn) ht
    ⟨zero_le_one, le_rfl⟩

/-- The comparisons needed for the finite block argument follow from the tested
paths themselves (`lem:normalize`). Here a prescribed degree on every nonvanishing
tested path replaces compactness of the target. -/
theorem column_block_comparison_fixed_degree (C : ℕ → ℂ[X]) (n D : ℕ) (J : Set ℝ)
    (hexact : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      columnPath C i j t ≠ 0 → (columnPath C i j t).natDegree = D)
    (hadm : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      Admissible J (columnPath C i j t))
    (i j : ℕ) (hij : i < j) (hjn : j ≤ n) (hi0 : C i ≠ 0) (hj0 : C j ≠ 0)
    (hind : ¬ ∃ c : ℂ, C i = c • C j)
    (hprop : (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i) ∨
      (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)) :
    SameLeadingRay (C i) (C j) :=
  column_block_comparison_of_degree C J D i j hij (hadm i j hij.le hjn)
    (fun hne t ht => hexact i j hij.le hjn t ht (hne t ht)) hi0 hj0 hind hprop

end

end

end RealRooted.IntervalPreservers
