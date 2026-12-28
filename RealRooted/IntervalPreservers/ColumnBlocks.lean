module

public import RealRooted.IntervalPreservers.ColumnPaths
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Connecting proportional blocks of endpoint columns

We implement the finite ordered-block argument in `l:sign` of
the interval-preserver manuscript. Zero columns are allowed throughout.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Positive real proportionality of leading coefficients at the same degree
(`l:sign`). -/
@[expose] def SameLeadingRay (p q : ℂ[X]) : Prop :=
  p.natDegree = q.natDegree ∧
    ∃ c : ℝ, 0 < c ∧ p.leadingCoeff = (c : ℂ) * q.leadingCoeff

theorem SameLeadingRay.refl (p : ℂ[X]) : SameLeadingRay p p := by
  exact ⟨rfl, 1, zero_lt_one, by simp⟩

theorem SameLeadingRay.symm {p q : ℂ[X]} (h : SameLeadingRay p q) :
    SameLeadingRay q p := by
  obtain ⟨hd, c, hc, heq⟩ := h
  refine ⟨hd.symm, c⁻¹, inv_pos.mpr hc, ?_⟩
  rw [Complex.ofReal_inv, heq, ← mul_assoc, inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]

theorem SameLeadingRay.trans {p q r : ℂ[X]} (h : SameLeadingRay p q)
    (h' : SameLeadingRay q r) : SameLeadingRay p r := by
  obtain ⟨hd, c, hc, heq⟩ := h
  obtain ⟨hd', c', hc', heq'⟩ := h'
  refine ⟨hd.trans hd', c * c', mul_pos hc hc', ?_⟩
  rw [heq, heq', Complex.ofReal_mul, mul_assoc]

private theorem proportional_symm {p q : ℂ[X]} (hp : p ≠ 0)
    (h : ∃ c : ℂ, p = c • q) : ∃ c : ℂ, q = c • p := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by
    intro h0
    exact hp (by simpa [h0] using hc)
  refine ⟨c⁻¹, ?_⟩
  rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

private theorem proportional_trans {p q r : ℂ[X]} (h : ∃ c : ℂ, p = c • q)
    (h' : ∃ c : ℂ, q = c • r) : ∃ c : ℂ, p = c • r := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  exact ⟨c * c', smul_smul _ _ _⟩

/-- The comparisons between neighboring proportional blocks connect every
surviving column when the columns do not have rank at most one (`l:sign`). -/
theorem sameLeadingRay_of_block_comparisons (C : ℕ → ℂ[X]) (n : ℕ)
    (hnotone : ∀ k ≤ n, C k ≠ 0 → ∃ l ≤ n, ¬ ∃ c : ℂ, C l = c • C k)
    (hcompare : ∀ i j, i < j → j ≤ n → C i ≠ 0 → C j ≠ 0 →
      (¬ ∃ c : ℂ, C i = c • C j) →
      ((∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i) ∨
        (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)) →
      SameLeadingRay (C i) (C j))
    (a : ℕ) (ha0 : C a ≠ 0)
    (hfirst : ∀ k < a, C k = 0) :
    ∀ k ≤ n, C k ≠ 0 → SameLeadingRay (C k) (C a) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn hk0
    have hak : a ≤ k := by
      by_contra h
      exact hk0 (hfirst k (lt_of_not_ge h))
    by_cases hprior : ∃ j < k, C j ≠ 0 ∧ ¬ ∃ c : ℂ, C j = c • C k
    · let s := (range k).filter fun j => C j ≠ 0 ∧ ¬ ∃ c : ℂ, C j = c • C k
      have hs : s.Nonempty := by
        obtain ⟨j, hj, hj0, hjp⟩ := hprior
        exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hj0, hjp⟩⟩
      let j := s.max' hs
      have hjmem : j ∈ s := Finset.max'_mem s hs
      have hjk : j < k := mem_range.mp (mem_filter.mp hjmem).1
      have hj0 := (mem_filter.mp hjmem).2.1
      have hjp := (mem_filter.mp hjmem).2.2
      have hmiddle : ∀ l, j < l → l < k → ∃ c : ℂ, C l = c • C k := by
        intro l hjl hlk
        by_contra hlp
        have hl0 : C l ≠ 0 := by
          intro hlzero
          exact hlp ⟨0, by simp [hlzero]⟩
        have hlmem : l ∈ s := mem_filter.mpr ⟨mem_range.mpr hlk, hl0, hlp⟩
        have hle : l ≤ j := Finset.le_max' s l hlmem
        lia
      exact (hcompare j k hjk hkn hj0 hk0 hjp (Or.inr hmiddle)).symm.trans
        (ih j hjk (by lia) hj0)
    · have hprefix : ∀ j < k, ∃ c : ℂ, C j = c • C k := by
        intro j hj
        by_cases hj0 : C j = 0
        · exact ⟨0, by simp [hj0]⟩
        · by_contra hjp
          exact hprior ⟨j, hj, hj0, hjp⟩
      obtain ⟨l, hln, hlp⟩ := hnotone k hkn hk0
      have hex : ∃ r : ℕ, r ≤ n ∧ ¬ ∃ c : ℂ, C r = c • C k := ⟨l, hln, hlp⟩
      let r := Nat.find hex
      have hrn : r ≤ n := (Nat.find_spec hex).1
      have hrp : ¬ ∃ c : ℂ, C r = c • C k := (Nat.find_spec hex).2
      have hr0 : C r ≠ 0 := by
        intro hzero
        exact hrp ⟨0, by simp [hzero]⟩
      have hkr : k < r := by
        by_contra h
        have hrk : r ≤ k := le_of_not_gt h
        rcases hrk.eq_or_lt with heq | hlt
        · exact hrp ⟨1, by simp [heq]⟩
        · exact hrp (hprefix r hlt)
      have hmiddle : ∀ j < r, ∃ c : ℂ, C j = c • C k := by
        intro j hj
        have hmin := Nat.find_min hex hj
        by_contra hjp
        exact hmin ⟨by lia, hjp⟩
      have hkp : ¬ ∃ c : ℂ, C k = c • C r := by
        intro h
        exact hrp (proportional_symm hk0 h)
      have hka : ∃ c : ℂ, C k = c • C a := by
        rcases hak.eq_or_lt with heq | hlt
        · exact ⟨1, by simp [heq]⟩
        · exact proportional_symm ha0 (hprefix a hlt)
      have hap : ¬ ∃ c : ℂ, C a = c • C r := by
        intro h
        exact hkp (proportional_trans hka h)
      have hkar := hcompare k r hkr hrn hk0 hr0 hkp
        (Or.inl fun j _ hjr => hmiddle j hjr)
      have haar := hcompare a r (by lia) hrn ha0 hr0 hap
        (Or.inl fun j _ hjr => proportional_trans (hmiddle j hjr) hka)
      exact hkar.trans haar.symm

end

end

end RealRooted.IntervalPreservers
