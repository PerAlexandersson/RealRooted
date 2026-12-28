module

public import RealRooted.IntervalPreservers.KernelLimits
import Mathlib.Data.Finset.Max

/-!
# At most two successive surviving columns

We complete the support argument in the shorter proof of `l:kernel` in
AlexanderssonFormalizations issue 283 and the interval-preserver manuscript.
-/

open Polynomial Set Finset Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem support_at_most_two {n : ℕ} (C : Fin (n + 1) → ℝ[X])
    (A : Fin (n + 1) → ℝ) (hA : ∀ i, 0 ≤ A i) (hsum : ∑ i, A i = 1)
    (a b : ℕ)
    (hzero : ∀ i, C i = 0 → A i = 0)
    (hmiss : ∀ i, C i ≠ 0 → ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b))
    (hleft : ∀ j i : Fin (n + 1), j < i → (i : ℕ) < a → C i ≠ 0 → A j = 0)
    (hright : ∀ j i : Fin (n + 1), b < (i : ℕ) → i < j → C i ≠ 0 → A j = 0) :
    (∃ i : Fin (n + 1), A i = 1 ∧ ∀ j, j ≠ i → A j = 0) ∨
      ∃ i j : Fin (n + 1), i < j ∧ 0 < A i ∧ 0 < A j ∧ A i + A j = 1 ∧
        (∀ k, k ≠ i → k ≠ j → A k = 0) ∧
        ∀ k : Fin (n + 1), i < k → k < j → C k = 0 := by
  classical
  let s := univ.filter fun i => A i ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    have hall : ∀ i, A i = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    simp [hall] at hsum
  let i := s.min' hs
  let j := s.max' hs
  have himem : i ∈ s := min'_mem s hs
  have hjmem : j ∈ s := max'_mem s hs
  have hiA : A i ≠ 0 := (mem_filter.mp himem).2
  have hjA : A j ≠ 0 := (mem_filter.mp hjmem).2
  have hi0 : C i ≠ 0 := fun h => hiA (hzero i h)
  have hj0 : C j ≠ 0 := fun h => hjA (hzero j h)
  have hij : i ≤ j := min'_le s j hjmem
  by_cases heq : i = j
  · have hother : ∀ k, k ≠ i → A k = 0 := by
      intro k hki
      by_contra hk
      have hkmem : k ∈ s := mem_filter.mpr ⟨mem_univ k, hk⟩
      have hmin : i ≤ k := min'_le s k hkmem
      have hmax : k ≤ j := le_max' s k hkmem
      exact hki (le_antisymm (heq ▸ hmax) hmin)
    left
    refine ⟨i, ?_, hother⟩
    have hsingle : (∑ k, A k) = A i := by
      apply sum_eq_single i
      · intro k _ hki
        exact hother k hki
      · simp
    exact hsingle.symm.trans hsum
  have hij' : i < j := lt_of_le_of_ne hij heq
  have hia : (i : ℕ) < a := by
    by_contra h
    have hbi : b < (i : ℕ) := by
      have hm := hmiss i hi0
      lia
    exact hjA (hright j i hbi hij' hi0)
  have hbj : b < (j : ℕ) := by
    by_contra h
    have hja : (j : ℕ) < a := by
      have hm := hmiss j hj0
      lia
    exact hiA (hleft i j hij' hja hj0)
  have hmiddle : ∀ k : Fin (n + 1), i < k → k < j → C k = 0 := by
    intro k hik hkj
    by_contra hk0
    have hm := hmiss k hk0
    by_cases hka : (k : ℕ) < a
    · exact hiA (hleft i k hik hka hk0)
    · have hbk : b < (k : ℕ) := by lia
      exact hjA (hright j k hbk hkj hk0)
  have hother : ∀ k, k ≠ i → k ≠ j → A k = 0 := by
    intro k hki hkj
    by_contra hk
    have hkmem : k ∈ s := mem_filter.mpr ⟨mem_univ k, hk⟩
    have hmin : i ≤ k := min'_le s k hkmem
    have hmax : k ≤ j := le_max' s k hkmem
    exact hk (hzero k (hmiddle k (lt_of_le_of_ne hmin hki.symm)
      (lt_of_le_of_ne hmax hkj)))
  right
  refine ⟨i, j, hij', lt_of_le_of_ne (hA i) hiA.symm,
    lt_of_le_of_ne (hA j) hjA.symm, ?_, hother, hmiddle⟩
  have hsumtwo : (∑ k, A k) = A i + A j := by
    calc
      _ = ∑ k ∈ ({i, j} : Finset (Fin (n + 1))), A k := by
        symm
        apply sum_subset (subset_univ _)
        intro k _ hk
        have hki : k ≠ i := by simpa using fun h => hk (by simp [h])
        have hkj : k ≠ j := by simpa using fun h => hk (by simp [h])
        exact hother k hki hkj
      _ = A i + A j := by simp [heq]
  exact hsumtwo.symm.trans hsum

/-- Limits of normalized output weights are supported on one endpoint column
or on two successive surviving columns (`l:kernel`). -/
theorem NormalizedColumns.limit_outputWeight_support
    {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS : NormalizedColumns n d S)
    (u : ℕ → Fin n → ℝ) (u₀ : Fin n → ℝ)
    (hu : ∀ k i, u k i ∈ Icc (0 : ℝ) 1) (hu₀ : ∀ i, u₀ i ∈ Icc (0 : ℝ) 1)
    (hne : ∀ k, S (tupleInput (u k)) ≠ 0) (hlim : Tendsto u atTop (𝓝 u₀))
    (hL : Tendsto (fun k => (S (tupleInput (u k))).coeff d) atTop (𝓝 0))
    (A : Fin (n + 1) → ℝ)
    (hA : ∀ j, Tendsto (fun k => outputWeight S d (u k) j) atTop (𝓝 (A j))) :
    (∃ i : Fin (n + 1), A i = 1 ∧ ∀ j, j ≠ i → A j = 0) ∨
      ∃ i j : Fin (n + 1), i < j ∧ 0 < A i ∧ 0 < A j ∧ A i + A j = 1 ∧
        (∀ k, k ≠ i → k ≠ j → A k = 0) ∧
        ∀ k : Fin (n + 1), i < k → k < j → S (endpoint n k) = 0 := by
  have hnonneg : ∀ j, 0 ≤ A j := by
    intro j
    exact ge_of_tendsto (hA j) (Filter.Eventually.of_forall fun k =>
      (hS.outputWeight_mem_Icc (u k) (hu k) (hne k) j).1)
  have hsum : ∑ j, A j = 1 := by
    have h := tendsto_finsetSum univ (fun j _ => hA j)
    have hsumk (k : ℕ) : (∑ j, outputWeight S d (u k) j) = 1 :=
      (hS.outputWeight_data (u k) (hu k) (hne k)).2.2.1
    simp only [hsumk] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hzero : ∀ j : Fin (n + 1), S (endpoint n j) = 0 → A j = 0 := by
    intro j hj
    have hz : Tendsto (fun k => outputWeight S d (u k) j) atTop (𝓝 0) := by
      simpa only [outputWeight, hj, coeff_zero, zero_mul, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hA j) hz
  have hulist : ∀ x ∈ List.ofFn u₀, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hu₀ i
  obtain ⟨a, b, hab, _, hsupport⟩ := weights_support_interval (List.ofFn u₀) hulist
  have hmiss : ∀ j : Fin (n + 1), S (endpoint n j) ≠ 0 →
      ¬ (a ≤ (j : ℕ) ∧ (j : ℕ) ≤ b) := by
    intro j hj hinterval
    have hp := (hsupport j).mpr hinterval
    have hz := hS.limit_weight_zero u u₀ hu hlim hL j hj
    change 0 < (tupleWeights u₀).coeff j at hp
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  apply support_at_most_two (fun j : Fin (n + 1) => S (endpoint n j)) A hnonneg hsum
    a b hzero hmiss
  · intro j i hji hia hi
    apply hS.limit_outputWeight_zero_of_between u u₀ hu hne hlim A hA j i a
      (Or.inl ⟨hji, hia⟩) hi ((hsupport a).mpr ⟨le_rfl, hab⟩)
    apply le_antisymm ?_ (weights_nonneg _ hulist _)
    apply le_of_not_gt
    intro hp
    have h := ((hsupport ((j : ℕ) + a - i)).mp hp).1
    lia
  · intro j i hbi hij hi
    apply hS.limit_outputWeight_zero_of_between u u₀ hu hne hlim A hA j i b
      (Or.inr ⟨hbi, hij⟩) hi ((hsupport b).mpr ⟨hab, le_rfl⟩)
    apply le_antisymm ?_ (weights_nonneg _ hulist _)
    apply le_of_not_gt
    intro hp
    have h := ((hsupport ((j : ℕ) + b - i)).mp hp).2
    lia

end

end

end RealRooted.IntervalPreservers
