module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripOscillation
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.EffectiveBKW.ZeroCount
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Root count and phase bands for the weighted three-state strip

First and last phase passages supply one ordered root in each open phase band.
The degree bound accounts for every root. Source: RealRooted issue #2089.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The continuous first- and last-passage intervals select an ordered root in
each phase band. This constructs the missing sign count for every row. -/
theorem weightedStripOscillation_exists_roots {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Set.Ioo 0 rho ∧ weightedStripOscillation rho e n (r i) = 0 ∧
        weightedStripPhase rho e n (r i) ∈
          Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi) := by
  have hroot (i : Fin (n / 2)) :
      ∃ t, t ∈ Set.Ioo 0 rho ∧ weightedStripOscillation rho e n t = 0 ∧
        weightedStripPhase rho e n t ∈
          Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi) ∧
        ∀ z ∈ Set.Icc 0 rho, z ≤ t →
          weightedStripPhase rho e n z < (i.val + 1 : ℝ) * Real.pi := by
    have hi : 2 * (i.val + 1) ≤ n := by have := i.isLt; lia
    have hn : n ≠ 0 := by lia
    obtain ⟨x, y, hxy, hsub, hy, hx, hband, hbefore⟩ :=
      weightedStripPhase_exists_passages hrho he hehalf n i.val hi
    have hx0 : x ∈ Set.Icc 0 rho := hsub ⟨le_rfl, hxy.le⟩
    have hy0 : y ∈ Set.Icc 0 rho := hsub ⟨hxy.le, le_rfl⟩
    have hsx := weightedStripOscillation_sign hrho he hehalf hx0 hn i.val hx.1.2
    have hsy := weightedStripOscillation_sign hrho he hehalf hy0 hn (i.val + 1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hy.1.2)
    have hsign : weightedStripOscillation rho e n x * weightedStripOscillation rho e n y < 0 := by
      rw [pow_succ, mul_neg_one] at hsy
      rcases neg_one_pow_eq_or ℝ i.val with h | h <;>
        rw [h] at hsx hsy <;> nlinarith [mul_pos hsx hsy]
    have hcont := (weightedStripOscillation_continuousOn (e := e) hrho n).mono hsub
    have hex : ∃ t ∈ Set.Ioo x y, weightedStripOscillation rho e n t = 0 := by
      rcases mul_neg_iff.mp hsign with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · exact intermediate_value_Ioo' hxy.le hcont ⟨hn, hp⟩
      · exact intermediate_value_Ioo hxy.le hcont ⟨hn, hp⟩
    obtain ⟨t, ht, hzero⟩ := hex
    refine ⟨t, ⟨hx0.1.trans_lt ht.1, ht.2.trans_le hy0.2⟩, hzero, hband t ht, ?_⟩
    intro z hz hzt
    exact hbefore z hz (hzt.trans_lt ht.2)
  choose r hr using hroot
  refine ⟨r, ?_, fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1⟩⟩
  intro i j hij
  by_contra hn
  have hle : r j ≤ r i := le_of_not_gt hn
  have hupper := (hr i).2.2.2 (r j) (Set.Ioo_subset_Icc_self (hr j).1) hle
  have hindex : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val by lia)
  have hlower := (hr j).2.2.1.1
  nlinarith [mul_le_mul_of_nonneg_right hindex Real.pi_pos.le]

/-- Every positive-`rho` strip row splits with distinct negative roots, and the
roots admit an increasing characteristic parametrization in successive phase bands. -/
theorem weightedStripRow_roots_of_pos {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    (weightedStripRow rho e n).Splits ∧ (weightedStripRow rho e n).roots.Nodup ∧
      ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧
        (∀ i, r i ∈ Set.Ioo 0 rho ∧
          (weightedStripRow rho e n).IsRoot (-characteristicScale rho (r i)) ∧
          weightedStripPhase rho e n (r i) ∈
            Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi)) ∧
        ∀ z ∈ (weightedStripRow rho e n).roots,
          ∃ i, z = -characteristicScale rho (r i) := by
  classical
  obtain ⟨r, hr, hroot⟩ := weightedStripOscillation_exists_roots hrho he hehalf n
  let x := fun i => -characteristicScale rho (r i)
  have hx : StrictAnti x := by
    intro i j hij
    exact neg_lt_neg (characteristicScale_strictMonoOn (hroot i).1 (hroot j).1 (hr hij))
  have hxroot (i : Fin (n / 2)) : (weightedStripRow rho e n).IsRoot (x i) := by
    have h := weightedStripOscillation_eq_eval (e := e) (hroot i).1.1 (hroot i).1.2 n
    rw [(hroot i).2.1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (Real.sqrt_pos.mpr (sub_pos.mpr (hroot i).1.2)).ne')
  let S := Finset.univ.image x
  have hcard : S.card = n / 2 := by
    simpa only [S, Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_of_injective Finset.univ hx.injective
  have hsroot : ∀ z ∈ S, (weightedStripRow rho e n).IsRoot z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hxroot i
  have hdeg : (weightedStripRow rho e n).natDegree ≤ S.card := by
    rw [hcard, weightedStripRow_natDegree hrho.le hehalf]
  obtain ⟨hsplit, hnodup, hcover⟩ := RealRooted.EffectiveBKW.splits_nodup_of_card_roots_ge
    (weightedStripRow_hasPosLeadingCoeff hrho.le hehalf n).ne_zero S hsroot hdeg
  refine ⟨hsplit, hnodup, r, hr,
    fun i => ⟨(hroot i).1, hxroot i, (hroot i).2.2⟩, ?_⟩
  intro z hz
  have hzS : z ∈ S := by rw [← hcover]; exact Multiset.mem_toFinset.mpr hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzS
  exact ⟨i, rfl⟩

end RealRooted
