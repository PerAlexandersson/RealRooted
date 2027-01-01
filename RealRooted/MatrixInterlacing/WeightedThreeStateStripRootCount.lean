module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripOscillation
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.MatrixInterlacing.WeightedThreeStateStripEffective
import RealRooted.EffectiveBKW.ZeroCount
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Root count and phase bands for the weighted three-state strip

First and last phase passages supply one ordered root in each open phase band.
The degree bound accounts for every root. Source: RealRooted issue #2089.

The argument only needs `e < 1` and the domination of the real mode by the conjugate pair on
the closed characteristic interval (`weightedStripOscillation_exists_roots_of_mode_lt`,
`weightedStripRow_roots_of_mode_lt`). It is reused under the tail condition of issue #2094 in
`WeightedThreeStateStripEventual`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- For `e < 1`, if the real mode is dominated by the conjugate pair on the closed
characteristic interval, then first and last passages select an ordered zero of the oscillation
in each of the `n / 2` phase bands. -/
theorem weightedStripOscillation_exists_roots_of_mode_lt {rho e : ℝ} {n : ℕ} (hrho : 0 < rho)
    (he : e < 1) (hmode : n ≠ 0 → ∀ r ∈ Set.Icc 0 rho,
      |weightedStripAmplitude rho e r * ((1 - r) * Real.sqrt (rho - r)) ^ n| <
        2 * ‖weightedStripPhaseAmplitude rho e r‖ * ‖weightedStripPhaseRoot rho r‖ ^ n) :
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
    have hmode := hmode (by have := i.isLt; lia)
    obtain ⟨x, y, hxy, hsub, hy, hx, hband, hbefore⟩ :=
      weightedStripPhase_exists_passages_of_lt_one hrho he n i.val (by have := i.isLt; lia)
    have hx0 : x ∈ Set.Icc 0 rho := hsub ⟨le_rfl, hxy.le⟩
    have hsx := weightedStripOscillation_sign_of_mode_lt (hmode x hx0) i.val hx.1.2
    have hsy := weightedStripOscillation_sign_of_mode_lt (hmode y hy.1.1) (i.val + 1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hy.1.2)
    obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Ioo x y, weightedStripOscillation rho e n t = 0 := by
      have hcont := (weightedStripOscillation_continuousOn (e := e) hrho n).mono hsub
      rcases neg_one_pow_eq_or ℝ i.val with h | h <;> rw [pow_succ, h] at hsy <;> rw [h] at hsx
      · exact intermediate_value_Ioo' hxy.le hcont ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo hxy.le hcont ⟨by linarith, by linarith⟩
    exact ⟨t, ⟨hx0.1.trans_lt ht.1, ht.2.trans_le hy.1.1.2⟩, hzero, hband t ht,
      fun z hz hzt => hbefore z hz (hzt.trans_lt ht.2)⟩
  choose r hr using hroot
  refine ⟨r, fun i j hij => ?_, fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1⟩⟩
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_right (show (i.val : ℝ) + 1 ≤ j.val by exact_mod_cast hij)
    Real.pi_pos.le, (hr j).2.2.1.1, (hr i).2.2.2 (r j) (Set.Ioo_subset_Icc_self (hr j).1) hn]

/-- The continuous first- and last-passage intervals select an ordered root in
each phase band. This constructs the missing sign count for every row. -/
theorem weightedStripOscillation_exists_roots {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Set.Ioo 0 rho ∧ weightedStripOscillation rho e n (r i) = 0 ∧
        weightedStripPhase rho e n (r i) ∈
          Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi) :=
  weightedStripOscillation_exists_roots_of_mode_lt hrho (by linarith) fun hn _ hr =>
    weightedStripOscillation_mode_lt hrho he hehalf hr hn

/-- For `e < 1`, if the real mode is dominated by the conjugate pair on the closed
characteristic interval, then the row splits with distinct negative roots, which have an
increasing characteristic parametrization in successive phase bands. -/
theorem weightedStripRow_roots_of_mode_lt {rho e : ℝ} {n : ℕ} (hrho : 0 < rho) (he : e < 1)
    (hmode : n ≠ 0 → ∀ r ∈ Set.Icc 0 rho,
      |weightedStripAmplitude rho e r * ((1 - r) * Real.sqrt (rho - r)) ^ n| <
        2 * ‖weightedStripPhaseAmplitude rho e r‖ * ‖weightedStripPhaseRoot rho r‖ ^ n) :
    (weightedStripRow rho e n).Splits ∧ (weightedStripRow rho e n).roots.Nodup ∧
      ∃ r : Fin (n / 2) → ℝ, StrictMono r ∧
        (∀ i, r i ∈ Set.Ioo 0 rho ∧
          (weightedStripRow rho e n).IsRoot (-characteristicScale rho (r i)) ∧
          weightedStripPhase rho e n (r i) ∈
            Set.Ioo ((i.val : ℝ) * Real.pi) ((i.val + 1 : ℝ) * Real.pi)) ∧
        ∀ z ∈ (weightedStripRow rho e n).roots,
          ∃ i, z = -characteristicScale rho (r i) := by
  obtain ⟨r, hr, hroot⟩ := weightedStripOscillation_exists_roots_of_mode_lt hrho he hmode
  let x := fun i => -characteristicScale rho (r i)
  have hx : StrictAnti x := fun i j hij =>
    neg_lt_neg (characteristicScale_strictMonoOn (hroot i).1 (hroot j).1 (hr hij))
  have hxroot (i : Fin (n / 2)) : (weightedStripRow rho e n).IsRoot (x i) :=
    (mul_eq_zero.mp ((weightedStripOscillation_eq_eval (e := e) (hroot i).1.1 (hroot i).1.2
      n).symm.trans (hroot i).2.1)).resolve_left
      (pow_ne_zero _ (Real.sqrt_pos.mpr (sub_pos.mpr (hroot i).1.2)).ne')
  let S := Finset.univ.image x
  obtain ⟨hsplit, hnodup, hcover⟩ := RealRooted.EffectiveBKW.splits_nodup_of_card_roots_ge
    (weightedStripRow_ne_zero rho e n) S
    (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hxroot i)
    (by rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin,
      weightedStripRow_natDegree_of_lt_one hrho.le he])
  refine ⟨hsplit, hnodup, r, hr, fun i => ⟨(hroot i).1, hxroot i, (hroot i).2.2⟩, fun z hz => ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hcover ▸ Multiset.mem_toFinset.mpr hz : z ∈ S)
  exact ⟨i, rfl⟩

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
          ∃ i, z = -characteristicScale rho (r i) :=
  weightedStripRow_roots_of_mode_lt hrho (by linarith) fun hn _ hr =>
    weightedStripOscillation_mode_lt hrho he hehalf hr hn

end RealRooted
