module

import RealRooted.CommonInterleaver.RightPencil
import RealRooted.CommonInterleaver.SameDegreeRootCount
import RealRooted.PositiveParameterLocalLowerCount
import RealRooted.RootCountLocalConstancy
import RealRooted.SameDegreeMultiplicityLowerCount
import RealRooted.RootMultiplicityMatching
import RealRooted.AffineFamily.RootCrossing
public import RealRooted.SimpleRoots
import RealRooted.PosCombo.Degree
public import RealRooted.ObreschkoffContinuity
import RealRooted.RootCountFinite

/-!
# Same-Degree Count Equality from Analytic Inputs

In the same-degree case there is no escaping root at the endpoint: the right
pencil has constant degree, so the local-lower-count/local-constancy machinery
used for the successor-degree case applies directly.  The upper root counts of
a no-common positive-combination pair differ by at most one, which gives the
same-degree case of the two-polynomial common-interleaver theorem.
-/

public section

open Polynomial

namespace RealRooted

/-- Near a simple root at the threshold, same-degree perturbations can change
the strict-upper root count by at most one, and only upward from the source
side.

This is the crossing analogue of the non-root local-constancy bridge from
`RootCountLocalConstancy`: the analytic input is still the multiplicity
lower-count theorem, but the finite count conclusion allows the single root at
`x` to move across the threshold. -/
theorem exists_eps_card_roots_gt_bounds_near_simple_root
    {f g : ℝ[X]} {μ x : ℝ}
    (hp_split : (f + C μ * g).Splits)
    (hsimple : HasSimpleRoots (f + C μ * g))
    (hroot : (f + C μ * g).IsRoot x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℝ, |ν - μ| < ε →
      (f + C ν * g).Splits →
      (f + C ν * g).natDegree = (f + C μ * g).natDegree →
      (((f + C μ * g).roots.filter (x < ·)).card ≤
          ((f + C ν * g).roots.filter (x < ·)).card ∧
        ((f + C ν * g).roots.filter (x < ·)).card ≤
          ((f + C μ * g).roots.filter (x < ·)).card + 1) := by
  classical
  set p : ℝ[X] := f + C μ * g
  have hp_def : p = f + C μ * g := rfl
  have hx_count : p.roots.count x = 1 :=
    hsimple.roots_count_eq_one (by simpa [hp_def] using hroot)
  have hx_not_erase : x ∉ p.roots.erase x := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, hx_count]
  obtain ⟨η, hη_pos, hη⟩ :=
    Multiset.exists_pos_le_abs_sub_of_not_mem (p.roots.erase x) hx_not_erase
  obtain ⟨ρ, hρ_pos, hρ_lt_η, hsep_centers⟩ :=
    Multiset.exists_pos_lt_and_two_mul_le_abs_sub_toFinset p.roots hη_pos
  obtain ⟨ε, hε_pos, hε⟩ :=
    exists_eps_forall_root_count_le_card_filter_near (f := f) (g := g)
      (μ0 := μ) hp_split ρ hρ_pos
  refine ⟨ε, hε_pos, ?_⟩
  intro ν hν hν_split hν_deg
  have hcount := hε ν hν hν_split hν_deg
  have hcount_local : ∀ a ∈ p.roots.toFinset,
      p.roots.count a ≤
        ((f + C ν * g).roots.filter (fun q ↦ |q - a| < ρ)).card :=
    fun a ha ↦ by
    simp_all
  have hcard : (f + C ν * g).roots.card = p.roots.card := by
    simpa [hν_split.natDegree_eq_card_roots.symm,
      hp_split.natDegree_eq_card_roots.symm] using hν_deg
  have hrel :=
    Multiset.rel_of_forall_le_count_of_card_eq
      hsep_centers hcount_local hcard
  have hsep_gt : ∀ r ∈ p.roots, x < r → ρ ≤ |r - x| := fun r hr hxr => by
    have hr_ne : r ≠ x := ne_of_gt hxr
    exact le_trans (le_of_lt hρ_lt_η)
      (hη r ((Multiset.mem_erase_of_ne hr_ne).2 hr))
  have hsep_ne : ∀ r ∈ p.roots, r ≠ x → ρ ≤ |r - x| := fun r hr hrx => by
    exact le_trans (le_of_lt hρ_lt_η)
      (hη r ((Multiset.mem_erase_of_ne hrx).2 hr))
  constructor
  · simpa [p, hp_def] using
      Multiset.card_filter_gt_le_of_rel_abs_sub_lt_of_gt_sep hsep_gt hrel
  · simpa [p, hp_def] using
      Multiset.card_filter_gt_le_add_one_of_rel_abs_sub_lt_of_count_eq_one
        hsep_ne hx_count hrel

/-- On a nonnegative same-degree right-family interval with no root at the
threshold, the strict-upper root count is constant. -/
theorem rightFamily_card_roots_gt_eq_of_no_isRoot_interval_sameDegree
    {f g : ℝ[X]} {μ₀ μ₁ x : ℝ}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g)
    (hdeg : g.natDegree = f.natDegree)
    (hμ₀_nonneg : 0 ≤ μ₀) (hμ₀μ₁ : μ₀ ≤ μ₁)
    (hne : ∀ μ ∈ Set.Icc μ₀ μ₁, ¬ (f + C μ * g).IsRoot x) :
    ((f + C μ₀ * g).roots.filter (x < ·)).card =
      ((f + C μ₁ * g).roots.filter (x < ·)).card := by
  have hf_split : f.Splits :=
    (hfg.isRealRooted_left_of_sameDegree hf_pos hg_pos hdeg).2
  have hsplit_nonneg : ∀ μ : ℝ, 0 ≤ μ → (f + C μ * g).Splits := fun μ hμ ↦ by
    by_cases hμ0 : μ = 0
    · simp_all
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (fun h ↦ hμ0 h.symm)
      simpa using (hfg (lam := 1) (μ := μ) zero_lt_one hμ_pos).2
  have hdeg_nonneg :
      ∀ μ : ℝ, 0 ≤ μ → (f + C μ * g).natDegree = f.natDegree :=
    fun μ hμ => by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (fun h => hμ0 h.symm)
      have hle : f.natDegree ≤ g.natDegree := by simp [hdeg]
      simpa [hdeg] using
        (PosComboRealRooted.family_natDegree_right
          (f := f) (g := g) hle hf_pos hg_pos hμ_pos)
  refine
    rightFamily_card_roots_gt_eq_of_local_lower_counts hμ₀μ₁ ?_ ?_ hne ?_
  · grind
  · grind
  · intro μ hμ ρ hρ
    exact positiveParameter_local_lower_count
      (fun ν hν ↦ hsplit_nonneg ν (le_trans hμ₀_nonneg hν.1))
      (fun ν hν ↦ by
        grind)
      hμ hρ

/-- Local lower counts from the multiplicity-continuity theorem give
strict-upper root-count equality on the unit interval. -/
theorem rightFamily_card_roots_gt_eq_zero_one_of_constant_degree
    {f g : ℝ[X]} {x : ℝ}
    (hdeg : ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (f + C μ * g).natDegree = (f + C (0 : ℝ) * g).natDegree)
    (hrr : ∀ μ ∈ Set.Icc (0 : ℝ) 1, (f + C μ * g).Splits)
    (hne : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ¬ (f + C μ * g).IsRoot x) :
    ((f + C (0 : ℝ) * g).roots.filter (x < ·)).card =
      ((f + C (1 : ℝ) * g).roots.filter (x < ·)).card := by
  simpa using
    (rightFamily_card_roots_gt_eq_zero_param_of_constant_degree
      (f := f) (g := g) (x := x) (μ := 1) zero_lt_one hdeg hrr hne).symm

/-- If an equal-degree positive-combination pair has no root at `x` anywhere in
the nonnegative right pencil, then `f` and `g` have the same number of roots
strictly above `x`.

This is the same-degree analogue of the successor-degree closed-segment count
assembly, but it uses only constant-degree local constancy; no escaping-root
argument is involved. -/
theorem sameDegree_card_roots_gt_eq_of_no_rightFamily_isRoot
    {f g : ℝ[X]} {x : ℝ}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g)
    (hdeg : g.natDegree = f.natDegree)
    (hxg : ¬ g.IsRoot x)
    (hno : ∀ {μ : ℝ}, 0 ≤ μ → ¬ (f + C μ * g).IsRoot x) :
    (f.roots.filter (x < ·)).card = (g.roots.filter (x < ·)).card := by
  have hf_split : f.Splits :=
    (hfg.isRealRooted_left_of_sameDegree hf_pos hg_pos hdeg).2
  have hg_split : g.Splits :=
    (hfg.isRealRooted_right_of_sameDegree hf_pos hg_pos hdeg).2
  have hsplit_fg : ∀ μ ∈ Set.Icc (0 : ℝ) 1, (f + C μ * g).Splits :=
    fun μ hμ ↦ by
    by_cases hμ0 : μ = 0
    · simp_all
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (fun h ↦ hμ0 h.symm)
      simpa using (hfg (lam := 1) (μ := μ) zero_lt_one hμ_pos).2
  have hdeg_fg : ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (f + C μ * g).natDegree = (f + C (0 : ℝ) * g).natDegree :=
    fun μ hμ => by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (fun h => hμ0 h.symm)
      have hle : f.natDegree ≤ g.natDegree := by simp [hdeg]
      simpa [hdeg] using
        (PosComboRealRooted.family_natDegree_right
          (f := f) (g := g) hle hf_pos hg_pos hμ_pos)
  have hne_fg : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ¬ (f + C μ * g).IsRoot x :=
    fun μ hμ => hno hμ.1
  have hfg_count :=
    rightFamily_card_roots_gt_eq_zero_one_of_constant_degree
      (f := f) (g := g) (x := x) hdeg_fg hsplit_fg hne_fg
  have hsplit_gf : ∀ μ ∈ Set.Icc (0 : ℝ) 1, (g + C μ * f).Splits :=
    fun μ hμ ↦ by
    by_cases hμ0 : μ = 0
    · simp_all
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (fun h ↦ hμ0 h.symm)
      simpa [add_comm] using
        (hfg (lam := μ) (μ := 1) hμ_pos zero_lt_one).2
  have hdeg_gf : ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (g + C μ * f).natDegree = (g + C (0 : ℝ) * f).natDegree :=
    fun μ hμ => by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (fun h => hμ0 h.symm)
      have hle : g.natDegree ≤ f.natDegree := by simp [hdeg]
      simpa [hdeg] using
        (PosComboRealRooted.family_natDegree_right
          (f := g) (g := f) hle hg_pos hf_pos hμ_pos)
  have hne_gf : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ¬ (g + C μ * f).IsRoot x :=
    fun μ hμ ↦ by
    by_cases hμ0 : μ = 0
    · simp_all
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (fun h ↦ hμ0 h.symm)
      exact rightFamily_not_isRoot_add_left_of_pos hμ_pos hno
  have hgf_count :=
    rightFamily_card_roots_gt_eq_zero_one_of_constant_degree
      (f := g) (g := f) (x := x) hdeg_gf hsplit_gf hne_gf
  grind

/-- Pointwise same-degree upper root-count bound in the no-crossing case. -/
theorem sameDegree_rootCountAbove_pointwise_of_no_rightFamily_isRoot
    {f g : ℝ[X]} {x : ℝ}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g)
    (hdeg : g.natDegree = f.natDegree)
    (hxg : ¬ g.IsRoot x)
    (hno : ∀ {μ : ℝ}, 0 ≤ μ → ¬ (f + C μ * g).IsRoot x) :
    ((f.roots.filter (x < ·)).card : ℤ) - (g.roots.filter (x < ·)).card ≤ 1 ∧
      ((g.roots.filter (x < ·)).card : ℤ) - (f.roots.filter (x < ·)).card ≤ 1 := by
  have hcard :=
    sameDegree_card_roots_gt_eq_of_no_rightFamily_isRoot
      hf_pos hg_pos hfg hdeg hxg hno
  simp_all

/-- Pointwise same-degree upper root-count bound when the positive right
pencil never hits the threshold. -/
theorem sameDegree_rootCountAbove_pointwise_of_not_exists_pos_isRoot
    {f g : ℝ[X]} {x : ℝ}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g)
    (hdeg : g.natDegree = f.natDegree)
    (hxf : ¬ f.IsRoot x) (hxg : ¬ g.IsRoot x)
    (hno_pos : ¬ ∃ μ : ℝ, 0 < μ ∧ (f + C μ * g).IsRoot x) :
    ((f.roots.filter (x < ·)).card : ℤ) - (g.roots.filter (x < ·)).card ≤ 1 ∧
      ((g.roots.filter (x < ·)).card : ℤ) - (f.roots.filter (x < ·)).card ≤ 1 := by
  refine
    sameDegree_rootCountAbove_pointwise_of_no_rightFamily_isRoot
      hf_pos hg_pos hfg hdeg hxg ?_
  grind

/-- Pointwise same-degree upper root-count bound in the single-crossing case. -/
theorem sameDegree_rootCountAbove_pointwise_of_exists_pos_isRoot
    {f g : ℝ[X]} {x : ℝ}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g)
    (hdeg : g.natDegree = f.natDegree)
    (hno : ∀ r, f.IsRoot r → ¬ g.IsRoot r)
    (hxf : ¬ f.IsRoot x) (hxg : ¬ g.IsRoot x)
    (hcross : ∃ μ : ℝ, 0 < μ ∧ (f + C μ * g).IsRoot x) :
    ((f.roots.filter (x < ·)).card : ℤ) - (g.roots.filter (x < ·)).card ≤ 1 ∧
      ((g.roots.filter (x < ·)).card : ℤ) - (f.roots.filter (x < ·)).card ≤ 1 := by
  obtain ⟨μ, hμ, hroot⟩ := hcross
  obtain ⟨_, _, _, _, huniq⟩ := hfg.root_crossing_data_unique_add_right hno hμ hroot
  have hsplit (τ : ℝ) (hτ : 0 < τ) : (f + C τ * g).Splits := by
    simpa using (hfg (lam := 1) (μ := τ) zero_lt_one hτ).2
  have hdeg' (τ : ℝ) (hτ : 0 < τ) : (f + C τ * g).natDegree = f.natDegree := by
    simpa [hdeg] using PosComboRealRooted.family_natDegree_right hdeg.ge hf_pos hg_pos hτ
  obtain ⟨ε, hε_pos, hε⟩ := exists_eps_card_roots_gt_bounds_near_simple_root
    (hsplit μ hμ) (hfg.hasSimpleRoots_add_right hno hμ) hroot
  obtain ⟨δ, hδ, hδμ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < μ ∧ δ < ε :=
    ⟨min μ ε / 2, by grind, by grind, by grind⟩
  have hL : 0 < μ - δ := by linarith
  have hR : 0 < μ + δ := by linarith
  obtain ⟨h1, h2⟩ := hε (μ - δ) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) (hsplit _ hL)
    (by rw [hdeg' _ hL, hdeg' μ hμ])
  obtain ⟨h3, h4⟩ := hε (μ + δ) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) (hsplit _ hR)
    (by rw [hdeg' _ hR, hdeg' μ hμ])
  have hF := rightFamily_card_roots_gt_eq_of_no_isRoot_interval_sameDegree (x := x)
    hf_pos hg_pos hfg hdeg le_rfl hL.le fun τ hτ hτr ↦ by
      rcases hτ.1.eq_or_lt with h | h
      · exact hxf (by simpa [← h] using hτr)
      · linarith [huniq τ h hτr, hτ.2]
  have hG := rightFamily_card_roots_gt_eq_of_no_isRoot_interval_sameDegree (x := x)
    hg_pos hf_pos hfg.comm hdeg.symm le_rfl (inv_pos.2 hR).le fun η hη hηr ↦ by
      rcases hη.1.eq_or_lt with h | h
      · exact hxg (by simpa [← h] using hηr)
      · linarith [huniq _ (inv_pos.2 h) ((add_right_isRoot_iff_add_left_inv h.ne').1 hηr),
          (le_inv_comm₀ h hR).1 hη.2]
  rw [C_0, zero_mul, add_zero] at hF hG
  have := add_right_roots_gt_card_eq_add_left_inv (f := f) (g := g) (x := x) hR.ne'
  lia

/-- Same-degree strict-upper root-count bounds from positive-combination
real-rootedness and no common roots.

This is the nonnegative-coefficient-free analytic count spine used by the
same-degree Liu bridge. -/
theorem sameDegree_rootCountAbove_bounds_of_posCombo_noCommon
    {f g : ℝ[X]}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g)
    (hdeg : g.natDegree = f.natDegree)
    (hno : ∀ r, f.IsRoot r → ¬ g.IsRoot r) :
    ∀ x : ℝ, ¬ f.IsRoot x → ¬ g.IsRoot x →
      ((f.roots.filter (x < ·)).card : ℤ) - (g.roots.filter (x < ·)).card ≤ 1 ∧
      ((g.roots.filter (x < ·)).card : ℤ) - (f.roots.filter (x < ·)).card ≤ 1 := by
  intro x hxf hxg
  by_cases hcross : ∃ μ : ℝ, 0 < μ ∧ (f + C μ * g).IsRoot x
  · exact
      sameDegree_rootCountAbove_pointwise_of_exists_pos_isRoot
        hf_pos hg_pos hfg hdeg hno hxf hxg hcross
  · exact
      sameDegree_rootCountAbove_pointwise_of_not_exists_pos_isRoot
        hf_pos hg_pos hfg hdeg hxf hxg hcross

/-- **Same-degree case of Chudnovsky--Seymour for two polynomials.** If every
positive combination of `f` and `g` is real-rooted, `f` and `g` have equal
degree, positive leading coefficients and no common roots, then they have a
common interleaver. -/
theorem pairHasCommonInterleaver_of_posCombo_sameDegree
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfg : PosComboRealRooted f g) (hdeg : g.natDegree = f.natDegree)
    (hno : ∀ r, f.IsRoot r → ¬ g.IsRoot r) :
    ∃ h : ℝ[X], StrictInterl f h ∧ StrictInterl g h :=
  pairHasCommonInterleaver_of_sameDegree_rootCountAbove_nonRoot
    hf_pos.ne_zero hg_pos.ne_zero
    (hfg.isRealRooted_left_of_sameDegree hf_pos hg_pos hdeg).2
    (hfg.isRealRooted_right_of_sameDegree hf_pos hg_pos hdeg).2 hdeg
    (sameDegree_rootCountAbove_bounds_of_posCombo_noCommon hf_pos hg_pos hfg hdeg hno)

end RealRooted
