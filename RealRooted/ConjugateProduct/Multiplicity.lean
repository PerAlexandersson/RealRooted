/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Multiplicity at the largest conjugate-product root

Section 1 of https://github.com/PerAlexandersson/RealRooted/issues/2708.
The sum ranges over distinct dominant values; each value contributes the square
of its algebraic multiplicity. The argument includes radius zero.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Polynomial

/-- The distinct dominant root values, without discarding their multiplicities in `roots`. -/
def dominantRoots (f : ℂ[X]) : Finset ℂ :=
  f.roots.toFinset.filter fun z => ‖z‖ = f.rootRadius

/-- A root is uniquely dominant as a value and has algebraic multiplicity one. -/
def HasUniqueSimpleDominantRoot (f : ℂ[X]) : Prop :=
  ∃ z ∈ f.roots, f.rootMultiplicity z = 1 ∧
    ∀ w ∈ f.roots, w ≠ z → ‖w‖ < ‖z‖

/-- Equality in the conjugate-product radius bound forces the same dominant value.
This includes the zero-radius case. -/
theorem mul_conj_eq_sq_rootRadius_iff {f : ℂ[X]} {a b : ℂ}
    (ha : a ∈ f.roots) (hb : b ∈ f.roots) :
    a * conj b = (↑(f.rootRadius ^ 2) : ℂ) ↔ a = b ∧ ‖a‖ = f.rootRadius := by
  constructor
  · intro h
    have ha2 : Complex.normSq a ≤ f.rootRadius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_rootRadius ha) 2
    have hb2 : Complex.normSq b ≤ f.rootRadius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_rootRadius hb) 2
    have hre : (a * conj b).re = f.rootRadius ^ 2 := congrArg Complex.re h
    have hab : a = b := by
      apply sub_eq_zero.mp
      apply Complex.normSq_eq_zero.mp
      have hs := Complex.normSq_sub a b
      have hn := Complex.normSq_nonneg (a - b)
      linarith
    refine ⟨hab, ?_⟩
    rw [← hab, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_inj] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (rootRadius_nonneg _)).mp h
  · rintro ⟨rfl, h⟩
    simpa only [h, Complex.ofReal_pow] using Complex.mul_conj' a

private theorem count_conjugateProducts_row {f : ℂ[X]} {a : ℂ} (ha : a ∈ f.roots) :
    (f.roots.map fun b => a * conj b).count (↑(f.rootRadius ^ 2) : ℂ) =
      if ‖a‖ = f.rootRadius then f.roots.count a else 0 := by
  classical
  rw [Multiset.count_map]
  have he :
      f.roots.filter (fun b => (↑(f.rootRadius ^ 2) : ℂ) = a * conj b) =
        f.roots.filter (fun b => a = b ∧ ‖a‖ = f.rootRadius) := by
    apply Multiset.filter_congr
    intro b hb
    exact eq_comm.trans (mul_conj_eq_sq_rootRadius_iff ha hb)
  rw [he]
  split_ifs with h
  · simp only [h, and_true, Multiset.filter_eq, Multiset.card_replicate]
  · simp only [h, and_false, Multiset.filter_false, Multiset.card_zero]

/-- The multiplicity of the largest real conjugate-product root is the sum of
squared multiplicities of the distinct dominant values. -/
theorem rootMultiplicity_conjugateProduct (f : ℂ[X]) :
    f.conjugateProduct.rootMultiplicity (↑(f.rootRadius ^ 2) : ℂ) =
      ∑ z ∈ f.dominantRoots, f.rootMultiplicity z ^ 2 := by
  classical
  rw [← count_roots, roots_conjugateProduct, conjugateProducts]
  change ((f.roots.bind fun a => f.roots.map (Prod.mk a)).map
    (fun p : ℂ × ℂ => p.1 * conj p.2)).count _ = _
  rw [Multiset.map_bind, Multiset.count_bind]
  simp only [Multiset.map_map, Function.comp_def]
  have he :
      (f.roots.map fun a =>
        (f.roots.map fun b => a * conj b).count (↑(f.rootRadius ^ 2) : ℂ)) =
      f.roots.map (fun a => if ‖a‖ = f.rootRadius then f.roots.count a else 0) := by
    apply Multiset.map_congr rfl
    intro a ha
    exact count_conjugateProducts_row ha
  rw [he, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul, dominantRoots, Finset.sum_filter, count_roots]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs <;> simp only [pow_two, mul_zero]

/-- A nonconstant polynomial has at least one distinct dominant value. -/
theorem dominantRoots_nonempty {f : ℂ[X]} (hd : f.natDegree ≠ 0) :
    f.dominantRoots.Nonempty := by
  obtain ⟨z, hz, he⟩ := exists_norm_eq_rootRadius hd
  exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, he⟩⟩

/-- Membership in the finite set of distinct dominant values. -/
theorem mem_dominantRoots {f : ℂ[X]} {z : ℂ} :
    z ∈ f.dominantRoots ↔ z ∈ f.roots ∧ ‖z‖ = f.rootRadius := by
  classical
  simp only [dominantRoots, Finset.mem_filter, Multiset.mem_toFinset]

/-- Unique simple dominance means that there is one dominant value of multiplicity one. -/
theorem hasUniqueSimpleDominantRoot_iff_singleton {f : ℂ[X]} :
    f.HasUniqueSimpleDominantRoot ↔
      ∃ z, f.dominantRoots = {z} ∧ f.rootMultiplicity z = 1 := by
  classical
  constructor
  · rintro ⟨z, hz, hm, hu⟩
    have he : ‖z‖ = f.rootRadius := by
      have hd : f.natDegree ≠ 0 := by
        intro h
        have hc := card_roots' f
        have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz⟩
        lia
      obtain ⟨w, hw, hwR⟩ := exists_norm_eq_rootRadius hd
      by_cases hwz : w = z
      · simpa only [hwz] using hwR
      · have hlt := hu w hw hwz
        have hle := norm_le_rootRadius hz
        linarith
    refine ⟨z, Finset.ext fun w => ?_, hm⟩
    rw [mem_dominantRoots, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwR⟩
      by_contra hwz
      have hlt := hu w hw hwz
      linarith
    · rintro rfl
      exact ⟨hz, he⟩
  · rintro ⟨z, hs, hm⟩
    have hz : z ∈ f.dominantRoots := by rw [hs]; exact Finset.mem_singleton_self _
    obtain ⟨hz, he⟩ := mem_dominantRoots.mp hz
    refine ⟨z, hz, hm, fun w hw hwz => ?_⟩
    rw [he]
    apply lt_of_le_of_ne (norm_le_rootRadius hw)
    intro hwR
    have hwd : w ∈ f.dominantRoots := mem_dominantRoots.mpr ⟨hw, hwR⟩
    rw [hs, Finset.mem_singleton] at hwd
    exact hwz hwd

/-- Unique simple dominance is equivalent to simplicity of the largest real product root. -/
theorem hasUniqueSimpleDominantRoot_iff_rootMultiplicity {f : ℂ[X]}
    (hd : f.natDegree ≠ 0) :
    f.HasUniqueSimpleDominantRoot ↔
      f.conjugateProduct.rootMultiplicity (↑(f.rootRadius ^ 2) : ℂ) = 1 := by
  classical
  rw [hasUniqueSimpleDominantRoot_iff_singleton, rootMultiplicity_conjugateProduct]
  constructor
  · rintro ⟨z, hs, hm⟩
    simp only [hs, Finset.sum_singleton, hm, one_pow]
  · intro hsum
    obtain ⟨z, hz⟩ := dominantRoots_nonempty hd
    have hzpos : 0 < f.rootMultiplicity z := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr (mem_dominantRoots.mp hz).1
    have hzle : f.rootMultiplicity z ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun w => f.rootMultiplicity w ^ 2)
        (fun w _ => Nat.zero_le _) hz
    have hzm : f.rootMultiplicity z = 1 := by nlinarith
    refine ⟨z, Finset.ext fun w => ?_, hzm⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hwz
      have hwpos : 0 < f.rootMultiplicity w := by
        rw [← count_roots]
        exact Multiset.count_pos.mpr (mem_dominantRoots.mp hw).1
      have hp : ({z, w} : Finset ℂ) ⊆ f.dominantRoots := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hz
        · exact hw
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hp
        (f := fun v => f.rootMultiplicity v ^ 2) (fun _ _ _ => Nat.zero_le _)
      simp only [Finset.sum_pair (Ne.symm hwz), hsum, hzm, one_pow] at hle
      nlinarith
    · rintro rfl
      exact hz

/-- Failure of unique simple dominance is equivalent to a repeated largest real product root. -/
theorem not_hasUniqueSimpleDominantRoot_iff {f : ℂ[X]} (hd : f.natDegree ≠ 0) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      1 < f.conjugateProduct.rootMultiplicity (↑(f.rootRadius ^ 2) : ℂ) := by
  rw [hasUniqueSimpleDominantRoot_iff_rootMultiplicity hd]
  have hpos : 0 < f.conjugateProduct.rootMultiplicity (↑(f.rootRadius ^ 2) : ℂ) := by
    rw [← count_roots]
    apply Multiset.count_pos.mpr
    exact (mem_roots (monic_conjugateProduct f).ne_zero).mpr
      (isGreatest_real_roots_conjugateProduct hd).1
  lia

/-- The three equivalent dominance-failure criteria, including a real endpoint at
which both the product polynomial and its derivative vanish. -/
theorem not_hasUniqueSimpleDominantRoot_iff_exists {f : ℂ[X]}
    (hd : f.natDegree ≠ 0) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      ∃ r : ℝ, f.conjugateProduct.eval (r : ℂ) = 0 ∧
        f.conjugateProduct.derivative.eval (r : ℂ) = 0 ∧
        ∀ s : ℝ, f.conjugateProduct.eval (s : ℂ) = 0 → s ≤ r := by
  rw [not_hasUniqueSimpleDominantRoot_iff hd]
  constructor
  · intro hm
    have hroots := (one_lt_rootMultiplicity_iff_isRoot
      (monic_conjugateProduct f).ne_zero).mp hm
    exact ⟨f.rootRadius ^ 2, hroots.1, hroots.2, fun s hs =>
      (isGreatest_real_roots_conjugateProduct hd).2 hs⟩
  · rintro ⟨r, hr, hdr, hmax⟩
    have he : r = f.rootRadius ^ 2 := le_antisymm
      ((isGreatest_real_roots_conjugateProduct hd).2 hr)
      (hmax _ (isGreatest_real_roots_conjugateProduct hd).1)
    rw [he] at hr hdr
    exact (one_lt_rootMultiplicity_iff_isRoot (monic_conjugateProduct f).ne_zero).mpr
      ⟨hr, hdr⟩

/-- For squarefree inputs, failure of unique simple dominance is exactly the
existence of two distinct dominant values. -/
theorem not_hasUniqueSimpleDominantRoot_iff_of_squarefree {f : ℂ[X]}
    (hd : f.natDegree ≠ 0) (hf : Squarefree f) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      ∃ a ∈ f.dominantRoots, ∃ b ∈ f.dominantRoots, a ≠ b := by
  classical
  have hm (z : ℂ) (hz : z ∈ f.dominantRoots) : f.rootMultiplicity z = 1 := by
    rw [← count_roots]
    exact Multiset.count_eq_one_of_mem
      (nodup_roots (PerfectField.separable_iff_squarefree.mpr hf))
      (mem_dominantRoots.mp hz).1
  have he : f.conjugateProduct.rootMultiplicity (↑(f.rootRadius ^ 2) : ℂ) =
      f.dominantRoots.card := by
    rw [rootMultiplicity_conjugateProduct]
    calc
      _ = ∑ z ∈ f.dominantRoots, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [hm z hz, one_pow]
      _ = _ := by simp
  rw [not_hasUniqueSimpleDominantRoot_iff hd, he, Finset.one_lt_card]

end Polynomial
