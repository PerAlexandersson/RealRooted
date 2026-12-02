/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-!
# Root support under specialization

The support and repeated-mode marking lemma from the latest comment on
https://github.com/PerAlexandersson/RealRooted/issues/2708.
Finite products of monic factors can collide under specialization. The
multiplicity sum, rather than a squarefreeness assumption after specialization,
accounts for all such collisions.
-/

public section

namespace Finset

/-- A positive integer weighting creates multiplicity at least two exactly when
there were already two occurrences, or an occurrence has weight at least two. -/
theorem two_le_sum_mul_iff {ι : Type*} (s : Finset ι) (n m : ι → ℕ)
    (hn : ∀ i ∈ s, n i ≠ 0) :
    2 ≤ ∑ i ∈ s, n i * m i ↔
      2 ≤ ∑ i ∈ s, m i ∨ ∃ i ∈ s, 2 ≤ n i ∧ 0 < m i := by
  constructor
  · intro h
    by_contra he
    push Not at he
    have heq : ∑ i ∈ s, n i * m i = ∑ i ∈ s, m i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hm : m i = 0
      · simp only [hm, mul_zero]
      · have hni := hn i hi
        have hle : n i < 2 := by
          by_contra hle
          have := he.2 i hi (by lia)
          lia
        have hni : n i = 1 := by lia
        rw [hni, one_mul]
    lia
  · rintro (h | ⟨i, hi, hni, hmi⟩)
    · apply h.trans
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hn i hi))
    · have hterm : 2 ≤ n i * m i := by
        simpa only [mul_one] using Nat.mul_le_mul hni (Nat.succ_le_of_lt hmi)
      exact hterm.trans (Finset.single_le_sum (f := fun j => n j * m j)
        (fun j _ => Nat.zero_le _) hi)

end Finset

namespace Polynomial

variable {K : Type*} [Field K]

/-- Multiplicities in a finite product of powers of monic factors are the
weighted sum of the specialized factor multiplicities. -/
theorem rootMultiplicity_prod_pow {ι : Type*} (s : Finset ι) (F : ι → K[X])
    (n : ι → ℕ) (hF : ∀ i ∈ s, (F i).Monic) (z : K) :
    (∏ i ∈ s, F i ^ n i).rootMultiplicity z =
      ∑ i ∈ s, n i * (F i).rootMultiplicity z := by
  classical
  have hp : (∏ i ∈ s, F i ^ n i).Monic :=
    monic_prod_of_monic _ _ fun i hi => (hF i hi).pow _
  rw [← count_roots, roots_prod _ _ hp.ne_zero, Multiset.count_bind]
  simp only [roots_pow, Multiset.count_nsmul, count_roots]
  rfl

/-- Positive powers preserve the support of a finite product of monic factors. -/
theorem isRoot_prod_pow_iff {ι : Type*} (s : Finset ι) (F : ι → K[X])
    (n : ι → ℕ) (hn : ∀ i ∈ s, n i ≠ 0) (z : K) :
    (∏ i ∈ s, F i ^ n i).IsRoot z ↔ (∏ i ∈ s, F i).IsRoot z := by
  simp only [IsRoot, eval_prod, eval_pow, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, (pow_eq_zero_iff (hn i hi)).mp he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, by rw [he, zero_pow (hn i hi)]⟩

/-- Repeated roots in a product of positive powers are marked either by a
collision in the support product, or by a factor carrying exponent at least two. -/
theorem two_le_rootMultiplicity_prod_pow_iff {ι : Type*} (s : Finset ι)
    (F : ι → K[X]) (n : ι → ℕ) (hF : ∀ i ∈ s, (F i).Monic)
    (hn : ∀ i ∈ s, n i ≠ 0) (z : K) :
    2 ≤ (∏ i ∈ s, F i ^ n i).rootMultiplicity z ↔
      2 ≤ (∏ i ∈ s, F i).rootMultiplicity z ∨
        (∏ i ∈ s.filter (fun i => 2 ≤ n i), F i).IsRoot z := by
  classical
  have he : (∏ i ∈ s, F i).rootMultiplicity z =
      ∑ i ∈ s, (F i).rootMultiplicity z := by
    simpa only [pow_one, one_mul] using rootMultiplicity_prod_pow s F (fun _ => 1) hF z
  rw [rootMultiplicity_prod_pow s F n hF z, he, Finset.two_le_sum_mul_iff s n _ hn]
  apply or_congr Iff.rfl
  simp only [IsRoot, eval_prod, Finset.prod_eq_zero_iff, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, hni, hmi⟩
    refine ⟨i, ⟨hi, hni⟩, ?_⟩
    exact isRoot_of_mem_roots (Multiset.count_pos.mp (by simpa only [count_roots] using hmi))
  · rintro ⟨i, ⟨hi, hni⟩, hroot⟩
    refine ⟨i, hi, hni, ?_⟩
    rw [← count_roots]
    exact Multiset.count_pos.mpr ((mem_roots (hF i hi).ne_zero).mpr hroot)

/-- The support and repeated-root marking statements hold after every coefficient
specialization of the monic factors, including at collisions. -/
theorem specialization_prod_pow {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (F : ι → R[X]) (n : ι → ℕ) (hF : ∀ i ∈ s, (F i).Monic)
    (hn : ∀ i ∈ s, n i ≠ 0) (φ : R →+* K) (z : K) :
    (((∏ i ∈ s, F i ^ n i).map φ).IsRoot z ↔
      ((∏ i ∈ s, F i).map φ).IsRoot z) ∧
    (2 ≤ ((∏ i ∈ s, F i ^ n i).map φ).rootMultiplicity z ↔
      2 ≤ ((∏ i ∈ s, F i).map φ).rootMultiplicity z ∨
        ((∏ i ∈ s.filter (fun i => 2 ≤ n i), F i).map φ).IsRoot z) := by
  classical
  simp only [Polynomial.map_prod, Polynomial.map_pow]
  exact ⟨isRoot_prod_pow_iff s (fun i => (F i).map φ) n hn z,
    two_le_rootMultiplicity_prod_pow_iff s (fun i => (F i).map φ) n
      (fun i hi => (hF i hi).map φ) hn z⟩

end Polynomial
