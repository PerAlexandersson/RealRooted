/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Weighted elementary symmetric means

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `Defs.lean` and `Operators.lean` for Shuqi Hu, Changyu Ren and
Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of
elementary symmetric functions*, arXiv:2410.13913.

The input is a multiset, as in `NewtonAux.newton_esymm_ineq`. A parameter
list convolves the normalized means with the coefficients of a polynomial
having only real roots. The index zero convention prevents natural subtraction
from spuriously contributing negative-index means.
-/

@[expose] public section

namespace RealRooted.Newton

/-- The normalized elementary symmetric mean `e_k / binomial(n,k)`. -/
noncomputable def elementaryMean (t : Multiset ℝ) (k : ℕ) : ℝ :=
  t.esymm k / (t.card.choose k : ℝ)

/-- The tuple version agrees with the normalized sum over all `k`-subsets.
This is the bridge to the elementary means used in arXiv:2410.13913. -/
theorem elementaryMean_map_univ {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    elementaryMean (Finset.univ.val.map x) k =
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i) /
        (n.choose k : ℝ) := by
  rw [elementaryMean, Finset.esymm_map_val]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Convolution with the linear factors whose parameters form `a`.
Every parameter contributes the recurrence `S_k ↦ S_k + a S_{k-1}`. -/
noncomputable def weightedMean (t : Multiset ℝ) : List ℝ → ℕ → ℝ
  | [], k => elementaryMean t k
  | _ :: as, 0 => weightedMean t as 0
  | a :: as, k + 1 => weightedMean t as (k + 1) + a * weightedMean t as k

/-- The three-term combination `E_k + (a+b) E_{k-1} + ab E_{k-2}`. -/
noncomputable def threeTermMean (t : Multiset ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  weightedMean t [a, b] k

/-- The binomial combination with coefficient polynomial `(1 + a z)^s`. -/
noncomputable def binomialMean (t : Multiset ℝ) (a : ℝ) (s k : ℕ) : ℝ :=
  weightedMean t (List.replicate s a) k

@[simp] theorem elementaryMean_zero (t : Multiset ℝ) : elementaryMean t 0 = 1 := by
  simp [elementaryMean, Multiset.esymm]

@[simp] theorem weightedMean_nil (t : Multiset ℝ) (k : ℕ) :
    weightedMean t [] k = elementaryMean t k := rfl

@[simp] theorem weightedMean_zero (t : Multiset ℝ) (as : List ℝ) :
    weightedMean t as 0 = 1 := by
  induction as with
  | nil => exact elementaryMean_zero t
  | cons a as ih => exact ih

/-- A nonzero index satisfies the convolution recurrence. -/
theorem weightedMean_cons (t : Multiset ℝ) (a : ℝ) (as : List ℝ) {k : ℕ} (hk : k ≠ 0) :
    weightedMean t (a :: as) k = weightedMean t as k + a * weightedMean t as (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rfl

@[simp] theorem threeTermMean_zero (t : Multiset ℝ) (a b : ℝ) :
    threeTermMean t a b 0 = 1 := weightedMean_zero t [a, b]

@[simp] theorem threeTermMean_one (t : Multiset ℝ) (a b : ℝ) :
    threeTermMean t a b 1 = elementaryMean t 1 + (a + b) := by
  simp only [threeTermMean, weightedMean, elementaryMean_zero]
  ring

/-- The explicit three-term formula, with all three indices nonnegative. -/
theorem threeTermMean_eq (t : Multiset ℝ) (a b : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    threeTermMean t a b k = elementaryMean t k + (a + b) * elementaryMean t (k - 1) +
      a * b * elementaryMean t (k - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by lia⟩
  simp only [threeTermMean, weightedMean, Nat.add_sub_cancel,
    show k + 2 - 1 = k + 1 by lia]
  ring

@[simp] theorem threeTermMean_zero_zero (t : Multiset ℝ) (k : ℕ) :
    threeTermMean t 0 0 k = elementaryMean t k := by
  cases k with
  | zero => simp
  | succ k => simp [threeTermMean, weightedMean]

@[simp] theorem binomialMean_zero (t : Multiset ℝ) (a : ℝ) (s : ℕ) :
    binomialMean t a s 0 = 1 := weightedMean_zero t _

@[simp] theorem binomialMean_zero_order (t : Multiset ℝ) (a : ℝ) (k : ℕ) :
    binomialMean t a 0 k = elementaryMean t k := rfl

/-- Pascal's recurrence for the binomial combination. -/
theorem binomialMean_succ (t : Multiset ℝ) (a : ℝ) (s : ℕ) {k : ℕ} (hk : k ≠ 0) :
    binomialMean t a (s + 1) k = binomialMean t a s k + a * binomialMean t a s (k - 1) :=
  weightedMean_cons t a (List.replicate s a) hk

/-- Explicit binomial expansion, truncated at the index to omit negative means. -/
theorem binomialMean_eq_sum (t : Multiset ℝ) (a : ℝ) (s k : ℕ) :
    binomialMean t a s k =
      ∑ i ∈ Finset.range (k + 1), (s.choose i : ℝ) * a ^ i * elementaryMean t (k - i) := by
  induction s generalizing k with
  | zero => simp [Finset.sum_range_succ']
  | succ s ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [binomialMean_succ t a s (by lia), ih, ih,
        Finset.sum_range_succ' (fun i ↦ (s.choose i : ℝ) * a ^ i *
          elementaryMean t (k + 1 - i)) (k + 1),
        Finset.sum_range_succ' (fun i ↦ ((s + 1).choose i : ℝ) * a ^ i *
          elementaryMean t (k + 1 - i)) (k + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- The order two binomial combination is the coincident-parameter three-term mean. -/
theorem binomialMean_two (t : Multiset ℝ) (a : ℝ) (k : ℕ) :
    binomialMean t a 2 k = threeTermMean t a a k := rfl

@[simp] theorem binomialMean_zero_param (t : Multiset ℝ) (s k : ℕ) :
    binomialMean t 0 s k = elementaryMean t k := by
  rw [binomialMean_eq_sum, Finset.sum_range_succ']
  simp

end RealRooted.Newton
