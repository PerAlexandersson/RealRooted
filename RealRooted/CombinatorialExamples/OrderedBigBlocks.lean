/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.CombinatorialExamples.OrderedBigBlocks.RootProperties
import RealRooted.Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Fully ordered set partitions counted by nonsingleton blocks

The recurrence and its Wronskian identity are in `OrderedBigBlocks.Recurrence`;
the simple-negative-root and strict-interlacing theorems are in
`OrderedBigBlocks.RootProperties`. This module also identifies the rows with
the first-block recurrence and proves the coefficient recurrence.

The root proof is adapted from Khaled Abdelli's MIT-licensed
`OrderedBigBlockJ2.lean`, commit `e0d06ccdb45de4c48173829b2ef56ec60764741e`,
https://github.com/1khvled/ordered-big-blocks. Its last-letter recurrence and
Wronskian cancellation follow Sections 2--4 of `docs/proof_j2_full.md`,
version 1.1.0, DOI 10.5281/zenodo.24835198.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace RealRooted.OrderedBigBlocks

/-- The first normalized last-letter entry is the preceding row. -/
private theorem refined_first (n : ℕ) : refined (n + 1) 1 = polynomial n := by
  cases n with
  | zero => rfl
  | succ n => exact refined_succ_one (n + 1) (by lia)

/-- Iterating the last-letter recurrence gives its binomial expansion. -/
private theorem refined_eq_choose (k n : ℕ) (hkn : k ≤ n) :
    refined (n + 1) (k + 1) =
      ∑ r ∈ range (k + 1), (k.choose r : ℝ[X]) * polynomial (n - r) := by
  induction k generalizing n with
  | zero => simp [refined_first]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    rw [refined_succ_succ (m + 1) (k + 1) (by lia) (by lia) (by lia),
      ih (m + 1) (by lia), ih m (by lia)]
    have h := Finset.sum_choose_succ_mul
      (fun r _ => polynomial (m + 1 - r)) k
    simpa only [Nat.add_sub_add_right] using h.symm

/-- The first-block coefficient is the linear-weight specialization of
upper-index Vandermonde convolution. -/
private theorem choose_weighted_sum (n r : ℕ) :
    ∑ j ∈ range n, (n - j) * j.choose r = (n + 1).choose (r + 2) := by
  simpa only [sum_range_succ, Nat.choose_one_right, Nat.sub_self, mul_zero,
    add_zero, Nat.add_assoc, mul_comm] using Nat.sum_range_succ_choose_mul_choose n r 1

/-- Extending the finite binomial expansion adds only zero terms. -/
private theorem refined_eq_choose_range (n j : ℕ) (hj : j < n) :
    refined n (j + 1) =
      ∑ r ∈ range n, (j.choose r : ℝ[X]) * polynomial (n - 1 - r) := by
  have hn : n - 1 + 1 = n := by lia
  rw [← hn, refined_eq_choose j (n - 1) (by lia), hn]
  apply Finset.sum_subset (Finset.range_mono (by lia : j + 1 ≤ n))
  intro r _ hr
  have hzero : j.choose r = 0 := Nat.choose_eq_zero_of_lt (by
    simp only [mem_range] at hr
    lia)
  simp only [hzero, Nat.cast_zero, zero_mul]

/-- Collapse the last-letter weights to one binomial first-block sum. -/
private theorem weighted_refined_eq_choose (n : ℕ) :
    (∑ j ∈ range n, ((n - j : ℕ) : ℝ[X]) * refined n (j + 1)) =
      ∑ r ∈ range n, ((n + 1).choose (r + 2) : ℝ[X]) * polynomial (n - 1 - r) := by
  calc
    _ = ∑ j ∈ range n, ∑ r ∈ range n,
        (((n - j) * j.choose r : ℕ) : ℝ[X]) * polynomial (n - 1 - r) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [refined_eq_choose_range n j (mem_range.mp hj), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.cast_mul, mul_assoc]
    _ = ∑ r ∈ range n, ∑ j ∈ range n,
        (((n - j) * j.choose r : ℕ) : ℝ[X]) * polynomial (n - 1 - r) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_mul, ← Nat.cast_sum, choose_weighted_sum]

/-- The collapsed recurrence separates a singleton first block from a larger first block. -/
private theorem polynomial_succ_eq_choose (n : ℕ) :
    polynomial (n + 1) = ((n + 1 : ℕ) : ℝ[X]) * polynomial n +
      X * ∑ r ∈ range n, ((n + 1).choose (r + 2) : ℝ[X]) *
        polynomial (n - 1 - r) := by
  cases n with
  | zero => simp [polynomial_one, polynomial_zero]
  | succ n =>
    rw [polynomial_succ (n + 1) (by lia)]
    simp only [map_natCast]
    congr 1
    rw [← weighted_refined_eq_choose, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [markedRefined, Nat.add_comm 1 j, Nat.add_sub_add_right]
    ring

/-- Choosing the first block gives the coefficient-level specification from issue #2737.
The summation variable `s` is one less than the first block size. -/
theorem polynomial_firstBlock (n : ℕ) :
    polynomial (n + 1) = ∑ s ∈ range (n + 1),
      ((n + 1).choose (s + 1) : ℝ[X]) * (if s = 0 then 1 else X) *
        polynomial (n - s) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, ↓reduceIte, Nat.choose_one_right, mul_one, Nat.sub_zero,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
  rw [polynomial_succ_eq_choose, add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [show n - (r + 1) = n - 1 - r by lia]
  ring

/-- Coefficients of the first-block recurrence, with a separate singleton contribution. -/
theorem coeff_polynomial_succ (n k : ℕ) :
    (polynomial (n + 1)).coeff (k + 1) =
      (n + 1 : ℝ) * (polynomial n).coeff (k + 1) +
        ∑ r ∈ range n, ((n + 1).choose (r + 2) : ℝ) *
          (polynomial (n - 1 - r)).coeff k := by
  rw [polynomial_succ_eq_choose, coeff_add, coeff_natCast_mul, coeff_X_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  simpa only [Polynomial.lcoeff_apply, coeff_natCast_mul] using
    (map_sum (Polynomial.lcoeff ℝ k)
      (fun r => ((n + 1).choose (r + 2) : ℝ[X]) * polynomial (n - 1 - r)) (range n))

end RealRooted.OrderedBigBlocks
