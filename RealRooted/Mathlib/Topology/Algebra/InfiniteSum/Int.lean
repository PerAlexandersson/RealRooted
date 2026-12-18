/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nonnegative integer tails

Upstream-shaped bounds that compare a nonnegative sum over `ℤ`, vanishing at
the central pair, with a natural-indexed majorant on its two tails.
-/

public section

open Finset
open scoped BigOperators Topology

noncomputable section

namespace Finset

/-- A nonnegative natural-indexed finite sum is bounded by a uniform bound on
all initial segments. -/
theorem sum_le_of_nonneg_of_le_sum_range {ρ : ℕ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {c : ℝ}
    (hfin : ∀ N, ∑ k ∈ range N, ρ k ≤ c) (s : Finset ℕ) :
    ∑ k ∈ s, ρ k ≤ c := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hρ k))
    (hfin (s.sup id + 1))
  intro k hk
  rw [mem_range]
  exact Nat.lt_succ_of_le (le_sup (f := id) hk)

end Finset

namespace Real

/-- A sum over an injective natural-indexed image is bounded by the full `tsum`. -/
private theorem sum_le_tsum_of_injOn {ρ : ℕ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hsum : Summable ρ)
    {G : ℤ → ℝ} {s : Finset ℤ} {f : ℤ → ℕ} (hf : Set.InjOn f s)
    (h : ∀ n ∈ s, G n ≤ ρ (f n)) : ∑ n ∈ s, G n ≤ ∑' k : ℕ, ρ k :=
  calc ∑ n ∈ s, G n ≤ ∑ n ∈ s, ρ (f n) := sum_le_sum h
    _ = ∑ k ∈ s.image f, ρ k := (sum_image hf).symm
    _ ≤ ∑' k : ℕ, ρ k := hsum.sum_le_tsum _ fun k _ => hρ k

/-- A nonnegative integer-indexed series vanishing at `0` and `-1` is bounded
by two copies of a nonnegative natural-indexed majorant for its positive and
negative tails. -/
theorem tsum_int_le_two_mul_tsum_nat {ρ : ℕ → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hsum : Summable ρ) {G : ℤ → ℝ} (hGsum : Summable G)
    (hGz : G 0 = 0) (hGm : G (-1) = 0)
    (hGpos : ∀ n : ℤ, 1 ≤ n → G n ≤ ρ (n - 1).toNat)
    (hGneg : ∀ n : ℤ, n ≤ -2 → G n ≤ ρ (-n - 2).toNat) :
    ∑' n : ℤ, G n ≤ 2 * ∑' k : ℕ, ρ k := by
  classical
  refine hGsum.tsum_le_of_sum_le (fun s => ?_)
  have h2 : ∑ n ∈ (s.filter (¬ 1 ≤ ·)).filter (· ≤ -2), G n ≤ ∑' k : ℕ, ρ k :=
    sum_le_tsum_of_injOn hρ hsum (f := fun n => (-n - 2).toNat)
      (fun a ha b hb hab => by simp only [mem_coe, mem_filter] at ha hb; lia)
      fun n hn => hGneg n (by simp only [mem_filter] at hn; lia)
  have h1 : ∑ n ∈ s.filter (1 ≤ ·), G n ≤ ∑' k : ℕ, ρ k :=
    sum_le_tsum_of_injOn hρ hsum (f := fun n => (n - 1).toNat)
      (fun a ha b hb hab => by simp only [mem_coe, mem_filter] at ha hb; lia)
      fun n hn => hGpos n (mem_filter.1 hn).2
  have h0 : ∑ n ∈ (s.filter (¬ 1 ≤ ·)).filter (¬ · ≤ -2), G n = 0 :=
    sum_eq_zero fun n hn => by
      simp only [mem_filter] at hn
      have : n = 0 ∨ n = -1 := by lia
      rcases this with rfl | rfl <;> assumption
  rw [← sum_filter_add_sum_filter_not s (1 ≤ ·),
    ← sum_filter_add_sum_filter_not (s.filter (¬ 1 ≤ ·)) (· ≤ -2)]
  linarith

/-- The finite-range version of `tsum_int_le_two_mul_tsum_nat`, which avoids
requiring the natural-indexed majorant itself to be summable. -/
theorem tsum_int_le_two_mul_of_sum_range_le {ρ : ℕ → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {c : ℝ} (hfin : ∀ N, ∑ k ∈ Finset.range N, ρ k ≤ c) {G : ℤ → ℝ}
    (hGsum : Summable G) (hGz : G 0 = 0) (hGm : G (-1) = 0)
    (hGpos : ∀ n : ℤ, 1 ≤ n → G n ≤ ρ (n - 1).toNat)
    (hGneg : ∀ n : ℤ, n ≤ -2 → G n ≤ ρ (-n - 2).toNat) :
    ∑' n : ℤ, G n ≤ 2 * c := by
  exact (tsum_int_le_two_mul_tsum_nat hρ (summable_of_sum_range_le hρ hfin)
    hGsum hGz hGm hGpos hGneg).trans
    (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_range_le hρ hfin) (by positivity))

end Real
