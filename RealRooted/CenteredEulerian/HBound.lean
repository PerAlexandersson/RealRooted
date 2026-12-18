/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.Real.Pi.Bounds
import RealRooted.CenteredEulerian.ArcsinBound
public import RealRooted.CenteredEulerian.Majorants
public import RealRooted.CenteredEulerian.Coefficients

/-!
# The coefficient sum of `h = (s/f)²`: `∑_{n ≥ 1} |h_n| ≤ 1 - 1/a`
Ported from Aristotle task `61da6424-89ea-4fbf-852c-6e47d3e3aef9`,
following the compendium zig-zag proof, Appendix B.
-/

public section

open PowerSeries Real Filter Topology

namespace RealRooted.CenteredEulerian

lemma nonnegPS_fT : NonnegPS fT := fun n => by
  rw [fT, coeff_mk]; have := coeff_fS_nonneg (n + 1); rwa [fS, coeff_mk] at this

lemma sum_coeff_fT_le (K : ℕ) : ∑ n ∈ Finset.range K, coeff n fT ≤ π / 2 := by
  have h := sum_coeff_fS_le (K + 1)
  rw [Finset.sum_range_succ', coeff_fS_zero, add_zero] at h
  convert h using 1
  apply Finset.sum_congr rfl; intro n _; rw [fT, coeff_mk, fS, coeff_mk]

lemma aConst_eq : aConst = (π / 2) ^ 2 := by rw [aConst]; ring

lemma sum_coeff_AtS_le (K : ℕ) : ∑ n ∈ Finset.range K, coeff n AtS ≤ aConst := by
  have h := sum_coeff_mul_le nonnegPS_fT nonnegPS_fT (zero_le_one) K
  simp only [one_pow, mul_one] at h
  rw [AtS, pow_two]
  refine h.trans ?_
  rw [← pow_two, aConst_eq]
  have h0 : 0 ≤ ∑ n ∈ Finset.range K, coeff n fT :=
    Finset.sum_nonneg (fun n _ => nonnegPS_fT n)
  exact pow_le_pow_left₀ h0 (sum_coeff_fT_le K) 2

lemma one_lt_aConst : 1 < aConst := by
  rw [aConst]; have := Real.pi_gt_three; nlinarith

lemma sum_abs_coeff_hS_le (K : ℕ) :
    ∑ n ∈ Finset.range K, |coeff (n + 1) hS| ≤ 1 - 1 / aConst := by
  have hcont : Continuous fun s : ℝ => ∑ n ∈ Finset.range K, |coeff (n + 1) hS| * s ^ (n + 1) :=
    by fun_prop
  have ht := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [one_pow, mul_one] at ht
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have hs0 := hs.1.le
  have summ (P : ℝ⟦X⟧) (h : ∀ n, |coeff n P| ≤ 1) :
      Summable (fun n => ‖coeff n P * s ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one hs0 hs.2)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (pow_nonneg hs0 _) (h n)
  have hA := summ AtS fun n => by
    rw [abs_of_nonneg (coeff_AtS_nonneg n)]
    exact coeff_AtS_le_one n
  have hH := summ hS abs_coeff_hS_le_one
  let SA := ∑' n, coeff n AtS * s ^ n
  have hprod : SA * (∑' n, coeff n hS * s ^ n) = 1 := by
    refine (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hH).trans ?_
    have heq : ∑' n, coeff n (AtS * hS) * s ^ n = 1 := by
      simp [AtS_mul_hS, coeff_one, ite_mul]
    refine Eq.trans (tsum_congr fun n => ?_) heq
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have he : kl.1 + kl.2 = n := by simpa using hkl
    rw [← he, pow_add]
    ring
  have hnn (n : ℕ) := mul_nonneg (coeff_AtS_nonneg n) (pow_nonneg hs0 n)
  have hpos : 0 < SA := lt_of_le_of_ne (tsum_nonneg hnn)
    (fun h => by rw [← h, zero_mul] at hprod; exact zero_ne_one hprod)
  have hle : SA ≤ aConst := by
    refine Real.tsum_le_of_sum_range_le hnn fun k => ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_coeff_AtS_le k)
    exact mul_le_of_le_one_right (coeff_AtS_nonneg n) (pow_le_one₀ hs0 hs.2.le)
  have hbound := one_div_le_one_div_of_le hpos hle
  rw [← (eq_div_iff hpos.ne').mpr ((mul_comm _ _).trans hprod),
    hH.of_norm.tsum_eq_zero_add, pow_zero, mul_one, coeff_hS_zero] at hbound
  have hsum : Summable (fun n => |coeff (n + 1) hS| * s ^ (n + 1)) := by
    simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs0] using
      (summable_nat_add_iff 1).mpr hH
  refine (hsum.sum_le_tsum _ (fun n _ => mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))).trans ?_
  rw [le_sub_comm, sub_eq_add_neg, ← tsum_neg]
  simpa only [abs_of_nonpos (coeff_hS_le_zero (Nat.succ_pos _)), neg_mul, neg_neg] using hbound

end RealRooted.CenteredEulerian
