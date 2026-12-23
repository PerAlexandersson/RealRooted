module

import RealRooted.CoefficientDominance.Sequence
import RealRooted.Mathlib.Algebra.Polynomial.Dominance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Coefficient dominance from log-concavity

Two adjacent small ratios force a coefficient term to dominate the rest of a
finite positive log-concave sequence, yielding a root-exclusion certificate.
-/

public section

open Finset Polynomial

namespace RealRooted.CoefficientDominance

/-- Geometric tail bound over a finite set whose terms decay along an injective exponent map. -/
private theorem sum_le_mul_geom_of_injOn {t : ℕ → ℝ} {S : Finset ℕ} {g : ℕ → ℕ} {r c : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (hr1 : r < 1) (hg : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b)
    (hg1 : ∀ k ∈ S, 1 ≤ g k) (hbound : ∀ k ∈ S, t k ≤ c * r ^ g k) :
    ∑ k ∈ S, t k ≤ c * (r / (1 - r)) := by
  classical
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_image hg]
  exact mul_le_mul_of_nonneg_left (sum_pow_le (by simpa using hg1) hr hr1) hc.le

/-- Bound the upper tail of a finite positive log-concave sequence by its first
adjacent ratio. -/
theorem sum_hi_le {t : ℕ → ℝ} {N j : ℕ} (hpositive : ∀ k, k < N → 0 < t k)
    (hlog_concave : ∀ k, k + 2 < N → t k * t (k + 2) ≤ (t (k + 1)) ^ 2)
    (hnext : j + 1 < N) (hratio : t (j + 1) / t j < 1) :
    ∑ k ∈ (range N).filter (fun k => j < k), t k
      ≤ t j * (t (j + 1) / t j / (1 - t (j + 1) / t j)) := by
  have hj : 0 < t j := hpositive j (by lia)
  refine sum_le_mul_geom_of_injOn (g := fun k => k - j) hj
    (div_nonneg (hpositive _ hnext).le hj.le) hratio (fun a ha b hb h => ?_)
    (fun k hk => Nat.sub_pos_of_lt (Finset.mem_filter.1 hk).2) fun k hk => ?_
  · simp only [Finset.mem_filter] at ha hb
    lia
  · rw [Finset.mem_filter, mem_range] at hk
    simpa [Nat.add_sub_of_le hk.2.le] using
      decay_up_range hpositive hlog_concave j (k - j) hnext (by lia)

/-- Bound the lower tail of a finite positive log-concave sequence by its first
adjacent ratio. -/
theorem sum_lo_le {t : ℕ → ℝ} {N j : ℕ} (hpositive : ∀ k, k < N → 0 < t k)
    (hlog_concave : ∀ k, k + 2 < N → t k * t (k + 2) ≤ (t (k + 1)) ^ 2)
    (hjN : j < N) (hj : 1 ≤ j) (hratio : t (j - 1) / t j < 1) :
    ∑ k ∈ (range N).filter (fun k => k < j), t k
      ≤ t j * (t (j - 1) / t j / (1 - t (j - 1) / t j)) := by
  have hmiddle : 0 < t j := hpositive j hjN
  refine sum_le_mul_geom_of_injOn (g := fun k => j - k) hmiddle
    (div_nonneg (hpositive _ (by lia)).le hmiddle.le) hratio (fun a ha b hb h => ?_)
    (fun k hk => Nat.sub_pos_of_lt (Finset.mem_filter.1 hk).2) fun k hk => ?_
  · simp only [Finset.mem_filter] at ha hb
    lia
  · obtain ⟨hk, hkj⟩ := Finset.mem_filter.1 hk
    simpa [Nat.sub_sub_self hkj.le] using
      decay_down_range hpositive hlog_concave j hjN (j - k) (by lia)

/-- If both adjacent ratios of a finite positive log-concave sequence are
below one third, its central term dominates all the others. -/
theorem sum_erase_lt {t : ℕ → ℝ} {N j : ℕ} (hpositive : ∀ k, k < N → 0 < t k)
    (hlog_concave : ∀ k, k + 2 < N → t k * t (k + 2) ≤ (t (k + 1)) ^ 2)
    (hj : 1 ≤ j) (hnext : j + 1 < N)
    (hupper : t (j + 1) / t j < 1 / 3) (hlower : t (j - 1) / t j < 1 / 3) :
    ∑ k ∈ (range N).erase j, t k < t j := by
  classical
  have hjN : j < N := by lia
  have hmiddle : 0 < t j := hpositive j hjN
  have hhi := sum_hi_le hpositive hlog_concave hnext (by linarith)
  have hlo := sum_lo_le hpositive hlog_concave hjN hj (by linarith)
  have hupper_tail := two_geom_lt_one hupper
  have hlower_tail := two_geom_lt_one hlower
  have hsplit : ∑ k ∈ (range N).erase j, t k
      = ∑ k ∈ (range N).filter (fun k => k < j), t k
        + ∑ k ∈ (range N).filter (fun k => j < k), t k := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, mem_range]
      constructor
      · rintro ⟨hne, hk⟩
        rcases Nat.lt_or_ge k j with hlt | hge
        · exact Or.inl ⟨hk, hlt⟩
        · exact Or.inr ⟨hk, by lia⟩
      · rintro (⟨hk, hlt⟩ | ⟨hk, hlt⟩) <;> exact ⟨by lia, hk⟩
    · refine Finset.disjoint_left.mpr (fun k hleft hright => ?_)
      rw [Finset.mem_filter] at hleft hright
      lia
  rw [hsplit]
  nlinarith [hhi, hlo, hupper_tail, hlower_tail, hmiddle]

/-- Positive log-concavity and small adjacent coefficient terms make the central
absolute coefficient term dominate the other terms at a positive evaluation point. -/
theorem sum_abs_coeff_mul_pow_erase_lt_of_logConcave {p : ℝ[X]} {N : ℕ}
    (hpositive : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    (hupper : (p.coeff (j + 1) * s ^ (j + 1)) / (p.coeff j * s ^ j) < 1 / 3)
    (hlower : (p.coeff (j - 1) * s ^ (j - 1)) / (p.coeff j * s ^ j) < 1 / 3) :
    ∑ i ∈ (range (N + 1)).erase j, |p.coeff i| * s ^ i < |p.coeff j| * s ^ j := by
  classical
  have habs : ∀ i, i < N + 1 → |p.coeff i| * s ^ i = p.coeff i * s ^ i := fun i hi => by
    rw [abs_of_pos (hpositive i (by lia))]
  rw [Finset.sum_congr rfl fun i hi => habs i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)),
    habs j (by lia)]
  refine sum_erase_lt (t := fun i => p.coeff i * s ^ i)
    (fun i hi => mul_pos (hpositive i (by lia)) (by positivity)) (fun i hi => ?_) hj (by lia)
    hupper hlower
  have hlocal := hlog_concave (i + 1) (by lia) (by lia)
  rw [Nat.add_sub_cancel] at hlocal
  calc p.coeff i * s ^ i * (p.coeff (i + 2) * s ^ (i + 2))
      = (p.coeff i * p.coeff (i + 2)) * (s ^ (i + 1)) ^ 2 := by ring
    _ ≤ (p.coeff (i + 1)) ^ 2 * (s ^ (i + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right hlocal (sq_nonneg _)
    _ = (p.coeff (i + 1) * s ^ (i + 1)) ^ 2 := by ring

/-- A polynomial with positive log-concave coefficients has no negative root at
a point whose two adjacent coefficient terms are each below one third of the
central term. -/
theorem eval_neg_ne_zero_of_dominant {p : ℝ[X]} {N : ℕ} (hdegree : p.natDegree = N)
    (hpositive : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    (hupper : (p.coeff (j + 1) * s ^ (j + 1)) / (p.coeff j * s ^ j) < 1 / 3)
    (hlower : (p.coeff (j - 1) * s ^ (j - 1)) / (p.coeff j * s ^ j) < 1 / 3) :
    p.eval (-s) ≠ 0 := by
  refine Polynomial.eval_neg_ne_zero_of_abs_coeff_term_dominates hs (j := j) (N := N + 1)
    (by rw [hdegree]; lia) (by lia) ?_
  exact sum_abs_coeff_mul_pow_erase_lt_of_logConcave hpositive hlog_concave hs j hj
    hnext hupper hlower

end RealRooted.CoefficientDominance
