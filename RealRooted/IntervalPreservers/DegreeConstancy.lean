module

public import RealRooted.IntervalPreservers.ComplexRoots
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Constancy of degree along admissible nonvanishing paths

We prove the bounded-root coefficient estimate needed for the degree assertion
immediately before `l:sign` in the interval-preserver manuscript.
-/

open Polynomial Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem degree_eq_of_coeff_near (q : ℂ[X]) (hq : q ≠ 0) (D : ℕ)
    (hqD : q.natDegree ≤ D) (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ p : ℂ[X], p.natDegree ≤ D →
      (∀ k, ‖p.coeff k‖ ≤ M * ‖p.leadingCoeff‖) →
      (∀ k ≤ D, ‖p.coeff k - q.coeff k‖ < δ) → p.natDegree = q.natDegree := by
  have hA : 0 < ‖q.coeff q.natDegree‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hq)
  obtain ⟨δ, hδ, hδeq⟩ : ∃ δ : ℝ, 0 < δ ∧ (M + 2) * δ = ‖q.coeff q.natDegree‖ :=
    ⟨_ / (M + 2), div_pos hA (by positivity), by field_simp⟩
  refine ⟨δ, hδ, fun p hpD hpbound hnear =>
    le_antisymm (not_lt.1 fun hgt => ?_) (not_lt.1 fun hlt => ?_)⟩
  · have htop := hnear p.natDegree hpD
    rw [coeff_eq_zero_of_natDegree_lt hgt, sub_zero, coeff_natDegree] at htop
    have htri := norm_sub_norm_le (q.coeff q.natDegree) (p.coeff q.natDegree)
    rw [norm_sub_rev] at htri
    nlinarith [hpbound q.natDegree, hnear q.natDegree hqD, mul_le_mul_of_nonneg_left htop.le hM]
  · have h := hnear q.natDegree hqD
    rw [coeff_eq_zero_of_natDegree_lt hlt, zero_sub, norm_neg] at h
    nlinarith [mul_nonneg hM hδ.le]

/-- Bounded roots prevent a degree change near a nonzero coefficient limit
(§2, before `l:sign`). -/
theorem eventually_natDegree_eq_of_admissible {α : Type*} {l : Filter α}
    (P : α → ℂ[X]) (q : ℂ[X]) (hq : q ≠ 0) (D : ℕ) (hqD : q.natDegree ≤ D)
    (J : Set ℝ) (B : ℝ) (hB : ∀ x ∈ J, ‖(x : ℂ)‖ ≤ B)
    (hdeg : ∀ᶠ t in l, (P t).natDegree ≤ D)
    (hadm : ∀ᶠ t in l, Admissible J (P t))
    (hcoeff : ∀ k, Tendsto (fun t => (P t).coeff k) l (𝓝 (q.coeff k))) :
    ∀ᶠ t in l, (P t).natDegree = q.natDegree := by
  let M := max B 1 ^ D * D.choose (D / 2)
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right B 1)) _)
    (Nat.cast_nonneg _)
  obtain ⟨δ, hδ, hnear⟩ := degree_eq_of_coeff_near q hq D hqD M hM
  have hall : ∀ᶠ t in l, ∀ k : Fin (D + 1),
      ‖(P t).coeff k - q.coeff k‖ < δ := by
    rw [Filter.eventually_all]
    intro k
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (hcoeff k).eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hdeg, hadm, hall] with t htdeg htadm htnear
  apply hnear (P t) htdeg
  · intro k
    simpa [M, mul_comm] using htadm.norm_coeff_le D htdeg B hB k
  · intro k hk
    exact htnear ⟨k, by lia⟩

/-- Degree is constant on a preconnected admissible nonvanishing path with a
uniform degree bound and a compact real target (§2, `l:sign`). -/
theorem natDegree_eq_on_path {α : Type*} [TopologicalSpace α]
    (S : Set α) (hS : IsPreconnected S) (P : α → ℂ[X]) (D : ℕ)
    (J : Set ℝ) (hJ : IsCompact J)
    (hdeg : ∀ t ∈ S, (P t).natDegree ≤ D)
    (hadm : ∀ t ∈ S, Admissible J (P t)) (hne : ∀ t ∈ S, P t ≠ 0)
    (hcoeff : ∀ k, ContinuousOn (fun t => (P t).coeff k) S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    (P x).natDegree = (P y).natDegree := by
  obtain ⟨B, _, hB⟩ := hJ.isBounded.exists_pos_norm_le
  apply hS.constant (f := fun t => (P t).natDegree) ?_ hx hy
  intro t ht
  rw [ContinuousWithinAt, nhds_discrete]
  apply tendsto_pure.mpr
  apply eventually_natDegree_eq_of_admissible P (P t) (hne t ht) D (hdeg t ht) J B
    (fun z hz => by simpa using hB z hz)
  · exact Filter.mem_of_superset self_mem_nhdsWithin fun u hu => hdeg u hu
  · exact Filter.mem_of_superset self_mem_nhdsWithin fun u hu => hadm u hu
  · intro k
    exact hcoeff k t ht

end

end

end RealRooted.IntervalPreservers
