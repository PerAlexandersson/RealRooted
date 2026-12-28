module

public import RealRooted.IntervalPreservers.OutputWeights
import RealRooted.IntervalPreservers.KernelWeights
import Mathlib.Topology.Sequences

/-!
# Vanishing weights at a killed input

We prove the limiting steps in the shorter kernel proof for `l:kernel` in
AlexanderssonFormalizations issue 283 and the interval-preserver manuscript.
-/

open Polynomial Set Finset Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

theorem NormalizedColumns.coeff_pos {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (j : ℕ) (hj : j ≤ n) (hne : S (endpoint n j) ≠ 0) :
    0 < (S (endpoint n j)).coeff d := by
  obtain ⟨hd, hp⟩ := hS j hj hne
  simpa only [← hd, coeff_natDegree] using hp

theorem NormalizedColumns.coeff_nonneg {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (j : ℕ) (hj : j ≤ n) :
    0 ≤ (S (endpoint n j)).coeff d := by
  by_cases h : S (endpoint n j) = 0
  · simp [h]
  · exact (hS.coeff_pos j hj h).le

/-- A single nonnegative term is bounded by the coefficient mass (`e:weights`). -/
theorem NormalizedColumns.weighted_coeff_le_mass {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (j : Fin (n + 1)) :
    (S (endpoint n j)).coeff d * (tupleWeights u).coeff j ≤
      (S (tupleInput u)).coeff d := by
  have hw (i : Fin (n + 1)) : 0 ≤ (tupleWeights u).coeff i := by
    apply weights_nonneg
    intro a ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
    exact hu l
  rw [tuple_output_coeff]
  simpa only [mul_comm] using Finset.single_le_sum
    (s := univ) (f := fun i : Fin (n + 1) =>
      (tupleWeights u).coeff i * (S (endpoint n i)).coeff d)
    (fun i _ => mul_nonneg (hw i) (hS.coeff_nonneg i (by lia))) (mem_univ j)

/-- The ratio bound in the shorter proof of `l:kernel` follows from normalization. -/
theorem NormalizedColumns.weight_ratio_bound {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0)
    (j : Fin (n + 1)) (hj : S (endpoint n j) ≠ 0) :
    (tupleWeights u).coeff j / (S (tupleInput u)).coeff d ≤
      1 / (S (endpoint n j)).coeff d := by
  have hL := (hS.outputWeight_data u hu hne).1
  apply (div_le_div_iff₀ hL (hS.coeff_pos j (by lia) hj)).mpr
  simpa only [one_mul, mul_comm] using hS.weighted_coeff_le_mass u hu j

/-- At a killed limiting input, every surviving column has zero limiting
unnormalized weight (`l:kernel`). -/
theorem NormalizedColumns.limit_weight_zero {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : ℕ → Fin n → ℝ) (u₀ : Fin n → ℝ)
    (hu : ∀ k i, u k i ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto u atTop (𝓝 u₀))
    (hL : Tendsto (fun k => (S (tupleInput (u k))).coeff d) atTop (𝓝 0))
    (j : Fin (n + 1)) (hj : S (endpoint n j) ≠ 0) :
    (tupleWeights u₀).coeff j = 0 := by
  have hpos := hS.coeff_pos j (by lia) hj
  have hcoeff := (continuous_tupleWeights_coeff n j).continuousAt.tendsto.comp hlim
  have hzero : Tendsto (fun k => (S (endpoint n j)).coeff d *
      (tupleWeights (u k)).coeff j) atTop (𝓝 0) := by
    apply squeeze_zero ?_ (fun k => hS.weighted_coeff_le_mass (u k) (hu k) j) hL
    intro k
    apply mul_nonneg hpos.le
    apply weights_nonneg
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hu k i
  have heq := tendsto_nhds_unique (hcoeff.const_mul ((S (endpoint n j)).coeff d)) hzero
  exact (mul_eq_zero.mp heq).resolve_left hpos.ne'

/-- A normalized limiting weight vanishes beyond any nearer surviving index,
using either extreme of the limiting support (`l:kernel`). -/
theorem NormalizedColumns.limit_outputWeight_zero_of_between
    {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS : NormalizedColumns n d S)
    (u : ℕ → Fin n → ℝ) (u₀ : Fin n → ℝ)
    (hu : ∀ k i, u k i ∈ Icc (0 : ℝ) 1)
    (hne : ∀ k, S (tupleInput (u k)) ≠ 0) (hlim : Tendsto u atTop (𝓝 u₀))
    (A : Fin (n + 1) → ℝ)
    (hA : ∀ j, Tendsto (fun k => outputWeight S d (u k) j) atTop (𝓝 (A j)))
    (j i : Fin (n + 1)) (a : ℕ)
    (hbetween : (j : ℕ) < i ∧ (i : ℕ) < a ∨ a < i ∧ (i : ℕ) < j)
    (hi : S (endpoint n i) ≠ 0)
    (hanchor : 0 < (tupleWeights u₀).coeff a)
    (hshift : (tupleWeights u₀).coeff ((j : ℕ) + a - i) = 0) : A j = 0 := by
  have hcoef (k : ℕ) : Tendsto (fun l => (weights (List.ofFn (u l))).coeff k)
      atTop (𝓝 ((tupleWeights u₀).coeff k)) :=
    (continuous_tupleWeights_coeff n k).continuousAt.tendsto.comp hlim
  have hratio := normalized_weight_tendsto_zero (fun k => List.ofFn (u k))
    (fun k x hx => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
      exact hu k l)
    (fun k => (S (tupleInput (u k))).coeff d)
    (fun k => (hS.outputWeight_data (u k) (hu k) (hne k)).1)
    (1 / (S (endpoint n i)).coeff d) ((tupleWeights u₀).coeff a)
    j i a hbetween hanchor (fun k => hS.weight_ratio_bound (u k) (hu k) (hne k) i hi)
    (hcoef a) (by simpa only [hshift] using hcoef ((j : ℕ) + a - i))
  have hzero : Tendsto (fun k => outputWeight S d (u k) j) atTop (𝓝 0) := by
    simpa only [outputWeight, tupleWeights, ← mul_div_assoc, mul_zero] using
      hratio.const_mul ((S (endpoint n j)).coeff d)
  exact tendsto_nhds_unique (hA j) hzero

end

end

end RealRooted.IntervalPreservers
