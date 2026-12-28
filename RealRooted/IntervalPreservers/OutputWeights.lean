module

public import RealRooted.IntervalPreservers.WeightSupport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Normalized weights of input outputs

We record the explicit weights in `e:weights` as functions of compact root
tuples for the limiting argument in `l:kernel` of the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The normalized coefficient attached to a surviving endpoint column
in equation `e:weights`. -/
@[expose] def outputWeight {n : ℕ} (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (d : ℕ)
    (u : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (S (endpoint n j)).coeff d * (tupleWeights u).coeff j / (S (tupleInput u)).coeff d

/-- The tuple version of the output expansion `e:bern`. -/
theorem tuple_output_eq_sum {n : ℕ} (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (u : Fin n → ℝ) :
    S (tupleInput u) = ∑ j : Fin (n + 1),
      (tupleWeights u).coeff j • S (endpoint n j) := by
  have h := map_input_eq_sum S (List.ofFn u)
  rw [Fin.sum_univ_eq_sum_range (fun j => (weights (List.ofFn u)).coeff j •
    S (endpoint (List.ofFn u).length j)) ((List.ofFn u).length + 1)] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (tupleWeights u).coeff j •
    S (endpoint n j)) (n + 1)]
  simpa only [tupleInput, tupleWeights, List.length_ofFn] using h

/-- Coefficients of an input output are the weighted column coefficients
(`e:weights`). -/
theorem tuple_output_coeff {n : ℕ} (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (u : Fin n → ℝ) (d : ℕ) :
    (S (tupleInput u)).coeff d = ∑ j : Fin (n + 1),
      (tupleWeights u).coeff j * (S (endpoint n j)).coeff d := by
  have h := congrArg (fun p : ℝ[X] => p.coeff d) (map_input_eq_sum S (List.ofFn u))
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (weights (List.ofFn u)).coeff j *
    (S (endpoint (List.ofFn u).length j)).coeff d) ((List.ofFn u).length + 1)] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (tupleWeights u).coeff j *
    (S (endpoint n j)).coeff d) (n + 1)]
  simpa only [tupleInput, tupleWeights, List.length_ofFn] using h

/-- All the explicit normalized weights are nonnegative, sum to one, vanish at
zero columns and give the monic output in `e:weights`. -/
theorem NormalizedColumns.outputWeight_data {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0) :
    0 < (S (tupleInput u)).coeff d ∧
      (∀ j, 0 ≤ outputWeight S d u j) ∧
      (∑ j, outputWeight S d u j) = 1 ∧
      (∀ j : Fin (n + 1), S (endpoint n j) = 0 → outputWeight S d u j = 0) ∧
      ((S (tupleInput u)).coeff d)⁻¹ • S (tupleInput u) =
        ∑ j : Fin (n + 1), outputWeight S d u j • ((S (endpoint n j)).coeff d)⁻¹ •
          S (endpoint n j) := by
  have hulist : ∀ a ∈ List.ofFn u, a ∈ Icc (0 : ℝ) 1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hu i
  have hv : ∀ j : Fin (n + 1), S (endpoint n j) ≠ 0 →
      0 < (S (endpoint n j)).coeff d := by
    intro j hj
    obtain ⟨hd, hp⟩ := hS j (by lia) hj
    simpa only [← hd, coeff_natDegree] using hp
  have hw (j : Fin (n + 1)) : 0 ≤ (tupleWeights u).coeff j :=
    weights_nonneg _ hulist j
  have hprod (j : Fin (n + 1)) :
      0 ≤ (tupleWeights u).coeff j * (S (endpoint n j)).coeff d := by
    by_cases hj : S (endpoint n j) = 0
    · simp [hj]
    · exact mul_nonneg (hw j) (hv j hj).le
  have hL : 0 < (S (tupleInput u)).coeff d := by
    have hnonneg : 0 ≤ (S (tupleInput u)).coeff d := by
      rw [tuple_output_coeff]
      exact Finset.sum_nonneg fun j _ => hprod j
    apply lt_of_le_of_ne hnonneg
    intro hzero
    exact hne ((hS.input_killed_iff (List.ofFn u) (by simp) hulist).mp hzero.symm)
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · intro j
    exact div_nonneg (by simpa only [mul_comm] using hprod j) hL.le
  · rw [show (∑ j, outputWeight S d u j) =
        (∑ j : Fin (n + 1), (tupleWeights u).coeff j * (S (endpoint n j)).coeff d) /
          (S (tupleInput u)).coeff d by
      simp only [outputWeight, ← sum_div, mul_comm]]
    rw [← tuple_output_coeff, div_self hL.ne']
  · intro j hj
    simp [outputWeight, hj]
  · have hexpand := map_input_eq_sum S (List.ofFn u)
    have hexpand' : S (tupleInput u) = ∑ j : Fin (n + 1),
        (tupleWeights u).coeff j • S (endpoint n j) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (weights (List.ofFn u)).coeff j •
        S (endpoint (List.ofFn u).length j)) ((List.ofFn u).length + 1)] at hexpand
      rw [Fin.sum_univ_eq_sum_range (fun j => (tupleWeights u).coeff j •
        S (endpoint n j)) (n + 1)]
      simpa only [tupleInput, tupleWeights, List.length_ofFn] using hexpand
    let L := (S (tupleInput u)).coeff d
    change L⁻¹ • S (tupleInput u) = _
    rw [hexpand', Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : S (endpoint n j) = 0
    · simp [hj]
    · simp only [smul_smul]
      congr 1
      unfold outputWeight
      change L⁻¹ * (tupleWeights u).coeff j =
        ((S (endpoint n j)).coeff d * (tupleWeights u).coeff j / L) *
          ((S (endpoint n j)).coeff d)⁻¹
      field_simp [hL.ne', (hv j hj).ne']

/-- Normalized output weights lie in the compact probability cube (`l:kernel`). -/
theorem NormalizedColumns.outputWeight_mem_Icc {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0)
    (j : Fin (n + 1)) : outputWeight S d u j ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨_, hnonneg, hsum, _, _⟩ := hS.outputWeight_data u hu hne
  refine ⟨hnonneg j, ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun i _ => hnonneg i) (mem_univ j)

end

end

end RealRooted.IntervalPreservers
