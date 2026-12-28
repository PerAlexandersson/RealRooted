module

public import RealRooted.IntervalPreservers.ExtremeRoot
import Mathlib.Topology.Order.Compact

/-!
# Two maximizations on the input slice

We maximize the output leading coefficient and then the sum of squares of
the real input coefficients, as in the proof of `t:main` in §3 of
the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The sum of squares used to select the extremal input in `t:main`. -/
@[expose] def coefficientSquares (n : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k : Fin (n + 1), (p.coeff k) ^ 2

theorem continuous_tupleInput_coefficientSquares (n : ℕ) :
    Continuous (fun u : Fin n → ℝ => coefficientSquares n (tupleInput u)) := by
  unfold coefficientSquares
  apply continuous_finsetSum
  intro k _
  exact (continuous_tupleInput_coeff n k).pow 2

/-- The compact slice over a surviving output zero has an input maximizing
the leading coefficient and, among those maximizers, the sum of squared
real coefficients (`t:main`). -/
theorem NormalizedColumns.exists_extreme_input {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (z : ℂ) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0)
    (hz : (complexify (S (tupleInput u))).IsRoot z) :
    ∃ v : Fin n → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧
      (complexify (S (tupleInput v))).IsRoot z ∧ 0 < (S (tupleInput v)).coeff d ∧
      (∀ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) →
        (complexify (S (tupleInput w))).IsRoot z →
        (S (tupleInput w)).coeff d ≤ (S (tupleInput v)).coeff d) ∧
      ∀ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) →
        (complexify (S (tupleInput w))).IsRoot z →
        (S (tupleInput w)).coeff d = (S (tupleInput v)).coeff d →
        coefficientSquares n (tupleInput w) ≤ coefficientSquares n (tupleInput v) := by
  let K := {v : Fin n → ℝ | ∀ i, v i ∈ Icc (0 : ℝ) 1}
  let F : Set (Fin n → ℝ) := {v | v ∈ K ∧ (complexify (S (tupleInput v))).IsRoot z}
  have heval : Continuous (fun v : Fin n → ℝ => (complexify (S (tupleInput v))).eval z) :=
    (continuous_map_tupleInput_eval hS).comp (continuous_id.prodMk continuous_const)
  have hF : IsCompact F := (isCompact_rootCube n).inter_right
    (isClosed_eq heval continuous_const)
  have hLcont := continuous_map_tupleInput_coeff n d S
  obtain ⟨v, hv, hmaxL⟩ := hF.exists_isMaxOn ⟨u, hu, hz⟩ hLcont.continuousOn
  let F' : Set (Fin n → ℝ) := {w | w ∈ F ∧
    (S (tupleInput w)).coeff d = (S (tupleInput v)).coeff d}
  have hF' : IsCompact F' := hF.inter_right (isClosed_eq hLcont continuous_const)
  obtain ⟨w, hw, hmaxSquares⟩ := hF'.exists_isMaxOn ⟨v, hv, rfl⟩
    (continuous_tupleInput_coefficientSquares n).continuousOn
  refine ⟨w, hw.1.1, hw.1.2, ?_, ?_, ?_⟩
  · have hpos := (hS.outputWeight_data u hu hne).1
    exact hpos.trans_le ((hmaxL ⟨hu, hz⟩).trans_eq hw.2.symm)
  · intro a ha haz
    exact (hmaxL ⟨ha, haz⟩).trans_eq hw.2.symm
  · intro a ha haz hmass
    apply hmaxSquares
    exact ⟨⟨ha, haz⟩, hmass.trans hw.2⟩

/-- Two opposite nonzero coefficient perturbations cannot both fail to
increase the coefficient-square objective (`t:main`). -/
theorem eq_zero_of_opposite_squares_le (n : ℕ) (p h : ℝ[X]) (hh : h.natDegree ≤ n)
    (ε : ℝ) (hε : 0 < ε)
    (hplus : coefficientSquares n (p + ε • h) ≤ coefficientSquares n p)
    (hminus : coefficientSquares n (p - ε • h) ≤ coefficientSquares n p) : h = 0 := by
  by_contra hh0
  have hpos : 0 < ∑ k : Fin (n + 1), (h.coeff k) ^ 2 := by
    apply Finset.sum_pos'
    · intro k _
      exact sq_nonneg _
    · exact ⟨⟨h.natDegree, by lia⟩, mem_univ _, sq_pos_of_ne_zero
        (leadingCoeff_ne_zero.mpr hh0)⟩
  have hid : coefficientSquares n (p + ε • h) + coefficientSquares n (p - ε • h) =
      2 * coefficientSquares n p + 2 * ε ^ 2 * ∑ k : Fin (n + 1), (h.coeff k) ^ 2 := by
    unfold coefficientSquares
    simp only [coeff_add, coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [← sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  nlinarith

end

end

end RealRooted.IntervalPreservers
