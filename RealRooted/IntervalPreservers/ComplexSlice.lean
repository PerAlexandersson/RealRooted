module

public import RealRooted.IntervalPreservers.OptimalDirections
import Mathlib.Topology.Order.Compact

/-!
# A compact slice for genuinely complex outputs

For `lem:moveZero` we maximize a real linear functional of one output
coefficient, then the squared real input coefficients. No condition on
the output roots, rank, or leading coefficient is imposed.
-/

open Polynomial RealRooted Set Filter Finset
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- A real objective extracted from a complex output coefficient
(`lem:moveZero`). -/
@[expose] def outputWitnessFunctional (U : ℝ[X] →ₗ[ℝ] ℂ[X]) (k : ℕ) (c : ℂ) :
    ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (star c * (U p).coeff k).re
  map_add' p q := by simp [mul_add]
  map_smul' t p := by simp; ring

/-- Every output coefficient is continuous in the real root tuple
(`lem:moveZero`). -/
theorem continuous_complex_map_tupleInput_coeff (n k : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X]) :
    Continuous (fun u : Fin n → ℝ => (U (tupleInput u)).coeff k) := by
  have heq (u : Fin n → ℝ) : U (tupleInput u) =
      ∑ j ∈ range (n + 1), (tupleInput u).coeff j • U (X ^ j) := by
    conv_lhs => rw [(tupleInput u).as_sum_range_C_mul_X_pow'
      (by simp : (tupleInput u).natDegree < n + 1)]
    simp only [← smul_eq_C_mul, map_sum, map_smul]
  simp_rw [heq, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply]
  apply continuous_finsetSum
  intro j _
  exact (continuous_tupleInput_coeff n j).smul continuous_const

/-- Output evaluation at a fixed point is continuous on the root cube
(`lem:moveZero`). -/
theorem continuous_complex_map_tupleInput_eval (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X]) (z : ℂ) :
    Continuous (fun u : Fin n → ℝ => (U (tupleInput u)).eval z) := by
  have heq (u : Fin n → ℝ) : U (tupleInput u) =
      ∑ j ∈ range (n + 1), (tupleInput u).coeff j • U (X ^ j) := by
    conv_lhs => rw [(tupleInput u).as_sum_range_C_mul_X_pow'
      (by simp : (tupleInput u).natDegree < n + 1)]
    simp only [← smul_eq_C_mul, map_sum, map_smul]
  simp_rw [heq, eval_finsetSum, eval_smul]
  apply continuous_finsetSum
  intro j _
  exact (continuous_tupleInput_coeff n j).smul continuous_const

/-- The two maxima on a complex output-zero slice (`lem:moveZero`). -/
@[expose] def ComplexOptimalInput (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X])
    (L : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (z : ℂ) : Prop :=
  (∀ a : ℝ[X], a.Monic → a.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) a →
    (U a).IsRoot z → L a ≤ L p) ∧
  ∀ a : ℝ[X], a.Monic → a.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) a →
    (U a).IsRoot z → L a = L p → coefficientSquares n a ≤ coefficientSquares n p

/-- A positive output witness survives both compact maximizations
(`lem:moveZero`). -/
theorem exists_complex_optimal_input (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X])
    (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : Continuous (fun u : Fin n → ℝ => L (tupleInput u)))
    (p : ℝ[X]) (hpm : p.Monic) (hpd : p.natDegree = n)
    (hpr : IsRealRootedIn (Icc (0 : ℝ) 1) p) (z : ℂ)
    (hz : (U p).IsRoot z) (hpos : 0 < L p) :
    ∃ a : ℝ[X], a.Monic ∧ a.natDegree = n ∧ IsRealRootedIn (Icc (0 : ℝ) 1) a ∧
      (U a).IsRoot z ∧ 0 < L a ∧ ComplexOptimalInput n U L a z := by
  obtain ⟨u, hu, huI⟩ := exists_tupleInput n p hpr hpm hpd
  let F : Set (Fin n → ℝ) :=
    {v | (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ (U (tupleInput v)).IsRoot z}
  have hF : IsCompact F := (isCompact_rootCube n).inter_right
    (isClosed_eq (continuous_complex_map_tupleInput_eval n U z) continuous_const)
  have huF : u ∈ F := ⟨huI, hu.symm ▸ hz⟩
  obtain ⟨v, hv, hmaxL⟩ := hF.exists_isMaxOn ⟨u, huF⟩ hL.continuousOn
  let G : Set (Fin n → ℝ) := {w | w ∈ F ∧ L (tupleInput w) = L (tupleInput v)}
  have hG : IsCompact G := hF.inter_right (isClosed_eq hL continuous_const)
  obtain ⟨w, hw, hmaxQ⟩ := hG.exists_isMaxOn ⟨v, hv, rfl⟩
    (continuous_tupleInput_coefficientSquares n).continuousOn
  refine ⟨tupleInput w, tupleInput_monic w, tupleInput_natDegree w,
    input_rooted _ (List.ofFn w) (by simpa using hw.1.1), hw.1.2, ?_, ?_⟩
  · have h : L (tupleInput u) ≤ L (tupleInput v) := hmaxL huF
    rw [hu] at h
    exact hpos.trans_le (h.trans_eq hw.2.symm)
  · constructor
    · intro a ha had har haz
      obtain ⟨t, ht, htI⟩ := exists_tupleInput n a har ha had
      exact ht ▸ (hmaxL ⟨htI, ht.symm ▸ haz⟩).trans_eq hw.2.symm
    · intro a ha had har haz heq
      obtain ⟨t, ht, htI⟩ := exists_tupleInput n a har ha had
      have hb : coefficientSquares n (tupleInput t) ≤ coefficientSquares n (tupleInput w) :=
        hmaxQ ⟨⟨htI, ht.symm ▸ haz⟩, (congrArg L ht).trans (heq.trans hw.2)⟩
      simpa only [ht] using hb

end

end

end RealRooted.IntervalPreservers
