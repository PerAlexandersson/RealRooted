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
    Continuous (fun u : Fin n → ℝ => (U (tupleInput u)).coeff k) :=
  continuous_linearMap_tupleInput n ((lcoeff ℂ k).restrictScalars ℝ ∘ₗ U)

/-- Output evaluation at a fixed point is continuous on the root cube
(`lem:moveZero`). -/
theorem continuous_complex_map_tupleInput_eval (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X]) (z : ℂ) :
    Continuous (fun u : Fin n → ℝ => (U (tupleInput u)).eval z) :=
  continuous_linearMap_tupleInput n ((leval z).restrictScalars ℝ ∘ₗ U)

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
  obtain ⟨w, hw, hmaxL, hmaxQ⟩ := exists_max_then_coefficientSquares_max hF ⟨u, huF⟩ hL
  refine ⟨tupleInput w, tupleInput_monic w, tupleInput_natDegree w,
    input_rooted _ (List.ofFn w) (by simpa using hw.1), hw.2,
    hpos.trans_le (hu ▸ hmaxL u huF), And.intro
      (fun a ha had har haz => ?_) fun a ha had har haz heq => ?_⟩ <;>
    obtain ⟨t, rfl, htI⟩ := exists_tupleInput n a har ha had
  exacts [hmaxL t ⟨htI, haz⟩, hmaxQ t ⟨htI, haz⟩ heq]

end

end

end RealRooted.IntervalPreservers
