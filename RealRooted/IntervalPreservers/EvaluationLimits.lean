module

public import RealRooted.IntervalPreservers.OutputDegree

/-!
# Evaluation limits for bounded-degree families

We use finite coefficient formulas in the compact extremal argument for
`t:main` of the interval-preserver manuscript.
-/

open Polynomial Set Finset Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Real scalar multiplication preserves an actual complex zero (`t:main`). -/
theorem complexify_isRoot_smul (p : ℝ[X]) (a : ℝ) (z : ℂ)
    (hz : (complexify p).IsRoot z) : (complexify (a • p)).IsRoot z := by
  change (p.map Complex.ofRealHom).eval z = 0 at hz
  change ((a • p).map Complex.ofRealHom).eval z = 0
  simp only [smul_eq_C_mul, Polynomial.map_mul, map_C, eval_mul, eval_C]
  rw [hz, mul_zero]

private theorem eval_complexify_eq_sum (p : ℝ[X]) (D : ℕ) (hp : p.natDegree ≤ D) (z : ℂ) :
    (complexify p).eval z = ∑ k ∈ range (D + 1), (p.coeff k : ℂ) * z ^ k := by
  change (p.map Complex.ofRealHom).eval z = _
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  simp [Polynomial.map_sum, eval_finsetSum]

/-- Coefficient limits and bounded degree allow the evaluation point to vary
(`t:main`, attainment of an extreme output zero). -/
theorem tendsto_eval_complexify {α : Type*} {l : Filter α} (P : α → ℝ[X]) (p : ℝ[X])
    (D : ℕ) (hP : ∀ a, (P a).natDegree ≤ D) (hp : p.natDegree ≤ D)
    (hc : ∀ k, Tendsto (fun a => (P a).coeff k) l (𝓝 (p.coeff k)))
    (Z : α → ℂ) (z : ℂ) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun a => (complexify (P a)).eval (Z a)) l (𝓝 ((complexify p).eval z)) := by
  simp_rw [eval_complexify_eq_sum _ D (hP _), eval_complexify_eq_sum p D hp]
  exact tendsto_finsetSum (range (D + 1)) fun k _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hc k)).mul (hz.pow k)

/-- Output evaluation is jointly continuous in the input roots and the complex
evaluation point (`t:main`). -/
theorem continuous_map_tupleInput_eval {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) :
    Continuous (fun v : (Fin n → ℝ) × ℂ => (complexify (S (tupleInput v.1))).eval v.2) := by
  have heq (v : (Fin n → ℝ) × ℂ) :=
    eval_complexify_eq_sum (S (tupleInput v.1)) d (hS.tuple_output_degree_le _) v.2
  simp_rw [heq]
  apply continuous_finsetSum
  intro k _
  exact (Complex.continuous_ofReal.comp
    ((continuous_map_tupleInput_coeff n k S).comp continuous_fst)).mul (continuous_snd.pow k)

end

end

end RealRooted.IntervalPreservers
