module

public import RealRooted.DerivativeProduct.ProductPower
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Evaluation of product-power maps at zeros of the weight

At a zero `e` of the weight, a derivative product is ordinary multiplication. Consequently
`S_g(p)(e) = p(g(e))`. These are the endpoint identities used for the exterior-root counts
in [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial

namespace RealRooted

variable {w : ℝ[X]} {c : ℕ → ℝ} {g : ℝ[X]} {e : ℝ}

/-- At a zero of the weight, only the zeroth summand of a derivative product survives. -/
theorem eval_derivProduct_of_eval_eq_zero (he : w.eval e = 0) (f h : ℝ[X]) :
    (derivProduct w c f h).eval e = c 0 * f.eval e * h.eval e := by
  rw [derivProduct, eval_finsetSum, Finset.sum_range_succ']
  simp only [eval_mul, eval_C, eval_pow, he, pow_succ, zero_mul, mul_zero,
    Finset.sum_const_zero, Function.iterate_zero, id, pow_zero, mul_one, zero_add]

/-- Evaluation of a product power at a zero of the weight is an ordinary scalar power. -/
theorem eval_derivProductPow_of_eval_eq_zero (hc0 : c 0 = 1) (he : w.eval e = 0)
    (n : ℕ) : (derivProductPow w c g n).eval e = g.eval e ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivProductPow_succ, eval_derivProduct_of_eval_eq_zero he, hc0, one_mul, ih,
      pow_succ']

/-- The product-power map evaluates by composition at every zero of the weight. -/
theorem eval_derivProductPowMap_of_eval_eq_zero (hc0 : c 0 = 1) (he : w.eval e = 0)
    (p : ℝ[X]) : (derivProductPowMap w c g p).eval e = p.eval (g.eval e) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, linearMap_C_mul, eval_mul, eval_C,
      derivProductPowMap_X_pow, eval_derivProductPow_of_eval_eq_zero hc0 he,
      eval_mul, eval_C, eval_pow, eval_X]

end RealRooted

namespace RealRooted

/-- A nonpositive value with positive values immediately to its right must vanish. -/
private theorem eval_eq_zero_of_nonpos_of_pos_right {w : ℝ[X]} {e : ℝ}
    (he : w.eval e ≤ 0) (hpos : ∀ x, e < x → 0 < w.eval x) : w.eval e = 0 := by
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ e + 1 / ((k : ℝ) + 1))
      Filter.atTop (nhds e) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := e)).add hε
  apply le_antisymm he
  apply ge_of_tendsto (w.continuous.continuousAt.tendsto.comp hlim)
  apply Filter.Eventually.of_forall
  intro k
  change 0 ≤ w.eval (e + 1 / ((k : ℝ) + 1))
  exact (hpos _ (lt_add_of_pos_right e (by positivity))).le

/-- A nonpositive value with positive values immediately to its left must vanish. -/
private theorem eval_eq_zero_of_nonpos_of_pos_left {w : ℝ[X]} {e : ℝ}
    (he : w.eval e ≤ 0) (hpos : ∀ x, x < e → 0 < w.eval x) : w.eval e = 0 := by
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ e - 1 / ((k : ℝ) + 1))
      Filter.atTop (nhds e) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := e)).sub hε
  apply le_antisymm he
  apply ge_of_tendsto (w.continuous.continuousAt.tendsto.comp hlim)
  apply Filter.Eventually.of_forall
  intro k
  change 0 ≤ w.eval (e - 1 / ((k : ℝ) + 1))
  exact (hpos _ (sub_lt_self e (by positivity))).le

/-- The endpoints of a nonempty compact sublevel interval of a real polynomial are zeros.
Thus no additional endpoint-root hypothesis is needed in applications of the count formulas. -/
theorem eval_endpoints_eq_zero_of_nonpos_set_Icc {w : ℝ[X]} {u v : ℝ} (huv : u ≤ v)
    (hW : {x : ℝ | w.eval x ≤ 0} = Set.Icc u v) : w.eval u = 0 ∧ w.eval v = 0 := by
  have hleft : w.eval u ≤ 0 := by
    change u ∈ {x : ℝ | w.eval x ≤ 0}
    rw [hW]
    exact ⟨le_rfl, huv⟩
  have hright : w.eval v ≤ 0 := by
    change v ∈ {x : ℝ | w.eval x ≤ 0}
    rw [hW]
    exact ⟨huv, le_rfl⟩
  constructor
  · apply eval_eq_zero_of_nonpos_of_pos_left hleft
    intro x hxu
    exact lt_of_not_ge fun hx ↦ (not_le.mpr hxu)
      (show x ∈ Set.Icc u v by rw [← hW]; exact hx).1
  · apply eval_eq_zero_of_nonpos_of_pos_right hright
    intro x hvx
    exact lt_of_not_ge fun hx ↦ (not_le.mpr hvx)
      (show x ∈ Set.Icc u v by rw [← hW]; exact hx).2

/-- The finite endpoint of a right-bounded polynomial sublevel ray is a zero. -/
theorem eval_eq_zero_of_nonpos_set_Iic {w : ℝ[X]} {v : ℝ}
    (hW : {x : ℝ | w.eval x ≤ 0} = Set.Iic v) : w.eval v = 0 := by
  apply eval_eq_zero_of_nonpos_of_pos_right (show w.eval v ≤ 0 by
    change v ∈ {x : ℝ | w.eval x ≤ 0}; rw [hW]; exact le_rfl)
  intro x hvx
  exact lt_of_not_ge fun hx ↦ (not_le.mpr hvx)
    (show x ∈ Set.Iic v by rw [← hW]; exact hx)

/-- The finite endpoint of a left-bounded polynomial sublevel ray is a zero. -/
theorem eval_eq_zero_of_nonpos_set_Ici {w : ℝ[X]} {u : ℝ}
    (hW : {x : ℝ | w.eval x ≤ 0} = Set.Ici u) : w.eval u = 0 := by
  apply eval_eq_zero_of_nonpos_of_pos_left (show w.eval u ≤ 0 by
    change u ∈ {x : ℝ | w.eval x ≤ 0}; rw [hW]; exact le_rfl)
  intro x hxu
  exact lt_of_not_ge fun hx ↦ (not_le.mpr hxu)
    (show x ∈ Set.Ici u by rw [← hW]; exact hx)

end RealRooted
