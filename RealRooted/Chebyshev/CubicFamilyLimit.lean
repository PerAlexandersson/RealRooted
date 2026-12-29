module

public import RealRooted.Chebyshev.CubicFamily
public import RealRooted.CombinatorialExamples.Narayana
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# The A339000 parameter family: numerator, scaling limit and parameter region

Complements to `RealRooted.Chebyshev.CubicFamily` (issue #2297).

* `sqrtRow_add_two_eq_narayanaQuot`, `coeff_sqrt_radicand_add_two`: the Narayana description
  `[t^{m+2}] sqrt (1 - 2(1+x)t + (1-x)²t²) = -2x narayanaQuot (m+1)` of the numerator of the
  generating function (1), and the resulting form `polynomial_add_two_narayana` of the
  recurrence.
* `tendsto_coeff_polynomial_comp`: the scaling limit `P_n^{(c)}(y/c) → R_n(y)` as `c → ∞`,
  coefficientwise, where `R_n = ChebyshevTransform.row n` is the A085478 row with
  `R_0 = 1`, `R_1 = 1 + y` and `R_{n+2} = (2+y)R_{n+1} - R_n`.
  `tendsto_mul_rootGrid`: the root brackets times `c` tend to `-4 sin²(jπ/(2n+1))`.
* `region_of_variation_le`, `region_iff_variation_le`: the domination inequality (10)
  is equivalent to the parameter region (3) for every `c > 0`.

See https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

public section

open Polynomial Filter Topology

namespace RealRooted.CubicFamily

/-! ### The Narayana description of the numerator -/

private theorem sqrtRow_two : A339000.sqrtRow 2 = -(2 * X) := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, A339000.sqrtRow, A339000.sqrtRow, A339000.sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_zero]
  norm_num
  ring

/-- The coefficients of `t^{m+2}` in the square-root numerator of (1) are
`-2x narayanaQuot (m+1)`. -/
theorem sqrtRow_add_two_eq_narayanaQuot (m : ℕ) :
    A339000.sqrtRow (m + 2) = -(2 * X) * narayanaQuot (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [sqrtRow_two, narayanaQuot_one, mul_one]
  | one =>
    rw [show (1 : ℕ) + 2 = 1 + 2 from rfl, A339000.sqrtRow, sqrtRow_two, A339000.sqrtRow,
      narayanaQuot_two]
    apply Polynomial.funext
    intro s
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
      eval_ofNat, Nat.cast_one]
    norm_num
    ring
  | more m ih ih1 =>
    rw [show m + 2 + 2 = (m + 2) + 2 from rfl, A339000.sqrtRow, ih1, ih,
      show m + 2 + 1 = (m + 1) + 2 from rfl, narayanaQuot_succ_succ (m + 1)]
    apply Polynomial.funext
    intro s
    simp only [narayanaCoeffA, narayanaCoeffB, eval_add, eval_sub, eval_mul, eval_C, eval_X,
      eval_pow, eval_one, eval_neg, eval_ofNat]
    push_cast
    field_simp
    ring

/-- The Narayana description of the numerator of the generating function (1):
`[t^{m+2}] sqrt (1 - 2(1+x)t + (1-x)²t²) = -2x narayanaQuot (m+1)`. -/
theorem coeff_sqrt_radicand_add_two (m : ℕ) :
    PowerSeries.coeff (m + 2) (PowerSeries.sqrt radicand) =
      -(2 * X) * narayanaQuot (m + 1) := by
  rw [← mk_sqrtRow_eq_sqrt, PowerSeries.coeff_mk, sqrtRow_add_two_eq_narayanaQuot]

/-- The recurrence of the family with the Narayana forcing term. -/
theorem polynomial_add_two_narayana (c : ℝ) (n : ℕ) :
    polynomial c (n + 2) = (2 + C (c + 2) * X) * polynomial c (n + 1) -
      (1 - X) ^ 2 * polynomial c n - 2 * X * narayanaQuot (n + 1) := by
  rw [polynomial_add_two, sqrtRow_add_two_eq_narayanaQuot]
  ring

/-! ### The scaling limit `c → ∞` -/

/-- The rows `P_n^{(1/s)}(s y)` as polynomials in `y` whose coefficients are
polynomials in `s`. -/
private noncomputable def scaledRow : ℕ → ℝ[X][X]
  | 0 => 1
  | 1 => 1 + C (1 + X) * X
  | n + 2 => (2 + C (1 + 2 * X) * X) * scaledRow (n + 1) -
      (1 - C X * X) ^ 2 * scaledRow n + ((A339000.sqrtRow (n + 2)).map C).comp (C X * X)

private theorem map_map_C_evalRingHom (p : ℝ[X]) (s : ℝ) :
    (p.map C).map (evalRingHom s) = p := by
  rw [Polynomial.map_map]
  convert Polynomial.map_id
  ext a
  simp

/-- Specializing the coefficient variable of `scaledRow` at `s ≠ 0` gives the substituted
row `P_n^{(1/s)}(s y)`. -/
private theorem polynomial_comp_eq_map {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    (polynomial s⁻¹ n).comp (C s * X) = (scaledRow n).map (evalRingHom s) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial, scaledRow]
  | one =>
    simp only [polynomial, scaledRow, add_comp, one_comp, mul_comp, C_comp, X_comp,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, coe_evalRingHom, eval_add, eval_one, eval_X]
    rw [← mul_assoc, ← C_mul]
    congr 3
    field_simp
  | more n ih ih1 =>
    rw [polynomial_add_two, scaledRow]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, one_comp, C_comp, X_comp, ofNat_comp,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_comp, map_map_C_evalRingHom, coe_evalRingHom, eval_add, eval_mul,
      eval_one, eval_X, eval_ofNat, Nat.cast_ofNat, ih, ih1]
    have hC : C (s⁻¹ + 2) * (C s * X) = C (1 + 2 * s) * X := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      field_simp
    rw [hC]

private theorem sqrtRow_add_two_comp_zero (n : ℕ) :
    (A339000.sqrtRow (n + 2)).comp 0 = 0 := by
  rw [sqrtRow_add_two_eq_narayanaQuot, mul_comp]
  simp

/-- Specializing the coefficient variable of `scaledRow` at `s = 0` gives the A085478 row. -/
private theorem map_evalRingHom_zero (n : ℕ) :
    (scaledRow n).map (evalRingHom 0) = ChebyshevTransform.row n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledRow, ChebyshevTransform.row, shiftedChebyshevFamily]
  | one =>
    simp only [scaledRow, ChebyshevTransform.row, shiftedChebyshevFamily, constantLagFamily_one,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, coe_evalRingHom, eval_add, eval_one, eval_X]
    norm_num
    ring
  | more n ih ih1 =>
    rw [scaledRow, ChebyshevTransform.row_add_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_comp, map_map_C_evalRingHom, coe_evalRingHom, eval_add, eval_mul,
      eval_one, eval_X, eval_ofNat, ih, ih1, sqrtRow_add_two_comp_zero,
      mul_zero, add_zero, C_1, C_0, one_mul, zero_mul, sub_zero, one_pow]
    ring

/-- The scaling limit of issue #2297: for fixed `n`, the coefficients of `P_n^{(c)}(y/c)`
tend, as `c → ∞`, to those of the A085478 row `R_n = ChebyshevTransform.row n`,
`R_0 = 1`, `R_1 = 1 + y`, `R_{n+2} = (2+y)R_{n+1} - R_n`. -/
theorem tendsto_coeff_polynomial_comp (n k : ℕ) :
    Tendsto (fun c : ℝ => ((polynomial c n).comp (C c⁻¹ * X)).coeff k) atTop
      (𝓝 ((ChebyshevTransform.row n).coeff k)) := by
  have hlim : Tendsto (fun c : ℝ => ((scaledRow n).coeff k).eval c⁻¹) atTop
      (𝓝 (((scaledRow n).coeff k).eval 0)) :=
    (((scaledRow n).coeff k).continuous.tendsto 0).comp tendsto_inv_atTop_zero
  rw [← map_evalRingHom_zero, coeff_map, coe_evalRingHom]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have h := polynomial_comp_eq_map (inv_ne_zero hc.ne') n
  rw [inv_inv] at h
  rw [h, coeff_map, coe_evalRingHom]

/-- The scaled root brackets: `c x_{n,j} → -4 sin²(jπ/(2n+1))` as `c → ∞`. -/
theorem tendsto_mul_rootGrid (n j : ℕ) :
    Tendsto (fun c : ℝ => c * rootGrid c n j) atTop (𝓝 (ChebyshevTransform.grid n j)) := by
  set g := ChebyshevTransform.grid n j
  set d := 4 + g
  have hd : 0 ≤ d := by
    have := Real.sin_sq_le_one (ChebyshevTransform.gridAngle n j)
    simp only [d, g, ChebyshevTransform.grid]
    linarith
  have hlim : Tendsto (fun c : ℝ => g / (1 + d * c⁻¹)) atTop (𝓝 (g / (1 + d * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul d))
      (by simp)
  rw [mul_zero, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have hr : rootGrid c n j = g / (c + d) := by
    simp only [rootGrid, point, g, d, ChebyshevTransform.grid]
    ring
  have hcd : 0 < c + d := by linarith
  rw [hr]
  field_simp

/-! ### The parameter region -/

/-- The converse (10) ⇒ (3): the domination inequality `4(c+4)V(c) ≤ π²√c` implies the
parameter region `8 ≤ (π² - 2)c + 4√c`. -/
theorem region_of_variation_le {c : ℝ} (hc : 0 < c)
    (hdom : 4 * (c + 4) * variation c ≤ Real.pi ^ 2 * Real.sqrt c) :
    8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c := by
  rcases le_or_gt 1 c with h1 | h1
  · exact region_of_one_le h1
  have hr0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hr2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have he : 4 * (c + 4) * variation c = 2 * (c + 4) / Real.sqrt c - 4 := by
    have h4 : c ≤ 4 := by linarith
    simp only [variation, h4, ↓reduceIte]
    field_simp
    ring
  rw [he, sub_le_iff_le_add, div_le_iff₀ hr0] at hdom
  nlinarith

/-- For `c > 0`, the parameter region (3) is equivalent to the domination
inequality (10). -/
theorem region_iff_variation_le {c : ℝ} (hc : 0 < c) :
    8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c ↔
      4 * (c + 4) * variation c ≤ Real.pi ^ 2 * Real.sqrt c :=
  ⟨variation_le_of_region hc, region_of_variation_le hc⟩

end RealRooted.CubicFamily
