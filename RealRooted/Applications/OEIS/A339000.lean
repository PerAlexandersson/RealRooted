module

public import RealRooted.Applications.OEIS.A339000Measure
public import RealRooted.Chebyshev.CubicIntegral
public import RealRooted.Chebyshev.CubicMeasure
public import RealRooted.Chebyshev.CubicTransform
import RealRooted.RootCounting.CubicSignGrid
import Mathlib.Tactic

/-!
# Simple real roots of A339000

The endpoint atom and uniform-density certificate are checked in `A339000Measure`.
Here we transport its signs through the fractional change of variables, preserving
the exact native square-root and denominator recurrences. The theorem
`splits_of_recurrence` applies directly to the existing downstream identities
`A339000_sqrt_rec` and `A339000_three_term`.

Source: unpublished manuscript, short proof of A339000, Theorem 1 and reduction;
https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory Set

namespace RealRooted.A339000

/-- The transported Chebyshev grid for the native rows. -/
noncomputable def rootGrid (n j : ℕ) : ℝ := point (ChebyshevTransform.gridAngle n j)

/-- The fractional substitution has a positive denominator-clearing factor. -/
theorem one_sub_point_pos (w : ℝ) : 0 < 1 - point w := by
  have hd : 0 < 5 - 4 * Real.sin w ^ 2 := by nlinarith [Real.sin_sq_le_one w]
  have he : 1 - point w = 5 / (5 - 4 * Real.sin w ^ 2) := by
    rw [point]
    field_simp
    ring
  rw [he]
  positivity

/-- The normalized native rows are exactly the Chebyshev moment transform. -/
theorem polynomial_eval_point (n : ℕ) {w : ℝ} (hw : Real.cos w ≠ 0) :
    (polynomial n).eval (point w) / (1 - point w) ^ n =
      (ChebyshevTransform.momentRow momentMeasure n).eval (-4 * Real.sin w ^ 2) := by
  rw [ChebyshevTransform.momentRow_eval momentMeasure_ae_mem,
    integral_momentMeasure (by fun_prop), integral_representation n hw]
  simp only [one_pow, one_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro b _
  ring

/-- Fractional transport preserves the order of the decreasing grid. -/
theorem rootGrid_strictAnti (n : ℕ) :
    StrictAnti (fun j : Fin (n + 1) => rootGrid n j) := by
  intro i j hij
  have hg := ChebyshevTransform.grid_strictAnti n hij
  have hd (k : ℕ) : 0 < 5 + ChebyshevTransform.grid n k := by
    unfold ChebyshevTransform.grid
    nlinarith [Real.sin_sq_le_one (ChebyshevTransform.gridAngle n k)]
  have he (k : ℕ) : rootGrid n k =
      ChebyshevTransform.grid n k / (5 + ChebyshevTransform.grid n k) := by
    dsimp [rootGrid, point, ChebyshevTransform.grid]
    ring
  change rootGrid n j < rootGrid n i
  change ChebyshevTransform.grid n j < ChebyshevTransform.grid n i at hg
  rw [he, he]
  rw [div_lt_div_iff₀ (hd _) (hd _)]
  nlinarith

/-- All transported grid points lie in `(-4,0]`. -/
theorem rootGrid_mem (n j : ℕ) (hj : j ≤ n) : rootGrid n j ∈ Ioc (-4 : ℝ) 0 := by
  have hg := ChebyshevTransform.grid_mem n j hj
  have he : rootGrid n j =
      ChebyshevTransform.grid n j / (5 + ChebyshevTransform.grid n j) := by
    dsimp [rootGrid, point, ChebyshevTransform.grid]
    ring
  have hd : 0 < 5 + ChebyshevTransform.grid n j := by linarith [hg.1]
  rw [he]
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith [hg.1]), div_nonpos_of_nonpos_of_nonneg hg.2 hd.le⟩

/-- Signs of the native rows at the transported grid. -/
theorem polynomial_rootGrid_sign (n j : ℕ) (hj : j ≤ n) :
    0 < (-1 : ℝ) ^ j * (polynomial n).eval (rootGrid n j) := by
  have hw := ChebyshevTransform.gridAngle_mem n j hj
  have hc : 0 < Real.cos (ChebyshevTransform.gridAngle n j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw.1], hw.2⟩
  have he := polynomial_eval_point n hc.ne'
  have hs := ChebyshevTransform.momentRow_grid_sign momentMeasure_ae_mem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lowerMeasure_le_momentMeasure strict_domination n j hj
  change 0 < (-1 : ℝ) ^ j * (ChebyshevTransform.momentRow momentMeasure n).eval
    (-4 * Real.sin (ChebyshevTransform.gridAngle n j) ^ 2) at hs
  rw [← he] at hs
  have hd := pow_pos (one_sub_point_pos (ChebyshevTransform.gridAngle n j)) n
  have hprod := mul_pos hs hd
  convert hprod using 1
  dsimp [rootGrid]
  field_simp

/-- Every A339000 row has full degree and only simple real roots, all in `(-4,0)`. -/
theorem polynomial_roots (n : ℕ) :
    (polynomial n).natDegree = n ∧ (polynomial n).Splits ∧
      (polynomial n).roots.Nodup ∧
      (∀ z ∈ (polynomial n).roots, z ∈ Ioo (-4 : ℝ) 0) ∧
      ∀ j : Fin n, ∃! z, z ∈ Ioo (rootGrid n (j + 1)) (rootGrid n j) ∧
        (polynomial n).IsRoot z := by
  have h := Polynomial.splits_nodup_unique_roots_of_strictAnti_alternating
    (polynomial_natDegree_le n) (fun i : Fin (n + 1) => rootGrid n i)
    (rootGrid_strictAnti n) (fun i => polynomial_rootGrid_sign n i (by lia))
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro z hz
  have hz' := h.2.2.2.1 z hz
  change rootGrid n n < z ∧ z < rootGrid n 0 at hz'
  have hleft := rootGrid_mem n n le_rfl
  have hzero : rootGrid n 0 = 0 := by simp [rootGrid, point, ChebyshevTransform.gridAngle]
  rw [hzero] at hz'
  exact ⟨hleft.1.trans hz'.1, hz'.2⟩

/-- Splitting of the canonical A339000 row. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits := (polynomial_roots n).2.1

/-- A339000 splitting from its native algebraic recurrence identities. The
hypotheses are exactly the two seeds and recurrences already proved downstream. -/
theorem splits_of_recurrence {P Q : ℕ → ℝ[X]}
    (hP0 : P 0 = 1) (hP1 : P 1 = 1 + 2 * X)
    (hQ0 : Q 0 = 1) (hQ1 : Q 1 = -(1 + X))
    (hQ : ∀ m : ℕ, C ((m : ℝ) + 2) * Q (m + 2) =
      (1 + X) * C (2 * (m : ℝ) + 1) * Q (m + 1) -
        (1 - X) ^ 2 * C ((m : ℝ) - 1) * Q m)
    (hP : ∀ m : ℕ, P (m + 2) =
      (2 + 3 * X) * P (m + 1) - (1 - X) ^ 2 * P m + Q (m + 2))
    (n : ℕ) : (P n).Splits := by
  rw [eq_polynomial_of_recurrence hP0 hP1 hQ0 hQ1 hQ hP n]
  exact polynomial_splits n

end RealRooted.A339000
