module

public import RealRooted.Chebyshev.CubicTransform
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.RootCounting.CubicSignGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# A measure criterion for simple roots of Chebyshev moment transforms

A probability measure on `[0,1]` dominating an atom at one and a uniform part
on `[0,b]` gives an alternating grid whenever `2a + h(b - 1/π) > 1`.

Source: unpublished manuscript, short proof of A339000, Theorem 1, with the
normalization and endpoint clarifications of its referee report.
See https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory Set

namespace RealRooted.ChebyshevTransform

/-- The angle of the `j`-th extremum for a row of index `n`. -/
noncomputable def gridAngle (n j : ℕ) : ℝ := j * Real.pi / (2 * n + 1)

/-- The decreasing Chebyshev grid, starting at zero. -/
noncomputable def grid (n j : ℕ) : ℝ := -4 * Real.sin (gridAngle n j) ^ 2

/-- Grid angles are nonnegative and strictly below `π/2`. -/
theorem gridAngle_mem (n j : ℕ) (hj : j ≤ n) :
    gridAngle n j ∈ Ico (0 : ℝ) (Real.pi / 2) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  refine ⟨by unfold gridAngle; positivity, ?_⟩
  rw [gridAngle, div_lt_div_iff₀ hN (by norm_num)]
  nlinarith [Real.pi_pos]

/-- The grid decreases strictly up to its last point. -/
theorem grid_strictAnti (n : ℕ) : StrictAnti (fun j : Fin (n + 1) => grid n j) := by
  intro i j hij
  have hi := gridAngle_mem n i (by lia)
  have hj := gridAngle_mem n j (by lia)
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hab : gridAngle n i < gridAngle n j := by
    unfold gridAngle
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' Real.pi_pos) (by positivity)
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ gridAngle n i by linarith [Real.pi_pos, hi.1]) hj.2.le hab
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hi.1 (by linarith [Real.pi_pos, hi.2])
  dsimp [grid]
  nlinarith

/-- The zeroth grid point is zero. -/
theorem grid_zero (n : ℕ) : grid n 0 = 0 := by simp [grid, gridAngle]

/-- All grid points belong to `(-4,0]`. -/
theorem grid_mem (n j : ℕ) (hj : j ≤ n) : grid n j ∈ Ioc (-4 : ℝ) 0 := by
  have hw := gridAngle_mem n j hj
  have hc : 0 < Real.cos (gridAngle n j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw.1, hw.2], hw.2⟩
  unfold grid
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq (gridAngle n j)]
  · nlinarith [sq_nonneg (Real.sin (gridAngle n j))]

/-- The endpoint normalization bounds every scaled integrand by one. -/
theorem abs_cos_mul_row_le (n : ℕ) {w s : ℝ} (hw0 : 0 ≤ w)
    (hw : w < Real.pi / 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    |Real.cos w * (row n).eval (-4 * (s * Real.sin w) ^ 2)| ≤ 1 := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hw0 (by linarith [Real.pi_pos])
  have harg0 : 0 ≤ s * Real.sin w := mul_nonneg hs.1 hsin
  have harg : s * Real.sin w ≤ Real.sin w := mul_le_of_le_one_left hsin hs.2
  have hu0 : 0 ≤ Real.arcsin (s * Real.sin w) := Real.arcsin_nonneg.mpr harg0
  have hu : Real.arcsin (s * Real.sin w) ≤ w := by
    calc Real.arcsin (s * Real.sin w) ≤ Real.arcsin (Real.sin w) :=
          Real.monotone_arcsin harg
      _ = w := Real.arcsin_sin (by linarith [Real.pi_pos]) hw.le
  have hc : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hw⟩
  have hcu := Real.cos_le_cos_of_nonneg_of_le_pi hu0
    (show w ≤ Real.pi by linarith [Real.pi_pos]) hu
  have hcu0 : 0 < Real.cos (Real.arcsin (s * Real.sin w)) := hc.trans_le hcu
  have he := row_eval n hcu0.ne'
  rw [Real.sin_arcsin (by linarith) (harg.trans (Real.sin_le_one w))] at he
  rw [he, ← mul_div_assoc, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hcu0,
    div_le_iff₀ hcu0, one_mul]
  exact (mul_le_of_le_one_right hc.le (Real.abs_cos_le_one _)).trans hcu

/-- The normalized uniform contribution is at most `1/π` at a nonzero grid angle. -/
theorem abs_cos_mul_integral_row_le (n j : ℕ) (hj0 : j ≠ 0) (hj : j ≤ n)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    |Real.cos (gridAngle n j) *
      ∫ s in (0 : ℝ)..b, (row n).eval (-4 * (s * Real.sin (gridAngle n j)) ^ 2)| ≤
        1 / Real.pi := by
  let w := gridAngle n j
  have hw := gridAngle_mem n j hj
  have hw0 : 0 < w := by dsimp [w, gridAngle]; positivity
  have hc : 0 < Real.cos w :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw.1, hw.2], hw.2⟩
  have hs : 0 < Real.sin w :=
    Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [Real.pi_pos, hw.2])
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have htan := Real.lt_tan hw0 hw.2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
  have hNw : (2 * (n : ℝ) + 1) * w = j * Real.pi := by
    dsimp [w, gridAngle]
    field_simp
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have hbound : Real.pi * Real.cos w ≤ (2 * n + 1) * Real.sin w := by
    have ht := mul_lt_mul_of_pos_left htan hN
    rw [← mul_assoc, hNw] at ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (mul_nonneg Real.pi_pos.le hc.le)]
  rw [integral_row n hw0 hw.2 hb0 hb, ← mul_div_assoc, abs_div, abs_mul,
    abs_of_pos hc, abs_of_pos (mul_pos hN hs)]
  apply (div_le_iff₀ (mul_pos hN hs)).mpr
  have hsine := mul_le_of_le_one_right hc.le (Real.abs_sin_le_one
    ((2 * n + 1) * Real.arcsin (b * Real.sin w)))
  have hquot : Real.cos w ≤ 1 / Real.pi * ((2 * n + 1) * Real.sin w) := by
    calc Real.cos w ≤ ((2 * n + 1) * Real.sin w) / Real.pi :=
          (le_div_iff₀ Real.pi_pos).mpr (by nlinarith)
      _ = 1 / Real.pi * ((2 * n + 1) * Real.sin w) := by ring
  exact hsine.trans hquot

/-- The prescribed atom and uniform component of a measure. -/
noncomputable def lowerMeasure (a h b : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac 1 + ENNReal.ofReal h • volume.restrict (Icc 0 b)

/-- A finite measure supported on `[0,1]` splits into its prescribed lower part
and a positive residual measure. -/
theorem integral_eq_add_residual {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) {a h b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb0 : 0 ≤ b)
    (hle : lowerMeasure a h b ≤ μ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s, f s ∂μ) = a * f 1 + h * (∫ s in (0 : ℝ)..b, f s) +
      ∫ s, f s ∂(μ - lowerMeasure a h b) := by
  let ν := lowerMeasure a h b
  have : IsFiniteMeasure (lowerMeasure a h b) := isFiniteMeasure_of_le μ hle
  have hi := integrable_of_continuous hμ hf
  have hir := hi.mono_measure (Measure.sub_le (ν := ν))
  have hin := hi.mono_measure hle
  have hadd := integral_add_measure hir hin
  rw [Measure.sub_add_cancel_of_le hle] at hadd
  rw [hadd, add_comm]
  congr 1
  rw [lowerMeasure, integral_add_measure (hin.mono_measure (Measure.le_add_right le_rfl))
    (hin.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hh, smul_eq_mul, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb0]

/-- The residual mass is precisely the probability mass left after the lower part. -/
theorem residual_mass {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) {a h b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb0 : 0 ≤ b)
    (hle : lowerMeasure a h b ≤ μ) :
    (μ - lowerMeasure a h b).real univ = 1 - a - h * b := by
  have hm := integral_eq_add_residual hμ ha hh hb0 hle (f := fun _ => 1)
    continuous_const
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one,
    intervalIntegral.integral_const, sub_zero] at hm
  linarith

/-- The atom fixes the sign at every nonzero Chebyshev grid point. -/
theorem momentRow_grid_sign {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) {a h b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hle : lowerMeasure a h b ≤ μ) (hdom : 1 < 2 * a + h * (b - 1 / Real.pi))
    (n j : ℕ) (hj : j ≤ n) :
    0 < (-1 : ℝ) ^ j * (momentRow μ n).eval (grid n j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [grid_zero, momentRow_eval_zero hμ, pow_zero, one_mul]
    norm_num
  let w := gridAngle n j
  let f : ℝ → ℝ := fun s => Real.cos w * (row n).eval (-4 * (s * Real.sin w) ^ 2)
  let ρ := μ - lowerMeasure a h b
  have hw := gridAngle_mem n j hj
  have hc : 0 < Real.cos w :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw.1, hw.2], hw.2⟩
  have hρ : ∀ᵐ s ∂ρ, s ∈ Icc (0 : ℝ) 1 := ae_mono Measure.sub_le hμ
  have hr : |∫ s, f s ∂ρ| ≤ 1 - a - h * b := by
    have ht := norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := 1)
      (hρ.mono fun s hs => by
        rw [Real.norm_eq_abs]
        exact abs_cos_mul_row_le n hw.1 hw.2 hs)
    change |∫ s, f s ∂ρ| ≤ _
    rw [← residual_mass hμ ha hh hb0 hle]
    simpa only [Real.norm_eq_abs, one_mul] using ht
  have hu : |∫ s in (0 : ℝ)..b, f s| ≤ 1 / Real.pi := by
    rw [intervalIntegral.integral_const_mul]
    exact abs_cos_mul_integral_row_le n j (by lia) hj hb0 hb
  have htotal := integral_eq_add_residual hμ ha hh hb0 hle
    (f := f) (by dsimp [f]; fun_prop)
  have hmain : f 1 = (-1 : ℝ) ^ j := by
    dsimp [f]
    rw [one_mul, mul_comm, row_eval_mul_cos]
    have he : (2 * (n : ℝ) + 1) * w = j * Real.pi := by
      dsimp [w, gridAngle]
      field_simp
    rw [he, Real.cos_nat_mul_pi]
  have hvalue : (∫ s, f s ∂μ) = Real.cos w * (momentRow μ n).eval (grid n j) := by
    rw [momentRow_eval hμ, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by dsimp [f, grid, w]; congr 2; ring
  rw [hmain, hvalue] at htotal
  have hsquare : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow]
  have herror : |h * (∫ s in (0 : ℝ)..b, f s) + ∫ s, f s ∂ρ| < a := by
    calc |h * (∫ s in (0 : ℝ)..b, f s) + ∫ s, f s ∂ρ|
        ≤ h * |∫ s in (0 : ℝ)..b, f s| + |∫ s, f s ∂ρ| := by
          simpa only [abs_mul, abs_of_nonneg hh] using abs_add_le
            (h * ∫ s in (0 : ℝ)..b, f s) (∫ s, f s ∂ρ)
      _ ≤ h * (1 / Real.pi) + (1 - a - h * b) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hh) hr
      _ < a := by linarith
  have hsign : 0 < (-1 : ℝ) ^ j * (Real.cos w * (momentRow μ n).eval (grid n j)) := by
    rw [htotal]
    have hbnd : |(-1 : ℝ) ^ j *
        (h * (∫ s in (0 : ℝ)..b, f s) + ∫ s, f s ∂ρ)| < a := by
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using herror
    have hl := neg_abs_le ((-1 : ℝ) ^ j *
      (h * (∫ s in (0 : ℝ)..b, f s) + ∫ s, f s ∂ρ))
    nlinarith [hsquare]
  exact (mul_pos_iff_of_pos_left hc).mp (by convert hsign using 1; ring)

/-- The probability-measure criterion: the transform has full degree, only simple
real roots, and one root in each open Chebyshev gap. The hypotheses allow an
arbitrary positive residual measure, including singular measures. -/
theorem momentRow_roots {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) {a h b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hle : lowerMeasure a h b ≤ μ) (hdom : 1 < 2 * a + h * (b - 1 / Real.pi))
    (n : ℕ) :
    (momentRow μ n).natDegree = n ∧ (momentRow μ n).Splits ∧
      (momentRow μ n).roots.Nodup ∧
      (∀ z ∈ (momentRow μ n).roots, z ∈ Ioo (-4 : ℝ) 0) ∧
      ∀ j : Fin n, ∃! z, z ∈ Ioo (grid n (j + 1)) (grid n j) ∧
        (momentRow μ n).IsRoot z := by
  have h := Polynomial.splits_nodup_unique_roots_of_strictAnti_alternating
    (momentRow_natDegree_le μ n) (fun i : Fin (n + 1) => grid n i) (grid_strictAnti n)
    (fun i => momentRow_grid_sign hμ ha hh hb0 hb hle hdom n i (by lia))
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro z hz
  have hz' := h.2.2.2.1 z hz
  change grid n n < z ∧ z < grid n 0 at hz'
  have hleft := grid_mem n n le_rfl
  rw [grid_zero] at hz'
  exact ⟨hleft.1.trans hz'.1, hz'.2⟩

/-- The splitting-only interface for the probability-measure criterion. -/
theorem momentRow_splits {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) {a h b : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hle : lowerMeasure a h b ≤ μ) (hdom : 1 < 2 * a + h * (b - 1 / Real.pi))
    (n : ℕ) : (momentRow μ n).Splits :=
  (momentRow_roots hμ ha hh hb0 hb hle hdom n).2.1

/-- The unit atom leaves every Chebyshev row unchanged. -/
theorem momentRow_dirac_one (n : ℕ) : momentRow (Measure.dirac 1) n = row n := by
  apply Polynomial.funext
  intro y
  rw [momentRow_eval (by simp)]
  simp only [integral_dirac, one_pow, one_mul]

/-- The unit-atom specialization, equivalently OEIS A085478, has exactly one
simple root in each open Chebyshev gap. -/
theorem row_roots (n : ℕ) :
    (row n).natDegree = n ∧ (row n).Splits ∧ (row n).roots.Nodup ∧
      (∀ z ∈ (row n).roots, z ∈ Ioo (-4 : ℝ) 0) ∧
      ∀ j : Fin n, ∃! z, z ∈ Ioo (grid n (j + 1)) (grid n j) ∧ (row n).IsRoot z := by
  have h := momentRow_roots (μ := Measure.dirac 1) (by simp)
    (a := 1) (h := 0) (b := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp [lowerMeasure]) (by norm_num) n
  rwa [momentRow_dirac_one] at h

end RealRooted.ChebyshevTransform
