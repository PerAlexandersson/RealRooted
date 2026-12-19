module

public import RealRooted.Applications.OEIS.A275442.ContractParameters
public import RealRooted.Applications.OEIS.A275442.ContractFamily
public import RealRooted.Applications.OEIS.A275442.ContractNodes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Applications.OEIS.A275442.ContractBounds
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Rescale
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.ContractGapSign
import RealRooted.Mathlib.RingTheory.PowerSeries.ContractQuadratic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Uniform node signs for the A275442 numerator interval

Exact partial fractions reduce Theorem 2 of the refereed A275442 short-proof
manuscript to the gap-two contraction theorem. All four initial bounds hold
uniformly for the closed interval `0 ≤ g ≤ 1`.
-/

public section

namespace RealRooted.Applications.OEIS.A275442

open PowerSeries

private noncomputable def dominantFactor (k : ℝ) : PowerSeries ℝ :=
  1 - C (k + 1) * X + C (dominantCoeff k) * X ^ 2

private noncomputable def residualFactor (k : ℝ) : PowerSeries ℝ :=
  1 + C k * X + C (residualCoeff k) * X ^ 2

private theorem factorization {k : ℝ} (hk : 1 < k) :
    dominantFactor k * residualFactor k = 1 - X - X ^ 2 - C (coordinate k) * X ^ 4 := by
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have h2 : dominantCoeff k + residualCoeff k - k * (k + 1) = -1 := by
    dsimp [dominantCoeff, residualCoeff, scale]
    field_simp; ring
  have h3 : k * dominantCoeff k - (k + 1) * residualCoeff k = 0 := by
    dsimp [dominantCoeff, residualCoeff]
    ring
  calc
    _ = 1 - X + C (dominantCoeff k + residualCoeff k - k * (k + 1)) * X ^ 2 +
        C (k * dominantCoeff k - (k + 1) * residualCoeff k) * X ^ 3 +
        C (dominantCoeff k * residualCoeff k) * X ^ 4 := by
      dsimp [dominantFactor, residualFactor]
      simp only [map_add, map_sub, map_mul, map_one]
      ring
    _ = _ := by
      rw [h2, h3]
      dsimp [coordinate]
      simp only [map_zero, zero_mul, add_zero, map_neg, map_one, neg_mul]
      ring

private theorem partial_fractions {k g : ℝ} (hk : 1 < k) :
    C (weight k) * (1 - C g * X ^ 2) =
      (C (amplitude k g) - C ((k + 1) * numeratorWeight k g) * X) * residualFactor k +
      (C (residualInitial k g) + C (k * numeratorWeight k g) * X) * dominantFactor k := by
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have h1 : k * amplitude k g - (k + 1) * residualInitial k g - numeratorWeight k g = 0 := by
    dsimp [amplitude, residualInitial, weight, numeratorWeight]
    ring
  have h2 : amplitude k g * residualCoeff k + residualInitial k g * dominantCoeff k -
      2 * k * (k + 1) * numeratorWeight k g = -g * weight k := by
    dsimp [amplitude, residualInitial, weight, numeratorWeight, dominantCoeff, residualCoeff,
      scale]
    field_simp; ring
  have h3 : k * numeratorWeight k g * dominantCoeff k -
      (k + 1) * numeratorWeight k g * residualCoeff k = 0 := by
    dsimp [dominantCoeff, residualCoeff]
    ring
  have hsum : amplitude k g + residualInitial k g = weight k := by
    dsimp [residualInitial]
    ring
  symm
  calc
    _ = C (amplitude k g + residualInitial k g) +
        C (k * amplitude k g - (k + 1) * residualInitial k g - numeratorWeight k g) * X +
        C (amplitude k g * residualCoeff k + residualInitial k g * dominantCoeff k -
          2 * k * (k + 1) * numeratorWeight k g) * X ^ 2 +
        C (k * numeratorWeight k g * dominantCoeff k -
          (k + 1) * numeratorWeight k g * residualCoeff k) * X ^ 3 := by
      dsimp [dominantFactor, residualFactor]
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
      ring
    _ = _ := by
      rw [h1, h2, h3, hsum]
      simp only [map_zero, zero_mul, add_zero, map_neg, map_mul]
      ring

private theorem exists_quadratic_decomposition {k g : ℝ} (hk : 1 < k) :
    ∃ D S : ℕ → ℝ,
      (LinearRecurrence.quadratic (k + 1) (-dominantCoeff k)).IsSolution D ∧
      (LinearRecurrence.quadratic (-k) (-residualCoeff k)).IsSolution S ∧
      (∀ i, weight k * (polynomial g i).eval (coordinate k) = D i + S i) ∧
      D 0 = amplitude k g ∧ S 0 = residualInitial k g ∧
      S 1 = k * (numeratorWeight k g - residualInitial k g) := by
  let D : PowerSeries ℝ := (C (amplitude k g) -
    C ((k + 1) * numeratorWeight k g) * X) * (dominantFactor k)⁻¹
  let S : PowerSeries ℝ := (C (residualInitial k g) +
    C (k * numeratorWeight k g) * X) * (residualFactor k)⁻¹
  have hD : dominantFactor k * D = C (amplitude k g) -
      C ((k + 1) * numeratorWeight k g) * X := by
    dsimp [D]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [dominantFactor]), mul_one]
  have hD' : (1 + C (-(k + 1)) * X + C (dominantCoeff k) * X ^ 2) * D =
      C (amplitude k g) + C (-((k + 1) * numeratorWeight k g)) * X := by
    simpa only [dominantFactor, map_neg, neg_mul, sub_eq_add_neg] using hD
  have hS : residualFactor k * S = C (residualInitial k g) +
      C (k * numeratorWeight k g) * X := by
    dsimp [S]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [residualFactor]), mul_one]
  have hDrec : (LinearRecurrence.quadratic (k + 1) (-dominantCoeff k)).IsSolution
      (fun i ↦ coeff i D) := by
    simpa only [neg_neg] using coeff_isSolution_of_quadratic_mul_eq_linear hD'
  have hSrec : (LinearRecurrence.quadratic (-k) (-residualCoeff k)).IsSolution
      (fun i ↦ coeff i S) := coeff_isSolution_of_quadratic_mul_eq_linear hS
  have hDi := coeff_zero_one_of_quadratic_mul_eq_linear hD'
  have hSi := coeff_zero_one_of_quadratic_mul_eq_linear hS
  have hsum : C (weight k) * generatingSeries g (coordinate k) = D + S := by
    apply mul_left_cancel₀ (a := dominantFactor k * residualFactor k) (by
      intro hzero
      have := congrArg constantCoeff hzero
      simp [dominantFactor, residualFactor] at this)
    calc
      _ = C (weight k) * (1 - C g * X ^ 2) := by
        rw [factorization hk]
        calc
          _ = C (weight k) * ((1 - X - X ^ 2 - C (coordinate k) * X ^ 4) *
              generatingSeries g (coordinate k)) := by ring
          _ = _ := by rw [denominator_mul_generatingSeries]
      _ = _ := by
        rw [partial_fractions hk, ← hD, ← hS]
        ring
  refine ⟨fun i ↦ coeff i D, fun i ↦ coeff i S, hDrec, hSrec, ?_, hDi.1, hSi.1, ?_⟩
  · intro i
    simpa only [coeff_C_mul, map_add, coeff_generatingSeries] using congrArg (coeff i) hsum
  · change coeff 1 S = k * (numeratorWeight k g - residualInitial k g)
    rw [hSi.2]
    ring

/-- At every admissible trigonometric node, all rows of the numerator interval
have their expected strict signs; no rank-dependent cutoff is needed. -/
theorem eval_sign_pos_of_parameter {g k θ : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hk : 1 < k) (hc0 : 0 < Real.cos θ) (hrel : parameterEquation (Real.cos θ) k = 0)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) {n j : ℕ} (hn : 4 ≤ n)
    (hnode : (n : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (polynomial g n).eval (coordinate k) := by
  have hq := dominantCoeff_pos hk
  obtain ⟨r, hr, hrsq⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = dominantCoeff k :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hq, Real.sq_sqrt hq.le⟩
  obtain ⟨D, S, hDrec, hSrec, hsum, hDi, hSi, hS1⟩ :=
    exists_quadratic_decomposition (g := g) hk
  have hcos : (k + 1) / r = 2 * Real.cos θ := by
    rw [div_eq_iff hr.ne']
    refine (sq_eq_sq₀ (by linarith) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, hrsq]
    linarith [mul_sq_cosine_eq hk hrel]
  have hDn := LinearRecurrence.quadraticRescale_isSolution hr.ne' hDrec
  rw [hcos, neg_div, hrsq, div_self hq.ne'] at hDn
  have hSn := LinearRecurrence.quadraticRescale_isSolution hr.ne' hSrec
  have hD0 : LinearRecurrence.quadraticRescale r D 0 = amplitude k g := by
    simpa only [LinearRecurrence.quadraticRescale, pow_zero, div_one] using hDi
  have hres := residual_gap_contract hk
  rw [← hrsq] at hres
  have hpos := LinearRecurrence.sign_add_pos_of_quadratic_cos_of_gap_contract
    (S := LinearRecurrence.quadraticRescale r S) (s := 2)
    (u := (k ^ 2 - 2 * residualCoeff k) / r ^ 2) (v := -(residualCoeff k / r ^ 2) ^ 2) hDn
    (by decide) (fun i => (LinearRecurrence.quadratic_gap_two hSn i).trans (by field_simp; ring))
    (by rw [hD0]; exact amplitude_pos hk hg0)
    (by rw [hD0]; exact normalized_residual_initial_bound hk hg0 hg1 hr hrsq hSrec hSi hS1)
    (by simpa only [abs_neg, abs_of_nonneg (sq_nonneg (residualCoeff k / r ^ 2))] using hres)
    hθ0 hθπ hn hnode
  have hw := weight_pos hk
  have hev : weight k * (polynomial g n).eval (coordinate k) =
      r ^ n * (LinearRecurrence.quadraticRescale r D n +
        LinearRecurrence.quadraticRescale r S n) := by
    rw [hsum n]
    have := (pow_pos hr n).ne'
    dsimp [LinearRecurrence.quadraticRescale]
    field_simp
  refine (mul_pos_iff_of_pos_left hw).mp ?_
  convert mul_pos (pow_pos hr n) hpos using 1
  linear_combination (-1 : ℝ) ^ j * hev

end RealRooted.Applications.OEIS.A275442
