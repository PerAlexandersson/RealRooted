module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Quadratic factors and seed bounds for A275442

The parameter identities and four initial bounds are those in Theorem 2 of the
unpublished refereed manuscript «A275442 · SHORT-ROUTE-FOUND» (December 2026).
The expanded expressions prove positivity symbolically for every `k > 1` and
`0 ≤ g ≤ 1`; they are not checks of finitely many rows or parameter values.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A275442

/-- The positive scale shared by the two quadratic factors. -/
noncomputable def scale (k : ℝ) : ℝ := (k * (k + 1) - 1) / (2 * k + 1)

/-- The quadratic coefficient of the dominant factor. -/
noncomputable def dominantCoeff (k : ℝ) : ℝ := (k + 1) * scale k

/-- The quadratic coefficient of the residual factor. -/
noncomputable def residualCoeff (k : ℝ) : ℝ := k * scale k

/-- The positive weight clearing the partial fractions. -/
noncomputable def weight (k : ℝ) : ℝ := 8 * (k * (k + 1)) ^ 2 + 3 * k * (k + 1) - 1

/-- The constant numerator of the dominant fraction. -/
noncomputable def amplitude (k g : ℝ) : ℝ :=
  (weight k + (2 * k + 1) * (3 * k * (k + 1) + 2 * g - 1)) / 2

/-- The constant numerator of the residual fraction. -/
noncomputable def residualInitial (k g : ℝ) : ℝ := weight k - amplitude k g

/-- The common linear numerator parameter in the partial fractions. -/
noncomputable def numeratorWeight (k g : ℝ) : ℝ :=
  g * (2 * k + 1) ^ 2 + 2 * k * (k + 1) * (k * (k + 1) - 1)

/-- The evaluation coordinate is the negative product of the quadratic coefficients. -/
noncomputable def coordinate (k : ℝ) : ℝ := -dominantCoeff k * residualCoeff k

private theorem interpolation_pos {g a b : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < (1 - g) * a + g * b := by
  rcases lt_or_eq_of_le hg1 with hg | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hg) ha) (mul_nonneg hg0 hb.le)
  · simpa using hb

/-- The factor scale is positive on the whole branch. -/
theorem scale_pos {k : ℝ} (hk : 1 < k) : 0 < scale k := by
  dsimp [scale]
  have : 0 < k * (k + 1) - 1 := by nlinarith
  positivity

/-- The dominant quadratic coefficient is positive. -/
theorem dominantCoeff_pos {k : ℝ} (hk : 1 < k) : 0 < dominantCoeff k := by
  exact mul_pos (by linarith) (scale_pos hk)

/-- The residual quadratic coefficient is positive. -/
theorem residualCoeff_pos {k : ℝ} (hk : 1 < k) : 0 < residualCoeff k := by
  exact mul_pos (by linarith) (scale_pos hk)

/-- Every branch coordinate is strictly negative. -/
theorem coordinate_neg {k : ℝ} (hk : 1 < k) : coordinate k < 0 := by
  dsimp [coordinate]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (dominantCoeff_pos hk)) (residualCoeff_pos hk)

/-- The partial-fraction weight is strictly positive. -/
theorem weight_pos {k : ℝ} (hk : 1 < k) : 0 < weight k := by
  dsimp [weight]
  nlinarith [sq_nonneg (k * (k + 1))]

/-- The dominant constant numerator is positive, including both numerator endpoints. -/
theorem amplitude_pos {k g : ℝ} (hk : 1 < k) (hg : 0 ≤ g) : 0 < amplitude k g := by
  have hw := weight_pos hk
  have hm : 0 < 2 * k + 1 := by linarith
  have hh : 0 < 3 * k * (k + 1) + 2 * g - 1 := by nlinarith
  exact div_pos (add_pos hw (mul_pos hm hh)) (by norm_num)

private theorem seed_0_add_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (1) * (amplitude k g * (1) + (residualInitial k g)) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (1) * (amplitude k g * (1) + (residualInitial k g)) = (1 - g) * (8 * (k - 1) ^ 4 +
    48 * (k - 1) ^ 3 + 107 * (k - 1) ^ 2 + 105 * (k - 1) + 37) + g * (8 * (k - 1) ^ 4 + 48 * (k
    - 1) ^ 3 + 107 * (k - 1) ^ 2 + 105 * (k - 1) + 37) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_0_sub_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (1) * (amplitude k g * (1) - (residualInitial k g)) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (1) * (amplitude k g * (1) - (residualInitial k g)) = (1 - g) * (6 * (k - 1) ^ 3 +
    27 * (k - 1) ^ 2 + 37 * (k - 1) + 15) + g * (6 * (k - 1) ^ 3 + 27 * (k - 1) ^ 2 + 41 * (k -
    1) + 21) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_1_add_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (2) * (amplitude k g * (k / 2) + (k * (numeratorWeight k g - residualInitial k g))) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (2) * (amplitude k g * (k / 2) + (k * (numeratorWeight k g - residualInitial k g)))
    = (1 - g) * (9 * (k - 1) ^ 4 + 44 * (k - 1) ^ 3 + 74 * (k - 1) ^ 2 + 51 * (k - 1) + 12) + g
    * (9 * (k - 1) ^ 4 + 52 * (k - 1) ^ 3 + 112 * (k - 1) ^ 2 + 108 * (k - 1) + 39) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_1_sub_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (2) * (amplitude k g * (k / 2) - (k * (numeratorWeight k g - residualInitial k g))) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (2) * (amplitude k g * (k / 2) - (k * (numeratorWeight k g - residualInitial k g)))
    = (1 - g) * (8 * (k - 1) ^ 5 + 53 * (k - 1) ^ 4 + 144 * (k - 1) ^ 3 + 202 * (k - 1) ^ 2 +
    143 * (k - 1) + 40) + g * (8 * (k - 1) ^ 5 + 53 * (k - 1) ^ 4 + 136 * (k - 1) ^ 3 + 168 * (k
    - 1) ^ 2 + 96 * (k - 1) + 19) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_2_add_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (2 * (2 * k + 1)) * (amplitude k g * (k ^ 2 / 2) + (-k * (k * (numeratorWeight k g -
      residualInitial k g)) - residualCoeff k * residualInitial k g)) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (2 * (2 * k + 1)) * (amplitude k g * (k ^ 2 / 2) + (-k * (k * (numeratorWeight k g
    - residualInitial k g)) - residualCoeff k * residualInitial k g)) = (1 - g) * (8 * (k - 1) ^
    7 + 72 * (k - 1) ^ 6 + 297 * (k - 1) ^ 5 + 719 * (k - 1) ^ 4 + 1072 * (k - 1) ^ 3 + 961 * (k
    - 1) ^ 2 + 473 * (k - 1) + 98) + g * (8 * (k - 1) ^ 7 + 72 * (k - 1) ^ 6 + 281 * (k - 1) ^ 5
    + 615 * (k - 1) ^ 4 + 806 * (k - 1) ^ 3 + 622 * (k - 1) ^ 2 + 255 * (k - 1) + 41) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_2_sub_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (2 * (2 * k + 1)) * (amplitude k g * (k ^ 2 / 2) - (-k * (k * (numeratorWeight k g -
      residualInitial k g)) - residualCoeff k * residualInitial k g)) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (2 * (2 * k + 1)) * (amplitude k g * (k ^ 2 / 2) - (-k * (k * (numeratorWeight k g
    - residualInitial k g)) - residualCoeff k * residualInitial k g)) = (1 - g) * (8 * (k - 1) ^
    7 + 92 * (k - 1) ^ 6 + 413 * (k - 1) ^ 5 + 959 * (k - 1) ^ 4 + 1260 * (k - 1) ^ 3 + 941 * (k
    - 1) ^ 2 + 369 * (k - 1) + 58) + g * (8 * (k - 1) ^ 7 + 92 * (k - 1) ^ 6 + 429 * (k - 1) ^ 5
    + 1071 * (k - 1) ^ 4 + 1566 * (k - 1) ^ 3 + 1354 * (k - 1) ^ 2 + 647 * (k - 1) + 133) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_3_add_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (3 * (2 * k + 1)) * (amplitude k g * (k ^ 3 / 3) + (-k * (-k * (k * (numeratorWeight k g
      - residualInitial k g)) - residualCoeff k * residualInitial k g) - residualCoeff k * (k *
      (numeratorWeight k g - residualInitial k g)))) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (3 * (2 * k + 1)) * (amplitude k g * (k ^ 3 / 3) + (-k * (-k * (k *
    (numeratorWeight k g - residualInitial k g)) - residualCoeff k * residualInitial k g) -
    residualCoeff k * (k * (numeratorWeight k g - residualInitial k g)))) = (1 - g) * (14 * (k -
    1) ^ 8 + 162 * (k - 1) ^ 7 + 770 * (k - 1) ^ 6 + 1995 * (k - 1) ^ 5 + 3112 * (k - 1) ^ 4 +
    2999 * (k - 1) ^ 3 + 1735 * (k - 1) ^ 2 + 544 * (k - 1) + 69) + g * (14 * (k - 1) ^ 8 + 162
    * (k - 1) ^ 7 + 782 * (k - 1) ^ 6 + 2083 * (k - 1) ^ 5 + 3385 * (k - 1) ^ 4 + 3473 * (k - 1)
    ^ 3 + 2228 * (k - 1) ^ 2 + 832 * (k - 1) + 141) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem seed_3_sub_pos {k g : ℝ} (hk : 1 < k)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < (3 * (2 * k + 1)) * (amplitude k g * (k ^ 3 / 3) - (-k * (-k * (k * (numeratorWeight k g
      - residualInitial k g)) - residualCoeff k * residualInitial k g) - residualCoeff k * (k *
      (numeratorWeight k g - residualInitial k g)))) := by
  have ht : 0 ≤ k - 1 := by linarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have heq : (3 * (2 * k + 1)) * (amplitude k g * (k ^ 3 / 3) - (-k * (-k * (k *
    (numeratorWeight k g - residualInitial k g)) - residualCoeff k * residualInitial k g) -
    residualCoeff k * (k * (numeratorWeight k g - residualInitial k g)))) = (1 - g) * (2 * (k -
    1) ^ 8 + 18 * (k - 1) ^ 7 + 104 * (k - 1) ^ 6 + 393 * (k - 1) ^ 5 + 898 * (k - 1) ^ 4 + 1235
    * (k - 1) ^ 3 + 1009 * (k - 1) ^ 2 + 454 * (k - 1) + 87) + g * (2 * (k - 1) ^ 8 + 18 * (k -
    1) ^ 7 + 92 * (k - 1) ^ 6 + 313 * (k - 1) ^ 5 + 673 * (k - 1) ^ 4 + 875 * (k - 1) ^ 3 + 650
    * (k - 1) ^ 2 + 244 * (k - 1) + 33) := by
    dsimp [amplitude, weight, residualInitial, numeratorWeight, residualCoeff, scale]
    field_simp [hm]; ring
  rw [heq]
  exact interpolation_pos hg0 hg1 (by positivity) (by positivity)

private theorem abs_lt_of_scaled_signs {h A b : ℝ} (hh : 0 < h)
    (hp : 0 < h * (A + b)) (hm : 0 < h * (A - b)) : |b| < A := by
  have hp' := (mul_pos_iff_of_pos_left hh).mp hp
  have hm' := (mul_pos_iff_of_pos_left hh).mp hm
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The first four unnormalized residual terms have the manuscript's sharp
positive envelopes, uniformly over the closed interval of numerator parameters. -/
theorem residual_initial_bounds {k g : ℝ} (hk : 1 < k) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    |residualInitial k g| < amplitude k g ∧
      |k * (numeratorWeight k g - residualInitial k g)| < amplitude k g * (k / 2) ∧
      |-k * (k * (numeratorWeight k g - residualInitial k g)) -
        residualCoeff k * residualInitial k g| < amplitude k g * (k ^ 2 / 2) ∧
      |-k * (-k * (k * (numeratorWeight k g - residualInitial k g)) -
        residualCoeff k * residualInitial k g) -
        residualCoeff k * (k * (numeratorWeight k g - residualInitial k g))| <
          amplitude k g * (k ^ 3 / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, mul_one] using abs_lt_of_scaled_signs zero_lt_one
      (seed_0_add_pos hk hg0 hg1) (seed_0_sub_pos hk hg0 hg1)
  · exact abs_lt_of_scaled_signs (by norm_num)
      (seed_1_add_pos hk hg0 hg1) (seed_1_sub_pos hk hg0 hg1)
  · exact abs_lt_of_scaled_signs (by linarith)
      (seed_2_add_pos hk hg0 hg1) (seed_2_sub_pos hk hg0 hg1)
  · exact abs_lt_of_scaled_signs (by linarith)
      (seed_3_add_pos hk hg0 hg1) (seed_3_sub_pos hk hg0 hg1)

end RealRooted.Applications.OEIS.A275442
