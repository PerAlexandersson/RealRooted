module

public import RealRooted.Applications.OEIS.A275442.ContractParameters
public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Rescale
import Mathlib.Tactic

/-!
# Uniform contraction and initial bounds for the A275442 residual factor

The even and odd subsequences contract on the entire parameter branch, even where
the one-step residual recurrence is not contracting. The four seed bounds hold
uniformly for the closed numerator interval of the refereed short-proof manuscript.
-/

public section

namespace RealRooted.Applications.OEIS.A275442

/-- The residual quadratic contracts after taking every second term. -/
theorem residual_gap_contract {k : ℝ} (hk : 1 < k) :
    |(k ^ 2 - 2 * residualCoeff k) / dominantCoeff k| +
      (residualCoeff k / dominantCoeff k) ^ 2 < 1 := by
  let u := (k ^ 2 - 2 * residualCoeff k) / dominantCoeff k
  let t := (residualCoeff k / dominantCoeff k) ^ 2
  let D := (k + 1) ^ 2 * (k * (k + 1) - 1)
  have hk0 : 0 < k := by linarith
  have hw : 0 < k * (k + 1) - 1 := by nlinarith
  have hm : 2 * k + 1 ≠ 0 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hplus : D * (1 - t + u) = k ^ 3 + 4 * k ^ 2 + k - 1 := by
    dsimp [D, t, u, dominantCoeff, residualCoeff, scale]
    field_simp; ring
  have hminus : D * (1 - t - u) = 3 * k ^ 3 + 2 * k ^ 2 - 3 * k - 1 := by
    dsimp [D, t, u, dominantCoeff, residualCoeff, scale]
    field_simp; ring
  have hp0 : 0 < k ^ 3 + 4 * k ^ 2 + k - 1 := by
    nlinarith [pow_pos hk0 3]
  have hm0 : 0 < 3 * k ^ 3 + 2 * k ^ 2 - 3 * k - 1 := by
    have hid : 3 * k ^ 3 + 2 * k ^ 2 - 3 * k - 1 =
        3 * (k - 1) ^ 3 + 11 * (k - 1) ^ 2 + 10 * (k - 1) + 1 := by ring
    rw [hid]
    have ht : 0 < k - 1 := by linarith
    positivity
  have hp : 0 < 1 - t + u := (mul_pos_iff_of_pos_left hD).mp (by rwa [hplus])
  have hn : 0 < 1 - t - u := (mul_pos_iff_of_pos_left hD).mp (by rwa [hminus])
  have hu : |u| < 1 - t := abs_lt.mpr ⟨by linarith, by linarith⟩
  change |u| + t < 1
  linarith

/-- The dominant scale exceeds the quadratic envelope needed for all four seeds. -/
theorem dominantCoeff_envelope {k : ℝ} (hk : 1 < k) : k ^ 2 / 2 < dominantCoeff k := by
  have hm : 0 < 2 * k + 1 := by linarith
  have hid : 2 * dominantCoeff k - k ^ 2 = (3 * k ^ 2 - 2) / (2 * k + 1) := by
    dsimp [dominantCoeff, scale]
    field_simp
    ring
  have hp : 0 < (3 * k ^ 2 - 2) / (2 * k + 1) := div_pos (by nlinarith) hm
  linarith

/-- The manuscript's four envelopes lie below the corresponding powers of the radius. -/
theorem radius_envelopes {k r : ℝ} (hk : 1 < k) (hr : 0 < r)
    (hrq : r ^ 2 = dominantCoeff k) : k / 2 ≤ r ∧ k ^ 2 / 2 ≤ r ^ 2 ∧ k ^ 3 / 3 ≤ r ^ 3 := by
  have hk0 : 0 < k := by linarith
  have h2 : k ^ 2 / 2 < r ^ 2 := by rw [hrq]; exact dominantCoeff_envelope hk
  have h1 : k / 2 ≤ r := by nlinarith
  have hlow : 2 * k / 3 ≤ r := by nlinarith
  refine ⟨h1, h2.le, ?_⟩
  have hm := mul_le_mul h2.le hlow (by positivity : 0 ≤ 2 * k / 3) (sq_nonneg r)
  nlinarith

/-- All four normalized residual seeds fit under the positive dominant amplitude. -/
theorem normalized_residual_initial_bound {k g r : ℝ} {S : ℕ → ℝ}
    (hk : 1 < k) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hr : 0 < r)
    (hrq : r ^ 2 = dominantCoeff k)
    (hS : (LinearRecurrence.quadratic (-k) (-residualCoeff k)).IsSolution S)
    (h0 : S 0 = residualInitial k g)
    (h1 : S 1 = k * (numeratorWeight k g - residualInitial k g)) :
    ∀ i < 4, |LinearRecurrence.quadraticRescale r S i| ≤ amplitude k g := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := residual_initial_bounds hk hg0 hg1
  obtain ⟨he1, he2, he3⟩ := radius_envelopes hk hr hrq
  have hA := (amplitude_pos hk hg0).le
  have hrec := LinearRecurrence.quadratic_isSolution_iff _ _ S |>.mp hS
  have hs2 : S 2 = -k * (k * (numeratorWeight k g - residualInitial k g)) -
      residualCoeff k * residualInitial k g := by
    simpa only [zero_add, h0, h1, neg_mul, sub_eq_add_neg] using hrec 0
  have hs3 : S 3 = -k * (-k * (k * (numeratorWeight k g - residualInitial k g)) -
      residualCoeff k * residualInitial k g) -
      residualCoeff k * (k * (numeratorWeight k g - residualInitial k g)) := by
    simpa only [Nat.reduceAdd, hs2, h1, neg_mul, sub_eq_add_neg] using hrec 1
  intro i hi
  interval_cases i
  · simpa only [LinearRecurrence.quadraticRescale, h0, pow_zero, div_one] using hb0.le
  · rw [LinearRecurrence.quadraticRescale, h1, abs_div, pow_one, abs_of_pos hr,
      div_le_iff₀ hr]
    exact hb1.le.trans (mul_le_mul_of_nonneg_left he1 hA)
  · rw [LinearRecurrence.quadraticRescale, hs2, abs_div, abs_of_pos (pow_pos hr 2),
      div_le_iff₀ (pow_pos hr 2)]
    exact hb2.le.trans (mul_le_mul_of_nonneg_left he2 hA)
  · rw [LinearRecurrence.quadraticRescale, hs3, abs_div, abs_of_pos (pow_pos hr 3),
      div_le_iff₀ (pow_pos hr 3)]
    exact hb3.le.trans (mul_le_mul_of_nonneg_left he3 hA)

end RealRooted.Applications.OEIS.A275442
