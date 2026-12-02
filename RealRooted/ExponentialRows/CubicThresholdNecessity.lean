module

public import RealRooted.ExponentialRows.AdmissibleMarkedSeries
import RealRooted.ExponentialRows.CubicThresholdObstruction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Necessity of the cubic threshold

Let `a, c > 0` and `b ≥ 0`, and suppose that the map `B ↦ a B + b B ^ 2 + c B ^ 3` sends every
admissible series (see `AdmissibleMarkedSeries`) to an admissible series. Then `9 a c ≤ 4 b ^ 2`.
The proof rescales a hypothetical counterexample with `4 b ^ 2 < 9 a c` to the series
`X + s X ^ 2 + X ^ 3` with `0 ≤ s` and `4 s ^ 2 < 9`, which is not admissible because its rows
fail to split over the reals for all large indices. The statement is also given for rows written
with `insertionRow` and for the literal rows `n! [z^n] exp (z + t B(z))`.

Source: RealRooted #2415, comment of 29 November 2026,
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721; ported from
https://github.com/silverdolphin863/realrooted-cubic-threshold (commit e6460452).
-/

public section

open Filter

namespace RealRooted.ExponentialRows

/-- If a cubic with `a, c > 0`, `b ≥ 0` and `4 b ^ 2 < 9 a c` preserved admissibility, then
`X + s X ^ 2 + X ^ 3` would be admissible for some `s` with `0 ≤ s` and `4 s ^ 2 < 9`. -/
private theorem exists_admissibleMarkedSeries_cubic_of_preserver {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hsub : 4 * b ^ 2 < 9 * a * c)
    (hpres : ∀ B, AdmissibleMarkedSeries B → AdmissibleMarkedSeries
      (PowerSeries.C a * B + PowerSeries.C b * B ^ 2 + PowerSeries.C c * B ^ 3)) :
    ∃ s : ℝ, 0 ≤ s ∧ 4 * s ^ 2 < 9 ∧ AdmissibleMarkedSeries
      (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  let r := Real.sqrt (a / c)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos ha hc)
  have hr2 : c * r ^ 2 = a := by
    dsimp [r]
    rw [Real.sq_sqrt (div_pos ha hc).le]
    field_simp
  let s := b * r / a
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hrs : a * r * s = b * r ^ 2 := by dsimp [s]; field_simp
  have hrc : a * r = c * r ^ 3 := by linear_combination -r * hr2
  have hsb : 4 * s ^ 2 < 9 := by
    dsimp [s]
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos ha)]
    nlinarith [mul_pos (sub_pos.mpr hsub) (sq_pos_of_pos hr)]
  let Xs : PowerSeries ℝ := PowerSeries.X
  let Q := Xs + PowerSeries.C s * Xs ^ 2 + Xs ^ 3
  have hx := hpres (PowerSeries.C r * Xs) (admissibleMarkedSeries_C_mul_X hr)
  have hid : PowerSeries.C a * (PowerSeries.C r * Xs) +
      PowerSeries.C b * (PowerSeries.C r * Xs) ^ 2 +
      PowerSeries.C c * (PowerSeries.C r * Xs) ^ 3 = PowerSeries.C (a * r) * Q := by
    have h1 := congrArg (PowerSeries.C (R := ℝ)) hrs
    have h2 := congrArg (PowerSeries.C (R := ℝ)) hrc
    simp only [map_mul, map_pow] at h1 h2
    dsimp only [Q]
    rw [map_mul]
    linear_combination -Xs ^ 2 * h1 - Xs ^ 3 * h2
  rw [hid] at hx
  have h := AdmissibleMarkedSeries.const_mul (inv_pos.mpr (mul_pos ha hr)) hx
  refine ⟨s, hs, hsb, ?_⟩
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_pos ha hr).ne', map_one, one_mul]
    using h

/-- If the rows `cubicExponentialRow 1 s n` fail to split for all large `n`, then
`X + s X ^ 2 + X ^ 3` is not admissible. -/
private theorem not_admissibleMarkedSeries_of_eventually_not_splits {s : ℝ}
    (hfail : ∀ᶠ n in atTop, ¬(cubicExponentialRow 1 s n).Splits) :
    ¬AdmissibleMarkedSeries
      (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  intro h
  obtain ⟨n, hn⟩ := hfail.exists
  apply hn
  simpa only [cubicExponentialRow_eq_insertionRow, map_one, one_mul] using h.2.2 n

/-- For `a, b, c ≥ 0`, the cubic image of a series with zero constant coefficient and nonnegative
coefficients again has both properties. So the cubic preserves admissibility if and only if it
preserves splitting of all rows `singletonExponentialRow`. -/
private theorem cubic_subst_admissible_iff_singletonExponentialRow {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ B, AdmissibleMarkedSeries B → AdmissibleMarkedSeries
      (PowerSeries.C a * B + PowerSeries.C b * B ^ 2 + PowerSeries.C c * B ^ 3)) ↔
      ∀ B : PowerSeries ℝ, PowerSeries.constantCoeff B = 0 →
        (∀ r, 0 ≤ PowerSeries.coeff r B) → (∀ n, (singletonExponentialRow B n).Splits) →
        ∀ n, (singletonExponentialRow
          (PowerSeries.C a * B + PowerSeries.C b * B ^ 2 + PowerSeries.C c * B ^ 3) n).Splits := by
  constructor
  · intro h B h0 hnn hrows
    exact (admissibleMarkedSeries_iff_singletonExponentialRow_splits.mp
      (h B (admissibleMarkedSeries_iff_singletonExponentialRow_splits.mpr ⟨h0, hnn, hrows⟩))).2.2
  · intro h B hB
    obtain ⟨h0, hnn, hrows⟩ := admissibleMarkedSeries_iff_singletonExponentialRow_splits.mp hB
    have hp (k n : ℕ) : 0 ≤ PowerSeries.coeff n (B ^ k) := by
      induction k generalizing n with
      | zero => simp only [pow_zero, PowerSeries.coeff_one]; split_ifs <;> positivity
      | succ k ih =>
        rw [pow_succ, PowerSeries.coeff_mul]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (ih _) (hnn _)
    apply admissibleMarkedSeries_iff_singletonExponentialRow_splits.mpr
    refine ⟨by simp [h0], ?_, h B h0 hnn hrows⟩
    intro n
    simp only [map_add, PowerSeries.coeff_C_mul]
    exact add_nonneg (add_nonneg (mul_nonneg ha (hnn n)) (mul_nonneg hb (hp 2 n)))
      (mul_nonneg hc (hp 3 n))

/-- For `0 ≤ s` and `4 s ^ 2 < 9`, the series `X + s X ^ 2 + X ^ 3` is not admissible. -/
theorem not_admissibleMarkedSeries_cubic {s : ℝ} (hs : 0 ≤ s) (hy : 4 * s ^ 2 < 9) :
    ¬AdmissibleMarkedSeries
      (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) :=
  not_admissibleMarkedSeries_of_eventually_not_splits
    (cubicExponentialRow_eventually_not_splits zero_le_one hs hy)

/-- Let `a, c > 0` and `b ≥ 0`. If `B ↦ a B + b B ^ 2 + c B ^ 3` sends admissible series to
admissible series, then `9 a c ≤ 4 b ^ 2`. -/
theorem nine_mul_le_of_cubic_subst_admissibleMarkedSeries {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hpres : ∀ B, AdmissibleMarkedSeries B → AdmissibleMarkedSeries
      (PowerSeries.C a * B + PowerSeries.C b * B ^ 2 + PowerSeries.C c * B ^ 3)) :
    9 * a * c ≤ 4 * b ^ 2 := by
  by_contra! hsub
  obtain ⟨s, hs, hys, hadm⟩ :=
    exists_admissibleMarkedSeries_cubic_of_preserver ha hb hc hsub hpres
  exact not_admissibleMarkedSeries_cubic hs hys hadm

/-- Let `a, c > 0` and `b ≥ 0`. If `B ↦ a B + b B ^ 2 + c B ^ 3` sends every series with zero
constant coefficient, nonnegative coefficients and real-rooted rows `n! [z^n] exp (z + t B(z))`
to a series with real-rooted such rows, then `9 a c ≤ 4 b ^ 2`. -/
theorem nine_mul_le_of_cubic_subst_singletonExponentialRow_splits {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hpres : ∀ B : PowerSeries ℝ, PowerSeries.constantCoeff B = 0 →
      (∀ r, 0 ≤ PowerSeries.coeff r B) → (∀ n, (singletonExponentialRow B n).Splits) →
      ∀ n, (singletonExponentialRow
        (PowerSeries.C a * B + PowerSeries.C b * B ^ 2 + PowerSeries.C c * B ^ 3) n).Splits) :
    9 * a * c ≤ 4 * b ^ 2 :=
  nine_mul_le_of_cubic_subst_admissibleMarkedSeries ha hb hc
    ((cubic_subst_admissible_iff_singletonExponentialRow ha.le hb hc.le).mpr hpres)

/-- Let `a, c > 0` and `b ≥ 0`. If `B ↦ a B + b B ^ 2 + c B ^ 3` sends every series with zero
constant coefficient, nonnegative coefficients and real-rooted insertion rows to a series with
real-rooted insertion rows, then `9 a c ≤ 4 b ^ 2`. -/
theorem nine_mul_le_of_cubic_subst_insertionRow_splits {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hpres : ∀ B : PowerSeries ℝ, PowerSeries.constantCoeff B = 0 →
      (∀ r, 0 ≤ PowerSeries.coeff r B) →
      (∀ n, (insertionRow (affineBlockWeights PowerSeries.X B) n).Splits) →
      ∀ n, (insertionRow (affineBlockWeights PowerSeries.X
        (PowerSeries.C a * B + PowerSeries.C b * B ^ 2 + PowerSeries.C c * B ^ 3)) n).Splits) :
    9 * a * c ≤ 4 * b ^ 2 :=
  nine_mul_le_of_cubic_subst_singletonExponentialRow_splits ha hb hc
    (fun B h0 hnn hrows n => by
      rw [← insertionRow_eq_singletonExponentialRow (by simp [h0])]
      exact hpres B h0 hnn
        (fun m => by rw [insertionRow_eq_singletonExponentialRow h0]; exact hrows m) n)

end RealRooted.ExponentialRows
