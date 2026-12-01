module

public import RealRooted.ExponentialRows.SubstitutionRows
import RealRooted.ExponentialRows.Substitution
import RealRooted.ExponentialRows.SubstitutionPolynomial
import RealRooted.PFPolynomial
import Mathlib.Tactic

/-!
# Admissible marked series

A formal series `B` with real coefficients is called admissible when its constant coefficient
is zero, all its coefficients are nonnegative, and every row `insertionRow
(affineBlockWeights X B) n` has only real zeros. The `n`-th such row is the polynomial
`n! [z^n] exp (z + t B(z))` in the variable `t`; this is recorded as `singletonExponentialRow`.
We show that the two descriptions of admissibility agree, that admissibility is preserved by
multiplication with a positive constant, and that `r X` is admissible for `r > 0`.

Source: RealRooted #2415, comment of 29 November 2026,
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721; ported from
https://github.com/silverdolphin863/realrooted-cubic-threshold (commit e6460452).
-/

@[expose] public section

open Polynomial

namespace RealRooted.ExponentialRows

/-- A formal series `B` is admissible if its constant coefficient is zero, all its coefficients
are nonnegative, and every insertion row with block weights `affineBlockWeights X B` splits over
the reals. -/
def AdmissibleMarkedSeries (B : PowerSeries ℝ) : Prop :=
  PowerSeries.constantCoeff B = 0 ∧ (∀ r, 0 ≤ PowerSeries.coeff r B) ∧
    ∀ n, (insertionRow (affineBlockWeights PowerSeries.X B) n).Splits

/-- The polynomial `n! [z^n] exp (z + t B(z))` in the variable `t`, computed as the
factorial multiple of the `n`-th coefficient of the formal exponential. -/
noncomputable def singletonExponentialRow (B : PowerSeries ℝ) (n : ℕ) : ℝ[X] :=
  C (n.factorial : ℝ) * PowerSeries.coeff n
    ((PowerSeries.exp ℝ[X]).subst (PowerSeries.X + PowerSeries.C X * PowerSeries.map C B))

/-- For a series with zero constant coefficient, the insertion row with block weights
`affineBlockWeights X B` is the factorial-scaled coefficient of the formal exponential. -/
theorem insertionRow_eq_singletonExponentialRow {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n : ℕ) :
    insertionRow (affineBlockWeights PowerSeries.X B) n = singletonExponentialRow B n := by
  simpa only [singletonExponentialRow, factorialCoeff, PowerSeries.map_X] using
    insertionRow_affineBlockWeights_eq_exponential PowerSeries.constantCoeff_X hB n

/-- Admissibility of `B` is the same as: zero constant coefficient, nonnegative coefficients,
and splitting of every row `singletonExponentialRow B n`. -/
theorem admissibleMarkedSeries_iff_singletonExponentialRow_splits {B : PowerSeries ℝ} :
    AdmissibleMarkedSeries B ↔ PowerSeries.constantCoeff B = 0 ∧
      (∀ r, 0 ≤ PowerSeries.coeff r B) ∧ ∀ n, (singletonExponentialRow B n).Splits := by
  constructor
  · rintro ⟨h0, hnn, hrows⟩
    exact ⟨h0, hnn, fun n => by
      simpa only [insertionRow_eq_singletonExponentialRow h0] using hrows n⟩
  · rintro ⟨h0, hnn, hrows⟩
    exact ⟨h0, hnn, fun n => by
      simpa only [insertionRow_eq_singletonExponentialRow h0] using hrows n⟩

/-- Multiplying an admissible series by a positive constant gives an admissible series. -/
theorem AdmissibleMarkedSeries.const_mul {k : ℝ} (hk : 0 < k) {B : PowerSeries ℝ}
    (hB : AdmissibleMarkedSeries B) : AdmissibleMarkedSeries (PowerSeries.C k * B) := by
  obtain ⟨h0, hn, ht⟩ := hB
  refine ⟨by simp [h0], fun r => by
    rw [PowerSeries.coeff_C_mul]
    exact mul_nonneg hk.le (hn r), ?_⟩
  intro n
  have hh := (insertionRow_isRealRooted_polynomial_subst h0
    (IsPFPolynomial.const_mul hk isPFPolynomial_X) hn n (ht n)).2
  simpa [PowerSeries.algebraMap_eq, mul_coeff_zero] using hh

/-- For `r > 0`, the series `r X` is admissible. -/
theorem admissibleMarkedSeries_C_mul_X {r : ℝ} (hr : 0 < r) :
    AdmissibleMarkedSeries (PowerSeries.C r * PowerSeries.X) := by
  apply AdmissibleMarkedSeries.const_mul hr
  refine ⟨PowerSeries.constantCoeff_X, ?_, ?_⟩
  · intro n
    rw [PowerSeries.coeff_X]
    split_ifs <;> positivity
  · intro n
    rw [insertionRow_affine_X_X]
    simpa only [add_comm (1 : ℝ[X]) X] using isPFPolynomial_X_add_one.splits.pow n

end RealRooted.ExponentialRows
