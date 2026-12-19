module

public import RealRooted.TuranHurwitz.FormalParity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairing a root along opposite formal flows

The denominator has constant coefficient one. We prove the factor identity
by clearing this formal unit and then performing polynomial algebra.
-/

public section

namespace RealRooted.TuranHurwitz

local notation "S" => complexTanhSeries

/-- The disk parameter attached to a root in the paired flow. -/
@[expose] noncomputable def pairedParameter (u r : ℂ) : ℂ :=
  ((1 - r * u) / (u - r)) ^ 2

/-- Clearing the denominator in one root factor of the formal flow. -/
theorem formalFlow_sub_mul_denominator (u r : ℂ) :
    (1 - PowerSeries.C u * S) * (formalFlow u - PowerSeries.C r) =
      PowerSeries.C (u - r) - PowerSeries.C (1 - r * u) * S := by
  have hcancel := PowerSeries.mul_inv_cancel (flowDenominator u) (by simp)
  dsimp [formalFlow, flowDenominator] at hcancel ⊢
  simp only [map_sub, map_one, map_mul]
  linear_combination (PowerSeries.C u - S) * hcancel

/-- Clearing the denominator in the root factor at reversed formal time. -/
theorem reverse_formalFlow_sub_mul_denominator (u r : ℂ) :
    (1 + PowerSeries.C u * S) *
        (PowerSeries.rescale (-1) (formalFlow u) - PowerSeries.C r) =
      PowerSeries.C (u - r) + PowerSeries.C (1 - r * u) * S := by
  have hcancel := PowerSeries.mul_inv_cancel (1 + PowerSeries.C u * S) (by simp)
  rw [rescale_neg_formalFlow]
  simp only [map_sub, map_one, map_mul]
  linear_combination (PowerSeries.C u + S) * hcancel

/-- Pairing one root at opposite formal times gives its quadratic kernel factor. -/
theorem formalFlow_root_pair (u r : ℂ) (hur : u - r ≠ 0) :
    (formalFlow u - PowerSeries.C r) *
        (PowerSeries.rescale (-1) (formalFlow u) - PowerSeries.C r) =
      PowerSeries.C ((u - r) ^ 2) *
        (1 - PowerSeries.C (pairedParameter u r) * S ^ 2) *
          (1 - PowerSeries.C (u ^ 2) * S ^ 2)⁻¹ := by
  let B : PowerSeries ℂ := 1 - PowerSeries.C (u ^ 2) * S ^ 2
  have hcancel := PowerSeries.mul_inv_cancel B (by simp [B])
  have hfactor : B = (1 - PowerSeries.C u * S) * (1 + PowerSeries.C u * S) := by
    simp only [B, map_pow]
    ring
  have heta : PowerSeries.C ((u - r) ^ 2) *
      PowerSeries.C (pairedParameter u r) = PowerSeries.C ((1 - r * u) ^ 2) := by
    rw [← map_mul]
    congr 1
    dsimp [pairedParameter]
    field_simp
  have h₁ := formalFlow_sub_mul_denominator u r
  have h₂ := reverse_formalFlow_sub_mul_denominator u r
  change _ = PowerSeries.C ((u - r) ^ 2) *
    (1 - PowerSeries.C (pairedParameter u r) * S ^ 2) * B⁻¹
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hcancel)
  simp only [map_pow] at heta h₁ h₂ ⊢
  linear_combination
    ((formalFlow u - PowerSeries.C r) * (PowerSeries.rescale (-1) (formalFlow u) -
      PowerSeries.C r)) * hfactor +
    ((1 + PowerSeries.C u * S) * (PowerSeries.rescale (-1) (formalFlow u) -
      PowerSeries.C r)) * h₁ +
    (PowerSeries.C (u - r) - PowerSeries.C (1 - r * u) * S) * h₂ + S ^ 2 * heta -
    (PowerSeries.C (u - r) ^ 2 * (1 - PowerSeries.C (pairedParameter u r) * S ^ 2)) * hcancel

end RealRooted.TuranHurwitz
