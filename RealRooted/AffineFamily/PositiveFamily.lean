module

public import RealRooted.AffineFamily.Basic
public import RealRooted.ObreschkoffContinuity
import RealRooted.Linear

/-!
# Affine family: positive-family packaging

The affine two-parameter family induces a one-parameter
`PosComboRealRooted` certificate.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

theorem posComboRealRooted_of_affine_family {f g : ℝ[X]}
    (h :
      ∀ {s t : ℝ}, 0 < s → 0 < t →
        ((((C s * X + C t) * f) + g) ≠ 0 ∧ (((C s * X + C t) * f) + g).Splits))
    {t : ℝ} (ht : 0 < t) :
    PosComboRealRooted (C t * f + g) (X * f) := by
  intro lam μ hlam hμ
  have hC : C lam * C (μ / lam) = C μ := by rw [← C_mul, mul_div_cancel₀ _ hlam.ne']
  obtain ⟨h1, h2⟩ := h (s := μ / lam) (by positivity) ht
  convert isRealRooted_C_mul h1 h2 hlam.ne' using 3 <;> linear_combination (-(X * f)) * hC

end RealRooted
