module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness of normalized formal first-order equations

Invertible formal series allow a Wronskian proof of uniqueness, avoiding
coefficient recursions or analytic initial-value theorems.
-/

public section

namespace RealRooted.TuranHurwitz

/-- Unit solutions of a common first-order formal equation with the same constant term agree. -/
theorem eq_of_mul_derivative_eq {A : Type*} [CommRing A] [HasUniqueDiv A]
    {U V f g : PowerSeries A} (hU : IsUnit U) (hg : IsUnit g)
    (hf : U * PowerSeries.derivative f = V * f)
    (hgdiff : U * PowerSeries.derivative g = V * g)
    (hconst : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  obtain ⟨u, rfl⟩ := hg
  set w : PowerSeries A := ↑u⁻¹ with hw
  have hQ : PowerSeries.derivative (f * w) = 0 := by
    rw [PowerSeries.derivative.leibniz, hw, PowerSeries.derivative_inv]
    simp only [smul_eq_mul]
    apply hU.mul_left_cancel
    linear_combination w * hf - f * w ^ 2 * hgdiff - V * f * w * u.mul_inv
  have heq : f * w = 1 := PowerSeries.derivative.ext (by rw [hQ, PowerSeries.derivative_one])
    (by rw [map_mul, hconst, ← map_mul, hw, u.mul_inv, map_one])
  linear_combination (u : PowerSeries A) * heq - f * u.mul_inv

end RealRooted.TuranHurwitz
