module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import RealRooted.BrandenLeite.AffineNegativePower
import RealRooted.BrandenLeite.AffineNegativePowerRecurrence
import RealRooted.BrandenLeite.RecurrenceContinuity

/-! Coefficientwise limits of canonical affine negative powers. -/

public section

open Filter Topology Polynomial

namespace RealRooted.BrandenLeite

/-- Canonical negative-power coefficient rows vary coefficientwise
continuously with the real exponent and both denominator power series. -/
theorem tendsto_coeff_affineNegativePowerCoeff
    {ι : Type*} {l : Filter ι}
    {κ : ι → ℝ} {κ₀ : ℝ}
    {Q B : ι → PowerSeries ℝ} {Q₀ B₀ : PowerSeries ℝ}
    (hQzero : ∀ t, PowerSeries.constantCoeff (Q t) = 1)
    (hBzero : ∀ t, PowerSeries.constantCoeff (B t) = 0)
    (hQ₀zero : PowerSeries.constantCoeff Q₀ = 1)
    (hB₀zero : PowerSeries.constantCoeff B₀ = 0)
    (hκ : Tendsto κ l (𝓝 κ₀))
    (hQ : ∀ k, Tendsto (fun t => PowerSeries.coeff k (Q t)) l
      (𝓝 (PowerSeries.coeff k Q₀)))
    (hB : ∀ k, Tendsto (fun t => PowerSeries.coeff k (B t)) l
      (𝓝 (PowerSeries.coeff k B₀)))
    (n i : ℕ) :
    Tendsto (fun t => (affineNegativePowerCoeff (κ t) (Q t) (B t) n).coeff i)
      l (𝓝 ((affineNegativePowerCoeff κ₀ Q₀ B₀ n).coeff i)) := by
  let G (Q B : PowerSeries ℝ) (k j : ℕ) : ℝ :=
    (C (PowerSeries.coeff k Q) - X * C (PowerSeries.coeff k B)).coeff j
  refine tendsto_of_negative_power_coefficient_recurrence
    (p := fun t n i => (affineNegativePowerCoeff (κ t) (Q t) (B t) n).coeff i)
    (p₀ := fun n i => (affineNegativePowerCoeff κ₀ Q₀ B₀ n).coeff i)
    (h := fun t => G (Q t) (B t)) (h₀ := G Q₀ B₀) hκ
    (fun k j => ?_) (fun j => ?_)
    (fun t m j => coeff_affineNegativePowerCoeff_recurrence
      (κ t) (Q t) (B t) (hQzero t) (hBzero t) m j)
    (coeff_affineNegativePowerCoeff_recurrence κ₀ Q₀ B₀ hQ₀zero hB₀zero) n i
  · rcases j with _ | _ | j <;> simp [G, hQ k, (hB k).neg, Polynomial.coeff_X,
      tendsto_const_nhds]
  · simpa only [affineNegativePowerCoeff_zero _ _ _ (hQzero _) (hBzero _),
      affineNegativePowerCoeff_zero _ _ _ hQ₀zero hB₀zero] using tendsto_const_nhds

end RealRooted.BrandenLeite
