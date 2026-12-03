module

public import RealRooted.Applications.OEIS.A272471.Recurrence
public import RealRooted.Applications.OEIS.A272471.ContractGeometry
public import RealRooted.Applications.OEIS.A272471.ContractSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Recurrence.ContractCoefficients
import Mathlib.Tactic

/-!
# Uniform signs for A272471 at its algebraic nodes

We apply the general contracting-cofactor criterion to the denominator factorization
in the unpublished manuscript «A272471 — a short proof for every row» (refereed
version, December 2026). The estimate starts at the first native row.
-/

public section

namespace RealRooted.Applications.OEIS.A272471

open PowerSeries

private theorem rescale_C_eq (r a : ℝ) : rescale r (C a) = C a := by
  ext n
  by_cases hn : n = 0 <;> simp [coeff_rescale, coeff_C, hn]

/-- The branch equation factors the rescaled generating-function denominator
into its oscillatory quadratic and contracting cofactor. -/
theorem denominator_rescale_eq {r p x : ℝ} (hr : r ≠ 0)
    (hroot : coefficientPolynomial (r ^ 2) p = 0)
    (hx : x = (p - 1) ^ 2 - (r ^ 2 + 1 / r ^ 2)) :
    rescale (1 / r) (denominator x) =
      (1 - C (p / r) * X + X ^ 2) *
        (1 + C ((p - 2) / r) * X + C (1 / r ^ 4) * X ^ 2) := by
  have h2 : (1 - x) / r ^ 2 = 1 + 1 / r ^ 4 - (p / r) * ((p - 2) / r) := by
    rw [hx]
    field_simp
    ring
  have h3 : -(1 + x) / r ^ 3 = (p - 2) / r - (p / r) * (1 / r ^ 4) := by
    rw [hx]
    dsimp [coefficientPolynomial] at hroot
    field_simp
    nlinarith [hroot]
  have heq : denominator x =
      1 - 2 * X + C (1 - x) * X ^ 2 - C (1 + x) * X ^ 3 + X ^ 4 := by
    dsimp [denominator]
    simp only [map_sub, map_add, map_one]
    ring
  calc
    rescale (1 / r) (denominator x) =
        1 - C (2 / r) * X + C ((1 - x) / r ^ 2) * X ^ 2 +
          C (-(1 + x) / r ^ 3) * X ^ 3 + C (1 / r ^ 4) * X ^ 4 := by
      rw [heq]
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow,
        rescale_X, rescale_C_eq, div_eq_mul_inv, map_neg]
      ring_nf
      simp only [map_pow]
      ring
    _ = _ := by
      rw [h2, h3]
      simp only [map_add, map_sub, map_mul, map_one, div_eq_mul_inv, map_ofNat]
      ring

/-- Every admissible algebraic node has the expected strict evaluation sign,
for all native row indices including zero. -/
theorem eval_sign_pos_of_node {θ r p x : ℝ}
    (hr : 1 < r) (hp2 : 2 < p) (hp3 : p < 3)
    (hroot : coefficientPolynomial (r ^ 2) p = 0)
    (hx : x = (p - 1) ^ 2 - (r ^ 2 + 1 / r ^ 2))
    (hp : p = 2 * Real.cos θ * r)
    (hc0 : 0 < Real.cos θ) (hc1 : Real.cos θ < 1)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (n j : ℕ) (hnode : ((n + 3 : ℕ) : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (a272471Polynomial n).eval x := by
  have hr0 : 0 < r := by linarith
  have hpr : p < 2 * r := by nlinarith
  obtain ⟨ha, hb, hab, hbq, hq1, hq0⟩ := contraction_parameters hr hp2 hp3 hpr
  let F := C r * rescale (1 / r) (generatingSeries x)
  have hfact := denominator_rescale_eq hr0.ne' hroot hx
  have hcp : p / r = 2 * Real.cos θ := by rw [hp]; field_simp
  rw [hcp] at hfact
  have hF : (1 - C (2 * Real.cos θ) * X + X ^ 2) *
      (1 + C ((p - 2) / r) * X + C (1 / r ^ 4) * X ^ 2) * F =
        X * (1 - C (1 / r) * X) := by
    rw [← hfact]
    calc
      _ = C r * rescale (1 / r) (denominator x * generatingSeries x) := by
        rw [map_mul]
        dsimp [F]
        ring
      _ = X * (1 - C (1 / r) * X) := by
        rw [denominator_mul_generatingSeries]
        simp only [map_mul, map_sub, map_one, rescale_X]
        have hrr : C r * C (1 / r) = (1 : PowerSeries ℝ) := by
          rw [← map_mul, mul_one_div_cancel hr0.ne', map_one]
        calc
          _ = (C r * C (1 / r)) * (X * (1 - C (1 / r) * X)) := by ring
          _ = _ := by rw [hrr, one_mul]
  have hpos := coeff_sign_pos_of_quadratic_contract ha hb hc0 hc1 hab hbq hq1 hq0
    hF hθ0 hθπ (by lia : 2 ≤ n + 3) hnode
  have heq : coeff (n + 3) F = r * (1 / r) ^ (n + 3) *
      (a272471Polynomial n).eval x := by
    simp only [F, coeff_C_mul, coeff_rescale, ← eval_eq_coeff_generatingSeries]
    ring
  rw [heq] at hpos
  have hfactor : 0 < r * (1 / r) ^ (n + 3) := by positivity
  have hmul : 0 < (r * (1 / r) ^ (n + 3)) *
      ((-1 : ℝ) ^ j * (a272471Polynomial n).eval x) := by
    convert hpos using 1; ring
  exact (mul_pos_iff_of_pos_left hfactor).mp hmul

end RealRooted.Applications.OEIS.A272471
