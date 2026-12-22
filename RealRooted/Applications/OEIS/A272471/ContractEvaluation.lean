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
  have hA : C r * C (1 / r) = (1 : ℝ⟦X⟧) := by
    rw [← map_mul, mul_one_div_cancel hr, map_one]
  have e1 : C (p / r) = C p * C (1 / r) := by rw [← map_mul, mul_one_div]
  have e2 : C ((p - 2) / r) = (C p - 2) * C (1 / r) := by
    rw [← map_ofNat C 2, ← map_sub, ← map_mul, ← mul_one_div]
  have e3 : C (1 / r ^ 4) = C (1 / r) ^ 4 := by rw [← map_pow, one_div_pow]
  have hx' : C x = (C p - 1) ^ 2 - (C r ^ 2 + C (1 / r) ^ 2) := by
    rw [hx, ← one_div_pow]
    simp only [map_sub, map_add, map_pow, map_one]
  have hroot' := congrArg (C : ℝ →+* ℝ⟦X⟧) hroot
  simp only [coefficientPolynomial, map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero,
    map_one] at hroot'
  rw [e1, e2, e3]
  simp only [denominator, map_sub, map_mul, map_add, map_one, map_pow, rescale_X, rescale_C_eq,
    hx']
  generalize C (1 / r) = A at hA ⊢
  generalize C r = s at hA hroot' ⊢
  generalize C p = P at hroot' ⊢
  linear_combination (-(A ^ 5) * X ^ 3) * hroot' + X ^ 2 * (A * s + 1) * (A ^ 3 * P ^ 2 * X +
    A ^ 3 * P * X * s ^ 2 - 2 * A ^ 3 * P * X - 3 * A ^ 3 * X * s ^ 2 + 2 * A ^ 3 * X +
    A * P * X - 2 * A * X + 1) * hA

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
  obtain ⟨ha, hb, hab, hbq, hq1, hq0⟩ := contraction_parameters hr hp2 hp3 (by nlinarith)
  let F := C r * rescale (1 / r) (generatingSeries x)
  have hfact := denominator_rescale_eq hr0.ne' hroot hx
  rw [show p / r = 2 * Real.cos θ by rw [hp]; field_simp] at hfact
  have hF : (1 - C (2 * Real.cos θ) * X + X ^ 2) *
      (1 + C ((p - 2) / r) * X + C (1 / r ^ 4) * X ^ 2) * F =
        X * (1 - C (1 / r) * X) := by
    have hrr : C r * C (1 / r) = (1 : PowerSeries ℝ) := by
      rw [← map_mul, mul_one_div_cancel hr0.ne', map_one]
    have h := congrArg (rescale (1 / r)) (denominator_mul_generatingSeries x)
    generalize C (2 * Real.cos θ) = k at hfact ⊢
    simp only [map_mul, map_sub, map_one, rescale_X, hfact] at h
    dsimp only [F]
    linear_combination C r * h + (X * (1 - C (1 / r) * X)) * hrr
  have hpos := coeff_sign_pos_of_quadratic_contract ha hb hc0 hc1 hab hbq hq1 hq0
    hF hθ0 hθπ (by lia : 2 ≤ n + 3) hnode
  rw [show coeff (n + 3) F = r * (1 / r) ^ (n + 3) * (a272471Polynomial n).eval x by
    simp only [F, coeff_C_mul, coeff_rescale, ← eval_eq_coeff_generatingSeries]
    ring] at hpos
  refine (mul_pos_iff_of_pos_left (by positivity : 0 < r * (1 / r) ^ (n + 3))).mp ?_
  convert hpos using 1
  ring

end RealRooted.Applications.OEIS.A272471
