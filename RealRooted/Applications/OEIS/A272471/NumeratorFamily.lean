module

public import RealRooted.Applications.OEIS.A272471.ContractDenominator
public import RealRooted.Applications.OEIS.A272471.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.Recurrence.ContractCoefficients
import RealRooted.Recurrence.Uniqueness
import Mathlib.Tactic

/-!
# The A272471 recurrence with an interval of numerators

The rows of A272471 are the coefficients, from rank three on, of
`t(1-t) / ((1-t)(1-t-t³)-xt²(1+t))`. Here we replace the numerator by `t(1-gt)`;
the denominator, hence the four-term recurrence, does not depend on `g`.

* `polynomial g n`: the rows, with `polynomial_one` identifying `g = 1` with A272471.
* `eval_eq_coeff_generatingSeries`: the rows are the coefficients of the rational series.
* `numerator_bounds`: for `3/4 ≤ g ≤ 1` the cofactor numerator satisfies the hypotheses
  of `RealRooted.coeff_sign_pos_of_quadratic_contract`.
* `eval_sign_pos_of_node_of_bounds`: at every algebraic node of `A272471.ContractGeometry`
  the row has the sign `(-1)^j` whenever `g / r` satisfies the contraction bounds.
* `eval_sign_pos_of_node`: this holds uniformly for `3/4 ≤ g ≤ 1`.

The native A272471 results of `A272471.ContractSeries`, `A272471.ContractEvaluation` and
`A272471.ContractRoots` are the case `g = 1`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowQuarticContractFamily.lean`,
`ProofsOeis/Tactic/RowQuarticContractSeries.lean`,
`ProofsOeis/Tactic/RowQuarticContractNumeratorBounds.lean` and
`ProofsOeis/Tactic/RowQuarticContractEvaluation.lean`).
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A272471.Numerator

section Family

open Polynomial

/-- Coefficients, starting at rank three, of the quartic rational series with numerator
`t * (1 - g * t)`. The denominator is independent of `g`. -/
noncomputable def polynomial (g : ℝ) : ℕ → ℝ[X]
  | 0 => C (3 - 2 * g) + X
  | 1 => C (5 - 3 * g) + C (5 - g) * X
  | 2 => C (8 - 5 * g) + C (14 - 5 * g) * X + X ^ 2
  | 3 => C (12 - 8 * g) + C (32 - 14 * g) * X + C (8 - g) * X ^ 2
  | n + 4 => 2 * polynomial g (n + 3) + (-1 + X) * polynomial g (n + 2) +
      (1 + X) * polynomial g (n + 1) - polynomial g n

/-- At `g = 1` the family is the A272471 row family. -/
theorem polynomial_one : polynomial 1 = a272471Polynomial := by
  funext n
  refine sequence_eq_of_same_lag_four_recurrence (P := polynomial 1) (Q := a272471Polynomial)
    (fun _ a b c d ↦ 2 * a + (-1 + X) * b + (1 + X) * c - d) ?_ ?_ ?_ ?_
    (fun _ ↦ rfl) (fun _ ↦ rfl) n <;>
  norm_num [polynomial, a272471Polynomial, map_ofNat]

end Family

open PowerSeries

/-- The extended generating function, whose coefficient at `n+3` is the row `n`. -/
noncomputable def generatingSeries (g x : ℝ) : PowerSeries ℝ :=
  (X * (1 - C g * X)) * (denominator x)⁻¹

/-- The extended series satisfies its defining denominator identity. -/
theorem denominator_mul_generatingSeries (g x : ℝ) :
    denominator x * generatingSeries g x = X * (1 - C g * X) := by
  dsimp [generatingSeries]
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [denominator]), mul_one]

private theorem denominator_eq (x : ℝ) :
    denominator x = 1 - 2 * X + C (1 - x) * X ^ 2 - C (1 + x) * X ^ 3 + X ^ 4 := by
  dsimp [denominator]
  simp only [map_sub, map_add, map_one]
  ring

private theorem coeff_generatingSeries_zero (g x : ℝ) :
    coeff 0 (generatingSeries g x) = 0 := by
  simp [generatingSeries, coeff_zero_eq_constantCoeff_apply]

private theorem coeff_generatingSeries_one (g x : ℝ) :
    coeff 1 (generatingSeries g x) = 1 := by
  have h := congrArg (coeff 1) (denominator_mul_generatingSeries g x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul,
    coeff_generatingSeries_zero] at h
  linarith

private theorem coeff_generatingSeries_two (g x : ℝ) :
    coeff 2 (generatingSeries g x) = 2 - g := by
  have h := congrArg (coeff 2) (denominator_mul_generatingSeries g x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul,
    coeff_generatingSeries_zero, coeff_generatingSeries_one] at h
  linarith

private theorem coeff_generatingSeries_three (g x : ℝ) :
    coeff 3 (generatingSeries g x) = 3 - 2 * g + x := by
  have h := congrArg (coeff 3) (denominator_mul_generatingSeries g x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul,
    coeff_generatingSeries_zero, coeff_generatingSeries_one, coeff_generatingSeries_two] at h
  linarith

private theorem coeff_generatingSeries_add_four (g x : ℝ) (n : ℕ) :
    coeff (n + 4) (generatingSeries g x) = 2 * coeff (n + 3) (generatingSeries g x) +
      (x - 1) * coeff (n + 2) (generatingSeries g x) +
      (1 + x) * coeff (n + 1) (generatingSeries g x) - coeff n (generatingSeries g x) := by
  have h := congrArg (coeff (n + 4)) (denominator_mul_generatingSeries g x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul] at h
  linarith

/-- The rational generating function has the four seeds and the recurrence of the rows,
with a three-place offset. -/
theorem eval_eq_coeff_generatingSeries (g : ℝ) (n : ℕ) (x : ℝ) :
    (polynomial g n).eval x = coeff (n + 3) (generatingSeries g x) := by
  have h3 := coeff_generatingSeries_three g x
  have h4 := coeff_generatingSeries_add_four g x 0
  have h5 := coeff_generatingSeries_add_four g x 1
  have h6 := coeff_generatingSeries_add_four g x 2
  simp only [Nat.reduceAdd, coeff_generatingSeries_zero, coeff_generatingSeries_one,
    coeff_generatingSeries_two, coeff_generatingSeries_three, zero_add] at h4 h5 h6
  refine sequence_eq_of_same_lag_four_recurrence
    (P := fun k ↦ (polynomial g k).eval x)
    (Q := fun k ↦ coeff (k + 3) (generatingSeries g x))
    (fun (_ : ℕ) (a b c d : ℝ) ↦ 2 * a + (x - 1) * b + (1 + x) * c - d)
    ?_ ?_ ?_ ?_ ?_ ?_ n
  · simpa [polynomial] using h3.symm
  · simp only [polynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Nat.reduceAdd]
    rw [h4]
    ring
  · simp only [polynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Nat.reduceAdd]
    rw [h5, h4]
    ring
  · simp only [polynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Nat.reduceAdd]
    rw [h6, h5, h4]
    ring
  · intro k
    simp only [polynomial, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  · intro k
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      coeff_generatingSeries_add_four g x (k + 3)

/-- The whole numerator interval satisfies the cofactor contraction bounds. -/
theorem numerator_bounds {g r : ℝ} (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1)
    (hr : 49 / 40 < r) :
    1 / r ^ 4 ≤ g / r ∧ g / r ≤ 1 ∧ 0 < g / r := by
  have hr0 : 0 < r := by linarith
  have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 49 / 40) hr.le 3
  have hproduct : 1 ≤ g * r ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg0) (pow_nonneg hr0.le 3)]
  refine ⟨?_, (div_le_one hr0).mpr (by linarith), div_pos (by linarith) hr0⟩
  calc
    1 / r ^ 4 ≤ (g * r ^ 3) / r ^ 4 :=
      div_le_div_of_nonneg_right hproduct (pow_nonneg hr0.le 4)
    _ = g / r := by field_simp

/-- Every admissible algebraic node has the expected strict evaluation sign, for all row
indices including zero, provided the cofactor numerator `g / r` satisfies the contraction
bounds of `RealRooted.coeff_sign_pos_of_quadratic_contract`. -/
theorem eval_sign_pos_of_node_of_bounds {g θ r p x : ℝ}
    (hr : 1 < r) (hp2 : 2 < p) (hp3 : p < 3)
    (hbq : 1 / r ^ 4 ≤ g / r) (hq1 : g / r ≤ 1) (hq0 : 0 < g / r)
    (hroot : coefficientPolynomial (r ^ 2) p = 0)
    (hx : x = (p - 1) ^ 2 - (r ^ 2 + 1 / r ^ 2))
    (hp : p = 2 * Real.cos θ * r)
    (hc0 : 0 < Real.cos θ) (hc1 : Real.cos θ < 1)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (n j : ℕ) (hnode : ((n + 3 : ℕ) : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (polynomial g n).eval x := by
  have hr0 : 0 < r := by linarith
  obtain ⟨ha, hb, hab, _, _, _⟩ := contraction_parameters hr hp2 hp3 (by nlinarith)
  let F := C r * rescale (1 / r) (generatingSeries g x)
  have hfact := denominator_rescale_eq hr0.ne' hroot hx
  rw [show p / r = 2 * Real.cos θ by rw [hp]; field_simp] at hfact
  have hF : (1 - C (2 * Real.cos θ) * X + X ^ 2) *
      (1 + C ((p - 2) / r) * X + C (1 / r ^ 4) * X ^ 2) * F =
        X * (1 - C (g / r) * X) := by
    have hrr : C r * C (1 / r) = (1 : PowerSeries ℝ) := by
      rw [← map_mul, mul_one_div_cancel hr0.ne', map_one]
    have hgr : C (g / r) = C g * C (1 / r) := by rw [← map_mul, mul_one_div]
    have hrC : rescale (1 / r) (C g) = C g := by
      ext n
      by_cases hn : n = 0 <;> simp [coeff_rescale, coeff_C, hn]
    have h := congrArg (rescale (1 / r)) (denominator_mul_generatingSeries g x)
    generalize C (2 * Real.cos θ) = k at hfact ⊢
    simp only [map_mul, map_sub, map_one, rescale_X, hfact, hrC] at h
    dsimp only [F]
    rw [hgr]
    linear_combination C r * h + (X * (1 - C g * C (1 / r) * X)) * hrr
  have hpos := coeff_sign_pos_of_quadratic_contract ha hb hc0 hc1 hab hbq hq1 hq0
    hF hθ0 hθπ (by lia : 2 ≤ n + 3) hnode
  rw [show coeff (n + 3) F = r * (1 / r) ^ (n + 3) * (polynomial g n).eval x by
    simp only [F, coeff_C_mul, coeff_rescale, ← eval_eq_coeff_generatingSeries]
    ring] at hpos
  refine (mul_pos_iff_of_pos_left (by positivity : 0 < r * (1 / r) ^ (n + 3))).mp ?_
  convert hpos using 1
  ring

/-- Every admissible algebraic node has the expected strict evaluation sign, for all row
indices including zero and uniformly over the numerator interval. -/
theorem eval_sign_pos_of_node {g θ r p x : ℝ}
    (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) (hradius : 49 / 40 < r)
    (hp2 : 2 < p) (hp3 : p < 3)
    (hroot : coefficientPolynomial (r ^ 2) p = 0)
    (hx : x = (p - 1) ^ 2 - (r ^ 2 + 1 / r ^ 2))
    (hp : p = 2 * Real.cos θ * r)
    (hc0 : 0 < Real.cos θ) (hc1 : Real.cos θ < 1)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (n j : ℕ) (hnode : ((n + 3 : ℕ) : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (polynomial g n).eval x := by
  obtain ⟨hbq, hq1, hq0⟩ := numerator_bounds hg0 hg1 hradius
  exact eval_sign_pos_of_node_of_bounds (by linarith) hp2 hp3 hbq hq1 hq0 hroot hx hp hc0 hc1
    hθ0 hθπ n j hnode

end RealRooted.Applications.OEIS.A272471.Numerator
