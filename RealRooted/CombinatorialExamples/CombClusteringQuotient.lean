/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CombClustering
import Mathlib.Tactic

/-!
# The normalized quartic in the cap-five comb denominator

We turn the downward division in the unpublished cap-five proof in
[RealRooted #2648](https://github.com/PerAlexandersson/RealRooted/issues/2648)
into an exposed polynomial quotient. The scalar branch equation implies the
polynomial and formal-series denominator factorizations, and hence the exact
Chebyshev convolution and real sine expansion for every row.

Branch existence and its Schur inequalities remain separate obligations.
`CombClusteringSchur` supplies the pole and inverse-series bounds once these
inequalities are established for `fiveNormalizedQuotient`.
-/

@[expose] public section

open Polynomial

namespace RealRooted.CombClustering

/-- The quartic quotient of the rescaled cap-five denominator before normalization. -/
noncomputable def fiveQuotient (r c : ℝ) : ℝ[X] :=
  let a₄ := r ^ 6
  let a₃ := 6 * r ^ 5 + 2 * c * a₄
  let a₂ := 11 * r ^ 4 + 2 * c * a₃ - a₄
  let a₁ := 8 * r ^ 3 + 2 * c * a₂ - a₃
  let a₀ := 4 * r ^ 2 + 2 * c * a₁ - a₂
  C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4

/-- The normalized quotient has constant coefficient one on the positive branch. -/
noncomputable def fiveNormalizedQuotient (r c : ℝ) : ℝ[X] :=
  C ((fiveQuotient r c).coeff 0)⁻¹ * fiveQuotient r c

/-- The downward quotient recurrence gives the exact division remainder. -/
theorem fiveQuotient_eval_division (r c u : ℝ) :
    (fiveQuotient r c).coeff 0 * (1 - r * u) + r * u * (kernel 5).eval (r * u) =
      (1 - 2 * c * u + u ^ 2) * (fiveQuotient r c).eval u +
        u * (r + (2 * c - r) * (fiveQuotient r c).coeff 0 -
          (fiveQuotient r c).coeff 1) := by
  convert five_denominator_division r c u using 1 <;>
    norm_num only [fiveQuotient, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C,
      eval_add, eval_mul, eval_C, eval_X, eval_pow, mul_zero, mul_one, add_zero, zero_add,
      ite_true, ite_false]

/-- The quotient is in the quartic degree box for every pair of parameters. -/
theorem natDegree_fiveQuotient_le (r c : ℝ) : (fiveQuotient r c).natDegree ≤ 4 := by
  unfold fiveQuotient
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ?_))
  · refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ?_))
    · refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ?_))
      · refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; norm_num) ?_)
        exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; norm_num)
      · rw [natDegree_X_pow]; norm_num
    · rw [natDegree_X_pow]; norm_num
  · rw [natDegree_X_pow]

/-- Normalization preserves the quartic degree bound. -/
theorem natDegree_fiveNormalizedQuotient_le (r c : ℝ) :
    (fiveNormalizedQuotient r c).natDegree ≤ 4 :=
  (natDegree_C_mul_le _ _).trans (natDegree_fiveQuotient_le r c)

/-- A nonzero normalizing coefficient gives constant coefficient one. -/
theorem coeff_zero_fiveNormalizedQuotient {r c : ℝ}
    (h : (fiveQuotient r c).coeff 0 ≠ 0) :
    (fiveNormalizedQuotient r c).coeff 0 = 1 := by
  rw [fiveNormalizedQuotient, coeff_C_mul, inv_mul_cancel₀ h]

/-- The scalar branch equation removes the remainder and factors the whole denominator. -/
theorem five_denominator_factorization {r c : ℝ}
    (hzero : (fiveQuotient r c).coeff 0 ≠ 0)
    (hbranch : r + (2 * c - r) * (fiveQuotient r c).coeff 0 -
      (fiveQuotient r c).coeff 1 = 0) :
    1 - C r * X + C ((fiveQuotient r c).coeff 0)⁻¹ * (C r * X) *
      (kernel 5).comp (C r * X) =
        (1 - C (2 * c) * X + X ^ 2) * fiveNormalizedQuotient r c := by
  apply Polynomial.funext
  intro u
  simp only [eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow, eval_comp,
    fiveNormalizedQuotient]
  have hd := fiveQuotient_eval_division r c u
  rw [hbranch, mul_zero, add_zero] at hd
  field_simp [hzero]
  linear_combination hd

/-- The branch equation identifies every comb row with the normalized quotient convolution. -/
theorem polynomial_five_eval_eq_chebyshev_sum {r c : ℝ}
    (hzero : (fiveQuotient r c).coeff 0 ≠ 0)
    (hbranch : r + (2 * c - r) * (fiveQuotient r c).coeff 0 -
      (fiveQuotient r c).coeff 1 = 0) (n : ℕ) :
    r ^ n * (polynomial 5 n).eval (-((fiveQuotient r c).coeff 0)⁻¹) =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j ((fiveNormalizedQuotient r c : PowerSeries ℝ)⁻¹) *
          ToeplitzPerturbation.chebU c (n - j) := by
  apply row_eval_eq_chebyshev_sum (kernel 5) _ r c
    (fiveNormalizedQuotient r c : PowerSeries ℝ)
  · exact coeff_zero_fiveNormalizedQuotient hzero
  · have hrescale (p : ℝ[X]) : PowerSeries.rescale r (p : PowerSeries ℝ) =
        (p.comp (C r * X) : PowerSeries ℝ) := by
      ext j
      simp only [PowerSeries.coeff_rescale, Polynomial.coeff_coe, comp_C_mul_X_coeff]
      ring
    have he := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ))
      (five_denominator_factorization hzero hbranch)
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] at he
    rw [show (1 - PowerSeries.X - PowerSeries.C (-((fiveQuotient r c).coeff 0)⁻¹) *
      (kernel 5 : PowerSeries ℝ) * PowerSeries.X) =
        ((1 - X - C (-((fiveQuotient r c).coeff 0)⁻¹) * kernel 5 * X : ℝ[X]) :
          PowerSeries ℝ) by simp only [Polynomial.coe_sub, Polynomial.coe_one,
          Polynomial.coe_X, Polynomial.coe_mul, Polynomial.coe_C], hrescale]
    simp only [sub_comp, one_comp, X_comp, mul_comp, C_comp]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_neg, map_neg]
    linear_combination he

/-- The real sine expansion of the cap-five row holds at every angular parameter on a branch. -/
theorem polynomial_five_eval_mul_sin {r θ : ℝ}
    (hzero : (fiveQuotient r (Real.cos θ)).coeff 0 ≠ 0)
    (hbranch : r + (2 * Real.cos θ - r) * (fiveQuotient r (Real.cos θ)).coeff 0 -
      (fiveQuotient r (Real.cos θ)).coeff 1 = 0) (n : ℕ) :
    r ^ n * (polynomial 5 n).eval (-((fiveQuotient r (Real.cos θ)).coeff 0)⁻¹) *
      Real.sin θ = ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j ((fiveNormalizedQuotient r (Real.cos θ) : PowerSeries ℝ)⁻¹) *
          Real.sin (((n : ℝ) + 1 - j) * θ) := by
  rw [polynomial_five_eval_eq_chebyshev_sum hzero hbranch, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc, ToeplitzPerturbation.chebU_mul_sin]
  have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [Nat.cast_sub hjn]
  congr 3
  ring

/-- The leading quotient coefficient is `r⁶`. -/
theorem coeff_fiveQuotient_four (r c : ℝ) : (fiveQuotient r c).coeff 4 = r ^ 6 := by
  norm_num only [fiveQuotient, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C,
    mul_zero, mul_one, add_zero, zero_add, ite_true, ite_false]

/-- At every nonzero radius the quotient has degree exactly four. -/
theorem natDegree_fiveQuotient {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    (fiveQuotient r c).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_fiveQuotient_le r c)
  rw [coeff_fiveQuotient_four]
  exact pow_ne_zero _ hr

/-- Normalization keeps all four quotient roots at every nonzero radius. -/
theorem natDegree_fiveNormalizedQuotient {r c : ℝ} (hr : r ≠ 0)
    (hzero : (fiveQuotient r c).coeff 0 ≠ 0) :
    (fiveNormalizedQuotient r c).natDegree = 4 := by
  rw [fiveNormalizedQuotient, natDegree_C_mul (inv_ne_zero hzero), natDegree_fiveQuotient hr]

end RealRooted.CombClustering
