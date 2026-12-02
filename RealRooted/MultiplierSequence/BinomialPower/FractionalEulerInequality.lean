module

public import RealRooted.MultiplierSequence.BinomialPower.FractionalEuler
public import RealRooted.MultiplierSequence.BinomialPower.FractionalEulerKernel
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# The fractional Euler energy inequality for polynomials

We prove the polynomial case of Kabluchko–Marynych (2026), arXiv:2611.40129,
Lemma 2.1. Finite polynomial induction justifies exchanging the compensated
exponential integral with any polynomial linear functional. We apply this to
the weighted pairing with `v`, then use the dilation contraction and the
orthogonality to `Dv`. The two endpoints follow by integration by parts.
-/

public section

open Polynomial MeasureTheory Set Real

noncomputable section

namespace RealRooted.BinomialPower

/-- The compensated exponential diagonal is the dilation remainder in equation
(6) of Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1. -/
theorem diagonalOperator_compensated_exp (p : ℝ[X]) (h : ℝ) :
    diagonalOperator (fun k => exp (-((k : ℝ) * h)) - 1 + (k : ℝ) * h) p =
      p.comp (C (exp (-h)) * X) - p + C h * theta p := by
  ext k
  rw [coeff_diagonalOperator, coeff_add, coeff_sub, comp_C_mul_X_coeff,
    coeff_C_mul, coeff_theta, ← Real.exp_nat_mul]
  simp only [mul_neg]
  ring

private theorem apply_diagonalOperator_monomial (L : ℝ[X] →ₗ[ℝ] ℝ)
    (γ : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    L (diagonalOperator γ (monomial n a)) = γ n * L (monomial n a) := by
  rw [diagonalOperator_monomial,
    show monomial n (γ n * a) = γ n • monomial n a by
      rw [smul_monomial, smul_eq_mul], map_smul, smul_eq_mul]

/-- Equation (6) of Kabluchko–Marynych (2026), arXiv:2611.40129, remains valid
after applying any real linear functional on polynomials. Integrability is
proved simultaneously by finite polynomial induction. -/
theorem integral_compensated_diagonal (L : ℝ[X] →ₗ[ℝ] ℝ) {s : ℝ}
    (hs : 1 < s) (hs2 : s < 2) (p : ℝ[X]) :
    IntegrableOn (fun h =>
      L (diagonalOperator (fun k => exp (-((k : ℝ) * h)) - 1 + (k : ℝ) * h) p) *
        h ^ (-1 - s)) (Ioi 0) ∧
      (∫ h in Ioi (0 : ℝ),
        L (diagonalOperator (fun k => exp (-((k : ℝ) * h)) - 1 + (k : ℝ) * h) p) *
          h ^ (-1 - s)) = fractionalEulerConstant s * L (fractionalEuler s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [diagonalOperator_add, map_add, add_mul]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [integral_add hp.1 hq.1, hp.2, hq.2]
    simp only [fractionalEuler, diagonalOperator_add, map_add]
    ring
  | monomial n a =>
    simp only [apply_diagonalOperator_monomial]
    have heq (h : ℝ) :
        (exp (-((n : ℝ) * h)) - 1 + (n : ℝ) * h) * L (monomial n a) * h ^ (-1 - s) =
          ((exp (-((n : ℝ) * h)) - 1 + (n : ℝ) * h) * h ^ (-1 - s)) *
            L (monomial n a) := by ring
    simp_rw [heq]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero, sub_self, add_zero,
        integral_zero, fractionalEuler, diagonalOperator_monomial,
        Real.zero_rpow (by linarith : s ≠ 0), map_zero, mul_zero,
        integrableOn_zero, true_and]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      refine ⟨(integrableOn_exp_neg_mul_sub_one_add_mul hs hs2 hn0).mul_const _, ?_⟩
      rw [integral_mul_const, integral_exp_neg_mul_sub_one_add_mul s hn0,
        fractionalEuler, apply_diagonalOperator_monomial]
      ring

/-- The compensated integral representation (6) in Kabluchko–Marynych (2026),
arXiv:2611.40129, Lemma 2.1, evaluated at an arbitrary real point. -/
theorem fractionalEulerConstant_mul_eval_eq_integral (p : ℝ[X]) (x : ℝ) {s : ℝ}
    (hs : 1 < s) (hs2 : s < 2) :
    fractionalEulerConstant s * (fractionalEuler s p).eval x =
      ∫ h in Ioi (0 : ℝ),
        (p.eval (exp (-h) * x) - p.eval x + h * (theta p).eval x) * h ^ (-1 - s) := by
  have h := integral_compensated_diagonal (Polynomial.leval x) hs hs2 p
  simpa only [diagonalOperator_compensated_exp, leval_apply, eval_add, eval_sub,
    eval_comp, eval_mul, eval_C, eval_X] using h.2.symm

private def weightedIntegral (v : ℝ[X]) (h0 : v.eval 0 = 0) (r : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in 0..r, v.eval x * p.eval x / x
  map_add' p q := by
    simp only [eval_add, mul_add, add_div]
    exact intervalIntegral.integral_add
      (intervalIntegrable_eval_mul_eval_div h0 p 0 r)
      (intervalIntegrable_eval_mul_eval_div h0 q 0 r)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring

private theorem weightedIntegral_compensated_exp_nonpos {v : ℝ[X]} {r : ℝ}
    (hr : 0 ≤ r) (h0 : v.eval 0 = 0) (hv : v.eval r = 0) {h : ℝ} (hh : 0 < h) :
    weightedIntegral v h0 r
      (diagonalOperator (fun k => exp (-((k : ℝ) * h)) - 1 + (k : ℝ) * h) v) ≤ 0 := by
  rw [diagonalOperator_compensated_exp, map_add, map_sub]
  have heq : weightedIntegral v h0 r (C h * theta v) =
      h * (∫ x in 0..r, v.eval x * (theta v).eval x / x) := by
    change (∫ x in 0..r, v.eval x * (C h * theta v).eval x / x) = _
    simp only [eval_mul, eval_C]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [heq, integral_eval_mul_theta_div_eq_zero h0 hv, mul_zero, add_zero]
  have hscale := integral_eval_dilate_sub_mul_div_nonpos h0 hr (exp_pos (-h))
    (exp_le_one_iff.mpr (by linarith : -h ≤ 0))
  have hsub := intervalIntegral.integral_sub
    (intervalIntegrable_eval_mul_eval_div h0 (v.comp (C (exp (-h)) * X)) 0 r)
    (intervalIntegrable_eval_mul_eval_div h0 v 0 r)
  change (∫ x in 0..r, v.eval x * (v.comp (C (exp (-h)) * X)).eval x / x) -
    (∫ x in 0..r, v.eval x * v.eval x / x) ≤ 0
  rw [← hsub]
  convert hscale using 1
  congr 1
  funext x
  simp only [eval_comp, eval_mul, eval_C, eval_X]
  ring

/-- The polynomial case of Kabluchko–Marynych (2026), arXiv:2611.40129,
Lemma 2.1: if `v(0) = v(r) = 0` and `1 ≤ s ≤ 2`, then
`∫₀ʳ v(x) D^s v(x) dx/x ≤ 0`. -/
theorem integral_eval_mul_fractionalEuler_nonpos {v : ℝ[X]} {r s : ℝ}
    (hr : 0 < r) (h0 : v.eval 0 = 0) (hv : v.eval r = 0)
    (hs : 1 ≤ s) (hs2 : s ≤ 2) :
    (∫ x in 0..r, v.eval x * (fractionalEuler s v).eval x / x) ≤ 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [integral_eval_mul_fractionalEuler_one h0 hv]
  rcases hs2.eq_or_lt with rfl | hs2
  · exact integral_eval_mul_fractionalEuler_two_nonpos hr.le hv
  have hrepr := integral_compensated_diagonal (weightedIntegral v h0 r) hs hs2 v
  have hnonpos : (∫ h in Ioi (0 : ℝ),
      weightedIntegral v h0 r
        (diagonalOperator (fun k => exp (-((k : ℝ) * h)) - 1 + (k : ℝ) * h) v) *
          h ^ (-1 - s)) ≤ 0 := by
    apply integral_nonpos_of_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro h hh
    exact mul_nonpos_of_nonpos_of_nonneg
      (weightedIntegral_compensated_exp_nonpos hr.le h0 hv hh)
      (Real.rpow_nonneg hh.le _)
  rw [hrepr.2] at hnonpos
  change fractionalEulerConstant s *
    (∫ x in 0..r, v.eval x * (fractionalEuler s v).eval x / x) ≤ 0 at hnonpos
  nlinarith [fractionalEulerConstant_pos hs hs2]

end RealRooted.BinomialPower
