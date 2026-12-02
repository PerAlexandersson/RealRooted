module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# The compensated exponential kernel for fractional Euler operators

We prove the convergence, positivity and dilation law for the improper integral
in Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1, equations (5)–(6).
The quadratic exponential estimate is supplied by Tau Ceti.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace RealRooted.BinomialPower

/-- The compensated exponential kernel in the proof of Kabluchko–Marynych
(2026), arXiv:2611.40129, Lemma 2.1. -/
def fractionalEulerKernel (s h : ℝ) : ℝ :=
  (exp (-h) - 1 + h) * h ^ (-1 - s)

/-- The normalization constant `C_s` in Kabluchko–Marynych (2026),
arXiv:2611.40129, Lemma 2.1. -/
def fractionalEulerConstant (s : ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ), fractionalEulerKernel s h

/-- The compensated exponential kernel is strictly positive on the positive half-line. -/
theorem fractionalEulerKernel_pos (s : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < fractionalEulerKernel s h := by
  have he := Real.add_one_lt_exp (neg_ne_zero.mpr hh.ne')
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hh _)

private theorem continuousOn_fractionalEulerKernel (s : ℝ) :
    ContinuousOn (fractionalEulerKernel s) (Ioi 0) := by
  unfold fractionalEulerKernel
  exact (((continuous_exp.comp continuous_neg).sub continuous_const).add
    continuous_id).continuousOn.mul
    (continuousOn_id.rpow_const (fun h hh => Or.inl (ne_of_gt hh)))

/-- The quadratic bound at zero gives integrability on `(0,1]` for `s < 2`. -/
private theorem integrableOn_fractionalEulerKernel_Ioc {s : ℝ} (hs : s < 2) :
    IntegrableOn (fractionalEulerKernel s) (Ioc 0 1) := by
  apply IntegrableOn.congr_set_ae (t := Ioo 0 1) _ Ioo_ae_eq_Ioc.symm
  have hbound : IntegrableOn (fun h : ℝ => h ^ (1 - s) / 2) (Ioo 0 1) := by
    apply Integrable.div_const
    change IntegrableOn (fun h : ℝ => h ^ (1 - s)) (Ioo 0 1)
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  refine hbound.mono'
    (((continuousOn_fractionalEulerKernel s).mono Ioo_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioo) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro h hh
  rw [Real.norm_of_nonneg (fractionalEulerKernel_pos s hh.1).le]
  have he := Real.exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.mpr hh.1.le)
  have hp : h ^ 2 * h ^ (-1 - s) = h ^ (1 - s) := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh.1]
    congr 1
    ring
  calc
    fractionalEulerKernel s h ≤ (h ^ 2 / 2) * h ^ (-1 - s) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh.1.le _)
      nlinarith
    _ = h ^ (1 - s) / 2 := by rw [div_mul_eq_mul_div, hp]

/-- The linear bound at infinity gives integrability on `(1,∞)` for `s > 1`. -/
private theorem integrableOn_fractionalEulerKernel_Ioi_one {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fractionalEulerKernel s) (Ioi 1) := by
  have hbound : IntegrableOn (fun h : ℝ => h ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hbound.mono'
    (((continuousOn_fractionalEulerKernel s).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro h hh
  have hh0 : 0 < h := zero_lt_one.trans hh
  rw [Real.norm_of_nonneg (fractionalEulerKernel_pos s hh0).le]
  have he : exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh0.le)
  calc
    fractionalEulerKernel s h ≤ h * h ^ (-1 - s) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hh0.le _)
    _ = h ^ (-s) := by
      calc
        h * h ^ (-1 - s) = h ^ (1 : ℝ) * h ^ (-1 - s) := by rw [Real.rpow_one]
        _ = h ^ (-s) := by
          rw [← Real.rpow_add hh0]
          congr 1
          ring

/-- The normalization integral converges for `1 < s < 2`, as asserted in the
proof of Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1. -/
theorem integrableOn_fractionalEulerKernel {s : ℝ} (hs : 1 < s) (hs2 : s < 2) :
    IntegrableOn (fractionalEulerKernel s) (Ioi 0) := by
  have heq : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      rcases le_or_gt x 1 with hx | hx
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr hx
  rw [← heq]
  exact (integrableOn_fractionalEulerKernel_Ioc hs2).union
    (integrableOn_fractionalEulerKernel_Ioi_one hs)

/-- The normalization constant is strictly positive for `1 < s < 2`, as in
Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1. -/
theorem fractionalEulerConstant_pos {s : ℝ} (hs : 1 < s) (hs2 : s < 2) :
    0 < fractionalEulerConstant s := by
  rw [fractionalEulerConstant, integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun h hh =>
      (fractionalEulerKernel_pos s hh).le) (integrableOn_fractionalEulerKernel hs hs2)]
  have heq : Function.support (fractionalEulerKernel s) ∩ Ioi 0 = Ioi 0 := by
    apply inter_eq_right.mpr
    intro h hh
    exact (fractionalEulerKernel_pos s hh).ne'
  rw [Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet, heq, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private theorem exp_neg_mul_sub_one_add_mul_eq (s : ℝ) {k h : ℝ}
    (hk : 0 < k) (hh : 0 < h) :
    (exp (-(k * h)) - 1 + k * h) * h ^ (-1 - s) =
      k ^ (1 + s) * fractionalEulerKernel s (k * h) := by
  have hpow : k ^ (1 + s) * k ^ (-1 - s) = 1 := by
    rw [← Real.rpow_add hk, show 1 + s + (-1 - s) = 0 by ring, Real.rpow_zero]
  rw [fractionalEulerKernel, Real.mul_rpow hk.le hh.le]
  linear_combination -(exp (-(k * h)) - 1 + k * h) * h ^ (-1 - s) * hpow

/-- The monomial compensated exponential integrand is integrable. This supplies
the finite-sum exchanges in Kabluchko–Marynych (2026), arXiv:2611.40129,
Lemma 2.1, equations (5)–(6). -/
theorem integrableOn_exp_neg_mul_sub_one_add_mul {s : ℝ} (hs : 1 < s) (hs2 : s < 2)
    {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun h => (exp (-(k * h)) - 1 + k * h) * h ^ (-1 - s)) (Ioi 0) := by
  have hint : IntegrableOn (fun h => fractionalEulerKernel s (k * h)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff _ 0 hk).mpr
    simpa only [mul_zero] using integrableOn_fractionalEulerKernel hs hs2
  apply (hint.const_mul (k ^ (1 + s))).congr
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro h hh
  exact (exp_neg_mul_sub_one_add_mul_eq s hk hh).symm

/-- Equation (5) of Kabluchko–Marynych (2026), arXiv:2611.40129:
the compensated exponential integral scales by `k^s`. -/
theorem integral_exp_neg_mul_sub_one_add_mul (s : ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ h in Ioi (0 : ℝ), (exp (-(k * h)) - 1 + k * h) * h ^ (-1 - s)) =
      k ^ s * fractionalEulerConstant s := by
  have heq : (∫ h in Ioi (0 : ℝ),
      (exp (-(k * h)) - 1 + k * h) * h ^ (-1 - s)) =
      ∫ h in Ioi (0 : ℝ), k ^ (1 + s) * fractionalEulerKernel s (k * h) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro h hh
    exact exp_neg_mul_sub_one_add_mul_eq s hk hh
  rw [heq, integral_const_mul, integral_comp_mul_left_Ioi _ 0 hk]
  simp only [mul_zero, smul_eq_mul, ← mul_assoc]
  unfold fractionalEulerConstant
  rw [Real.rpow_add hk, Real.rpow_one]
  field_simp

end RealRooted.BinomialPower
