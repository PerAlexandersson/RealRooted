module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorCriterion
import RealRooted.Basic.AffineInterlacing
import RealRooted.Linear
import RealRooted.BrandenLeite.CompositionRow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Affine recognition of the quadratic-numerator primitive

The exact rational identity retains scalar numerator parameters and checks
that the affine slope is nonzero. We record leading-sign normalization for
negative slopes and the constant-`B` two-factor denominator from #2526.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The order-two denominator after the change `y = a x + b`. -/
def affineDenominator (s a b : ℝ) : PowerSeries ℝ[X] :=
  1 - PowerSeries.C (C a * X + C b) * PowerSeries.X +
    PowerSeries.C (C s) * PowerSeries.X ^ 2

/-- The exact affine rational identity, with the original quadratic numerator retained. -/
theorem affineDenominator_mul_mk (s u v a b : ℝ) :
    affineDenominator s a b *
      PowerSeries.mk (fun n => (polynomial s u v n).comp (C a * X + C b)) =
        numerator u v := by
  let f := Polynomial.compRingHom (C a * X + C b)
  have hm : PowerSeries.map f (PowerSeries.mk (polynomial s u v)) =
      PowerSeries.mk (fun n => (polynomial s u v n).comp (C a * X + C b)) := by
    ext n
    simp [f]
  have he := congrArg (PowerSeries.map f) (denominator_mul_mk s u v)
  simp only [map_mul, hm] at he
  simpa [f, denominator, numerator, affineDenominator] using he

/-- The affine rational identity identifies all rows with both numerator parameters retained. -/
theorem eq_comp_affine_of_identity {P : ℕ → ℝ[X]} {s u v a b : ℝ}
    (h : affineDenominator s a b * PowerSeries.mk P = numerator u v) :
    ∀ n, P n = (polynomial s u v n).comp (C a * X + C b) := by
  have hm (f : PowerSeries ℝ[X]) : PowerSeries.mk (fun n => PowerSeries.coeff n f) = f := by
    ext n
    simp
  have he : P = fun n => (polynomial s u v n).comp (C a * X + C b) :=
    BrandenLeite.eq_of_mk_mul_mk_eq_mk
      (D := fun n => PowerSeries.coeff n (affineDenominator s a b))
      (E := fun n => PowerSeries.coeff n (numerator u v))
      (by simp [affineDenominator]) (by simpa only [hm] using h)
      (by simpa only [hm] using affineDenominator_mul_mk s u v a b)
  exact fun n => congrFun he n

/-- The affine identity gate gives the sharp splitting criterion for the input family. -/
theorem forall_splits_iff_of_affine_identity {P : ℕ → ℝ[X]} {s u v a b : ℝ}
    (hs : 0 < s) (ha : a ≠ 0)
    (h : affineDenominator s a b * PowerSeries.mk P = numerator u v) :
    (∀ n, (P n).Splits) ↔ v ≤ s ∨ 4 * v ≤ u ^ 2 := by
  have he : P = fun n => (polynomial s u v n).comp (C a * X + C b) :=
    funext (eq_comp_affine_of_identity h)
  rw [he]
  exact forall_splits_comp_affine_iff hs ha

/-- The constant-`B` two-factor denominator is exactly the affine order-two denominator. -/
theorem affineDenominator_two_factor (p q β : ℝ) :
    affineDenominator (p * q) β (p + q) =
      (1 - PowerSeries.C (C p) * PowerSeries.X) *
        (1 - PowerSeries.C (C q) * PowerSeries.X) -
          PowerSeries.C (C β * X) * PowerSeries.X := by
  simp only [affineDenominator, map_add, map_mul]
  ring

/-- After an invertible affine change, the leading coefficient is the slope to the row degree. -/
theorem leadingCoeff_comp_affine (s u v a b : ℝ) (ha : a ≠ 0) (n : ℕ) :
    ((polynomial s u v n).comp (C a * X + C b)).leadingCoeff = a ^ n := by
  rw [leadingCoeff_comp (by rw [natDegree_linear ha]; norm_num),
    (isMonicOfDegree s u v n).monic.leadingCoeff, leadingCoeff_linear ha,
    (isMonicOfDegree s u v n).natDegree_eq, one_mul]

/-- Multiplication by the inverse leading coefficient normalizes either slope sign to monic rows. -/
theorem monic_normalized_comp_affine (s u v a b : ℝ) (ha : a ≠ 0) (n : ℕ) :
    (C ((a ^ n)⁻¹) * (polynomial s u v n).comp (C a * X + C b)).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp_affine s u v a b ha n, inv_mul_cancel₀ (pow_ne_zero n ha)]

private theorem interlaces_comp_affine {f g : ℝ[X]} (h : Interlaces f g)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Interlaces (f.comp (C a * X + C b)) (g.comp (C a * X + C b)) := by
  have hpos {a : ℝ} (ha : 0 < a) :
      Interlaces (f.comp (C a * X + C b)) (g.comp (C a * X + C b)) := by
    have he := ((h.toStrictInterl.comp_X_add_C b).comp_C_mul_X ha).toInterlaces (by
      simpa [natDegree_comp, ha.ne'] using h.2.2.1)
    simpa [comp_assoc] using he
  rcases ha.lt_or_gt with ha | ha
  · have he := interlaces_comp_neg_X (hpos (neg_pos.2 ha))
    simpa [comp_assoc, C_neg] using he
  · exact hpos ha

/-- Weak consecutive interlacing is preserved by either sign of nonzero affine slope. -/
theorem interlaces_comp_affine_of_le {s u v a b : ℝ}
    (hs : 0 < s) (hv : v ≤ s) (ha : a ≠ 0) (n : ℕ) :
    Interlaces ((polynomial s u v n).comp (C a * X + C b))
      ((polynomial s u v (n + 1)).comp (C a * X + C b)) :=
  interlaces_comp_affine ((forall_interlaces_iff hs).2 hv n) ha b

/-- The weak interlacing criterion is unchanged by an invertible real affine change. -/
theorem forall_interlaces_comp_affine_iff {s u v a b : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (∀ n, Interlaces ((polynomial s u v n).comp (C a * X + C b))
      ((polynomial s u v (n + 1)).comp (C a * X + C b))) ↔ v ≤ s := by
  constructor
  · intro h
    apply (forall_interlaces_iff (u := u) hs).1
    have he : a * (-b / a) + b = 0 := by
      field_simp [ha]
      ring
    have hcomp : (C a * X + C b).comp (C a⁻¹ * X + C (-b / a)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      calc
        _ = C (a * a⁻¹) * X + C (a * (-b / a) + b) := by
          simp only [C_add, C_mul]
          ring
        _ = X := by simp [mul_inv_cancel₀ ha, he]
    intro n
    have hback := interlaces_comp_affine (h n) (inv_ne_zero ha) (-b / a)
    simpa only [comp_assoc, hcomp, comp_X] using hback
  · intro hv n
    exact interlaces_comp_affine_of_le hs hv ha n

/-- The genuine strict-interlacing and simple-root criterion is unchanged by either slope sign. -/
theorem forall_simple_comp_affine_iff {s u v a b : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (∀ n, IsSimpleRealRooted ((polynomial s u v n).comp (C a * X + C b)) ∧
      Interlaces ((polynomial s u v n).comp (C a * X + C b))
        ((polynomial s u v (n + 1)).comp (C a * X + C b)) ∧
      ∀ r, ¬ (((polynomial s u v n).comp (C a * X + C b)).IsRoot r ∧
        ((polynomial s u v (n + 1)).comp (C a * X + C b)).IsRoot r)) ↔ v < s := by
  constructor
  · intro h
    have hv := (forall_interlaces_comp_affine_iff hs ha).1 (fun n => (h n).2.1)
    have hne : v ≠ s := by
      intro heq
      have he : a * ((-u - b) / a) + b = -u := by
        field_simp [ha]
        ring
      have hfirst : (polynomial s u v 1).IsRoot (-u) := by simp
      have hsecond : (polynomial s u v 2).IsRoot (-u) := by
        rw [Polynomial.IsRoot.def, polynomial_two_eval_neg, heq, sub_self]
      apply (h 1).2.2 ((-u - b) / a)
      constructor
      · simpa only [Polynomial.IsRoot.def, eval_comp, eval_add, eval_mul,
          eval_C, eval_X, he] using hfirst
      · simpa only [Polynomial.IsRoot.def, eval_comp, eval_add, eval_mul,
          eval_C, eval_X, he] using hsecond
    exact lt_of_le_of_ne hv hne
  · intro hv n
    have hp := isSimpleRealRooted_of_lt hs hv u n
    have hsimple := hp.2.2.comp_C_mul_X_add_C (a := a) (b := b) ha
    refine ⟨⟨hsimple.ne_zero, hp.2.1.comp_of_natDegree_le_one
      (by rw [natDegree_linear ha]), hsimple⟩,
      interlaces_comp_affine_of_le hs hv.le ha n, ?_⟩
    rintro r ⟨hr, hrnext⟩
    apply no_common_root_of_lt hs hv u n (a * r + b)
    constructor
    · simpa only [Polynomial.IsRoot.def, eval_comp, eval_add, eval_mul,
        eval_C, eval_X] using hr
    · simpa only [Polynomial.IsRoot.def, eval_comp, eval_add, eval_mul,
        eval_C, eval_X] using hrnext

end RealRooted.QuadraticNumerator
