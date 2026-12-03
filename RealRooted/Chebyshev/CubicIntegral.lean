module

public import RealRooted.Chebyshev.CubicTransform
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Integral representation of A339000

The numerator recurrence describes the formal square root with constant term one.
We retain the algebraic recurrence interface needed by the native downstream rows.
The integral recurrences identify that interface with the Chebyshev moment model;
no oscillation estimates enter this identification.

The recurrence identification is adapted from `ProofsOeis/A339000.lean`,
commit 9686881, and the unpublished short-proof report for A339000.
See https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory

namespace RealRooted.A339000

/-- The auxiliary row family of the A339000 Chebyshev-average argument, defined by its
three-term recurrence. -/
noncomputable def sqrtRow : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -(1 + X)
  | m + 2 =>
      C (1 / ((m : ℝ) + 2)) *
        ((1 + X) * C (2 * (m : ℝ) + 1) * sqrtRow (m + 1) -
          (1 - X) ^ 2 * C ((m : ℝ) - 1) * sqrtRow m)

private theorem sqrtRow_rec (m : ℕ) :
    C ((m : ℝ) + 2) * sqrtRow (m + 2) =
      (1 + X) * C (2 * (m : ℝ) + 1) * sqrtRow (m + 1) -
        (1 - X) ^ 2 * C ((m : ℝ) - 1) * sqrtRow m := by
  rw [sqrtRow, ← mul_assoc, ← C_mul]
  have hm : ((m : ℝ) + 2) * (1 / ((m : ℝ) + 2)) = 1 := by
    have : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  rw [hm, C_1, one_mul]


/-- The A339000 rows, defined by their square-root numerator and quadratic denominator. -/
noncomputable def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 2 * X
  | n + 2 => (2 + 3 * X) * polynomial (n + 1) -
      (1 - X) ^ 2 * polynomial n + sqrtRow (n + 2)

private theorem polynomial_add_two (n : ℕ) :
    polynomial (n + 2) = (2 + 3 * X) * polynomial (n + 1) -
      (1 - X) ^ 2 * polynomial n + sqrtRow (n + 2) := rfl

private noncomputable def par (w : ℝ) : ℝ := 2 * Real.sin w / Real.sqrt 5

private noncomputable def ang (w b : ℝ) : ℝ := Real.arcsin (par w * Real.sin b)

private noncomputable def TI (w k b : ℝ) : ℝ :=
  Real.cos (k * ang w b) * Real.cos b ^ 2 / Real.cos (ang w b)

private noncomputable def Tk (w k : ℝ) : ℝ := ∫ b in (0:ℝ)..(Real.pi / 2), TI w k b

private theorem sqrt_five_gt_two : (2:ℝ) < Real.sqrt 5 := by
  have h : Real.sqrt 4 < Real.sqrt 5 := by
    apply Real.sqrt_lt_sqrt <;> norm_num
  rwa [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at h

private theorem abs_par_lt_one (w : ℝ) : |par w| < 1 := by
  have h5 := sqrt_five_gt_two
  have hs : |Real.sin w| ≤ 1 := Real.abs_sin_le_one w
  rw [par, abs_div, abs_mul, div_lt_one (by rw [abs_of_nonneg (Real.sqrt_nonneg 5)]; linarith)]
  rw [abs_of_nonneg (Real.sqrt_nonneg 5), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

private theorem abs_par_mul_sin_lt_one (w b : ℝ) : |par w * Real.sin b| < 1 := by
  have h1 := abs_par_lt_one w
  have hs : |Real.sin b| ≤ 1 := Real.abs_sin_le_one b
  rw [abs_mul]
  nlinarith [abs_nonneg (par w), abs_nonneg (Real.sin b)]

private theorem sin_ang (w b : ℝ) : Real.sin (ang w b) = par w * Real.sin b := by
  have h := abs_par_mul_sin_lt_one w b
  rw [abs_lt] at h
  exact Real.sin_arcsin h.1.le h.2.le

private theorem cos_ang_eq (w b : ℝ) :
    Real.cos (ang w b) = Real.sqrt (1 - (par w * Real.sin b) ^ 2) := by
  rw [ang, Real.cos_arcsin]

private theorem cos_ang_pos (w b : ℝ) : 0 < Real.cos (ang w b) := by
  rw [cos_ang_eq]
  apply Real.sqrt_pos.2
  have h := abs_par_mul_sin_lt_one w b
  nlinarith [abs_nonneg (par w * Real.sin b), sq_abs (par w * Real.sin b)]

private theorem cos_ang_ne (w b : ℝ) : Real.cos (ang w b) ≠ 0 := (cos_ang_pos w b).ne'

private theorem continuous_ang (w : ℝ) : Continuous (ang w) :=
  Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_sin)

private theorem continuous_TI (w k : ℝ) : Continuous (TI w k) := by
  unfold TI
  exact (((Real.continuous_cos.comp (continuous_const.mul (continuous_ang w))).mul
    (Real.continuous_cos.pow 2)).div
      (Real.continuous_cos.comp (continuous_ang w)) (fun b => cos_ang_ne w b))

private theorem hasDerivAt_ang (w b : ℝ) :
    HasDerivAt (fun b => ang w b) (par w * Real.cos b / Real.cos (ang w b)) b := by
  have h (c : ℝ) (hc : |c * Real.sin b| < 1) :
      HasDerivAt (fun t => Real.arcsin (c * Real.sin t))
        (c * Real.cos b / Real.cos (Real.arcsin (c * Real.sin b))) b := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
      have hsin : HasDerivAt (fun t : ℝ => c * Real.sin t) (c * Real.cos b) b :=
        (Real.hasDerivAt_sin b).const_mul c
      have harc : HasDerivAt Real.arcsin
          (1 / Real.sqrt (1 - (c * Real.sin b) ^ 2)) (c * Real.sin b) :=
        Real.hasDerivAt_arcsin (by linarith) (by linarith)
      have hd : c * Real.cos b / Real.cos (Real.arcsin (c * Real.sin b)) =
          (1 / Real.sqrt (1 - (c * Real.sin b) ^ 2)) * (c * Real.cos b) := by
        rw [Real.cos_arcsin]
        ring
      rw [hd]
      exact HasDerivAt.comp (x := b) (h := fun t : ℝ => c * Real.sin t)
        (h₂ := Real.arcsin) (h' := c * Real.cos b)
        (h₂' := 1 / Real.sqrt (1 - (c * Real.sin b) ^ 2)) harc hsin
  exact h (par w) (abs_par_mul_sin_lt_one w b)

/-- The pointwise identity behind the three-term recursion for `Tk`. -/
private theorem Trec_pointwise (w k b : ℝ) :
    4 * par w * (k * (par w * Real.cos b / Real.cos (ang w b)) *
        Real.cos (k * ang w b) * Real.cos b ^ 3 +
        Real.sin (k * ang w b) * (3 * Real.cos b ^ 2 * (-Real.sin b))) =
      k * (TI w (k + 2) b + TI w (k - 2) b) -
        2 * k * (1 - 2 * par w ^ 2) * TI w k b -
        3 * (TI w (k - 2) b - TI w (k + 2) b) := by
  have hc := cos_ang_ne w b
  have h2 : (k + 2) * ang w b = k * ang w b + 2 * ang w b := by ring
  have h3 : (k - 2) * ang w b = k * ang w b - 2 * ang w b := by ring
  have hcos2 : Real.cos (2 * ang w b) = 1 - 2 * (par w * Real.sin b) ^ 2 := by
    rw [Real.cos_two_mul, ← sin_ang w b]
    nlinarith [Real.sin_sq_add_cos_sq (ang w b)]
  have hsin2 : Real.sin (2 * ang w b) = 2 * (par w * Real.sin b) * Real.cos (ang w b) := by
    rw [Real.sin_two_mul, sin_ang]
  unfold TI
  rw [h2, h3, Real.cos_add, Real.cos_sub, hcos2, hsin2]
  field_simp
  linear_combination (par w ^ 2 * Real.cos b ^ 2 * k * Real.cos (k * ang w b) * 4) *
    (Real.sin_sq_add_cos_sq b)

private theorem intervalIntegrable_TI (w k : ℝ) :
    IntervalIntegrable (TI w k) MeasureTheory.volume 0 (Real.pi / 2) :=
  (continuous_TI w k).intervalIntegrable _ _

private theorem Tlin (w c1 c2 c3 k1 k2 k3 : ℝ) :
    (∫ b in (0:ℝ)..(Real.pi / 2),
        (c1 * TI w k1 b + c2 * TI w k2 b + c3 * TI w k3 b)) =
      c1 * Tk w k1 + c2 * Tk w k2 + c3 * Tk w k3 := by
  rw [intervalIntegral.integral_add
      (((intervalIntegrable_TI w k1).const_mul c1).add
        ((intervalIntegrable_TI w k2).const_mul c2))
      ((intervalIntegrable_TI w k3).const_mul c3),
    intervalIntegral.integral_add ((intervalIntegrable_TI w k1).const_mul c1)
      ((intervalIntegrable_TI w k2).const_mul c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

/-- The three-term recursion for `Tk`. -/
private theorem Trec (w k : ℝ) :
    (k + 3) * Tk w (k + 2) =
      2 * k * (1 - 2 * par w ^ 2) * Tk w k - (k - 3) * Tk w (k - 2) := by
  have hderiv : ∀ b : ℝ,
      HasDerivAt (fun b : ℝ => Real.sin (k * ang w b) * Real.cos b ^ 3)
        (k * (par w * Real.cos b / Real.cos (ang w b)) * Real.cos (k * ang w b) *
            Real.cos b ^ 3 +
          Real.sin (k * ang w b) * (3 * Real.cos b ^ 2 * (-Real.sin b))) b := by
    intro b
    have h1 : HasDerivAt (fun b => Real.sin (k * ang w b))
        (Real.cos (k * ang w b) * (k * (par w * Real.cos b / Real.cos (ang w b)))) b :=
      ((hasDerivAt_ang w b).const_mul k).sin
    have h2 : HasDerivAt (fun b : ℝ => Real.cos b ^ 3)
        (3 * Real.cos b ^ 2 * (-Real.sin b)) b := by
      have h := (show HasDerivAt (fun x : ℝ => Real.cos x) (-Real.sin b) b from
        Real.hasDerivAt_cos b).pow 3
      push_cast at h
      exact h.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : Continuous (fun b : ℝ =>
      k * (par w * Real.cos b / Real.cos (ang w b)) * Real.cos (k * ang w b) * Real.cos b ^ 3 +
        Real.sin (k * ang w b) * (3 * Real.cos b ^ 2 * (-Real.sin b))) := by
    apply Continuous.add
    · exact ((continuous_const.mul ((continuous_const.mul Real.continuous_cos).div
        (Real.continuous_cos.comp (continuous_ang w)) (fun b => cos_ang_ne w b))).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_ang w)))).mul
            (Real.continuous_cos.pow 3)
    · exact (Real.continuous_sin.comp (continuous_const.mul (continuous_ang w))).mul
        ((continuous_const.mul (Real.continuous_cos.pow 2)).mul Real.continuous_sin.neg)
  have hFTC : (∫ b in (0:ℝ)..(Real.pi / 2),
      (k * (par w * Real.cos b / Real.cos (ang w b)) * Real.cos (k * ang w b) * Real.cos b ^ 3 +
        Real.sin (k * ang w b) * (3 * Real.cos b ^ 2 * (-Real.sin b)))) =
      Real.sin (k * ang w (Real.pi / 2)) * Real.cos (Real.pi / 2) ^ 3 -
        Real.sin (k * ang w 0) * Real.cos 0 ^ 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hderiv b)
      (hcont.intervalIntegrable _ _)
  have hzero : (∫ b in (0:ℝ)..(Real.pi / 2),
      (k * (par w * Real.cos b / Real.cos (ang w b)) * Real.cos (k * ang w b) * Real.cos b ^ 3 +
        Real.sin (k * ang w b) * (3 * Real.cos b ^ 2 * (-Real.sin b)))) = 0 := by
    rw [hFTC]
    simp [ang]
  have hexp : (∫ b in (0:ℝ)..(Real.pi / 2),
      (4 * par w) *
        (k * (par w * Real.cos b / Real.cos (ang w b)) * Real.cos (k * ang w b) * Real.cos b ^ 3 +
          Real.sin (k * ang w b) * (3 * Real.cos b ^ 2 * (-Real.sin b)))) =
      (k + 3) * Tk w (k + 2) + (k - 3) * Tk w (k - 2) +
        (-(2 * k * (1 - 2 * par w ^ 2))) * Tk w k := by
    rw [← Tlin w (k + 3) (k - 3) (-(2 * k * (1 - 2 * par w ^ 2))) (k + 2) (k - 2) k]
    apply intervalIntegral.integral_congr
    intro b _
    have h := Trec_pointwise w k b
    linarith [h]
  rw [intervalIntegral.integral_const_mul, hzero, mul_zero] at hexp
  linarith [hexp]


/-! ### The weighted integrals `Zk` -/

private noncomputable def ZI (w k b : ℝ) : ℝ := TI w k b / (1 + 4 * Real.cos b ^ 2)

private noncomputable def Zk (w k : ℝ) : ℝ := ∫ b in (0:ℝ)..(Real.pi / 2), ZI w k b

private theorem one_add_four_cos_sq_pos (b : ℝ) : 0 < 1 + 4 * Real.cos b ^ 2 := by positivity

private theorem continuous_ZI (w k : ℝ) : Continuous (ZI w k) :=
  (continuous_TI w k).div (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
    (fun b => (one_add_four_cos_sq_pos b).ne')

private theorem int_lin3 {f1 f2 f3 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2)
    (h3 : Continuous f3) (c1 c2 c3 : ℝ) :
    (∫ b in (0:ℝ)..(Real.pi / 2), (c1 * f1 b + c2 * f2 b + c3 * f3 b)) =
      c1 * (∫ b in (0:ℝ)..(Real.pi / 2), f1 b) + c2 * (∫ b in (0:ℝ)..(Real.pi / 2), f2 b) +
        c3 * (∫ b in (0:ℝ)..(Real.pi / 2), f3 b) := by
  have i1 := (h1.intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) (Real.pi / 2)).const_mul c1
  have i2 := (h2.intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) (Real.pi / 2)).const_mul c2
  have i3 := (h3.intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) (Real.pi / 2)).const_mul c3
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private theorem par_sq (w : ℝ) : par w ^ 2 = 4 * Real.sin w ^ 2 / 5 := by
  rw [par, div_pow, Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)]
  ring

/-- The inhomogeneous three-term relation for `Zk`. -/
private theorem Zrec (w k : ℝ) :
    Zk w (k + 2) - 2 * Real.cos (2 * w) * Zk w k + Zk w (k - 2) = par w ^ 2 * Tk w k := by
  have key : ∀ b : ℝ,
      ZI w (k + 2) b + (-(2 * Real.cos (2 * w))) * ZI w k b + 1 * ZI w (k - 2) b =
        par w ^ 2 * TI w k b := by
    intro b
    have hc := cos_ang_ne w b
    have hd := (one_add_four_cos_sq_pos b).ne'
    have h2 : (k + 2) * ang w b = k * ang w b + 2 * ang w b := by ring
    have h3 : (k - 2) * ang w b = k * ang w b - 2 * ang w b := by ring
    have hcos2 : Real.cos (2 * ang w b) = 1 - 2 * (par w * Real.sin b) ^ 2 := by
      rw [Real.cos_two_mul, ← sin_ang w b]
      nlinarith [Real.sin_sq_add_cos_sq (ang w b)]
    have hcw : Real.cos (2 * w) = 1 - 2 * Real.sin w ^ 2 := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq w]
    have hps : Real.sin w ^ 2 = 5 * par w ^ 2 / 4 := by
      rw [par_sq]; ring
    unfold ZI TI
    rw [h2, h3, Real.cos_add, Real.cos_sub, hcos2, hcw, hps]
    field_simp
    linear_combination (-(16 * Real.cos b ^ 2 * Real.cos (k * ang w b) * par w ^ 2)) *
      (Real.sin_sq_add_cos_sq b)
  have := int_lin3 (continuous_ZI w (k + 2)) (continuous_ZI w k) (continuous_ZI w (k - 2))
    1 (-(2 * Real.cos (2 * w))) 1
  rw [show (∫ b in (0:ℝ)..(Real.pi / 2),
      ((1:ℝ) * ZI w (k + 2) b + (-(2 * Real.cos (2 * w))) * ZI w k b + 1 * ZI w (k - 2) b)) =
      ∫ b in (0:ℝ)..(Real.pi / 2), par w ^ 2 * TI w k b from
    intervalIntegral.integral_congr (fun b _ => by rw [one_mul] at *; exact key b)] at this
  rw [intervalIntegral.integral_const_mul] at this
  simp only [one_mul] at this
  rw [← Zk, ← Zk, ← Zk, ← Tk] at this
  linarith [this]

/-! ### Base values -/

private theorem int_cos_sq : (∫ b in (0:ℝ)..(Real.pi / 2), Real.cos b ^ 2) = Real.pi / 4 := by
  rw [integral_cos_sq]
  simp
  ring

private theorem int_sin_sq_cos_sq :
    (∫ b in (0:ℝ)..(Real.pi / 2), Real.sin b ^ 2 * Real.cos b ^ 2) = Real.pi / 16 := by
  have hderiv : ∀ b : ℝ, HasDerivAt (fun b : ℝ => b / 8 - Real.sin (4 * b) / 32)
      (Real.sin b ^ 2 * Real.cos b ^ 2) b := by
    intro b
    have h1 : HasDerivAt (fun b : ℝ => b / 8) (1 / 8) b := by
      simpa using (hasDerivAt_id b).div_const 8
    have hb : HasDerivAt (fun b : ℝ => 4 * b) 4 b := by
      simpa using (hasDerivAt_id b).const_mul (4:ℝ)
    have h2 : HasDerivAt (fun b : ℝ => Real.sin (4 * b) / 32)
        (Real.cos (4 * b) * 4 / 32) b := hb.sin.div_const 32
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    have h4 : Real.cos (4 * b) = 1 - 2 * Real.sin (2 * b) ^ 2 := by
      rw [show (4:ℝ) * b = 2 * (2 * b) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (2 * b)]
    rw [h4, Real.sin_two_mul]
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b : ℝ => b / 8 - Real.sin (4 * b) / 32) (fun b _ => hderiv b)
    ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)|>.intervalIntegrable
      (μ := MeasureTheory.volume) 0 (Real.pi / 2))
  rw [this]
  rw [show (4:ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
  simp
  ring

/-- The reciprocal cosine integral determining the endpoint atom. -/
noncomputable def reciprocalIntegral : ℝ :=
  ∫ b in (0 : ℝ)..(Real.pi / 2), 1 / (1 + 4 * Real.cos b ^ 2)

/-- The endpoint atom in the probability representation of A339000. -/
noncomputable def atomMass : ℝ := 2 * reciprocalIntegral / Real.pi

private theorem continuous_invw : Continuous (fun b : ℝ => 1 / (1 + 4 * Real.cos b ^ 2)) :=
  continuous_const.div (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
    (fun b => (one_add_four_cos_sq_pos b).ne')

private theorem int_cos_sq_div :
    (∫ b in (0:ℝ)..(Real.pi / 2), Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) =
      (Real.pi / 2 - reciprocalIntegral) / 4 := by
  have key : ∀ b : ℝ, Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2) =
      (1/4 : ℝ) * 1 + (-(1/4) : ℝ) * (1 / (1 + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ) := by
    intro b
    have hd := (one_add_four_cos_sq_pos b).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_congr (g := fun b => (1/4 : ℝ) * 1 +
      (-(1/4) : ℝ) * (1 / (1 + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ)) (fun b _ => key b),
    int_lin3 continuous_const continuous_invw continuous_const]
  simp [reciprocalIntegral]
  ring

private theorem continuous_cos_sq_div :
    Continuous (fun b : ℝ => Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) :=
  (Real.continuous_cos.pow 2).div
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
    (fun b => (one_add_four_cos_sq_pos b).ne')

private theorem int_cos_four_div :
    (∫ b in (0:ℝ)..(Real.pi / 2), Real.cos b ^ 4 / (1 + 4 * Real.cos b ^ 2)) =
      (Real.pi / 4 - (Real.pi / 2 - reciprocalIntegral) / 4) / 4 := by
  have key : ∀ b : ℝ, Real.cos b ^ 4 / (1 + 4 * Real.cos b ^ 2) =
      (1/4 : ℝ) * (Real.cos b ^ 2) + (-(1/4) : ℝ) * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2))
        + 0 * (1:ℝ) := by
    intro b
    have hd := (one_add_four_cos_sq_pos b).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_congr (g := fun b => (1/4 : ℝ) * (Real.cos b ^ 2) +
      (-(1/4) : ℝ) * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ))
      (fun b _ => key b),
    int_lin3 (show Continuous (fun b : ℝ => Real.cos b ^ 2) from Real.continuous_cos.pow 2)
      continuous_cos_sq_div continuous_const]
  rw [int_cos_sq, int_cos_sq_div]
  simp
  ring

private theorem cos_ang_sq (w b : ℝ) :
    Real.cos (ang w b) ^ 2 = 1 - (par w * Real.sin b) ^ 2 := by
  rw [cos_ang_eq, Real.sq_sqrt]
  nlinarith [abs_par_mul_sin_lt_one w b, abs_nonneg (par w * Real.sin b),
    sq_abs (par w * Real.sin b)]

private theorem TI_three (w b : ℝ) :
    TI w 3 b = (1 - 4 * par w ^ 2 * Real.sin b ^ 2) * Real.cos b ^ 2 := by
  have hc := cos_ang_ne w b
  have h := cos_ang_sq w b
  unfold TI
  rw [Real.cos_three_mul]
  field_simp
  nlinarith [h, Real.cos_three_mul (ang w b)]

private theorem Tk_three (w : ℝ) : Tk w 3 = Real.pi / 4 * (1 - par w ^ 2) := by
  have h : ∀ b : ℝ, TI w 3 b =
      (1:ℝ) * (Real.cos b ^ 2) + (-(4 * par w ^ 2)) * (Real.sin b ^ 2 * Real.cos b ^ 2)
        + 0 * (1:ℝ) := by
    intro b
    rw [TI_three]
    ring
  rw [Tk, intervalIntegral.integral_congr (fun b _ => h b),
    int_lin3 (show Continuous (fun b : ℝ => Real.cos b ^ 2) from Real.continuous_cos.pow 2)
      (show Continuous (fun b : ℝ => Real.sin b ^ 2 * Real.cos b ^ 2) from
        (Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)) continuous_const,
    int_cos_sq, int_sin_sq_cos_sq]
  ring

private theorem TI_one (w b : ℝ) : TI w 1 b = Real.cos b ^ 2 := by
  have hc := cos_ang_ne w b
  unfold TI
  rw [one_mul]
  field_simp

private theorem Zk_one (w : ℝ) : Zk w 1 = Real.pi / 8 * (1 - atomMass) := by
  have h : ∀ b : ℝ, ZI w 1 b = Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2) := by
    intro b; rw [ZI, TI_one]
  rw [Zk, intervalIntegral.integral_congr (fun b _ => h b), int_cos_sq_div, atomMass]
  field_simp
  ring

private theorem Zk_three (w : ℝ) :
    Zk w 3 = Real.pi / 8 * ((1 - 4 * par w ^ 2) * (1 - atomMass) + par w ^ 2 * (1 + atomMass)) := by
  have h : ∀ b : ℝ, ZI w 3 b =
      (1 - 4 * par w ^ 2) * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) +
        (4 * par w ^ 2) * (Real.cos b ^ 4 / (1 + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ) := by
    intro b
    have hd := (one_add_four_cos_sq_pos b).ne'
    rw [ZI, TI_three]
    field_simp
    linear_combination (-(4 * par w ^ 2 * Real.cos b ^ 2)) * (Real.sin_sq_add_cos_sq b)
  rw [Zk, intervalIntegral.integral_congr (fun b _ => h b),
    int_lin3 continuous_cos_sq_div
      (show Continuous (fun b : ℝ => Real.cos b ^ 4 / (1 + 4 * Real.cos b ^ 2)) from
        (Real.continuous_cos.pow 4).div
          (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
          (fun b => (one_add_four_cos_sq_pos b).ne')) continuous_const,
    int_cos_sq_div, int_cos_four_div, atomMass]
  field_simp
  ring


/-- The evaluation point attached to the angle `w`. -/
noncomputable def point (w : ℝ) : ℝ := -(4 * Real.sin w ^ 2) / (5 - 4 * Real.sin w ^ 2)

private theorem den5_pos (w : ℝ) : 0 < 5 - 4 * Real.sin w ^ 2 := by
  nlinarith [Real.sin_sq_le_one w]

private theorem one_sub_point (w : ℝ) : 1 - point w = 5 / (5 - 4 * Real.sin w ^ 2) := by
  have h := (den5_pos w).ne'
  rw [point]
  field_simp
  ring

private theorem one_sub_pt_pos (w : ℝ) : 0 < 1 - point w := by
  rw [one_sub_point]
  exact div_pos (by norm_num) (den5_pos w)

private theorem one_sub_pt_ne (w : ℝ) : (1 - point w) ≠ 0 := (one_sub_pt_pos w).ne'

private theorem pt_ratio (w : ℝ) : (2 + 3 * point w) / (1 - point w) = 2 * Real.cos (2 * w) := by
  have h := (den5_pos w).ne'
  have hc : Real.cos (2 * w) = 1 - 2 * Real.sin w ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq w]
  rw [point, hc]
  field_simp
  ring

private theorem pt_cosphi (w : ℝ) : (1 + point w) / (1 - point w) = 1 - 2 * par w ^ 2 := by
  have h := (den5_pos w).ne'
  rw [point, par_sq]
  field_simp
  ring

private theorem pt_par_sq (w : ℝ) : par w ^ 2 = -(point w) / (1 - point w) := by
  have h := (den5_pos w).ne'
  rw [point, par_sq]
  field_simp
  ring

/-- The normalised row values. -/
private noncomputable def phat (n : ℕ) (w : ℝ) : ℝ :=
  (polynomial n).eval (point w) / (1 - point w) ^ n

/-- The normalised values of the square-root family. -/
private noncomputable def gg (m : ℕ) (w : ℝ) : ℝ :=
  (sqrtRow m).eval (point w) / (1 - point w) ^ m

private theorem gg_rec (m : ℕ) (w : ℝ) :
    ((m : ℝ) + 2) * gg (m + 2) w =
      (1 - 2 * par w ^ 2) * (2 * (m : ℝ) + 1) * gg (m + 1) w -
        ((m : ℝ) - 1) * gg m w := by
  have hD := one_sub_pt_ne w
  have hDm : (1 - point w) ^ m ≠ 0 := pow_ne_zero m hD
  have h := congrArg (Polynomial.eval (point w)) (sqrtRow_rec m)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C] at h
  rw [← pt_cosphi w]
  simp only [gg, pow_succ]
  field_simp
  linear_combination h

private theorem phat_rec (m : ℕ) (w : ℝ) :
    phat (m + 2) w = 2 * Real.cos (2 * w) * phat (m + 1) w - phat m w + gg (m + 2) w := by
  have hD := one_sub_pt_ne w
  have hDm : (1 - point w) ^ m ≠ 0 := pow_ne_zero m hD
  have h := congrArg (Polynomial.eval (point w)) (polynomial_add_two m)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h
  rw [← pt_ratio w]
  simp only [phat, gg, pow_succ]
  field_simp
  linear_combination h


private theorem sqrtRow_two : sqrtRow 2 = -(2 * X) := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, sqrtRow, sqrtRow, sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_zero]
  norm_num
  ring

private theorem sqrtRow_three : sqrtRow 3 = -(2 * X) - 2 * X ^ 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, sqrtRow, sqrtRow_two, sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_one]
  norm_num
  ring

private theorem gg_two (w : ℝ) : gg 2 w = 2 * par w ^ 2 * (1 - par w ^ 2) := by
  have hD := one_sub_pt_ne w
  rw [gg, sqrtRow_two, pt_par_sq]
  simp only [eval_neg, eval_mul, eval_ofNat, eval_X]
  field_simp
  ring

private theorem gg_three (w : ℝ) :
    gg 3 w = 2 * par w ^ 2 * (1 - par w ^ 2) * (1 - 2 * par w ^ 2) := by
  have hD := one_sub_pt_ne w
  rw [gg, sqrtRow_three, pt_par_sq]
  simp only [eval_neg, eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow]
  field_simp
  ring

private theorem Tk_five (w : ℝ) :
    Tk w 5 = (1 - 2 * par w ^ 2) * (Real.pi / 4 * (1 - par w ^ 2)) := by
  have h := Trec w 3
  norm_num at h
  rw [Tk_three] at h
  linarith

/-- The normalised square-root family is an explicit multiple of the `Tk` integrals. -/
private theorem gg_eq : ∀ (m : ℕ) (w : ℝ),
    gg (m + 2) w = 8 * par w ^ 2 / Real.pi * Tk w (2 * (m : ℝ) + 3)
  | 0, w => by
      have hpi := Real.pi_ne_zero
      rw [show ((0 : ℕ) + 2) = 2 from rfl, gg_two,
        show (2 * ((0:ℕ) : ℝ) + 3) = 3 by norm_num, Tk_three]
      field_simp
      ring
  | 1, w => by
      have hpi := Real.pi_ne_zero
      rw [show ((1 : ℕ) + 2) = 3 from rfl, gg_three,
        show (2 * ((1:ℕ) : ℝ) + 3) = 5 by norm_num, Tk_five]
      field_simp
      ring
  | m + 2, w => by
      have h0 := gg_eq m w
      have h1 := gg_eq (m + 1) w
      have hg := gg_rec (m + 2) w
      have ht := Trec w (2 * (m : ℝ) + 5)
      have e1 : Tk w (2 * (((m : ℕ) + 1 : ℕ) : ℝ) + 3) = Tk w (2 * (m : ℝ) + 5) :=
        congrArg (Tk w) (by push_cast; ring)
      have e2 : Tk w (2 * (m : ℝ) + 5 + 2) = Tk w (2 * (m : ℝ) + 7) :=
        congrArg (Tk w) (by ring)
      have e3 : Tk w (2 * (m : ℝ) + 5 - 2) = Tk w (2 * (m : ℝ) + 3) :=
        congrArg (Tk w) (by ring)
      rw [e2, e3] at ht
      rw [e1] at h1
      simp only [show m + 2 + 2 = m + 4 from rfl, show m + 2 + 1 = m + 3 from rfl] at hg
      simp only [show m + 1 + 2 = m + 3 from rfl] at h1
      rw [show ((m + 2 : ℕ) + 2) = m + 4 from rfl,
        show (2 * (((m : ℕ) + 2 : ℕ) : ℝ) + 3) = 2 * (m : ℝ) + 7 by push_cast; ring]
      push_cast at hg h0 h1 ⊢
      rw [h0, h1] at hg
      have h4 : ((m : ℝ) + 4) ≠ 0 := by positivity
      apply mul_left_cancel₀ h4
      linear_combination hg - (4 * par w ^ 2 / Real.pi) * ht


private theorem cos_ladder (w t : ℝ) :
    Real.cos (t + 2 * w) = 2 * Real.cos (2 * w) * Real.cos t - Real.cos (t - 2 * w) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The integral representation of the normalised rows: a pure Chebyshev main term plus a
decaying oscillatory remainder. -/
private theorem phat_eq : ∀ (n : ℕ) (w : ℝ), Real.cos w ≠ 0 →
    phat n w =
      atomMass * (Real.cos ((2 * (n : ℝ) + 1) * w) / Real.cos w) +
        8 / Real.pi * Zk w (2 * (n : ℝ) + 1)
  | 0, w, hw => by
      have hpi := Real.pi_ne_zero
      rw [show (2 * ((0:ℕ) : ℝ) + 1) = 1 by norm_num, Zk_one, one_mul, phat]
      simp only [polynomial, eval_one, pow_zero, div_one]
      field_simp
      ring
  | 1, w, hw => by
      have hpi := Real.pi_ne_zero
      have hden := (den5_pos w).ne'
      rw [show (2 * ((1:ℕ) : ℝ) + 1) = 3 by norm_num, Zk_three, Real.cos_three_mul,
        show 4 * Real.cos w ^ 3 - 3 * Real.cos w =
          Real.cos w * (4 * Real.cos w ^ 2 - 3) from by ring, Real.cos_sq', phat]
      simp only [polynomial, eval_add, eval_mul, eval_one, eval_ofNat, eval_X, pow_one]
      rw [point, par_sq]
      field_simp
      ring
  | n + 2, w, hw => by
      have h0 := phat_eq n w hw
      have h1 := phat_eq (n + 1) w hw
      have hp := phat_rec n w
      have hgg := gg_eq n w
      have hz := Zrec w (2 * (n : ℝ) + 3)
      rw [congrArg (Zk w) (show 2 * (n : ℝ) + 3 + 2 = 2 * (n : ℝ) + 5 from by ring),
        congrArg (Zk w) (show 2 * (n : ℝ) + 3 - 2 = 2 * (n : ℝ) + 1 from by ring)] at hz
      rw [congrArg Real.cos (show (2 * (((n + 1 : ℕ)) : ℝ) + 1) * w
            = (2 * (n : ℝ) + 3) * w from by push_cast; ring),
        congrArg (Zk w) (show 2 * (((n + 1 : ℕ)) : ℝ) + 1 = 2 * (n : ℝ) + 3 from by
          push_cast; ring)] at h1
      rw [congrArg Real.cos (show (2 * (((n + 2 : ℕ)) : ℝ) + 1) * w
            = (2 * (n : ℝ) + 5) * w from by push_cast; ring),
        congrArg (Zk w) (show 2 * (((n + 2 : ℕ)) : ℝ) + 1 = 2 * (n : ℝ) + 5 from by
          push_cast; ring)]
      have ecos : Real.cos ((2 * (n : ℝ) + 5) * w) =
          2 * Real.cos (2 * w) * Real.cos ((2 * (n : ℝ) + 3) * w) -
            Real.cos ((2 * (n : ℝ) + 1) * w) := by
        have h := cos_ladder w ((2 * (n : ℝ) + 3) * w)
        rw [show (2 * (n : ℝ) + 3) * w + 2 * w = (2 * (n : ℝ) + 5) * w from by ring,
          show (2 * (n : ℝ) + 3) * w - 2 * w = (2 * (n : ℝ) + 1) * w from by ring] at h
        exact h
      rw [hp, h0, h1, hgg, ecos]
      linear_combination (-8 / Real.pi) * hz



/-- The uniform lower bound on the endpoint atom needed at `c = 1`. -/
theorem atomMass_ge : (17 : ℝ) / 45 ≤ atomMass := by
  let f : ℝ → ℝ := fun b =>
    16 / 45 * Real.cos b ^ 4 - 4 / 5 * Real.cos b ^ 2 + 29 / 45
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpoint (b : ℝ) : f b ≤ 1 / (1 + 4 * Real.cos b ^ 2) := by
    have hd := one_add_four_cos_sq_pos b
    rw [le_div_iff₀ hd]
    have h := mul_nonneg (show 0 ≤ 4 - 4 * Real.cos b ^ 2 by
      nlinarith [Real.cos_sq_le_one b]) (sq_nonneg (4 * Real.cos b ^ 2 - 2))
    dsimp [f]
    nlinarith
  have hfour : (∫ b in (0 : ℝ)..(Real.pi / 2), Real.cos b ^ 4) = 3 * Real.pi / 16 := by
    have hi : (∫ b in (0 : ℝ)..(Real.pi / 2),
        Real.cos b ^ 2 - Real.sin b ^ 2 * Real.cos b ^ 2) =
        Real.pi / 4 - Real.pi / 16 := by
      have h1 : IntervalIntegrable (fun b : ℝ => Real.cos b ^ 2) volume 0 (Real.pi / 2) :=
        (Real.continuous_cos.pow 2).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun b : ℝ => Real.sin b ^ 2 * Real.cos b ^ 2)
          volume 0 (Real.pi / 2) :=
        ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2, int_cos_sq, int_sin_sq_cos_sq]
    have he (b : ℝ) : Real.cos b ^ 4 =
        Real.cos b ^ 2 - Real.sin b ^ 2 * Real.cos b ^ 2 := by
      linear_combination Real.cos b ^ 2 * (Real.sin_sq_add_cos_sq b)
    rw [intervalIntegral.integral_congr (fun b _ => he b), hi]
    ring
  have hint : (∫ b in (0 : ℝ)..(Real.pi / 2), f b) = 17 * Real.pi / 90 := by
    have he (b : ℝ) : f b = (16 / 45 : ℝ) * Real.cos b ^ 4 +
        (-4 / 5 : ℝ) * Real.cos b ^ 2 + (29 / 45 : ℝ) * 1 := by dsimp [f]; ring
    rw [intervalIntegral.integral_congr (fun b _ => he b),
      int_lin3
        (show Continuous (fun b : ℝ => Real.cos b ^ 4) from Real.continuous_cos.pow 4)
        (show Continuous (fun b : ℝ => Real.cos b ^ 2) from Real.continuous_cos.pow 2)
        (show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const),
      hfour, int_cos_sq, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    ring
  have hmono := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    (hf.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (continuous_invw.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (fun b _ => hpoint b)
  rw [hint] at hmono
  rw [atomMass, le_div_iff₀ Real.pi_pos]
  change 17 * Real.pi / 90 ≤ reciprocalIntegral at hmono
  linarith

/-- The density in angle coordinates has precisely the complementary mass. -/
theorem integral_weight :
    (∫ b in (0 : ℝ)..(Real.pi / 2),
      8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2))) = 1 - atomMass := by
  rw [intervalIntegral.integral_const_mul, int_cos_sq_div, atomMass]
  field_simp
  ring

/-- The native quadratic recurrence is the Chebyshev moment integral, after the
increasing fractional change of variables from the short proof. -/
theorem integral_representation (n : ℕ) {w : ℝ} (hw : Real.cos w ≠ 0) :
    (polynomial n).eval (point w) / (1 - point w) ^ n =
      atomMass * (ChebyshevTransform.row n).eval (-4 * Real.sin w ^ 2) +
      ∫ b in (0 : ℝ)..(Real.pi / 2),
        8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) *
          (ChebyshevTransform.row n).eval
            (-4 * ((2 / Real.sqrt 5 * Real.sin b) * Real.sin w) ^ 2) := by
  have he (b : ℝ) :
      8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) *
          (ChebyshevTransform.row n).eval
            (-4 * ((2 / Real.sqrt 5 * Real.sin b) * Real.sin w) ^ 2) =
        8 / Real.pi * ZI w (2 * n + 1) b := by
    have hsin := sin_ang w b
    have harg : ((2 / Real.sqrt 5 * Real.sin b) * Real.sin w) = Real.sin (ang w b) := by
      rw [hsin, par]
      ring
    rw [harg, ChebyshevTransform.row_eval n (cos_ang_ne w b)]
    dsimp [ZI, TI]
    ring
  rw [intervalIntegral.integral_congr (fun b _ => he b),
    intervalIntegral.integral_const_mul, ChebyshevTransform.row_eval n hw]
  exact phat_eq n w hw

/-- A native row sequence with the same numerator and denominator recurrences
is the canonical A339000 family. This interface retains only algebraic obligations. -/
theorem eq_polynomial_of_recurrence {P Q : ℕ → ℝ[X]}
    (hP0 : P 0 = 1) (hP1 : P 1 = 1 + 2 * X)
    (hQ0 : Q 0 = 1) (hQ1 : Q 1 = -(1 + X))
    (hQ : ∀ m : ℕ, C ((m : ℝ) + 2) * Q (m + 2) =
      (1 + X) * C (2 * (m : ℝ) + 1) * Q (m + 1) -
        (1 - X) ^ 2 * C ((m : ℝ) - 1) * Q m)
    (hP : ∀ m : ℕ, P (m + 2) =
      (2 + 3 * X) * P (m + 1) - (1 - X) ^ 2 * P m + Q (m + 2)) :
    ∀ n, P n = polynomial n := by
  have hQeq (n : ℕ) : Q n = sqrtRow n := by
    induction n using Nat.twoStepInduction with
    | zero => exact hQ0
    | one => exact hQ1
    | more n ih ih1 =>
      apply mul_left_cancel₀ (show C ((n : ℝ) + 2) ≠ 0 by exact C_ne_zero.mpr (by positivity))
      rw [hQ, sqrtRow_rec, ih, ih1]
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hP0
  | one => exact hP1
  | more n ih ih1 => rw [hP, polynomial_add_two, ih, ih1, hQeq]

/-- The square-root numerator has degree at most its row index. -/
theorem sqrtRow_natDegree_le (n : ℕ) : (sqrtRow n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sqrtRow]
  | one => simp only [sqrtRow]; compute_degree
  | more n ih ih1 =>
    rw [sqrtRow]
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hd : ((1 + X : ℝ[X]) * C (2 * (n : ℝ) + 1)).natDegree ≤ 1 :=
        (natDegree_mul_C_le _ _).trans (by compute_degree)
      lia
    · apply natDegree_mul_le.trans
      have hd : (((1 - X : ℝ[X]) ^ 2) * C ((n : ℝ) - 1)).natDegree ≤ 2 :=
        (natDegree_mul_C_le _ _).trans (by compute_degree)
      lia

/-- The denominator recurrence preserves the row-index degree bound. -/
theorem polynomial_natDegree_le (n : ℕ) : (polynomial n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial]
  | one => simp [polynomial]
  | more n ih ih1 =>
    rw [polynomial_add_two]
    apply (natDegree_add_le _ _).trans
    apply max_le _ (sqrtRow_natDegree_le _)
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hd : (2 + 3 * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      lia
    · apply natDegree_mul_le.trans
      have hd : ((1 - X : ℝ[X]) ^ 2).natDegree ≤ 2 := by compute_degree
      lia

end RealRooted.A339000
