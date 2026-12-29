module

public import RealRooted.Chebyshev.CubicIntegral
public import RealRooted.Chebyshev.CubicMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import RealRooted.Mathlib.RingTheory.PowerSeries.Sqrt
import RealRooted.RootCounting.CubicSignGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The A339000 parameter family

For `c > 0` the rows `P_n^{(c)}` have the generating function
`sqrt (1 - 2(1+x)t + (1-x)²t²) / (1 - (2 + (c+2)x)t + (1-x)²t²)`.
We define them by the inhomogeneous three-term recurrence of this quotient, whose
forcing term is the square-root numerator `A339000.sqrtRow`.

Main results (issue #2297):
* `mk_polynomial_mul_denominator`, `mk_sqrtRow_eq_sqrt`: the recurrence rows have the
  generating function (1); the numerator is `PowerSeries.sqrt` of the radicand.
* `polynomial_eval_point` (Lemma 2): after the fractional substitution `ξ_c(w)` the
  normalized rows are `√(c/(c+4)) cos((2n+1)w) / cos w` plus `8/π` times an
  oscillatory integral `Z_c(w, 2n+1)`.
* `abs_oscIntegral_le` (Lemma 3): `|Z_c(w,K)| ≤ V(c)/(K a)`, from the integration by
  parts bound `abs_integral_mul_deriv_mul_cos_le` and the exact variation
  `integral_abs_deriv_weight`.
* `polynomial_roots` (Theorem 1): if `(π² - 2)c + 4√c ≥ 8` (in particular if `c ≥ 1`),
  then `P_n^{(c)}` has degree `n` and `n` simple roots in `(-4/c, 0)`, one in each gap
  of the transported Chebyshev grid. The root count uses
  `Polynomial.splits_nodup_unique_roots_of_strictAnti_alternating`.
* `polynomial_one_eq`: at `c = 1` the family is the A339000 row family.

The integral recurrences generalize those of `RealRooted.Chebyshev.CubicIntegral`.

See https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory Set

namespace RealRooted.CubicFamily

/-! ### The family -/

/-- The rows `P_n^{(c)}` of issue #2297, defined by the recurrence of the generating
function `sqrt (1 - 2(1+x)t + (1-x)²t²) / (1 - (2 + (c+2)x)t + (1-x)²t²)`. -/
noncomputable def polynomial (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + C (c + 1) * X
  | n + 2 => (2 + C (c + 2) * X) * polynomial c (n + 1) -
      (1 - X) ^ 2 * polynomial c n + A339000.sqrtRow (n + 2)

/-- The inhomogeneous three-term recurrence of the family. -/
theorem polynomial_add_two (c : ℝ) (n : ℕ) :
    polynomial c (n + 2) = (2 + C (c + 2) * X) * polynomial c (n + 1) -
      (1 - X) ^ 2 * polynomial c n + A339000.sqrtRow (n + 2) := rfl

private theorem sqrtRow_rec (m : ℕ) :
    C ((m : ℝ) + 2) * A339000.sqrtRow (m + 2) =
      (1 + X) * C (2 * (m : ℝ) + 1) * A339000.sqrtRow (m + 1) -
        (1 - X) ^ 2 * C ((m : ℝ) - 1) * A339000.sqrtRow m := by
  rw [A339000.sqrtRow, ← mul_assoc, ← C_mul]
  have hm : ((m : ℝ) + 2) * (1 / ((m : ℝ) + 2)) = 1 := by
    have : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  rw [hm, C_1, one_mul]

/-- The rows have degree at most their index. -/
theorem polynomial_natDegree_le (c : ℝ) (n : ℕ) : (polynomial c n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial]
  | one => simp only [polynomial]; compute_degree
  | more n ih ih1 =>
    rw [polynomial_add_two]
    apply (natDegree_add_le _ _).trans
    apply max_le _ (A339000.sqrtRow_natDegree_le _)
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (by compute_degree) ih1).trans_eq (by lia)
    · exact (natDegree_mul_le_of_le (by compute_degree) ih).trans_eq (by lia)

private theorem sqrtRow_eval_zero_add_two (m : ℕ) : (A339000.sqrtRow (m + 2)).eval 0 = 0 := by
  have hrec (m : ℕ) := congrArg (eval 0) (sqrtRow_rec m)
  simp only [eval_mul, eval_C, eval_sub, eval_add, eval_one, eval_X, eval_pow] at hrec
  have h0 : (A339000.sqrtRow 0).eval 0 = 1 := by simp [A339000.sqrtRow]
  have h1 : (A339000.sqrtRow 1).eval 0 = -1 := by simp [A339000.sqrtRow]
  have h2 : (A339000.sqrtRow 2).eval 0 = 0 := by
    have h := hrec 0
    rw [h0, h1] at h
    norm_num at h
    linarith
  induction m using Nat.twoStepInduction with
  | zero => exact h2
  | one =>
    have h := hrec 1
    rw [h2] at h
    norm_num at h
    exact h
  | more m ih ih1 =>
    have h := hrec (m + 2)
    rw [ih, ih1] at h
    push_cast at h
    have hm : ((m : ℝ) + 2 + 2) ≠ 0 := by positivity
    simpa [hm] using h

/-- Every row has constant term one. -/
theorem polynomial_eval_zero (c : ℝ) (n : ℕ) : (polynomial c n).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial]
  | one => simp [polynomial]
  | more n ih ih1 =>
    rw [polynomial_add_two]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      ih, ih1, sqrtRow_eval_zero_add_two]
    norm_num

/-- At `c = 1` the family is the A339000 row family. -/
theorem polynomial_one_eq : polynomial 1 = A339000.polynomial := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    change 1 + C ((1 : ℝ) + 1) * X = 1 + 2 * X
    rw [show (1 : ℝ) + 1 = 2 by norm_num, map_ofNat]
  | more n ih ih1 =>
    rw [polynomial_add_two, ih, ih1]
    change _ = (2 + 3 * X) * A339000.polynomial (n + 1) -
      (1 - X) ^ 2 * A339000.polynomial n + A339000.sqrtRow (n + 2)
    rw [show (1 : ℝ) + 2 = 3 by norm_num, map_ofNat]

/-! ### The generating function -/

/-- The radicand `1 - 2(1+x)t + (1-x)²t²` of the generating function (1). -/
noncomputable def radicand : PowerSeries ℝ[X] :=
  1 - PowerSeries.C (2 * (1 + X)) * PowerSeries.X +
    PowerSeries.C ((1 - X) ^ 2) * PowerSeries.X ^ 2

/-- The denominator `1 - (2 + (c+2)x)t + (1-x)²t²` of the generating function (1). -/
noncomputable def denominator (c : ℝ) : PowerSeries ℝ[X] :=
  1 - PowerSeries.C (2 + C (c + 2) * X) * PowerSeries.X +
    PowerSeries.C ((1 - X) ^ 2) * PowerSeries.X ^ 2

private theorem coeff_succ_derivative_mul_X_sq (y : PowerSeries ℝ[X]) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.derivative y * PowerSeries.X ^ 2) =
      PowerSeries.coeff m y * (m : ℝ[X]) := by
  rcases m with _ | k
  · simp [PowerSeries.coeff_mul_X_pow']
  · rw [show k + 1 + 1 = k + 2 by ring, PowerSeries.coeff_mul_X_pow,
      PowerSeries.coeff_derivative]
    push_cast
    ring

private theorem constantCoeff_radicand : PowerSeries.constantCoeff radicand = 1 := by
  simp [radicand]

/-- The coefficient recurrence of the square root of the radicand. -/
private theorem coeff_sqrt_radicand_rec (m : ℕ) :
    ((m : ℝ[X]) + 2) * PowerSeries.coeff (m + 2) (PowerSeries.sqrt radicand) =
      (1 + X) * (2 * (m : ℝ[X]) + 1) * PowerSeries.coeff (m + 1) (PowerSeries.sqrt radicand) -
        (1 - X) ^ 2 * ((m : ℝ[X]) - 1) * PowerSeries.coeff m (PowerSeries.sqrt radicand) := by
  set G := PowerSeries.sqrt radicand
  have h := PowerSeries.two_mul_mul_derivative_sqrt constantCoeff_radicand
  have hd : PowerSeries.derivative radicand = -PowerSeries.C (2 * (1 + X)) +
      PowerSeries.C ((1 - X) ^ 2 * 2) * PowerSeries.X := by
    simp only [radicand, map_add, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_C_mul_X, PowerSeries.derivative_C_mul_X_sq]
    ring
  have hl : 2 * radicand * PowerSeries.derivative G =
      PowerSeries.C 2 * PowerSeries.derivative G -
        PowerSeries.C (2 * (2 * (1 + X))) * (PowerSeries.derivative G * PowerSeries.X) +
        PowerSeries.C (2 * (1 - X) ^ 2) * (PowerSeries.derivative G * PowerSeries.X ^ 2) := by
    simp only [radicand, map_mul, map_ofNat]
    ring
  have hr : PowerSeries.derivative radicand * G =
      -PowerSeries.C (2 * (1 + X)) * G + PowerSeries.C ((1 - X) ^ 2 * 2) * (G * PowerSeries.X) := by
    rw [hd]
    ring
  rw [hl, hr] at h
  have hc := congrArg (PowerSeries.coeff (m + 1)) h
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, neg_mul,
    PowerSeries.coeff_succ_mul_X, coeff_succ_derivative_mul_X_sq,
    PowerSeries.coeff_derivative] at hc
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ[X]) ≠ 0)
  push_cast at hc
  linear_combination hc

/-- The square-root numerator of (1) is the canonical square root of the radicand. -/
theorem mk_sqrtRow_eq_sqrt : PowerSeries.mk A339000.sqrtRow = PowerSeries.sqrt radicand := by
  set G := PowerSeries.sqrt radicand
  have h0 : PowerSeries.coeff 0 G = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_sqrt constantCoeff_radicand]
  have h1 : PowerSeries.coeff 1 G = -(1 + X) := by
    have h := congrArg (PowerSeries.coeff 0)
      (PowerSeries.two_mul_mul_derivative_sqrt constantCoeff_radicand)
    have hl : 2 * radicand * PowerSeries.derivative G =
        PowerSeries.C 2 * PowerSeries.derivative G -
          PowerSeries.C (2 * (2 * (1 + X))) * (PowerSeries.derivative G * PowerSeries.X) +
          PowerSeries.C (2 * (1 - X) ^ 2) * (PowerSeries.derivative G * PowerSeries.X ^ 2) := by
      simp only [radicand, map_mul, map_ofNat]
      ring
    have hr : PowerSeries.derivative radicand * G =
        -PowerSeries.C (2 * (1 + X)) * G +
          PowerSeries.C ((1 - X) ^ 2 * 2) * (G * PowerSeries.X) := by
      simp only [radicand, map_add, map_sub, PowerSeries.derivative_one,
        PowerSeries.derivative_C_mul_X, PowerSeries.derivative_C_mul_X_sq]
      ring
    rw [hl, hr] at h
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, neg_mul,
      PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_derivative,
      h0] at h
    norm_num at h
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ[X]) ≠ 0)
    linear_combination h
  have key (n : ℕ) : PowerSeries.coeff n G = A339000.sqrtRow n := by
    induction n using Nat.twoStepInduction with
    | zero => rw [h0]; rfl
    | one => rw [h1]; rfl
    | more n ih ih1 =>
      have hs := sqrtRow_rec n
      simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, map_one] at hs
      apply mul_left_cancel₀ (by exact_mod_cast (show n + 2 ≠ 0 by lia) : ((n : ℝ[X]) + 2) ≠ 0)
      rw [coeff_sqrt_radicand_rec, ih, ih1, hs]
  ext n
  rw [PowerSeries.coeff_mk, key]

/-- The generating function (1): `(∑ P_n^{(c)} t^n) (1 - (2+(c+2)x)t + (1-x)²t²)` is the
square root of `1 - 2(1+x)t + (1-x)²t²` with constant coefficient one. -/
theorem mk_polynomial_mul_denominator (c : ℝ) :
    PowerSeries.mk (polynomial c) * denominator c = PowerSeries.sqrt radicand := by
  rw [← mk_sqrtRow_eq_sqrt]
  have he : PowerSeries.mk (polynomial c) * denominator c =
      PowerSeries.mk (polynomial c) -
        PowerSeries.C (2 + C (c + 2) * X) * (PowerSeries.mk (polynomial c) * PowerSeries.X) +
        PowerSeries.C ((1 - X) ^ 2) *
          (PowerSeries.mk (polynomial c) * PowerSeries.X ^ 2) := by
    rw [denominator]
    ring
  rw [he]
  refine PowerSeries.ext fun n => ?_
  rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp [polynomial, A339000.sqrtRow, PowerSeries.coeff_mul_X_pow']
  · have hX := PowerSeries.coeff_succ_mul_X 0 (PowerSeries.mk (polynomial c))
    rw [zero_add] at hX
    rw [hX, PowerSeries.coeff_mul_X_pow']
    simp only [PowerSeries.coeff_mk, polynomial, A339000.sqrtRow, map_add, C_1, map_ofNat]
    norm_num
    ring
  · rw [PowerSeries.coeff_succ_mul_X, show n + 1 + 1 = n + 2 from rfl,
      PowerSeries.coeff_mul_X_pow]
    simp only [PowerSeries.coeff_mk, polynomial_add_two]
    ring

/-! ### Oscillatory integrals -/

/-- The amplitude `a = 2 sin w / √(c+4)` of issue #2297. -/
noncomputable def amplitude (c w : ℝ) : ℝ := 2 * Real.sin w / Real.sqrt (c + 4)

/-- The phase `φ(b) = arcsin (a sin b)` of issue #2297. -/
noncomputable def phase (c w b : ℝ) : ℝ := Real.arcsin (amplitude c w * Real.sin b)

/-- The oscillatory integral `Z_c(w,K)` of issue #2297, display (4). -/
noncomputable def oscIntegral (c w K : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..(Real.pi / 2), Real.cos (K * phase c w b) * Real.cos b ^ 2 /
    ((c + 4 * Real.cos b ^ 2) * Real.cos (phase c w b))

/-- The fractional substitution `ξ_c(w)` of issue #2297, display (2). -/
noncomputable def point (c w : ℝ) : ℝ := -(4 * Real.sin w ^ 2) / (c + 4 - 4 * Real.sin w ^ 2)

private noncomputable def ang (a b : ℝ) : ℝ := Real.arcsin (a * Real.sin b)

private noncomputable def TI (a k b : ℝ) : ℝ :=
  Real.cos (k * ang a b) * Real.cos b ^ 2 / Real.cos (ang a b)

private noncomputable def Tk (a k : ℝ) : ℝ := ∫ b in (0:ℝ)..(Real.pi / 2), TI a k b

private theorem abs_mul_sin_lt_one {a : ℝ} (ha : |a| < 1) (b : ℝ) : |a * Real.sin b| < 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg (Real.sin b), Real.abs_sin_le_one b]

private theorem sin_ang {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    Real.sin (ang a b) = a * Real.sin b := by
  have h := abs_lt.mp (abs_mul_sin_lt_one ha b)
  exact Real.sin_arcsin h.1.le h.2.le

private theorem cos_ang_sq {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    Real.cos (ang a b) ^ 2 = 1 - (a * Real.sin b) ^ 2 := by
  rw [ang, Real.cos_arcsin, Real.sq_sqrt]
  nlinarith [abs_mul_sin_lt_one ha b, abs_nonneg (a * Real.sin b), sq_abs (a * Real.sin b)]

private theorem cos_ang_pos {a : ℝ} (ha : |a| < 1) (b : ℝ) : 0 < Real.cos (ang a b) := by
  rw [ang, Real.cos_arcsin]
  apply Real.sqrt_pos.2
  nlinarith [abs_mul_sin_lt_one ha b, abs_nonneg (a * Real.sin b), sq_abs (a * Real.sin b)]

private theorem cos_ang_ne {a : ℝ} (ha : |a| < 1) (b : ℝ) : Real.cos (ang a b) ≠ 0 :=
  (cos_ang_pos ha b).ne'

private theorem continuous_ang (a : ℝ) : Continuous (ang a) :=
  Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_sin)

private theorem continuous_TI {a : ℝ} (ha : |a| < 1) (k : ℝ) : Continuous (TI a k) := by
  unfold TI
  exact (((Real.continuous_cos.comp (continuous_const.mul (continuous_ang a))).mul
    (Real.continuous_cos.pow 2)).div
      (Real.continuous_cos.comp (continuous_ang a)) (fun b => cos_ang_ne ha b))

private theorem hasDerivAt_ang {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    HasDerivAt (fun b => ang a b) (a * Real.cos b / Real.cos (ang a b)) b := by
  have h := abs_lt.mp (abs_mul_sin_lt_one ha b)
  simpa only [ang, Real.cos_arcsin, one_div, div_eq_mul_inv,
    mul_comm, one_mul, Function.comp_def] using
    (Real.hasDerivAt_arcsin (ne_of_gt h.1) (ne_of_lt h.2)).comp b
      ((Real.hasDerivAt_sin b).const_mul a)

/-- The pointwise identity behind the three-term recursion for `Tk`. -/
private theorem Trec_pointwise {a : ℝ} (ha : |a| < 1) (k b : ℝ) :
    4 * a * (k * (a * Real.cos b / Real.cos (ang a b)) *
        Real.cos (k * ang a b) * Real.cos b ^ 3 +
        Real.sin (k * ang a b) * (3 * Real.cos b ^ 2 * (-Real.sin b))) =
      k * (TI a (k + 2) b + TI a (k - 2) b) -
        2 * k * (1 - 2 * a ^ 2) * TI a k b -
        3 * (TI a (k - 2) b - TI a (k + 2) b) := by
  have hsc := sin_ang ha b ▸ Real.sin_sq_add_cos_sq (ang a b)
  unfold TI
  rw [show (k + 2) * ang a b = k * ang a b + 2 * ang a b by ring,
    show (k - 2) * ang a b = k * ang a b - 2 * ang a b by ring, Real.cos_add, Real.cos_sub,
    Real.sin_two_mul, Real.cos_two_mul', sin_ang ha]
  field_simp [cos_ang_ne ha b]
  linear_combination (4 * a ^ 2 * k * Real.cos (k * ang a b) * Real.cos b ^ 2) *
    Real.sin_sq_add_cos_sq b - 2 * k * Real.cos (k * ang a b) * Real.cos b ^ 2 * hsc

private theorem int_lin3 {f1 f2 f3 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2)
    (h3 : Continuous f3) (c1 c2 c3 : ℝ) :
    (∫ b in (0:ℝ)..(Real.pi / 2), (c1 * f1 b + c2 * f2 b + c3 * f3 b)) =
      c1 * (∫ b in (0:ℝ)..(Real.pi / 2), f1 b) + c2 * (∫ b in (0:ℝ)..(Real.pi / 2), f2 b) +
        c3 * (∫ b in (0:ℝ)..(Real.pi / 2), f3 b) := by
  have i1 := (h1.intervalIntegrable (μ := volume) (0:ℝ) (Real.pi / 2)).const_mul c1
  have i2 := (h2.intervalIntegrable (μ := volume) (0:ℝ) (Real.pi / 2)).const_mul c2
  have i3 := (h3.intervalIntegrable (μ := volume) (0:ℝ) (Real.pi / 2)).const_mul c3
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- The three-term recursion for `Tk`. -/
private theorem Trec {a : ℝ} (ha : |a| < 1) (k : ℝ) :
    (k + 3) * Tk a (k + 2) =
      2 * k * (1 - 2 * a ^ 2) * Tk a k - (k - 3) * Tk a (k - 2) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ b, F b =
      k * (a * Real.cos b / Real.cos (ang a b)) * Real.cos (k * ang a b) * Real.cos b ^ 3 +
        Real.sin (k * ang a b) * (3 * Real.cos b ^ 2 * (-Real.sin b)) := ⟨_, fun _ => rfl⟩
  have hderiv : ∀ b,
      HasDerivAt (fun b : ℝ => Real.sin (k * ang a b) * Real.cos b ^ 3) (F b) b := fun b => by
      rw [hF]
      exact (((hasDerivAt_ang ha b).const_mul k).sin.mul
        ((Real.hasDerivAt_cos b).pow 3)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  have hcont : Continuous F := by
    rw [show F = _ from funext hF]
    have := continuous_ang a
    fun_prop (disch := exact fun b => cos_ang_ne ha b)
  have hzero : (∫ b in (0:ℝ)..(Real.pi / 2), F b) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hderiv b)
      (hcont.intervalIntegrable _ _)]
    simp [ang]
  have hexp : (∫ b in (0:ℝ)..(Real.pi / 2), (4 * a) * F b) =
      (k + 3) * Tk a (k + 2) + (k - 3) * Tk a (k - 2) +
        (-(2 * k * (1 - 2 * a ^ 2))) * Tk a k := by
    rw [Tk, Tk, Tk, ← int_lin3 (continuous_TI ha (k + 2)) (continuous_TI ha (k - 2))
      (continuous_TI ha k)]
    exact intervalIntegral.integral_congr fun b _ => by
      simp only [hF]
      linarith [Trec_pointwise ha k b]
  rw [intervalIntegral.integral_const_mul, hzero, mul_zero] at hexp
  linarith [hexp]

/-! ### The weighted integrals `Zk` -/

private noncomputable def ZI (c a k b : ℝ) : ℝ :=
  Real.cos (k * ang a b) * Real.cos b ^ 2 / ((c + 4 * Real.cos b ^ 2) * Real.cos (ang a b))

private noncomputable def Zk (c a k : ℝ) : ℝ := ∫ b in (0:ℝ)..(Real.pi / 2), ZI c a k b

private theorem den_pos {c : ℝ} (hc : 0 < c) (b : ℝ) : 0 < c + 4 * Real.cos b ^ 2 := by
  positivity

private theorem continuous_den (c : ℝ) : Continuous fun b : ℝ => c + 4 * Real.cos b ^ 2 :=
  continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2))

private theorem ZI_eq (c a k b : ℝ) : ZI c a k b = TI a k b / (c + 4 * Real.cos b ^ 2) := by
  rw [ZI, TI, div_div, mul_comm (Real.cos (ang a b))]

private theorem continuous_ZI {c a : ℝ} (hc : 0 < c) (ha : |a| < 1) (k : ℝ) :
    Continuous (ZI c a k) := by
  rw [show ZI c a k = fun b => TI a k b / (c + 4 * Real.cos b ^ 2) from funext (ZI_eq c a k)]
  exact (continuous_TI ha k).div (continuous_den c) (fun b => (den_pos hc b).ne')

/-- The inhomogeneous three-term relation for `Zk`. -/
private theorem Zrec {c a : ℝ} (hc : 0 < c) (ha : |a| < 1) (k : ℝ) :
    Zk c a (k + 2) - (2 - (c + 4) * a ^ 2) * Zk c a k + Zk c a (k - 2) = a ^ 2 * Tk a k := by
  have key (b : ℝ) :
      ZI c a (k + 2) b + (-(2 - (c + 4) * a ^ 2)) * ZI c a k b + ZI c a (k - 2) b =
        a ^ 2 * TI a k b := by
    have hd := (den_pos hc b).ne'
    have hden : c + 4 * Real.cos b ^ 2 = c + 4 - 4 * Real.sin b ^ 2 := by
      linear_combination 4 * Real.sin_sq_add_cos_sq b
    have hT : TI a (k + 2) b + (-(2 - (c + 4) * a ^ 2)) * TI a k b + TI a (k - 2) b =
        a ^ 2 * (c + 4 - 4 * Real.sin b ^ 2) * TI a k b := by
      have hca := cos_ang_ne ha b
      have hcos2 : Real.cos (2 * ang a b) = 1 - 2 * (a * Real.sin b) ^ 2 := by
        rw [Real.cos_two_mul, ← sin_ang ha b]
        nlinarith [Real.sin_sq_add_cos_sq (ang a b)]
      unfold TI
      rw [show (k + 2) * ang a b = k * ang a b + 2 * ang a b by ring,
        show (k - 2) * ang a b = k * ang a b - 2 * ang a b by ring,
        Real.cos_add, Real.cos_sub, hcos2]
      field_simp
      ring
    rw [ZI_eq, ZI_eq, ZI_eq, ← mul_div_assoc, ← add_div, ← add_div, hT, ← hden]
    field_simp
  have h := int_lin3 (continuous_ZI hc ha (k + 2)) (continuous_ZI hc ha k)
    (continuous_ZI hc ha (k - 2)) 1 (-(2 - (c + 4) * a ^ 2)) 1
  rw [intervalIntegral.integral_congr (g := fun b => a ^ 2 * TI a k b)
    fun b _ => by simpa using key b, intervalIntegral.integral_const_mul] at h
  unfold Zk Tk
  linarith

/-! ### Base values -/

private theorem int_cos_sq : (∫ b in (0:ℝ)..(Real.pi / 2), Real.cos b ^ 2) = Real.pi / 4 := by
  rw [integral_cos_sq]
  simp
  ring

private theorem int_sin_sq_cos_sq :
    (∫ b in (0:ℝ)..(Real.pi / 2), Real.sin b ^ 2 * Real.cos b ^ 2) = Real.pi / 16 := by
  rw [integral_sin_sq_mul_cos_sq, show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring,
    Real.sin_two_pi]
  simp only [sub_zero, mul_zero, Real.sin_zero, zero_div]
  ring

/-- The reciprocal integral `∫ db / (c + 4 cos² b)`. -/
private noncomputable def recip (c : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..(Real.pi / 2), 1 / (c + 4 * Real.cos b ^ 2)

/-- The endpoint weight of the representation, before its closed form is known. -/
private noncomputable def atom (c : ℝ) : ℝ := 2 * c * recip c / Real.pi

private theorem continuous_inv_den {c : ℝ} (hc : 0 < c) :
    Continuous (fun b : ℝ => 1 / (c + 4 * Real.cos b ^ 2)) :=
  continuous_const.div (continuous_den c) (fun b => (den_pos hc b).ne')

private theorem continuous_cos_sq_div {c : ℝ} (hc : 0 < c) :
    Continuous (fun b : ℝ => Real.cos b ^ 2 / (c + 4 * Real.cos b ^ 2)) :=
  (Real.continuous_cos.pow 2).div (continuous_den c) (fun b => (den_pos hc b).ne')

private theorem int_cos_sq_div {c : ℝ} (hc : 0 < c) :
    (∫ b in (0:ℝ)..(Real.pi / 2), Real.cos b ^ 2 / (c + 4 * Real.cos b ^ 2)) =
      (Real.pi / 2 - c * recip c) / 4 := by
  have key : ∀ b : ℝ, Real.cos b ^ 2 / (c + 4 * Real.cos b ^ 2) =
      (1/4 : ℝ) * 1 + (-(c/4) : ℝ) * (1 / (c + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ) := by
    intro b
    have hd := (den_pos hc b).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_congr (g := fun b => (1/4 : ℝ) * 1 +
      (-(c/4) : ℝ) * (1 / (c + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ)) (fun b _ => key b),
    int_lin3 continuous_const (continuous_inv_den hc) continuous_const, recip]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

private theorem int_cos_four_div {c : ℝ} (hc : 0 < c) :
    (∫ b in (0:ℝ)..(Real.pi / 2), Real.cos b ^ 4 / (c + 4 * Real.cos b ^ 2)) =
      Real.pi / 16 - c / 4 * ((Real.pi / 2 - c * recip c) / 4) := by
  have key : ∀ b : ℝ, Real.cos b ^ 4 / (c + 4 * Real.cos b ^ 2) =
      1 / 4 * Real.cos b ^ 2 - c / 4 * (Real.cos b ^ 2 / (c + 4 * Real.cos b ^ 2)) := fun b => by
    have hd := (den_pos hc b).ne'
    field_simp
    ring
  simp_rw [key]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_sq, int_cos_sq_div hc]
  · ring
  · exact ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  · exact ((continuous_cos_sq_div hc).const_mul _).intervalIntegrable _ _

private theorem TI_three {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    TI a 3 b = (1 - 4 * a ^ 2 * Real.sin b ^ 2) * Real.cos b ^ 2 := by
  have hc := cos_ang_ne ha b
  have h := cos_ang_sq ha b
  unfold TI
  rw [Real.cos_three_mul]
  field_simp
  nlinarith [h, Real.cos_three_mul (ang a b)]

private theorem Tk_three {a : ℝ} (ha : |a| < 1) : Tk a 3 = Real.pi / 4 * (1 - a ^ 2) := by
  have h : ∀ b : ℝ, TI a 3 b =
      (1:ℝ) * (Real.cos b ^ 2) + (-(4 * a ^ 2)) * (Real.sin b ^ 2 * Real.cos b ^ 2)
        + 0 * (1:ℝ) := by
    intro b
    rw [TI_three ha]
    ring
  rw [Tk, intervalIntegral.integral_congr (fun b _ => h b),
    int_lin3 (show Continuous (fun b : ℝ => Real.cos b ^ 2) from Real.continuous_cos.pow 2)
      (show Continuous (fun b : ℝ => Real.sin b ^ 2 * Real.cos b ^ 2) from
        (Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)) continuous_const,
    int_cos_sq, int_sin_sq_cos_sq]
  ring

private theorem TI_one {a : ℝ} (ha : |a| < 1) (b : ℝ) : TI a 1 b = Real.cos b ^ 2 := by
  have hc := cos_ang_ne ha b
  unfold TI
  rw [one_mul]
  field_simp

private theorem Zk_one {c a : ℝ} (hc : 0 < c) (ha : |a| < 1) :
    Zk c a 1 = (Real.pi / 2 - c * recip c) / 4 := by
  have h : ∀ b : ℝ, ZI c a 1 b = Real.cos b ^ 2 / (c + 4 * Real.cos b ^ 2) := by
    intro b; rw [ZI_eq, TI_one ha]
  rw [Zk, intervalIntegral.integral_congr (fun b _ => h b), int_cos_sq_div hc]

private theorem Zk_three {c a : ℝ} (hc : 0 < c) (ha : |a| < 1) :
    Zk c a 3 = (1 - 4 * a ^ 2) * ((Real.pi / 2 - c * recip c) / 4) +
      4 * a ^ 2 * (Real.pi / 16 - c / 4 * ((Real.pi / 2 - c * recip c) / 4)) := by
  have h : ∀ b : ℝ, ZI c a 3 b =
      (1 - 4 * a ^ 2) * (Real.cos b ^ 2 / (c + 4 * Real.cos b ^ 2)) +
        (4 * a ^ 2) * (Real.cos b ^ 4 / (c + 4 * Real.cos b ^ 2)) + 0 * (1:ℝ) := fun b ↦ by
    have hs : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
    rw [ZI_eq, TI_three ha, hs]
    ring
  rw [Zk, intervalIntegral.integral_congr (fun b _ => h b),
    int_lin3 (continuous_cos_sq_div hc)
      (show Continuous (fun b : ℝ => Real.cos b ^ 4 / (c + 4 * Real.cos b ^ 2)) from
        (Real.continuous_cos.pow 4).div (continuous_den c) (fun b => (den_pos hc b).ne'))
      continuous_const,
    int_cos_sq_div hc, int_cos_four_div hc]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, zero_mul,
    add_zero]

private theorem Tk_five {a : ℝ} (ha : |a| < 1) :
    Tk a 5 = (1 - 2 * a ^ 2) * (Real.pi / 4 * (1 - a ^ 2)) := by
  have h := Trec ha 3
  norm_num at h
  rw [Tk_three ha] at h
  linarith

/-! ### The fractional substitution -/

private theorem den_point_pos {c : ℝ} (hc : 0 < c) (w : ℝ) : 0 < c + 4 - 4 * Real.sin w ^ 2 := by
  nlinarith [Real.sin_sq_le_one w]

/-- The denominator-clearing factor of the substitution. -/
theorem one_sub_point {c : ℝ} (hc : 0 < c) (w : ℝ) :
    1 - point c w = (c + 4) / (c + 4 - 4 * Real.sin w ^ 2) := by
  have h := (den_point_pos hc w).ne'
  rw [point]
  field_simp
  ring

/-- The denominator-clearing factor of the substitution is positive. -/
theorem one_sub_point_pos {c : ℝ} (hc : 0 < c) (w : ℝ) : 0 < 1 - point c w := by
  rw [one_sub_point hc]
  exact div_pos (by linarith) (den_point_pos hc w)

private theorem amplitude_sq {c : ℝ} (hc : 0 < c) (w : ℝ) :
    amplitude c w ^ 2 = 4 * Real.sin w ^ 2 / (c + 4) := by
  rw [amplitude, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  ring

private theorem abs_amplitude_lt_one {c : ℝ} (hc : 0 < c) (w : ℝ) : |amplitude c w| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, amplitude_sq hc, div_lt_one (by linarith)]
  nlinarith [Real.sin_sq_le_one w]

private theorem two_cos_two_mul {c : ℝ} (hc : 0 < c) (w : ℝ) :
    2 * Real.cos (2 * w) = 2 - (c + 4) * amplitude c w ^ 2 := by
  rw [amplitude_sq hc, Real.cos_two_mul, Real.cos_sq']
  field_simp
  ring

private theorem pt_ratio {c : ℝ} (hc : 0 < c) (w : ℝ) :
    (2 + (c + 2) * point c w) / (1 - point c w) = 2 - (c + 4) * amplitude c w ^ 2 := by
  have h := (den_point_pos hc w).ne'
  rw [one_sub_point hc, amplitude_sq hc, point]
  field_simp
  ring

private theorem pt_cosphi {c : ℝ} (hc : 0 < c) (w : ℝ) :
    (1 + point c w) / (1 - point c w) = 1 - 2 * amplitude c w ^ 2 := by
  have h := (den_point_pos hc w).ne'
  rw [one_sub_point hc, amplitude_sq hc, point]
  field_simp
  ring

private theorem pt_par_sq {c : ℝ} (hc : 0 < c) (w : ℝ) :
    amplitude c w ^ 2 = -(point c w) / (1 - point c w) := by
  have h := (den_point_pos hc w).ne'
  rw [one_sub_point hc, amplitude_sq hc, point]
  field_simp

/-- The normalised row values. -/
private noncomputable def phat (c : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  (polynomial c n).eval (point c w) / (1 - point c w) ^ n

/-- The normalised values of the square-root family. -/
private noncomputable def gg (c : ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  (A339000.sqrtRow m).eval (point c w) / (1 - point c w) ^ m

private theorem gg_rec {c : ℝ} (hc : 0 < c) (m : ℕ) (w : ℝ) :
    ((m : ℝ) + 2) * gg c (m + 2) w =
      (1 - 2 * amplitude c w ^ 2) * (2 * (m : ℝ) + 1) * gg c (m + 1) w -
        ((m : ℝ) - 1) * gg c m w := by
  have hD := (one_sub_point_pos hc w).ne'
  have hDm : (1 - point c w) ^ m ≠ 0 := pow_ne_zero m hD
  have h := congrArg (Polynomial.eval (point c w)) (sqrtRow_rec m)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C] at h
  rw [← pt_cosphi hc w]
  simp only [gg, pow_succ]
  field_simp
  linear_combination h

private theorem phat_rec {c : ℝ} (hc : 0 < c) (m : ℕ) (w : ℝ) :
    phat c (m + 2) w = (2 - (c + 4) * amplitude c w ^ 2) * phat c (m + 1) w - phat c m w +
      gg c (m + 2) w := by
  have hD := (one_sub_point_pos hc w).ne'
  have hDm : (1 - point c w) ^ m ≠ 0 := pow_ne_zero m hD
  have h := congrArg (Polynomial.eval (point c w)) (polynomial_add_two c m)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat,
    eval_C] at h
  rw [← pt_ratio hc w]
  simp only [phat, gg, pow_succ]
  field_simp
  linear_combination h

private theorem sqrtRow_two : A339000.sqrtRow 2 = -(2 * X) := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, A339000.sqrtRow, A339000.sqrtRow, A339000.sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_zero]
  norm_num
  ring

private theorem sqrtRow_three : A339000.sqrtRow 3 = -(2 * X) - 2 * X ^ 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, A339000.sqrtRow, sqrtRow_two, A339000.sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_one]
  norm_num
  ring

private theorem gg_two {c : ℝ} (hc : 0 < c) (w : ℝ) :
    gg c 2 w = 2 * amplitude c w ^ 2 * (1 - amplitude c w ^ 2) := by
  have hD := (one_sub_point_pos hc w).ne'
  rw [gg, sqrtRow_two, pt_par_sq hc]
  simp only [eval_neg, eval_mul, eval_ofNat, eval_X]
  field_simp
  ring

private theorem gg_three {c : ℝ} (hc : 0 < c) (w : ℝ) :
    gg c 3 w = 2 * amplitude c w ^ 2 * (1 - amplitude c w ^ 2) *
      (1 - 2 * amplitude c w ^ 2) := by
  have hD := (one_sub_point_pos hc w).ne'
  rw [gg, sqrtRow_three, pt_par_sq hc]
  simp only [eval_neg, eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow]
  field_simp
  ring

/-- The normalised square-root family is an explicit multiple of the `Tk` integrals. -/
private theorem gg_eq {c : ℝ} (hc : 0 < c) : ∀ (m : ℕ) (w : ℝ),
    gg c (m + 2) w = 8 * amplitude c w ^ 2 / Real.pi *
      Tk (amplitude c w) (2 * (m : ℝ) + 3)
  | 0, w => by
      have hpi := Real.pi_ne_zero
      simp only [Nat.cast_zero, mul_zero, zero_add, gg_two hc,
        Tk_three (abs_amplitude_lt_one hc w)]
      field_simp
      ring
  | 1, w => by
      have hpi := Real.pi_ne_zero
      norm_num [gg_three hc, Tk_five (abs_amplitude_lt_one hc w)]
      field_simp
      ring
  | m + 2, w => by
      have h4 : ((m : ℝ) + 4) ≠ 0 := by positivity
      have hg := gg_rec hc (m + 2) w
      have h0 := gg_eq hc m w
      have h1 := gg_eq hc (m + 1) w
      have ht := Trec (abs_amplitude_lt_one hc w) (2 * (m : ℝ) + 5)
      apply mul_left_cancel₀ h4
      push_cast at hg h1 ⊢
      ring_nf at hg h0 h1 ht ⊢
      linear_combination hg + (1 - 2 * amplitude c w ^ 2) * (2 * ((m : ℝ) + 2) + 1) * h1 -
        ((m : ℝ) + 1) * h0 - (4 * amplitude c w ^ 2 / Real.pi) * ht

private theorem cos_ladder (w t : ℝ) :
    Real.cos (t + 2 * w) = 2 * Real.cos (2 * w) * Real.cos t - Real.cos (t - 2 * w) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The integral representation with the endpoint weight still in integral form. -/
private theorem phat_eq {c : ℝ} (hc : 0 < c) : ∀ (n : ℕ) (w : ℝ), Real.cos w ≠ 0 →
    phat c n w =
      atom c * (Real.cos ((2 * (n : ℝ) + 1) * w) / Real.cos w) +
        8 / Real.pi * Zk c (amplitude c w) (2 * (n : ℝ) + 1)
  | 0, w, hw => by
      rw [show (2 * ((0:ℕ) : ℝ) + 1) = 1 by norm_num, Zk_one hc (abs_amplitude_lt_one hc w),
        one_mul, phat, atom]
      simp only [polynomial, eval_one, pow_zero, div_one]
      field_simp
      ring
  | 1, w, hw => by
      have hden := (den_point_pos hc w).ne'
      have hc4 : c + 4 ≠ 0 := by positivity
      rw [show (2 * ((1:ℕ) : ℝ) + 1) = 3 by norm_num, Zk_three hc (abs_amplitude_lt_one hc w),
        Real.cos_three_mul, show 4 * Real.cos w ^ 3 - 3 * Real.cos w =
          Real.cos w * (4 * Real.cos w ^ 2 - 3) from by ring, Real.cos_sq', phat, atom]
      simp only [polynomial, eval_add, eval_mul, eval_one, eval_C, eval_X, pow_one]
      rw [one_sub_point hc, point, amplitude_sq hc]
      field_simp
      ring
  | n + 2, w, hw => by
      have hz := Zrec hc (abs_amplitude_lt_one hc w) (2 * (n : ℝ) + 3)
      have hcl := cos_ladder w ((2 * (n : ℝ) + 3) * w)
      rw [two_cos_two_mul hc] at hcl
      rw [phat_rec hc n w, phat_eq hc n w hw, phat_eq hc (n + 1) w hw, gg_eq hc n w]
      push_cast
      ring_nf at hz hcl ⊢
      linear_combination (-8 / Real.pi) * hz - (atom c / Real.cos w) * hcl

/-! ### The endpoint weight -/

private theorem cos_sq_add_mul_sin_sq_pos {k : ℝ} (hk : 0 < k) (b : ℝ) :
    0 < Real.cos b ^ 2 + k * Real.sin b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq b
  rcases le_total k 1 with hk1 | hk1
  · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sq_nonneg (Real.cos b))]
  · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sq_nonneg (Real.sin b))]

/-- A smooth antiderivative of `k / (cos² b + k² sin² b)`, equal to `arctan (k tan b)`
on `[0, π/2)`. -/
private noncomputable def arctanWeight (k b : ℝ) : ℝ :=
  b + Real.arctan ((k - 1) * Real.sin b * Real.cos b / (Real.cos b ^ 2 + k * Real.sin b ^ 2))

private theorem hasDerivAt_arctanWeight {k : ℝ} (hk : 0 < k) (b : ℝ) :
    HasDerivAt (arctanWeight k) (k / (Real.cos b ^ 2 + k ^ 2 * Real.sin b ^ 2)) b := by
  have hD := cos_sq_add_mul_sin_sq_pos hk b
  have hE := cos_sq_add_mul_sin_sq_pos (pow_pos hk 2) b
  have hN : HasDerivAt (fun b => (k - 1) * Real.sin b * Real.cos b)
      ((k - 1) * Real.cos b * Real.cos b + (k - 1) * Real.sin b * (-Real.sin b)) b :=
    ((Real.hasDerivAt_sin b).const_mul (k - 1)).mul (Real.hasDerivAt_cos b)
  have hDd : HasDerivAt (fun b => Real.cos b ^ 2 + k * Real.sin b ^ 2)
      (2 * Real.cos b * (-Real.sin b) + k * (2 * Real.sin b * Real.cos b)) b := by
    convert ((Real.hasDerivAt_cos b).pow 2).add (((Real.hasDerivAt_sin b).pow 2).const_mul k)
      using 1
    push_cast
    ring
  have h : HasDerivAt (arctanWeight k) _ b :=
    (hasDerivAt_id b).add ((hN.div hDd hD.ne').arctan)
  convert h using 1
  have hsc := Real.sin_sq_add_cos_sq b
  simp only [Pi.div_apply]
  field_simp
  linear_combination (-(k * Real.cos b ^ 2 + k ^ 3 * Real.sin b ^ 2) *
    (Real.sin b ^ 2 + Real.cos b ^ 2)) * hsc

private theorem integral_arctanWeight {k : ℝ} (hk : 0 < k) :
    (∫ b in (0 : ℝ)..(Real.pi / 2), k / (Real.cos b ^ 2 + k ^ 2 * Real.sin b ^ 2)) =
      Real.pi / 2 := by
  have hE (b : ℝ) := cos_sq_add_mul_sin_sq_pos (pow_pos hk 2) b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun b _ => hasDerivAt_arctanWeight hk b)
    ((continuous_const.div (by fun_prop) (fun b => (hE b).ne')).intervalIntegrable _ _)]
  simp [arctanWeight]

/-- The endpoint weight is `λ = √(c/(c+4))`. -/
private theorem atom_eq {c : ℝ} (hc : 0 < c) : atom c = Real.sqrt (c / (c + 4)) := by
  set l := Real.sqrt (c / (c + 4)) with hl
  have hc4 : 0 < c + 4 := by linarith
  have hl0 : 0 < l := Real.sqrt_pos.2 (div_pos hc hc4)
  have hl2 : (c + 4) * l ^ 2 = c := by
    rw [hl, Real.sq_sqrt (div_pos hc hc4).le]
    field_simp
  have hr : recip c = 1 / ((c + 4) * l) * (Real.pi / 2) := by
    rw [← integral_arctanWeight hl0, ← intervalIntegral.integral_const_mul, recip]
    apply intervalIntegral.integral_congr
    intro b _
    have hE : (c + 4) * (Real.cos b ^ 2 + l ^ 2 * Real.sin b ^ 2) = c + 4 * Real.cos b ^ 2 := by
      linear_combination Real.sin b ^ 2 * hl2 + c * Real.sin_sq_add_cos_sq b
    have hE0 := cos_sq_add_mul_sin_sq_pos (pow_pos hl0 2) b
    dsimp only
    rw [← hE]
    field_simp
  rw [atom, hr]
  field_simp
  linear_combination -hl2

/-- Lemma 2 of issue #2297: after the substitution `x = ξ_c(w)`, the normalized row is
the Chebyshev main term with weight `√(c/(c+4))` plus `8/π` times `Z_c(w, 2n+1)`. -/
theorem polynomial_eval_point {c : ℝ} (hc : 0 < c) (n : ℕ) {w : ℝ} (hw : Real.cos w ≠ 0) :
    (polynomial c n).eval (point c w) / (1 - point c w) ^ n =
      Real.sqrt (c / (c + 4)) * (Real.cos ((2 * n + 1) * w) / Real.cos w) +
        8 / Real.pi * oscIntegral c w (2 * n + 1) := by
  rw [← atom_eq hc]
  exact phat_eq hc n w hw

/-! ### Integration by parts and the variation of the weight -/

/-- Integration by parts for an oscillatory integral: if `μ sin (Kφ)` vanishes at both
endpoints, then `|∫ μ φ' cos (Kφ)| ≤ (∫ |μ'|) / K`. -/
theorem abs_integral_mul_deriv_mul_cos_le {μ μ' φ φ' : ℝ → ℝ} {A B K : ℝ} (hAB : A ≤ B)
    (hK : 0 < K) (hμ : ∀ x, HasDerivAt μ (μ' x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hμ' : Continuous μ') (hφ' : Continuous φ')
    (hA : μ A * Real.sin (K * φ A) = 0) (hB : μ B * Real.sin (K * φ B) = 0) :
    |∫ x in A..B, μ x * φ' x * Real.cos (K * φ x)| ≤ (∫ x in A..B, |μ' x|) / K := by
  have hμc : Continuous μ := continuous_iff_continuousAt.2 fun x => (hμ x).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hF (x : ℝ) : HasDerivAt (fun x => μ x * Real.sin (K * φ x))
      (μ' x * Real.sin (K * φ x) + μ x * (Real.cos (K * φ x) * (K * φ' x))) x :=
    (hμ x).mul (((hφ x).const_mul K).sin)
  have i1 : IntervalIntegrable (fun x => μ' x * Real.sin (K * φ x)) volume A B :=
    (by fun_prop : Continuous fun x => μ' x * Real.sin (K * φ x)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => μ x * (Real.cos (K * φ x) * (K * φ' x))) volume A B :=
    (by fun_prop : Continuous fun x => μ x * (Real.cos (K * φ x) * (K * φ' x))).intervalIntegrable
      _ _
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (i1.add i2)
  rw [hA, hB, sub_zero, intervalIntegral.integral_add i1 i2] at hint
  have h2 : (∫ x in A..B, μ x * (Real.cos (K * φ x) * (K * φ' x))) =
      K * ∫ x in A..B, μ x * φ' x * Real.cos (K * φ x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  have hbound : |∫ x in A..B, μ' x * Real.sin (K * φ x)| ≤ ∫ x in A..B, |μ' x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hAB).trans ?_
    apply intervalIntegral.integral_mono_on hAB
    · exact (by fun_prop : Continuous fun x => |μ' x * Real.sin (K * φ x)|).intervalIntegrable
        _ _
    · exact (by fun_prop : Continuous fun x => |μ' x|).intervalIntegrable _ _
    intro x _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [le_div_iff₀ hK]
  have he : K * (∫ x in A..B, μ x * φ' x * Real.cos (K * φ x)) =
      -∫ x in A..B, μ' x * Real.sin (K * φ x) := by linarith
  calc |∫ x in A..B, μ x * φ' x * Real.cos (K * φ x)| * K
      = |K * ∫ x in A..B, μ x * φ' x * Real.cos (K * φ x)| := by
        rw [abs_mul, abs_of_pos hK, mul_comm]
    _ = |∫ x in A..B, μ' x * Real.sin (K * φ x)| := by rw [he, abs_neg]
    _ ≤ _ := hbound

/-- The weight `μ_c(b) = cos b / (c + 4 cos² b)` of the integration by parts. -/
noncomputable def weight (c b : ℝ) : ℝ := Real.cos b / (c + 4 * Real.cos b ^ 2)

/-- The constant `V(c)` of issue #2297, display (8): the total variation of `μ_c`
on `[0, π/2]`. -/
noncomputable def variation (c : ℝ) : ℝ :=
  if c ≤ 4 then 1 / (2 * Real.sqrt c) - 1 / (c + 4) else 1 / (c + 4)

private noncomputable def weightDeriv (c b : ℝ) : ℝ :=
  -Real.sin b * (c - 4 * Real.cos b ^ 2) / (c + 4 * Real.cos b ^ 2) ^ 2

private theorem hasDerivAt_weight {c : ℝ} (hc : 0 < c) (b : ℝ) :
    HasDerivAt (weight c) (weightDeriv c b) b := by
  have hd := (den_pos hc b).ne'
  have h : HasDerivAt (weight c) _ b := (Real.hasDerivAt_cos b).div
    ((hasDerivAt_const b c).add (((Real.hasDerivAt_cos b).pow 2).const_mul 4)) hd
  convert h using 1
  rw [weightDeriv]
  field_simp
  push_cast
  ring

private theorem continuous_weightDeriv {c : ℝ} (hc : 0 < c) : Continuous (weightDeriv c) := by
  unfold weightDeriv
  exact (by fun_prop : Continuous fun b : ℝ => -Real.sin b * (c - 4 * Real.cos b ^ 2)).div
    ((continuous_den c).pow 2) (fun b => pow_ne_zero 2 (den_pos hc b).ne')

private theorem integral_abs_eq_of_sign {f f' : ℝ → ℝ} {A B s : ℝ} (hAB : A ≤ B)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hs : |s| = 1)
    (hsign : ∀ x ∈ Icc A B, 0 ≤ s * f' x) :
    (∫ x in A..B, |f' x|) = s * (f B - f A) := by
  have h1 : (∫ x in A..B, |f' x|) = ∫ x in A..B, s * f' x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hAB] at hx
    dsimp only
    rw [← abs_of_nonneg (hsign x hx), abs_mul, hs, one_mul]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hf'.intervalIntegrable _ _)]

private theorem integral_abs_weightDeriv {c : ℝ} (hc : 0 < c) :
    (∫ b in (0 : ℝ)..(Real.pi / 2), |weightDeriv c b|) = variation c := by
  have hpi := Real.pi_pos
  have hsin {b : ℝ} (hb : b ∈ Icc 0 (Real.pi / 2)) : 0 ≤ Real.sin b :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2])
  have hcos {b : ℝ} (hb : b ∈ Icc 0 (Real.pi / 2)) : 0 ≤ Real.cos b :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1], hb.2⟩
  have hwd (b : ℝ) : weightDeriv c b =
      Real.sin b * (4 * Real.cos b ^ 2 - c) / (c + 4 * Real.cos b ^ 2) ^ 2 := by
    rw [weightDeriv]
    ring
  have hw0 : weight c 0 = 1 / (c + 4) := by simp [weight]
  have hwpi : weight c (Real.pi / 2) = 0 := by simp [weight]
  have hfun (b : ℝ) := hasDerivAt_weight hc b
  rw [variation]
  split_ifs with h4
  · set r := Real.sqrt c with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hc
    have hr2 : r ^ 2 = c := Real.sq_sqrt hc.le
    have hr1 : r / 2 ≤ 1 := by nlinarith
    set b0 := Real.arccos (r / 2)
    have hb0 : b0 ∈ Icc 0 (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (by positivity)⟩
    have hcb0 : Real.cos b0 = r / 2 := Real.cos_arccos (by linarith) hr1
    have hwb0 : weight c b0 = 1 / (4 * r) := by
      rw [weight, hcb0]
      field_simp
      nlinarith
    have hi (u v : ℝ) := ((continuous_weightDeriv hc).abs.intervalIntegrable (μ := volume) u v)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b0) (hi b0 (Real.pi / 2)),
      integral_abs_eq_of_sign hb0.1 hfun (continuous_weightDeriv hc) (s := 1) (by simp),
      integral_abs_eq_of_sign hb0.2 hfun (continuous_weightDeriv hc) (s := -1) (by simp),
      hw0, hwpi, hwb0]
    · field_simp
      ring
    · intro b hb
      have hbI : b ∈ Icc 0 (Real.pi / 2) := ⟨hb0.1.trans hb.1, hb.2⟩
      have hcb : Real.cos b ≤ r / 2 :=
        hcb0 ▸ Real.cos_le_cos_of_nonneg_of_le_pi hb0.1 (by linarith [hb.2]) hb.1
      rw [hwd, neg_one_mul, neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (hsin hbI) (by nlinarith [hcos hbI])
    · intro b hb
      have hbI : b ∈ Icc 0 (Real.pi / 2) := ⟨hb.1, hb.2.trans hb0.2⟩
      have hcb : r / 2 ≤ Real.cos b :=
        hcb0 ▸ Real.cos_le_cos_of_nonneg_of_le_pi hb.1 (by linarith [hb0.2]) hb.2
      rw [hwd, one_mul]
      apply div_nonneg _ (sq_nonneg _)
      exact mul_nonneg (hsin hbI) (by nlinarith)
  · rw [integral_abs_eq_of_sign (by positivity) hfun (continuous_weightDeriv hc) (s := -1)
      (by simp), hw0, hwpi]
    · ring
    · intro b hb
      rw [hwd, neg_one_mul, neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (hsin hb)
        (by nlinarith [Real.cos_sq_le_one b])

/-- The total variation of `μ_c` on `[0, π/2]` is `V(c)`. -/
theorem integral_abs_deriv_weight {c : ℝ} (hc : 0 < c) :
    (∫ b in (0 : ℝ)..(Real.pi / 2), |deriv (weight c) b|) = variation c := by
  simp_rw [fun b => (hasDerivAt_weight hc b).deriv]
  exact integral_abs_weightDeriv hc

/-- Lemma 3 of issue #2297: `|Z_c(w,K)| ≤ V(c) / (K a)`. -/
theorem abs_oscIntegral_le {c w K : ℝ} (hc : 0 < c) (hw0 : 0 < w) (hw : w < Real.pi / 2)
    (hK : 0 < K) : |oscIntegral c w K| ≤ variation c / (K * amplitude c w) := by
  set a := amplitude c w with ha_def
  have ha : |a| < 1 := abs_amplitude_lt_one hc w
  have hs : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [Real.pi_pos])
  have ha0 : 0 < a := div_pos (by positivity) (Real.sqrt_pos.2 (by linarith))
  have hφ' : Continuous fun b => a * Real.cos b / Real.cos (ang a b) :=
    (continuous_const.mul Real.continuous_cos).div (Real.continuous_cos.comp (continuous_ang a))
      (fun b => cos_ang_ne ha b)
  have hibp := abs_integral_mul_deriv_mul_cos_le (by positivity : (0 : ℝ) ≤ Real.pi / 2) hK
    (hasDerivAt_weight hc) (hasDerivAt_ang ha) (continuous_weightDeriv hc) hφ'
    (by simp [ang]) (by simp [weight])
  rw [integral_abs_weightDeriv hc] at hibp
  have heq : (∫ b in (0 : ℝ)..(Real.pi / 2),
      weight c b * (a * Real.cos b / Real.cos (ang a b)) * Real.cos (K * ang a b)) =
      a * oscIntegral c w K := by
    rw [oscIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro b _
    have h1 := cos_ang_ne ha b
    have h2 := (den_pos hc b).ne'
    change _ = a * (Real.cos (K * ang a b) * Real.cos b ^ 2 /
      ((c + 4 * Real.cos b ^ 2) * Real.cos (ang a b)))
    simp only [weight]
    field_simp
  rw [heq, abs_mul, abs_of_pos ha0] at hibp
  rw [le_div_iff₀ (mul_pos hK ha0)]
  rw [le_div_iff₀ hK] at hibp
  linarith

/-! ### Theorem 1 -/

/-- The transported grid `x_{n,j} = ξ_c(jπ/(2n+1))` of issue #2297, display (2). -/
noncomputable def rootGrid (c : ℝ) (n j : ℕ) : ℝ := point c (ChebyshevTransform.gridAngle n j)

private theorem rootGrid_eq (c : ℝ) (n k : ℕ) :
    rootGrid c n k = ChebyshevTransform.grid n k / (c + 4 + ChebyshevTransform.grid n k) := by
  dsimp [rootGrid, point, ChebyshevTransform.grid]
  ring

/-- The transported grid decreases strictly. -/
theorem rootGrid_strictAnti {c : ℝ} (hc : 0 < c) (n : ℕ) :
    StrictAnti (fun j : Fin (n + 1) => rootGrid c n j) := by
  intro i j hij
  have hg := ChebyshevTransform.grid_strictAnti n hij
  have hd (k : Fin (n + 1)) : 0 < c + 4 + ChebyshevTransform.grid n k := by
    linarith [(ChebyshevTransform.grid_mem n k (by lia)).1]
  change rootGrid c n j < rootGrid c n i
  change ChebyshevTransform.grid n j < ChebyshevTransform.grid n i at hg
  rw [rootGrid_eq, rootGrid_eq, div_lt_div_iff₀ (hd _) (hd _)]
  nlinarith

/-- All transported grid points lie in `(-4/c, 0]`. -/
theorem rootGrid_mem {c : ℝ} (hc : 0 < c) (n j : ℕ) (hj : j ≤ n) :
    rootGrid c n j ∈ Ioc (-4 / c) 0 := by
  have hg := ChebyshevTransform.grid_mem n j hj
  have hd : 0 < c + 4 + ChebyshevTransform.grid n j := by linarith [hg.1]
  rw [rootGrid_eq]
  refine ⟨(div_lt_div_iff₀ hc hd).2 ?_, div_nonpos_of_nonpos_of_nonneg hg.2 hd.le⟩
  nlinarith [mul_pos (show 0 < ChebyshevTransform.grid n j + 4 by linarith [hg.1])
    (show 0 < c + 4 by linarith)]

/-- The parameter region (3) gives the domination inequality (10). -/
theorem variation_le_of_region {c : ℝ} (hc : 0 < c)
    (hreg : 8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c) :
    4 * (c + 4) * variation c ≤ Real.pi ^ 2 * Real.sqrt c := by
  have hr0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hr2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  rw [variation]
  split_ifs with h4
  · have he : 4 * (c + 4) * (1 / (2 * Real.sqrt c) - 1 / (c + 4)) =
        2 * (c + 4) / Real.sqrt c - 4 := by
      field_simp
      ring
    rw [he, sub_le_iff_le_add, div_le_iff₀ hr0]
    nlinarith
  · have hr : 2 ≤ Real.sqrt c := by nlinarith
    have he : 4 * (c + 4) * (1 / (c + 4)) = 4 := by field_simp
    rw [he]
    nlinarith [Real.pi_gt_three]

/-- Every `c ≥ 1` belongs to the parameter region (3). -/
theorem region_of_one_le {c : ℝ} (hc : 1 ≤ c) :
    8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c := by
  have hr : 1 ≤ Real.sqrt c := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hc
  have hp : 7 ≤ Real.pi ^ 2 - 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ c)]

/-- The sign `(-1)^j P_n^{(c)}(x_{n,j}) > 0` at a nonzero grid point, display (11). -/
private theorem polynomial_rootGrid_sign_of_pos {c : ℝ} (hc : 0 < c)
    (hdom : 4 * (c + 4) * variation c ≤ Real.pi ^ 2 * Real.sqrt c) (n j : ℕ)
    (hj0 : 0 < j) (hj : j ≤ n) :
    0 < (-1 : ℝ) ^ j * (polynomial c n).eval (rootGrid c n j) := by
  set w := ChebyshevTransform.gridAngle n j with hw_def
  have hw := ChebyshevTransform.gridAngle_mem n j hj
  have hpi := Real.pi_pos
  have hw0 : 0 < w :=
    div_pos (mul_pos (Nat.cast_pos.2 hj0) Real.pi_pos) (by positivity)
  have hco : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith, hw.2⟩
  have hs : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [hw.2])
  set K : ℝ := 2 * n + 1 with hK_def
  have hK : 0 < K := by positivity
  have hKw : K * w = j * Real.pi := by
    rw [hK_def, hw_def, ChebyshevTransform.gridAngle]
    field_simp
  have htan := Real.lt_tan hw0 hw.2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hco] at htan
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj0
  have hKs : Real.pi * Real.cos w < K * Real.sin w := by
    have h5 : Real.pi * Real.cos w ≤ K * w * Real.cos w := by
      rw [hKw]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hj1) hpi.le) hco.le]
    linarith [mul_lt_mul_of_pos_left htan hK]
  -- the representation and the error bound
  have hd := pow_pos (one_sub_point_pos hc w) n
  rw [← div_pos_iff_of_pos_right hd, mul_div_assoc, rootGrid, ← hw_def,
    polynomial_eval_point hc n hco.ne', ← hK_def, hKw, Real.cos_nat_mul_pi]
  set Z := oscIntegral c w K
  set S := Real.sqrt (c + 4) with hS
  set r := Real.sqrt c with hr
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hS2 : S ^ 2 = c + 4 := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 hc
  have hZ := abs_oscIntegral_le hc hw0 hw.2 hK
  rw [amplitude, ← hS, le_div_iff₀ (mul_pos hK (div_pos (by positivity) hS0))] at hZ
  have h1 : |Z| * K * (2 * Real.sin w) ≤ variation c * S := by
    have h := mul_le_mul_of_nonneg_right hZ hS0.le
    rw [show |Z| * (K * (2 * Real.sin w / S)) * S = |Z| * K * (2 * Real.sin w) by
      field_simp] at h
    exact h
  have key : 8 * Real.cos w * |Z| * S < Real.pi * r := by
    have hKs0 : 0 < K * Real.sin w := mul_pos hK hs
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.cos w * S)
    have h3 := mul_le_mul_of_nonneg_left hdom hco.le
    have h4 := mul_lt_mul_of_pos_left hKs (mul_pos hpi hr0)
    refine lt_of_mul_lt_mul_right (a := K * Real.sin w) ?_ hKs0.le
    calc 8 * Real.cos w * |Z| * S * (K * Real.sin w)
        = 4 * Real.cos w * S * (|Z| * K * (2 * Real.sin w)) := by ring
      _ ≤ 4 * Real.cos w * S * (variation c * S) := h2
      _ = Real.cos w * (4 * (c + 4) * variation c) := by rw [← hS2]; ring
      _ ≤ Real.cos w * (Real.pi ^ 2 * r) := h3
      _ = Real.pi * r * (Real.pi * Real.cos w) := by ring
      _ < Real.pi * r * (K * Real.sin w) := h4
  have hkey : 8 / Real.pi * |Z| < r / S / Real.cos w := by
    have he : r / S / Real.cos w - 8 / Real.pi * |Z| =
        (Real.pi * r - 8 * Real.cos w * |Z| * S) / (Real.pi * S * Real.cos w) := by
      field_simp
    have := div_pos (sub_pos.2 key) (by positivity : 0 < Real.pi * S * Real.cos w)
    linarith
  rw [Real.sqrt_div hc.le, ← hr, ← hS]
  have hsq : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hlow : -(8 / Real.pi * |Z|) ≤ (-1 : ℝ) ^ j * (8 / Real.pi * Z) := by
    have h := neg_abs_le ((-1 : ℝ) ^ j * (8 / Real.pi * Z))
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 8 / Real.pi)] at h
  have he : (-1 : ℝ) ^ j * (r / S * ((-1) ^ j / Real.cos w) + 8 / Real.pi * Z) =
      ((-1 : ℝ) ^ j * (-1) ^ j) * (r / S / Real.cos w) + (-1) ^ j * (8 / Real.pi * Z) := by
    ring
  rw [he, hsq, one_mul]
  linarith

/-- The zeroth transported grid point is zero. -/
theorem rootGrid_zero (c : ℝ) (n : ℕ) : rootGrid c n 0 = 0 := by
  simp [rootGrid, point, ChebyshevTransform.gridAngle]

/-- Display (11) of issue #2297: in the parameter region (3),
`(-1)^j P_n^{(c)}(x_{n,j}) > 0` for `0 ≤ j ≤ n`. -/
theorem polynomial_rootGrid_sign {c : ℝ} (hc : 0 < c)
    (hreg : 8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c) (n j : ℕ) (hj : j ≤ n) :
    0 < (-1 : ℝ) ^ j * (polynomial c n).eval (rootGrid c n j) := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0, rootGrid_zero, polynomial_eval_zero]
    norm_num
  · exact polynomial_rootGrid_sign_of_pos hc (variation_le_of_region hc hreg) n j h0 hj

/-- Theorem 1 of issue #2297: in the parameter region (3), `P_n^{(c)}` has degree `n`,
splits with simple roots, all in `(-4/c, 0)`, and has exactly one root in each gap
`(x_{n,j+1}, x_{n,j})` of the transported Chebyshev grid. -/
theorem polynomial_roots {c : ℝ} (hc : 0 < c)
    (hreg : 8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c) (n : ℕ) :
    (polynomial c n).natDegree = n ∧ (polynomial c n).Splits ∧
      (polynomial c n).roots.Nodup ∧
      (∀ z ∈ (polynomial c n).roots, z ∈ Ioo (-4 / c) 0) ∧
      ∀ j : Fin n, ∃! z, z ∈ Ioo (rootGrid c n (j + 1)) (rootGrid c n j) ∧
        (polynomial c n).IsRoot z := by
  have hsign (i : Fin (n + 1)) :
      0 < (-1 : ℝ) ^ i.val * (polynomial c n).eval (rootGrid c n i) :=
    polynomial_rootGrid_sign hc hreg n i (by lia)
  have h := Polynomial.splits_nodup_unique_roots_of_strictAnti_alternating
    (polynomial_natDegree_le c n) (fun i : Fin (n + 1) => rootGrid c n i)
    (rootGrid_strictAnti hc n) hsign
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro z hz
  have hz' := h.2.2.2.1 z hz
  change rootGrid c n n < z ∧ z < rootGrid c n 0 at hz'
  rw [rootGrid_zero] at hz'
  exact ⟨(rootGrid_mem hc n n le_rfl).1.trans hz'.1, hz'.2⟩

/-- Theorem 1 for `c ≥ 1`, where condition (3) holds automatically. -/
theorem polynomial_roots_of_one_le {c : ℝ} (hc : 1 ≤ c) (n : ℕ) :
    (polynomial c n).natDegree = n ∧ (polynomial c n).Splits ∧
      (polynomial c n).roots.Nodup ∧
      (∀ z ∈ (polynomial c n).roots, z ∈ Ioo (-4 / c) 0) ∧
      ∀ j : Fin n, ∃! z, z ∈ Ioo (rootGrid c n (j + 1)) (rootGrid c n j) ∧
        (polynomial c n).IsRoot z :=
  polynomial_roots (by linarith) (region_of_one_le hc) n

/-- Splitting of `P_n^{(c)}` in the parameter region (3). -/
theorem polynomial_splits {c : ℝ} (hc : 0 < c)
    (hreg : 8 ≤ (Real.pi ^ 2 - 2) * c + 4 * Real.sqrt c) (n : ℕ) :
    (polynomial c n).Splits :=
  (polynomial_roots hc hreg n).2.1

end RealRooted.CubicFamily
