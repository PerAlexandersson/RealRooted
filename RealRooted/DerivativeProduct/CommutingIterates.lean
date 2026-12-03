module

public import RealRooted.DerivativeProduct.Commuting
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.QuadraticLimit
public import RealRooted.RootLocation.Basic
public import RealRooted.CubicDiscriminant
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.RootLocation.DerivativeSigns
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Sharp ranges for iterated quadratic commuters

For `D = x(x+1)d/dx`, we prove the global range `|a| ≤ 1` for `D(D+a)` and all its
positive odd powers, and the exact square range `a²(a²+3)² ≤ 32`. Every even power
preserves throughout the square range. We identify the existing `QuadraticLimit`
operator explicitly; its row-orbit criterion remains a separate statement.

Source: the unpublished manuscript in
[RealRooted #2377](https://github.com/PerAlexandersson/RealRooted/issues/2377).
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted.QuadraticDifferential

/-- The second-order commuter `D(D+a)`. -/
def secondOrder (a : ℝ) : Module.End ℝ ℝ[X] :=
  weightedDerivative * (weightedDerivative + a • 1)

/-- The endomorphism representation agrees with the existing differential-orbit operator. -/
theorem secondOrder_apply (a : ℝ) (p : ℝ[X]) :
    secondOrder a p = QuadraticProduct.differential a p := by
  simp only [secondOrder, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, weightedDerivative_apply, smul_eq_C_mul,
    derivative_mul, derivative_C, derivative_X, derivative_one,
    add_zero, one_mul, mul_one, QuadraticProduct.differential, map_add, C_1, zero_mul]
  ring

/-- The linear kernel of `D(D+a)`. -/
theorem secondOrder_eq_normalForm (a : ℝ) :
    secondOrder a = normalForm 0 (2 * X + C (1 + a)) := by
  apply LinearMap.ext
  intro p
  rw [secondOrder_apply, normalForm_apply, betaProduct_add_left,
    show (2 * X : ℝ[X]) = C 2 * X by rw [map_ofNat], betaProduct_C_mul_left,
    betaProduct_C_left, betaProduct_X_left]
  apply Polynomial.funext
  intro x
  norm_num [QuadraticProduct.differential]
  ring

/-- The kernel of the square of `D(D+a)`. -/
def squareKernel (a : ℝ) : ℝ[X] :=
  C 24 * X ^ 3 + C (12 * (a + 3)) * X ^ 2 +
    C (2 * (a ^ 2 + 6 * a + 7)) * X + C ((a + 1) ^ 2)

/-- Squaring the operator gives the explicit cubic kernel from issue #2377. -/
theorem secondOrder_sq_eq_normalForm (a : ℝ) :
    secondOrder a ^ 2 = normalForm 0 (squareKernel a) := by
  rw [pow_two, secondOrder_eq_normalForm, normalForm_mul]
  congr 1
  rw [betaProduct_add_left, show (2 * X : ℝ[X]) = C 2 * X by rw [map_ofNat],
    betaProduct_C_mul_left, betaProduct_C_left, betaProduct_X_left]
  apply Polynomial.funext
  intro x
  norm_num [derivative_mul, squareKernel]
  ring

/-- The square kernel has degree three for every real parameter. -/
theorem squareKernel_natDegree (a : ℝ) : (squareKernel a).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · dsimp [squareKernel]
    compute_degree
  · simp only [squareKernel, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num

/-- The cubic discriminant is a positive multiple of the sharp parameter inequality. -/
theorem cubicDiscr_squareKernel (a : ℝ) :
    cubicDiscr (squareKernel a) = 192 * (32 - a ^ 2 * (a ^ 2 + 3) ^ 2) := by
  rw [squareKernel, cubicDiscr_of_coeffs]
  ring

/-- The cubic kernel splits precisely on the sharp square range. -/
theorem squareKernel_splits_iff (a : ℝ) :
    (squareKernel a).Splits ↔ a ^ 2 * (a ^ 2 + 3) ^ 2 ≤ 32 := by
  rw [← cubicDiscr_nonneg_iff_splits_of_natDegree_le_three (squareKernel_natDegree a).le,
    cubicDiscr_squareKernel]
  constructor <;> intro h <;> linarith

private theorem sq_lt_two_of_square_range {a : ℝ} (ha : a ^ 2 * (a ^ 2 + 3) ^ 2 ≤ 32) :
    a ^ 2 < 2 := by
  by_contra h
  have hsq : 25 ≤ (a ^ 2 + 3) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
  nlinarith

private theorem cubic_pos_right {a z : ℝ} (ha : a ^ 2 < 2) (hz : 1 < z) :
    0 < 3 * z ^ 3 + 3 * a * z ^ 2 + (a ^ 2 - 2) * z - a := by
  have hamin : -3 / 2 < a := by nlinarith
  have hc : 0 < a ^ 2 + 6 * a + 7 := by nlinarith [sq_nonneg (a + 3 / 2)]
  have hd : 0 < 3 * a + 9 := by linarith
  have heq : 3 * z ^ 3 + 3 * a * z ^ 2 + (a ^ 2 - 2) * z - a =
      (a + 1) ^ 2 + (z - 1) * (a ^ 2 + 6 * a + 7) +
        (z - 1) ^ 2 * (3 * a + 9) + 3 * (z - 1) ^ 3 := by ring
  rw [heq]
  positivity

/-- Under the discriminant inequality every square-kernel root lies in `[-1,0]`,
including equality at the discriminant boundary. -/
theorem isRealRootedIn_squareKernel_iff (a : ℝ) :
    IsRealRootedIn (Icc (-1) 0) (squareKernel a) ↔ a ^ 2 * (a ^ 2 + 3) ^ 2 ≤ 32 := by
  refine ⟨fun h => (squareKernel_splits_iff a).mp h.splits, fun ha => ?_⟩
  refine IsRealRootedIn.of_rootsIn
    (ne_zero_of_natDegree_gt (n := 0) (by rw [squareKernel_natDegree]; norm_num))
    ((squareKernel_splits_iff a).mpr ha) ?_
  intro x hx
  have hroot : 3 * (2 * x + 1) ^ 3 + 3 * a * (2 * x + 1) ^ 2 +
      (a ^ 2 - 2) * (2 * x + 1) - a = 0 := by
    have heq : (squareKernel a).eval x = 3 * (2 * x + 1) ^ 3 +
        3 * a * (2 * x + 1) ^ 2 + (a ^ 2 - 2) * (2 * x + 1) - a := by
      simp only [squareKernel, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
    exact heq.symm.trans hx
  have hasq := sq_lt_two_of_square_range ha
  constructor
  · by_contra h
    have hz : 1 < -(2 * x + 1) := by simp only [not_le] at h; linarith
    have hc := cubic_pos_right (a := -a) (by nlinarith : (-a) ^ 2 < 2) hz
    nlinarith
  · by_contra h
    have hz : 1 < 2 * x + 1 := by simp only [not_le] at h; linarith
    have hc := cubic_pos_right hasq hz
    linarith

/-- The exact global preservation range for the square of `D(D+a)`. -/
theorem forall_mapsRealRootedIn_secondOrder_sq_iff (a : ℝ) :
    (∀ n, MapsRealRootedIn (secondOrder a ^ 2) n univ univ) ↔
      a ^ 2 * (a ^ 2 + 3) ^ 2 ≤ 32 := by
  rw [secondOrder_sq_eq_normalForm]
  have hne : squareKernel a ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [squareKernel_natDegree]; norm_num)
  have h := (normalForm_tfae (c := 0) hne).out 1 3
  simpa [isRealRootedIn_squareKernel_iff] using h

/-- The exact global preservation range for `D(D+a)` itself. -/
theorem forall_mapsRealRootedIn_secondOrder_iff (a : ℝ) :
    (∀ n, MapsRealRootedIn (secondOrder a) n univ univ) ↔ |a| ≤ 1 := by
  have heq : (2 * X + C (1 + a) : ℝ[X]) = C 2 * (X - C (-(1 + a) / 2)) := by
    apply Polynomial.funext
    intro x
    norm_num
    ring
  have hne : (2 * X + C (1 + a) : ℝ[X]) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero _)
  rw [secondOrder_eq_normalForm]
  have ht := (normalForm_tfae (c := 0) hne).out 1 3
  have h : (∀ n, MapsRealRootedIn (normalForm 0 (2 * X + C (1 + a))) n univ univ) ↔
      IsRealRootedIn (Icc (-1) 0) (2 * X + C (1 + a)) := by
    simpa using ht
  rw [h, heq, IsRealRootedIn.C_mul_iff (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro hr
    have := hr.mem_of_isRoot (by simp : (X - C (-(1 + a) / 2)).IsRoot (-(1 + a) / 2))
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · intro ha
    apply IsRealRootedIn.X_sub_C
    rw [abs_le] at ha
    constructor <;> linarith [ha.1, ha.2]

/-- The kernel of the positive power `(D(D+a))^(n+1)`. -/
def powerKernel (a : ℝ) : ℕ → ℝ[X]
  | 0 => 2 * X + C (1 + a)
  | n + 1 => betaProduct 2 (2 * X + C (1 + a))
      (X * (X + 1) * powerKernel a n).derivative

/-- The generalized-diamond kernel represents every positive operator power. -/
theorem secondOrder_pow_eq_normalForm (a : ℝ) (n : ℕ) :
    secondOrder a ^ (n + 1) = normalForm 0 (powerKernel a n) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, powerKernel] using secondOrder_eq_normalForm a
  | succ n ih =>
    rw [pow_succ', ih, secondOrder_eq_normalForm, normalForm_mul]
    rfl

/-- Every positive-power kernel has odd degree and positive leading coefficient. -/
theorem powerKernel_degree_leadingCoeff (a : ℝ) (n : ℕ) :
    (powerKernel a n).natDegree = 2 * n + 1 ∧ 0 < (powerKernel a n).leadingCoeff := by
  have hlin : (2 * X + C (1 + a) : ℝ[X]).natDegree = 1 ∧
      (2 * X + C (1 + a) : ℝ[X]).leadingCoeff = 2 := by
    rw [show (2 : ℝ[X]) = C 2 by rw [map_ofNat]]
    exact ⟨natDegree_linear (by norm_num), leadingCoeff_linear (by norm_num)⟩
  have hlin0 : (2 * X + C (1 + a) : ℝ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [hlin.2]; norm_num)
  have hw : (X * (X + 1) : ℝ[X]).Monic := monic_X.mul (by simpa using monic_X_add_C (1 : ℝ))
  have hwdeg : (X * (X + 1) : ℝ[X]).natDegree = 2 := by compute_degree; norm_num
  induction n with
  | zero => simpa only [powerKernel, Nat.mul_zero, zero_add] using ⟨hlin.1, by linarith [hlin.2]⟩
  | succ n ih =>
    have hv : powerKernel a n ≠ 0 := leadingCoeff_ne_zero.mp ih.2.ne'
    have hdeg : (X * (X + 1) * powerKernel a n).natDegree = 2 + (2 * n + 1) := by
      rw [natDegree_mul hw.ne_zero hv, hwdeg, ih.1]
    have hd0 : (X * (X + 1) * powerKernel a n).derivative ≠ 0 :=
      derivative_ne_zero.mpr (by rw [hdeg]; lia)
    have hlc : 0 < (X * (X + 1) * powerKernel a n).derivative.leadingCoeff := by
      rw [leadingCoeff_derivative, leadingCoeff_mul, hw.leadingCoeff, one_mul]
      exact mul_pos ih.2 (by rw [hdeg]; positivity)
    constructor
    · change (derivProduct _ _ _ _).natDegree = _
      rw [natDegree_derivProduct natDegree_X_mul_X_add_one_le
        (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
        (betaCoeff_zero 2) (betaCoeff_nonneg (by norm_num)) hlin0 hd0,
        hlin.1, natDegree_derivative, hdeg]
      lia
    · exact leadingCoeff_derivProduct_pos natDegree_X_mul_X_add_one_le
        (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
        (betaCoeff_zero 2) (betaCoeff_nonneg (by norm_num)) hlin0 hd0
        (by rw [hlin.2]; norm_num) hlc

/-- Endpoint values of the power kernels are ordinary powers. -/
theorem powerKernel_eval_endpoints (a : ℝ) (n : ℕ) :
    (powerKernel a n).eval 0 = (1 + a) ^ (n + 1) ∧
      (powerKernel a n).eval (-1) = -(1 - a) ^ (n + 1) := by
  have heval (v : ℝ[X]) (r : ℝ) (hr : r = 0 ∨ r = -1) :
      (betaProduct 2 (2 * X + C (1 + a)) (X * (X + 1) * v).derivative).eval r =
        (2 * r + 1 + a) * (2 * r + 1) * v.eval r := by
    have hw : (X * (X + 1) : ℝ[X]).eval r = 0 := by
      rcases hr with rfl | rfl <;> norm_num
    rw [betaProduct, eval_derivProduct_of_eval_eq_zero hw, betaCoeff_zero]
    simp only [one_mul, eval_add, eval_mul, eval_ofNat, eval_X, eval_C,
      derivative_mul, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
      eval_one, hw, zero_mul]
    ring
  induction n with
  | zero => norm_num [powerKernel]; ring
  | succ n ih =>
    change (betaProduct _ _ _).eval 0 = _ ∧ (betaProduct _ _ _).eval (-1) = _
    rw [heval _ 0 (Or.inl rfl), heval _ (-1) (Or.inr rfl), ih.1, ih.2,
      pow_succ', pow_succ']
    constructor <;> ring

/-- Every power of a global preserver preserves real-rootedness, with zero outputs allowed. -/
theorem mapsRealRootedIn_pow {A : Module.End ℝ ℝ[X]}
    (hA : ∀ n, MapsRealRootedIn A n univ univ) (k : ℕ) :
    ∀ n, MapsRealRootedIn (A ^ k) n univ univ := by
  induction k with
  | zero => intro n p _ hp; exact Or.inr hp
  | succ k ih =>
    intro n p hn hp
    rw [pow_succ', mul_apply_eq_comp]
    rcases ih n p hn hp with hz | hs
    · left
      rw [hz, map_zero]
    · exact hA _ _ le_rfl hs

/-- The exact range for every positive odd iterate of `D(D+a)`. -/
theorem forall_mapsRealRootedIn_secondOrder_odd_pow_iff (a : ℝ) {k : ℕ} (hk : Odd k) :
    (∀ n, MapsRealRootedIn (secondOrder a ^ k) n univ univ) ↔ |a| ≤ 1 := by
  refine ⟨fun h => ?_, fun ha => mapsRealRootedIn_pow
    ((forall_mapsRealRootedIn_secondOrder_iff a).mpr ha) k⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [secondOrder_pow_eq_normalForm] at h
  have hpos := (powerKernel_degree_leadingCoeff a n).2
  have hv : powerKernel a n ≠ 0 := leadingCoeff_ne_zero.mp hpos.ne'
  have ht := (normalForm_tfae (c := 0) hv).out 1 3
  have hroots := ((ht.mp h).2 : IsRealRootedIn (Icc (-1) 0) (powerKernel a n))
  have hright := hroots.mono (show Icc (-1 : ℝ) 0 ⊆ Iic 0 from fun _ hx => hx.2)
  have hleft := hroots.mono (show Icc (-1 : ℝ) 0 ⊆ Ici (-1) from fun _ hx => hx.1)
  have hr := hright.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
  have hl := hleft.negOnePow_mul_eval_iterate_derivative_nonneg 0
  have hodd : Odd (powerKernel a n).natDegree := by
    rw [(powerKernel_degree_leadingCoeff a n).1]
    exact ⟨n, rfl⟩
  rw [Nat.add_zero, hodd.neg_one_pow] at hl
  simp only [Function.iterate_zero, id_eq] at hr hl
  have hr0 : 0 ≤ (1 + a) ^ (n + 1) := by
    rw [← (powerKernel_eval_endpoints a n).1]
    exact nonneg_of_mul_nonneg_right hr hpos
  have hl0 : 0 ≤ (1 - a) ^ (n + 1) := by
    rw [(powerKernel_eval_endpoints a n).2] at hl
    have hmul : 0 ≤ (powerKernel a n).leadingCoeff * (1 - a) ^ (n + 1) := by
      nlinarith only [hl]
    exact nonneg_of_mul_nonneg_right hmul hpos
  have ha1 := hk.pow_nonneg_iff.mp hr0
  have ha2 := hk.pow_nonneg_iff.mp hl0
  rw [abs_le]
  constructor <;> linarith

/-- Every even iterate preserves globally throughout the sharp square range. -/
theorem forall_mapsRealRootedIn_secondOrder_even_pow {a : ℝ}
    (ha : a ^ 2 * (a ^ 2 + 3) ^ 2 ≤ 32) (k n : ℕ) :
    MapsRealRootedIn (secondOrder a ^ (2 * k)) n univ univ := by
  rw [pow_mul]
  exact mapsRealRootedIn_pow ((forall_mapsRealRootedIn_secondOrder_sq_iff a).mpr ha) k n

/-- The earlier all-row range lies within the global square-preserver range. -/
theorem forall_mapsRealRootedIn_secondOrder_sq_of_row_splits {a : ℝ}
    (ha : ∀ n, (QuadraticProduct.row a n).Splits) :
    ∀ n, MapsRealRootedIn (secondOrder a ^ 2) n univ univ := by
  apply (forall_mapsRealRootedIn_secondOrder_sq_iff a).mpr
  have h := QuadraticProduct.sq_le_of_forall_row_splits ha
  have hsq : (a ^ 2 + 3) ^ 2 ≤ 81 / 4 := by nlinarith [sq_nonneg a]
  calc
    a ^ 2 * (a ^ 2 + 3) ^ 2 ≤ (3 / 2) * (a ^ 2 + 3) ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ 32 := by linarith

end RealRooted.QuadraticDifferential
