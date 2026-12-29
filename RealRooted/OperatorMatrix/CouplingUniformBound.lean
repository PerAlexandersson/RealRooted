module

public import RealRooted.OperatorMatrix.CouplingThresholds
import RealRooted.Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# A sharp uniform error bound for the coupling ray criterion

For `a, b > 0`, `0 ≤ theta₀, theta₂ ≤ 1` and real `j, k`, consider
`J(t) = a² + j t + b² t²` and `S(t) = theta₀ a² + k t + theta₂ b² t²`, so the endpoint
fractions of `S` relative to `J` are `theta₀` and `theta₂`.  Put `h = j + 2 a b > 0`,
`C = k + a b (theta₀ + theta₂)` and `eta = a b (theta₀ - theta₂)² / 4`, and write
`D = dist(C, [0, h])² / (4 h)` (`couplingIntervalDistance`).  The least coupling `W`
satisfying `CouplingRayCriterion J S W` obeys the uniform bound

  `D ≤ W ≤ D + eta`,

where the lower bound is the test at the central ray `t = a / b` and the upper bound holds on
every positive ray.  The constant `eta` is sharp: `W - D → eta` as `k → ±∞`.

This module formalizes the scalar results of the last comment of RealRooted issue #2150
("A sharp uniform error bound for arbitrary endpoint fractions"):

* `couplingRemainder_sq_le`: the elementary remainder estimate (3), in square-root-free form;
* `couplingViolation_le_of_uniform`: the one-sided bound (4);
* `couplingRayCriterion_of_uniform_bound`, `uniform_bound_le_of_couplingRayCriterion`:
  the two halves of the uniform bound (1);
* `couplingRayCriterion_quadratic_endpoints`, `exists_couplingRayCriterion_iff_endpoints`:
  necessity and sufficiency of the endpoint inequalities;
* `leastCoupling` with `couplingRayCriterion_iff_leastCoupling_le`, and the bounds
  `uniform_bound_le_leastCoupling`, `leastCoupling_le_uniform_bound`;
* `tendsto_leastCoupling_sub_atTop`, `tendsto_leastCoupling_sub_atBot`: sharpness (2), in
  the form `W(k) - D(k) → eta` (the `O(|k|⁻¹)` rate is not formalized);
* `couplingRayCriterion_zero_iff`, `leastCoupling_quadratic_eq_zero_iff`: the zero-coupling
  range (5);
* `couplingRayCriterion_singular_iff`: the singular boundary `h = 0`, where the criterion is
  `C = 0` together with `a b (theta₀ - theta₂)² ≤ 4 w`.

The proofs avoid square roots by writing `j₀ = a²`, `j₂ = b²`.  These are statements about the
scalar `CouplingRayCriterion`; they do not assert the operator-preservation equivalence that is
still open in issue #2150.
-/

@[expose] public section

noncomputable section

namespace RealRooted.OperatorMatrix

open Filter Topology

/-! ### The elementary estimates -/

/-- The elementary remainder estimate (3) of issue #2150, without square roots.  If the
remainder `-(a - x) (p a - q x)` is positive, it is controlled by the geometric mean `a x`
of the two endpoint scales. -/
theorem couplingRemainder_sq_le {a x p q : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hneg : (a - x) * (p * a - q * x) < 0) :
    (p * a - q * x) ^ 2 ≤ a * x * (p - q) ^ 2 := by
  have key : a * x * (p - q) ^ 2 - (p * a - q * x) ^ 2 =
      (a - x) * (q ^ 2 * x - p ^ 2 * a) := by ring
  rcases lt_trichotomy a x with hax | hax | hax
  · have h1 : 0 < p * a - q * x := pos_of_mul_neg_right hneg (by linarith)
    have h2 : (q * x) ^ 2 ≤ (p * a) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : p ^ 2 * a * a ≤ p ^ 2 * a * x :=
      mul_le_mul_of_nonneg_left hax.le (by positivity)
    have h4 : q ^ 2 * x - p ^ 2 * a ≤ 0 := by nlinarith
    nlinarith
  · subst hax
    simp at hneg
  · have h1 : p * a - q * x < 0 := neg_of_mul_neg_right hneg (by linarith)
    have h2 : (p * a) ^ 2 ≤ (q * x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : q ^ 2 * x * x ≤ q ^ 2 * x * a :=
      mul_le_mul_of_nonneg_left hax.le (by positivity)
    have h4 : 0 ≤ q ^ 2 * x - p ^ 2 * a := by nlinarith
    nlinarith

/-- A square-root-free Cauchy--Schwarz step for two nonnegative terms. -/
private theorem sq_add_le_mul_add {u v A B X Y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h₁ : u ^ 2 ≤ A * X) (h₂ : v ^ 2 ≤ B * Y) :
    (u + v) ^ 2 ≤ (A + B) * (X + Y) := by
  have h3 : (2 * u * v) ^ 2 ≤ (A * Y + B * X) ^ 2 := by
    nlinarith [mul_le_mul h₁ h₂ (sq_nonneg v) (mul_nonneg hA hX), sq_nonneg (A * Y - B * X)]
  have h4 : 2 * u * v ≤ A * Y + B * X :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h3
  nlinarith

/-- The one-sided bound (4) of issue #2150.  A violation of the form
`P = M t - (a - b t) (p a - q b t)` against `Q = h t + (a - b t)²` is controlled by the
positive part of `M` and the difference of the endpoint fractions `p, q`. -/
theorem couplingViolation_le_of_uniform {a b h p q M w t P Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 < h) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t)
    (hw : max M 0 ^ 2 / (4 * h) + a * b * (p - q) ^ 2 / 4 ≤ w)
    (hP : P = M * t - (a - b * t) * (p * a - q * b * t))
    (hQ : Q = h * t + (a - b * t) ^ 2) :
    P ≤ 0 ∨ P ^ 2 ≤ 4 * w * t * Q := by
  refine (le_or_gt P 0).imp_right fun hPpos => ?_
  have hv : max (-((a - b * t) * (p * a - q * b * t))) 0 ^ 2 ≤
      a * b * (p - q) ^ 2 * (t * (a - b * t) ^ 2) := by
    rcases le_or_gt (-((a - b * t) * (p * a - q * b * t))) 0 with hR | hR
    · rw [max_eq_right hR, zero_pow two_ne_zero]
      positivity
    · rw [max_eq_left hR.le]
      have hneg : (a - b * t) * (p * a - q * (b * t)) < 0 := by linarith
      have hrem := couplingRemainder_sq_le ha (by positivity) hp hq hneg
      calc (-((a - b * t) * (p * a - q * b * t))) ^ 2 =
            (a - b * t) ^ 2 * (p * a - q * (b * t)) ^ 2 := by ring
        _ ≤ (a - b * t) ^ 2 * (a * (b * t) * (p - q) ^ 2) :=
            mul_le_mul_of_nonneg_left hrem (sq_nonneg _)
        _ = _ := by ring
  have hu : (max M 0 * t) ^ 2 ≤ max M 0 ^ 2 / h * (h * t ^ 2) :=
    le_of_eq (by field_simp)
  have hle : P ≤ max M 0 * t + max (-((a - b * t) * (p * a - q * b * t))) 0 := by
    have := mul_le_mul_of_nonneg_right (le_max_left M 0) ht.le
    have := le_max_left (-((a - b * t) * (p * a - q * b * t))) 0
    rw [hP]
    linarith
  have hsum := sq_add_le_mul_add (mul_nonneg (le_max_right M 0) ht.le) (le_max_right _ _)
    (div_nonneg (sq_nonneg _) hh.le) (by positivity) (by positivity) (by positivity) hu hv
  have hAB : max M 0 ^ 2 / h + a * b * (p - q) ^ 2 ≤ 4 * w := by
    have e : max M 0 ^ 2 / h = 4 * (max M 0 ^ 2 / (4 * h)) := by
      field_simp
    linarith
  have hQt : 0 ≤ t * Q := by
    rw [hQ]
    positivity
  calc P ^ 2 ≤ (max M 0 * t + max (-((a - b * t) * (p * a - q * b * t))) 0) ^ 2 :=
        pow_le_pow_left₀ hPpos.le hle 2
    _ ≤ (max M 0 ^ 2 / h + a * b * (p - q) ^ 2) * (t * Q) := by
        convert hsum using 2
        rw [hQ]
        ring
    _ ≤ 4 * w * (t * Q) := mul_le_mul_of_nonneg_right hAB hQt
    _ = 4 * w * t * Q := by ring

/-! ### The uniform bound -/

/-- The upper half of the uniform bound (1) of issue #2150: the central-ray value plus the
endpoint-fraction defect `eta = a b (theta₀ - theta₂)² / 4` is an admissible coupling on every
positive ray. -/
theorem couplingRayCriterion_of_uniform_bound {a b j k θ₀ θ₂ w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b)
    (hw : couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4 ≤ w) :
    CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) w := by
  have hd0 : 0 ≤ couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) :=
    le_max_left _ _
  have hlow : max (-(k + a * b * (θ₀ + θ₂))) 0 ^ 2 / (4 * (j + 2 * a * b)) ≤
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (le_max_of_le_right (le_max_left _ _)) hd0) 2) (by positivity)
  have hup : max (k + a * b * (θ₀ + θ₂) - (j + 2 * a * b)) 0 ^ 2 / (4 * (j + 2 * a * b)) ≤
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (le_max_of_le_right (le_max_right _ _)) hd0) 2) (by positivity)
  intro t ht
  constructor
  · rcases couplingViolation_le_of_uniform (M := -(k + a * b * (θ₀ + θ₂))) (p := θ₀) (q := θ₂)
        (w := w)
        (P := -(θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2))
        (Q := a ^ 2 + j * t + b ^ 2 * t ^ 2) ha hb hh hθ₀ hθ₂ ht (by linarith)
        (by ring) (by ring) with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by simpa only [neg_sq] using h1)
  · rcases couplingViolation_le_of_uniform (M := k + a * b * (θ₀ + θ₂) - (j + 2 * a * b))
        (p := 1 - θ₀) (q := 1 - θ₂) (w := w)
        (P := θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2 - (a ^ 2 + j * t + b ^ 2 * t ^ 2))
        (Q := a ^ 2 + j * t + b ^ 2 * t ^ 2) ha hb hh (by linarith) (by linarith) ht
        (by rw [show (1 - θ₀ - (1 - θ₂)) ^ 2 = (θ₀ - θ₂) ^ 2 by ring]; linarith)
        (by ring) (by ring) with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr ((sub_sq_comm _ _).trans_le h1)

/-- A positive rescaling of one scalar side of the ray test can be cancelled. -/
private theorem raySide_of_pos_rescaling {p h w t : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p * t ∨ (p * t) ^ 2 ≤ 4 * w * t * (h * t)) :
    0 ≤ p ∨ p ^ 2 ≤ 4 * w * h := by
  rcases hp with hp | hp
  · left
    exact nonneg_of_mul_nonneg_left hp ht
  · right
    have hmul : t ^ 2 * p ^ 2 ≤ t ^ 2 * (4 * w * h) := by convert hp using 1 <;> ring
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos ht)

/-- The two scalar disjunctions are the interval-distance bound. -/
private theorem scalar_criterion_iff_distance {c h w : ℝ} (hw : 0 ≤ w) (hh : 0 < h) :
    ((0 ≤ c ∨ c ^ 2 ≤ 4 * w * h) ∧ (c ≤ h ∨ (h - c) ^ 2 ≤ 4 * w * h)) ↔
      couplingIntervalDistance c h ^ 2 / (4 * h) ≤ w := by
  rw [← couplingRayCriterion_quadratic_iff_of_boundary (j₀ := 0) (j₂ := 0) (s₀ := 0) (s₂ := 0)
      hw le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (zero_mul 0)]
  exact couplingRayCriterion_quadratic_iff_distance_of_boundary (j₀ := 0) (j₂ := 0) (s₀ := 0)
    (s₂ := 0) hw le_rfl hh le_rfl le_rfl le_rfl le_rfl le_rfl (zero_mul 0)

/-- The lower half of the uniform bound (1) of issue #2150: the test at the central ray
`t = a / b` forces the interval-distance bound. -/
theorem uniform_bound_le_of_couplingRayCriterion {a b j k θ₀ θ₂ w : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < j + 2 * a * b) (hw : 0 ≤ w)
    (hcrit : CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) w) :
    couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
      (4 * (j + 2 * a * b)) ≤ w := by
  rw [← scalar_criterion_iff_distance hw hh]
  have hτ : 0 < a / b := div_pos ha hb
  have hJ : a ^ 2 + j * (a / b) + b ^ 2 * (a / b) ^ 2 = (j + 2 * a * b) * (a / b) := by
    field_simp
    ring
  have hS : θ₀ * a ^ 2 + k * (a / b) + θ₂ * b ^ 2 * (a / b) ^ 2 =
      (k + a * b * (θ₀ + θ₂)) * (a / b) := by
    field_simp
    ring
  obtain ⟨h1, h2⟩ := hcrit (a / b) hτ
  simp only [hJ, hS] at h1 h2
  refine ⟨raySide_of_pos_rescaling hτ h1, ?_⟩
  exact (raySide_of_pos_rescaling (p := j + 2 * a * b - (k + a * b * (θ₀ + θ₂)))
    (h := j + 2 * a * b) hτ (by simpa only [sub_mul, sub_nonneg] using h2)).imp
    sub_nonneg.mp id

/-! ### Necessity of the endpoint inequalities -/

/-- Inverting the positive parameter exchanges the constant and quadratic terms. -/
private theorem QuadraticRaySide.reverse {j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ}
    (h : QuadraticRaySide j₀ j₁ j₂ p₀ p₁ p₂ w) :
    QuadraticRaySide j₂ j₁ j₀ p₂ p₁ p₀ w := by
  intro t ht
  have rev (a b c : ℝ) : c + b * t + a * t ^ 2 = t ^ 2 * (a + b * t⁻¹ + c * t⁻¹ ^ 2) := by
    field_simp
    ring
  rw [rev p₀ p₁ p₂, rev j₀ j₁ j₂]
  refine (h t⁻¹ (inv_pos.mpr ht)).imp (mul_nonneg (sq_nonneg t)) fun hp => ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_
  field_simp

/-- A one-sided quadratic ray test forces a nonnegative constant term: near `t = 0` the
quadratic bound tends to zero. -/
private theorem QuadraticRaySide.const_nonneg {j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ}
    (hside : QuadraticRaySide j₀ j₁ j₂ p₀ p₁ p₂ w) : 0 ≤ p₀ := by
  by_contra hp₀
  have hp₀' : p₀ < 0 := lt_of_not_ge hp₀
  have hc : Continuous fun t : ℝ => p₀ + p₁ * t + p₂ * t ^ 2 := by fun_prop
  have hd : Continuous fun t : ℝ => 4 * w * t * (j₀ + j₁ * t + j₂ * t ^ 2) := by fun_prop
  have h1 := (hc.continuousAt (x := 0)).eventually_lt (continuousAt_const (y := (0 : ℝ)))
    (by simpa using hp₀')
  have h2 := (hd.continuousAt (x := 0)).eventually_lt (hc.pow 2).continuousAt
    (by have : 0 < p₀ ^ 2 := by nlinarith
        simpa using this)
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  simp only [Pi.pow_apply] at h2
  rcases hside t ht with hs | hs
  · linarith
  · linarith

/-- The endpoint inequalities `0 ≤ s₀ ≤ j₀` and `0 ≤ s₂ ≤ j₂` are necessary for the ray
criterion with any coupling (issue #2150, necessity part of the uniform bound). -/
theorem couplingRayCriterion_quadratic_endpoints {j₀ j₁ j₂ s₀ s₁ s₂ w : ℝ}
    (hcrit : CouplingRayCriterion (fun t ↦ j₀ + j₁ * t + j₂ * t ^ 2)
      (fun t ↦ s₀ + s₁ * t + s₂ * t ^ 2) w) :
    0 ≤ s₀ ∧ s₀ ≤ j₀ ∧ 0 ≤ s₂ ∧ s₂ ≤ j₂ := by
  have hlow : QuadraticRaySide j₀ j₁ j₂ s₀ s₁ s₂ w := fun t ht => (hcrit t ht).1
  have hup : QuadraticRaySide j₀ j₁ j₂ (j₀ - s₀) (j₁ - s₁) (j₂ - s₂) w := by
    intro t ht
    have h2 := (hcrit t ht).2
    simp only at h2
    exact h2.imp (fun h => by linarith) fun h => by convert h using 2; ring
  have h0 := hlow.const_nonneg
  have h1 := hup.const_nonneg
  have h2 := hlow.reverse.const_nonneg
  have h3 := hup.reverse.const_nonneg
  exact ⟨h0, by linarith, h2, by linarith⟩

/-- The quadratic `J = a² + j t + b² t²` is nonnegative on the positive ray when
`j + 2 a b > 0`, since `J(t) = (j + 2 a b) t + (a - b t)²`. -/
theorem couplingQuadJ_nonneg {a b j : ℝ} (hh : 0 < j + 2 * a * b) (t : ℝ) (ht : 0 < t) :
    0 ≤ a ^ 2 + j * t + b ^ 2 * t ^ 2 := by
  have : a ^ 2 + j * t + b ^ 2 * t ^ 2 = (j + 2 * a * b) * t + (a - b * t) ^ 2 := by ring
  rw [this]
  positivity

/-- A finite nonnegative coupling exists exactly under the endpoint inequalities, when both
endpoint coefficients of `J` are positive and `j + 2 a b > 0` (issue #2150). -/
theorem exists_couplingRayCriterion_iff_endpoints {a b j s₀ k s₂ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < j + 2 * a * b) :
    (∃ w, 0 ≤ w ∧ CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ s₀ + k * t + s₂ * t ^ 2) w) ↔
      0 ≤ s₀ ∧ s₀ ≤ a ^ 2 ∧ 0 ≤ s₂ ∧ s₂ ≤ b ^ 2 := by
  constructor
  · rintro ⟨w, -, hw⟩
    exact couplingRayCriterion_quadratic_endpoints hw
  · rintro ⟨h0, h0', h2, h2'⟩
    have ha2 : 0 < a ^ 2 := by positivity
    have hb2 : 0 < b ^ 2 := by positivity
    have hS : (fun t ↦ s₀ + k * t + s₂ * t ^ 2) =
        fun t ↦ s₀ / a ^ 2 * a ^ 2 + k * t + s₂ / b ^ 2 * b ^ 2 * t ^ 2 := by
      funext t
      field_simp
    rw [hS]
    exact ⟨_, add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by positivity),
      couplingRayCriterion_of_uniform_bound ha.le hb.le (div_nonneg h0 ha2.le)
        ((div_le_one ha2).2 h0') (div_nonneg h2 hb2.le) ((div_le_one hb2).2 h2') hh le_rfl⟩

/-! ### The least coupling -/

/-- The least nonnegative coupling allowed by the ray criterion, defined as an infimum.  By
convention it is `0` if no coupling works. -/
def leastCoupling (J S : ℝ → ℝ) : ℝ :=
  sInf {w | 0 ≤ w ∧ CouplingRayCriterion J S w}

/-- The least coupling is nonnegative. -/
theorem leastCoupling_nonneg (J S : ℝ → ℝ) : 0 ≤ leastCoupling J S :=
  Real.sInf_nonneg fun _ hw => hw.1

/-- The ray criterion is monotone in the coupling when `J` is nonnegative on the ray. -/
theorem CouplingRayCriterion.mono {J S : ℝ → ℝ} {w w' : ℝ} (hJ : ∀ t, 0 < t → 0 ≤ J t)
    (h : CouplingRayCriterion J S w) (hww' : w ≤ w') : CouplingRayCriterion J S w' := by
  intro t ht
  have hm : 4 * w * t * J t ≤ 4 * w' * t * J t := by
    have := mul_nonneg ht.le (hJ t ht)
    nlinarith
  obtain ⟨h1, h2⟩ := h t ht
  exact ⟨h1.imp_right (·.trans hm), h2.imp_right (·.trans hm)⟩

/-- The infimum of the admissible couplings is itself admissible: each ray condition is
closed in the coupling. -/
theorem couplingRayCriterion_leastCoupling {J S : ℝ → ℝ} (hJ : ∀ t, 0 < t → 0 ≤ J t)
    (hne : ∃ w, 0 ≤ w ∧ CouplingRayCriterion J S w) :
    CouplingRayCriterion J S (leastCoupling J S) := by
  obtain ⟨w₀, hw₀, hc₀⟩ := hne
  have key (t : ℝ) (ht : 0 < t) (x : ℝ)
      (hx : ∀ w, 0 ≤ w → CouplingRayCriterion J S w → x ≤ 4 * w * t * J t) :
      x ≤ 4 * leastCoupling J S * t * J t := by
    rcases (mul_nonneg ht.le (hJ t ht)).eq_or_lt with h0 | h0
    · have := hx w₀ hw₀ hc₀
      have e : ∀ w : ℝ, 4 * w * t * J t = 4 * w * (t * J t) := fun w => by ring
      rw [e] at this ⊢
      rw [← h0] at this ⊢
      simpa using this
    · have hle : x / (4 * (t * J t)) ≤ leastCoupling J S := by
        refine le_csInf ⟨w₀, hw₀, hc₀⟩ fun w hw => ?_
        rw [div_le_iff₀ (by positivity)]
        have := hx w hw.1 hw.2
        linarith [show 4 * w * t * J t = w * (4 * (t * J t)) by ring]
      rw [div_le_iff₀ (by positivity)] at hle
      linarith [show 4 * leastCoupling J S * t * J t =
        leastCoupling J S * (4 * (t * J t)) by ring]
  intro t ht
  constructor
  · by_cases hS : 0 ≤ S t
    · exact Or.inl hS
    · exact Or.inr (key t ht _ fun w _ hc => (hc t ht).1.resolve_left hS)
  · by_cases hS : S t ≤ J t
    · exact Or.inl hS
    · exact Or.inr (key t ht _ fun w _ hc => (hc t ht).2.resolve_left hS)

/-- When some coupling works, the admissible nonnegative couplings are exactly those above
`leastCoupling J S`. -/
theorem couplingRayCriterion_iff_leastCoupling_le {J S : ℝ → ℝ} (hJ : ∀ t, 0 < t → 0 ≤ J t)
    (hne : ∃ w, 0 ≤ w ∧ CouplingRayCriterion J S w) {w : ℝ} (hw : 0 ≤ w) :
    CouplingRayCriterion J S w ↔ leastCoupling J S ≤ w :=
  ⟨fun h => csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hw, h⟩,
    fun h => (couplingRayCriterion_leastCoupling hJ hne).mono hJ h⟩

/-- A coupling at which the criterion fails lies strictly below the least coupling. -/
private theorem lt_leastCoupling_of_not {J S : ℝ → ℝ} (hJ : ∀ t, 0 < t → 0 ≤ J t)
    (hne : ∃ w, 0 ≤ w ∧ CouplingRayCriterion J S w) {w : ℝ}
    (hw : ¬ CouplingRayCriterion J S w) : w < leastCoupling J S :=
  lt_of_not_ge fun h => hw ((couplingRayCriterion_leastCoupling hJ hne).mono hJ h)

/-- The least coupling is at most the central-ray value plus `eta` (upper half of (1)). -/
theorem leastCoupling_le_uniform_bound {a b j k θ₀ θ₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) ≤
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4 :=
  csInf_le ⟨0, fun _ hx => hx.1⟩
    ⟨add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by positivity),
      couplingRayCriterion_of_uniform_bound ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh le_rfl⟩

/-- Some nonnegative coupling works when both endpoint fractions lie in `[0, 1]`. -/
theorem exists_couplingRayCriterion_of_fractions {a b j k θ₀ θ₂ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    ∃ w, 0 ≤ w ∧ CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) w :=
  ⟨_, add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by positivity),
    couplingRayCriterion_of_uniform_bound ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh le_rfl⟩

/-- The least coupling is at least the central-ray value (lower half of (1)). -/
theorem uniform_bound_le_leastCoupling {a b j k θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) ≤
      leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) :=
  uniform_bound_le_of_couplingRayCriterion ha hb hh (leastCoupling_nonneg _ _)
    (couplingRayCriterion_leastCoupling (couplingQuadJ_nonneg hh)
      (exists_couplingRayCriterion_of_fractions ha.le hb.le hθ₀ hθ₀' hθ₂ hθ₂' hh))

/-! ### Sharpness -/

/-- The sharpness rays of issue #2150.  For every `ε > 0` and all large `M`, the ray
`t = (a / b) (1 - h (q - p) / M)` makes the one-sided violation positive and larger than the
coupling `M² / (4 h) + a b (p - q)² / 4 - ε` allows. -/
theorem eventually_exists_couplingViolation {a b h p q ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∃ t, 0 < t ∧
      0 < M * t - (a - b * t) * (p * a - q * b * t) ∧
      4 * (M ^ 2 / (4 * h) + a * b * (p - q) ^ 2 / 4 - ε) * t * (h * t + (a - b * t) ^ 2) <
        (M * t - (a - b * t) * (p * a - q * b * t)) ^ 2 := by
  have hu : Tendsto (fun M : ℝ => M / (M - h * (q - p))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℝ => (M + -(h * (q - p)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h2 := (h1.const_mul (h * (q - p))).const_add 1
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (h * (q - p))] with M hM
    have hM' : M - h * (q - p) ≠ 0 := (sub_pos.2 hM).ne'
    rw [← sub_eq_add_neg]
    field_simp
    ring
  let G : ℝ × ℝ → ℝ := fun z => 2 * (-(a * b * p) * (h * (q - p)) * z.1 +
      a * b * q * (h * (q - p))) +
    (-(a * b * p) * (h * (q - p)) * z.1 * z.2 + a * b * q * (h * (q - p)) * z.2) ^ 2 -
    a * b * (h * (q - p)) ^ 2 / h * z.1 - a * b * (p - q) ^ 2 * h -
    (a * b) ^ 2 * (p - q) ^ 2 * (h * (q - p)) ^ 2 * z.1 * z.2 ^ 2
  let δ : ℝ × ℝ → ℝ := fun z =>
    -(a * b * p) * (h * (q - p)) * z.1 * z.2 + a * b * q * (h * (q - p)) * z.2
  have huv := hu.prodMk_nhds (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hG : Tendsto (fun M : ℝ => G (M / (M - h * (q - p)), M⁻¹)) atTop (𝓝 0) := by
    have hG0 : G (1, 0) = 0 := by
      simp only [G]
      field_simp
      ring
    rw [← hG0]
    exact ((show Continuous G by fun_prop).tendsto (1, 0)).comp huv
  have hδ : Tendsto (fun M : ℝ => δ (M / (M - h * (q - p)), M⁻¹)) atTop (𝓝 0) := by
    have hδ0 : δ (1, 0) = 0 := by simp [δ]
    rw [← hδ0]
    exact ((show Continuous δ by fun_prop).tendsto (1, 0)).comp huv
  have hD : Tendsto (fun M : ℝ => M + δ (M / (M - h * (q - p)), M⁻¹)) atTop atTop :=
    tendsto_id.atTop_add hδ
  filter_upwards [hG.eventually (lt_mem_nhds (by nlinarith : -(4 * ε * h) < 0)),
    hD.eventually_gt_atTop 0, eventually_gt_atTop (max (h * (q - p)) 0)] with M hGM hDM hMc
  have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hMc
  have hMc' : 0 < M - h * (q - p) := sub_pos.2 (lt_of_le_of_lt (le_max_left _ _) hMc)
  simp only [G, δ] at hGM hDM
  set D := M + (-(a * b * p) * (h * (q - p)) * (M / (M - h * (q - p))) * M⁻¹ +
    a * b * q * (h * (q - p)) * M⁻¹) with hDdef
  set A := h + a * b * (h * (q - p)) ^ 2 * (M / (M - h * (q - p))) * M⁻¹ ^ 2 with hAdef
  set t := a * (M - h * (q - p)) / (b * M) with htdef
  have ht : 0 < t := by positivity
  have hP : M * t - (a - b * t) * (p * a - q * b * t) = t * D := by
    rw [htdef, hDdef]
    field_simp
    ring
  have hX : h * t + (a - b * t) ^ 2 = t * A := by
    rw [htdef, hAdef]
    field_simp
    ring
  have hF : D ^ 2 - (M ^ 2 / h + a * b * (p - q) ^ 2) * A =
      2 * (-(a * b * p) * (h * (q - p)) * (M / (M - h * (q - p))) +
        a * b * q * (h * (q - p))) +
      (-(a * b * p) * (h * (q - p)) * (M / (M - h * (q - p))) * M⁻¹ +
        a * b * q * (h * (q - p)) * M⁻¹) ^ 2 -
      a * b * (h * (q - p)) ^ 2 / h * (M / (M - h * (q - p))) - a * b * (p - q) ^ 2 * h -
      (a * b) ^ 2 * (p - q) ^ 2 * (h * (q - p)) ^ 2 * (M / (M - h * (q - p))) * M⁻¹ ^ 2 := by
    rw [hDdef, hAdef]
    field_simp
    ring
  have hA : h ≤ A := by
    rw [hAdef]
    have : 0 ≤ a * b * (h * (q - p)) ^ 2 * (M / (M - h * (q - p))) * M⁻¹ ^ 2 := by positivity
    linarith
  have key : (M ^ 2 / h + a * b * (p - q) ^ 2 - 4 * ε) * A < D ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 4 * ε)]
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hP]
    exact mul_pos ht hDM
  · rw [hP, hX]
    calc 4 * (M ^ 2 / (4 * h) + a * b * (p - q) ^ 2 / 4 - ε) * t * (t * A) =
          t ^ 2 * ((M ^ 2 / h + a * b * (p - q) ^ 2 - 4 * ε) * A) := by
          field_simp
      _ < t ^ 2 * D ^ 2 := mul_lt_mul_of_pos_left key (by positivity)
      _ = (t * D) ^ 2 := by ring

/-- In the `k → +∞` tail, the criterion fails just below `D(k) + eta`. -/
theorem eventually_not_couplingRayCriterion_atTop {a b j θ₀ θ₂ ε : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < j + 2 * a * b) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ¬ CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2)
      (couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4 - ε) := by
  have hM : Tendsto (fun k : ℝ => k + (a * b * (θ₀ + θ₂) - (j + 2 * a * b))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hM.eventually (eventually_exists_couplingViolation (p := 1 - θ₀)
      (q := 1 - θ₂) ha hb hh hε),
    eventually_ge_atTop (j + 2 * a * b - a * b * (θ₀ + θ₂))] with k ⟨t, ht, hP, hlt⟩ hk hcrit
  have hdist : couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) =
      k + (a * b * (θ₀ + θ₂) - (j + 2 * a * b)) := by
    unfold couplingIntervalDistance
    rw [max_eq_right (show -(k + a * b * (θ₀ + θ₂)) ≤
        k + a * b * (θ₀ + θ₂) - (j + 2 * a * b) by linarith),
      max_eq_right (show 0 ≤ k + a * b * (θ₀ + θ₂) - (j + 2 * a * b) by linarith)]
    ring
  have h2 := (hcrit t ht).2
  simp only [hdist] at h2
  rcases h2 with h2 | h2
  · linarith
  · linarith

/-- In the `k → -∞` tail, the criterion fails just below `D(k) + eta`. -/
theorem eventually_not_couplingRayCriterion_atBot {a b j θ₀ θ₂ ε : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < j + 2 * a * b) (hε : 0 < ε) :
    ∀ᶠ k in atBot, ¬ CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2)
      (couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4 - ε) := by
  have hM : Tendsto (fun k : ℝ => -k + -(a * b * (θ₀ + θ₂))) atBot atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop
  filter_upwards [hM.eventually (eventually_exists_couplingViolation (p := θ₀)
      (q := θ₂) ha hb hh hε),
    eventually_le_atBot (-(a * b * (θ₀ + θ₂)))] with k ⟨t, ht, hP, hlt⟩ hk hcrit
  have hdist : couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) =
      -k + -(a * b * (θ₀ + θ₂)) := by
    unfold couplingIntervalDistance
    rw [max_eq_left (show k + a * b * (θ₀ + θ₂) - (j + 2 * a * b) ≤
        -(k + a * b * (θ₀ + θ₂)) by linarith),
      max_eq_right (show 0 ≤ -(k + a * b * (θ₀ + θ₂)) by linarith)]
    ring
  have h1 := (hcrit t ht).1
  simp only [hdist] at h1
  rcases h1 with h1 | h1
  · linarith
  · linarith

/-- Squeeze for the least coupling between `D` and `D + eta`, given eventual failure just
below `D + eta`. -/
private theorem tendsto_leastCoupling_sub_of_eventually {l : Filter ℝ} {a b j θ₀ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b)
    (hev : ∀ ε, 0 < ε → ∀ᶠ k in l, ¬ CouplingRayCriterion
      (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2)
      (couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4 - ε)) :
    Tendsto (fun k ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) -
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b))) l (𝓝 (a * b * (θ₀ - θ₂) ^ 2 / 4)) := by
  rw [tendsto_order]
  refine ⟨fun e he => ?_, fun e he => Eventually.of_forall fun k => ?_⟩
  · filter_upwards [hev ((a * b * (θ₀ - θ₂) ^ 2 / 4 - e) / 2) (by linarith)] with k hk
    have := lt_leastCoupling_of_not (couplingQuadJ_nonneg hh)
      (exists_couplingRayCriterion_of_fractions ha.le hb.le hθ₀ hθ₀' hθ₂ hθ₂' hh) hk
    linarith
  · have := leastCoupling_le_uniform_bound (k := k) ha.le hb.le hθ₀ hθ₀' hθ₂ hθ₂' hh
    linarith

/-- Sharpness (2) of issue #2150 in the tail `k → +∞`: the least coupling exceeds the
central-ray value by `eta + o(1)`. -/
theorem tendsto_leastCoupling_sub_atTop {a b j θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    Tendsto (fun k ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) -
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b))) atTop (𝓝 (a * b * (θ₀ - θ₂) ^ 2 / 4)) :=
  tendsto_leastCoupling_sub_of_eventually ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh
    fun _ hε => eventually_not_couplingRayCriterion_atTop ha hb hh hε

/-- Sharpness (2) of issue #2150 in the tail `k → -∞`. -/
theorem tendsto_leastCoupling_sub_atBot {a b j θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    Tendsto (fun k ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) -
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b))) atBot (𝓝 (a * b * (θ₀ - θ₂) ^ 2 / 4)) :=
  tendsto_leastCoupling_sub_of_eventually ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh
    fun _ hε => eventually_not_couplingRayCriterion_atBot ha hb hh hε

/-! ### Zero coupling -/

/-- Elimination of a positive scalar from a quadratic with nonnegative end coefficients. -/
private theorem quadratic_nonneg_pos_iff {A B C₀ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C₀) :
    (∀ r : ℝ, 0 < r → 0 ≤ A + B * r + C₀ * r ^ 2) ↔
      0 ≤ B ∨ B ^ 2 ≤ 4 * A * C₀ := by
  refine ⟨fun h => (le_or_gt 0 B).imp_right fun hB => ?_, ?_⟩
  · have hd := discrim_le_zero (a := C₀) (b := B) (c := A) fun r => by
      rcases lt_or_ge 0 r with hr | hr
      · nlinarith [h r hr]
      · nlinarith [mul_nonneg hC (sq_nonneg r), mul_nonneg_of_nonpos_of_nonpos hB.le hr]
    dsimp [discrim] at hd
    nlinarith
  · rintro (hB | hB) r hr
    · positivity
    · have hd : discrim C₀ B A ≤ 0 := by
        dsimp [discrim]
        nlinarith
      nlinarith [Quadratic.nonneg_of_nonneg_of_discrim_nonpos hC hA hd r]

private theorem lower_sqrt_iff_square {A C₀ s : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C₀) :
    -2 * √(A * C₀) ≤ s ↔ 0 ≤ s ∨ s ^ 2 ≤ 4 * A * C₀ := by
  have hsqrt : 0 ≤ √(A * C₀) := Real.sqrt_nonneg _
  have hsqrt_sq : √(A * C₀) ^ 2 = A * C₀ := Real.sq_sqrt (mul_nonneg hA hC)
  constructor
  · intro h
    by_cases hs : 0 ≤ s
    · exact Or.inl hs
    · right
      nlinarith
  · rintro (hs | hs)
    · nlinarith
    · nlinarith

/-- The zero-coupling criterion (5) of issue #2150: under the endpoint inequalities, the ray
criterion holds with `w = 0` exactly when `-2 √(s₀ s₂) ≤ s₁ ≤ j₁ + 2 √((j₀ - s₀) (j₂ - s₂))`,
that is, when `S` and `J - S` are nonnegative on the positive ray. -/
theorem couplingRayCriterion_zero_iff {j₀ j₁ j₂ s₀ s₁ s₂ : ℝ} (hs₀ : 0 ≤ s₀)
    (hs₀j : s₀ ≤ j₀) (hs₂ : 0 ≤ s₂) (hs₂j : s₂ ≤ j₂) :
    CouplingRayCriterion (fun t ↦ j₀ + j₁ * t + j₂ * t ^ 2)
        (fun t ↦ s₀ + s₁ * t + s₂ * t ^ 2) 0 ↔
      -2 * √(s₀ * s₂) ≤ s₁ ∧ s₁ ≤ j₁ + 2 * √((j₀ - s₀) * (j₂ - s₂)) := by
  have hside (x y t : ℝ) : (0 ≤ x ∨ x ^ 2 ≤ 4 * 0 * t * y) ↔ 0 ≤ x := by
    simp only [mul_zero, zero_mul]
    exact ⟨fun h => h.elim id fun h =>
      (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg x))).ge, Or.inl⟩
  have hcrit : CouplingRayCriterion (fun t ↦ j₀ + j₁ * t + j₂ * t ^ 2)
      (fun t ↦ s₀ + s₁ * t + s₂ * t ^ 2) 0 ↔
      (∀ t : ℝ, 0 < t → 0 ≤ s₀ + s₁ * t + s₂ * t ^ 2) ∧
        ∀ t : ℝ, 0 < t → 0 ≤ (j₀ - s₀) + (j₁ - s₁) * t + (j₂ - s₂) * t ^ 2 := by
    simp only [CouplingRayCriterion, ← forall_and]
    refine forall₂_congr fun t _ => and_congr (hside _ _ _) ?_
    exact (or_congr_left sub_nonneg.symm).trans ((hside _ _ _).trans
      ⟨fun h => by linarith, fun h => by linarith⟩)
  rw [hcrit, quadratic_nonneg_pos_iff hs₀ hs₂,
    quadratic_nonneg_pos_iff (sub_nonneg.2 hs₀j) (sub_nonneg.2 hs₂j),
    ← lower_sqrt_iff_square hs₀ hs₂,
    ← lower_sqrt_iff_square (sub_nonneg.2 hs₀j) (sub_nonneg.2 hs₂j)]
  exact and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- The least coupling vanishes exactly when the criterion holds with zero coupling. -/
theorem leastCoupling_eq_zero_iff {J S : ℝ → ℝ} (hJ : ∀ t, 0 < t → 0 ≤ J t)
    (hne : ∃ w, 0 ≤ w ∧ CouplingRayCriterion J S w) :
    leastCoupling J S = 0 ↔ CouplingRayCriterion J S 0 := by
  rw [couplingRayCriterion_iff_leastCoupling_le hJ hne le_rfl]
  exact ⟨fun h => h.le, fun h => le_antisymm h (leastCoupling_nonneg _ _)⟩

/-- The zero-coupling statement (5) of issue #2150 for positive endpoint coefficients:
`W(k) = 0` iff `-2 √(s₀ s₂) ≤ k ≤ j + 2 √((a² - s₀) (b² - s₂))`. -/
theorem leastCoupling_quadratic_eq_zero_iff {a b j s₀ k s₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < j + 2 * a * b) (hs₀ : 0 ≤ s₀) (hs₀j : s₀ ≤ a ^ 2) (hs₂ : 0 ≤ s₂)
    (hs₂j : s₂ ≤ b ^ 2) :
    leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2) (fun t ↦ s₀ + k * t + s₂ * t ^ 2) =
        0 ↔
      -2 * √(s₀ * s₂) ≤ k ∧ k ≤ j + 2 * √((a ^ 2 - s₀) * (b ^ 2 - s₂)) := by
  rw [leastCoupling_eq_zero_iff (couplingQuadJ_nonneg hh)
      ((exists_couplingRayCriterion_iff_endpoints ha hb hh).2 ⟨hs₀, hs₀j, hs₂, hs₂j⟩),
    couplingRayCriterion_zero_iff hs₀ hs₀j hs₂ hs₂j]

/-! ### The singular quadratic boundary -/

/-- One side of the criterion on the singular boundary, where `J = (a - b t)²`. -/
private theorem singular_side {a b t p q w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : a * b * (p - q) ^ 2 ≤ 4 * w) :
    0 ≤ (a - b * t) * (p * a - q * b * t) ∨
      ((a - b * t) * (p * a - q * b * t)) ^ 2 ≤ 4 * w * t * (a - b * t) ^ 2 := by
  refine (le_or_gt 0 _).imp_right fun hneg => ?_
  have hrem := couplingRemainder_sq_le ha (by positivity : 0 ≤ b * t) hp hq
    (by linarith [show (a - b * t) * (p * a - q * (b * t)) =
      (a - b * t) * (p * a - q * b * t) by ring])
  calc ((a - b * t) * (p * a - q * b * t)) ^ 2 =
        (a - b * t) ^ 2 * (p * a - q * (b * t)) ^ 2 := by ring
    _ ≤ (a - b * t) ^ 2 * (a * (b * t) * (p - q) ^ 2) :=
        mul_le_mul_of_nonneg_left hrem (sq_nonneg _)
    _ ≤ (a - b * t) ^ 2 * (4 * w * t) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = 4 * w * t * (a - b * t) ^ 2 := by ring

/-- The singular quadratic boundary `h = j + 2 a b = 0` of issue #2150: the criterion holds
iff the central value vanishes, `C = 0`, and `a b (theta₀ - theta₂)² ≤ 4 w`.  Thus the least
coupling is exactly `eta` when `C = 0`, and no coupling works otherwise. -/
theorem couplingRayCriterion_singular_iff {a b k θ₀ θ₂ w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1) (hw : 0 ≤ w) :
    CouplingRayCriterion (fun t ↦ a ^ 2 + -2 * a * b * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) w ↔
      k + a * b * (θ₀ + θ₂) = 0 ∧ a * b * (θ₀ - θ₂) ^ 2 ≤ 4 * w := by
  have hτ : 0 < a / b := div_pos ha hb
  constructor
  · intro hcrit
    have hC : k + a * b * (θ₀ + θ₂) = 0 := by
      obtain ⟨h1, h2⟩ := hcrit (a / b) hτ
      have hJ : a ^ 2 + -2 * a * b * (a / b) + b ^ 2 * (a / b) ^ 2 = 0 := by
        field_simp
        ring
      have hS : θ₀ * a ^ 2 + k * (a / b) + θ₂ * b ^ 2 * (a / b) ^ 2 =
          (k + a * b * (θ₀ + θ₂)) * (a / b) := by
        field_simp
        ring
      simp only [hJ, hS, mul_zero, zero_sub, neg_sq] at h1 h2
      have e1 : 0 ≤ (k + a * b * (θ₀ + θ₂)) * (a / b) :=
        h1.elim id fun h => by nlinarith [sq_nonneg ((k + a * b * (θ₀ + θ₂)) * (a / b))]
      have e2 : (k + a * b * (θ₀ + θ₂)) * (a / b) ≤ 0 :=
        h2.elim id fun h => by nlinarith [sq_nonneg ((k + a * b * (θ₀ + θ₂)) * (a / b))]
      exact (mul_eq_zero.1 (le_antisymm e2 e1)).resolve_right hτ.ne'
    refine ⟨hC, ?_⟩
    have hk : k = -(a * b * (θ₀ + θ₂)) := by linarith
    subst hk
    by_contra hlt
    have hlt' : 4 * w < a * b * (θ₀ - θ₂) ^ 2 := lt_of_not_ge hlt
    have hg : 0 < (θ₀ * a - θ₂ * b * (a / b)) ^ 2 - 4 * w * (a / b) := by
      have : (θ₀ * a - θ₂ * b * (a / b)) ^ 2 - 4 * w * (a / b) =
          a / b * (a * b * (θ₀ - θ₂) ^ 2 - 4 * w) := by
        field_simp
      rw [this]
      exact mul_pos hτ (by linarith)
    have hgev := ((show Continuous fun t : ℝ => (θ₀ * a - θ₂ * b * t) ^ 2 - 4 * w * t by
      fun_prop).tendsto (a / b)).eventually (lt_mem_nhds hg)
    have hf : Continuous fun t : ℝ => θ₀ * a - θ₂ * b * t := by fun_prop
    have hfτ : θ₀ * a - θ₂ * b * (a / b) = a * (θ₀ - θ₂) := by
      field_simp
    -- a violating ray close to `a / b`, on the side where `S < 0`
    have hviol (t : ℝ) (ht : 0 < t) (hneg : (a - b * t) * (θ₀ * a - θ₂ * b * t) < 0)
        (hgt : 0 < (θ₀ * a - θ₂ * b * t) ^ 2 - 4 * w * t) : False := by
      have hne : a - b * t ≠ 0 := by
        rintro h
        rw [h, zero_mul] at hneg
        exact lt_irrefl 0 hneg
      rcases (hcrit t ht).1 with h | h
      · have : θ₀ * a ^ 2 + -(a * b * (θ₀ + θ₂)) * t + θ₂ * b ^ 2 * t ^ 2 =
            (a - b * t) * (θ₀ * a - θ₂ * b * t) := by ring
        simp only [this] at h
        linarith
      · have e1 : (θ₀ * a ^ 2 + -(a * b * (θ₀ + θ₂)) * t + θ₂ * b ^ 2 * t ^ 2) ^ 2 =
            (a - b * t) ^ 2 * (θ₀ * a - θ₂ * b * t) ^ 2 := by ring
        have e2 : 4 * w * t * (a ^ 2 + -2 * a * b * t + b ^ 2 * t ^ 2) =
            (a - b * t) ^ 2 * (4 * w * t) := by ring
        simp only [e1, e2] at h
        have := mul_lt_mul_of_pos_left (by linarith : 4 * w * t < (θ₀ * a - θ₂ * b * t) ^ 2)
          (pow_pos (abs_pos.2 hne) 2)
        rw [sq_abs] at this
        linarith
    rcases lt_trichotomy θ₂ θ₀ with h₂₀ | h₂₀ | h₂₀
    · have hfev := (hf.tendsto (a / b)).eventually
        (lt_mem_nhds (show 0 < θ₀ * a - θ₂ * b * (a / b) by rw [hfτ]; nlinarith))
      obtain ⟨t, ⟨hft, hgt⟩, htτ⟩ := (((hfev.and hgev).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (a / b) ∈ 𝓝[>] (a / b))).exists
      have hbt : a < b * t := by
        have := (div_lt_iff₀ hb).1 (Set.mem_Ioi.1 htτ)
        linarith
      exact hviol t (hτ.trans htτ) (mul_neg_of_neg_of_pos (by linarith) hft) hgt
    · subst h₂₀
      nlinarith
    · have hfev := (hf.tendsto (a / b)).eventually
        (gt_mem_nhds (show θ₀ * a - θ₂ * b * (a / b) < 0 by rw [hfτ]; nlinarith))
      have hpos := (continuous_id.tendsto (a / b)).eventually (lt_mem_nhds hτ)
      obtain ⟨t, ⟨⟨hft, hgt⟩, ht⟩, htτ⟩ :=
        ((((hfev.and hgev).and hpos).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Iio (a / b) ∈ 𝓝[<] (a / b))).exists
      have hbt : b * t < a := by
        have := (lt_div_iff₀ hb).1 (Set.mem_Iio.1 htτ)
        linarith
      exact hviol t ht (mul_neg_of_pos_of_neg (by linarith) hft) hgt
  · rintro ⟨hC, hη⟩ t ht
    have hk : k = -(a * b * (θ₀ + θ₂)) := by linarith
    subst hk
    have hJ : a ^ 2 + -2 * a * b * t + b ^ 2 * t ^ 2 = (a - b * t) ^ 2 := by ring
    have hS : θ₀ * a ^ 2 + -(a * b * (θ₀ + θ₂)) * t + θ₂ * b ^ 2 * t ^ 2 =
        (a - b * t) * (θ₀ * a - θ₂ * b * t) := by ring
    have hJS : (a - b * t) ^ 2 - (a - b * t) * (θ₀ * a - θ₂ * b * t) =
        (a - b * t) * ((1 - θ₀) * a - (1 - θ₂) * b * t) := by ring
    simp only
    rw [hJ, hS]
    refine ⟨singular_side ha.le hb.le ht hθ₀ hθ₂ hη, ?_⟩
    rw [hJS]
    exact (singular_side ha.le hb.le ht (by linarith) (by linarith)
      (by rw [show (1 - θ₀ - (1 - θ₂)) ^ 2 = (θ₀ - θ₂) ^ 2 by ring]; exact hη)).imp
      (fun h => by linarith) id

end RealRooted.OperatorMatrix
