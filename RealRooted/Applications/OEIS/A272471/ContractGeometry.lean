module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Algebraic nodes for A272471

The branch equation and factorization come from the unpublished manuscript
«A272471 — a short proof for every row» (refereed version, December 2026).
The elementary node-ordering lemmas are adapted from the previously checked
`ProofsOeis/A272471.lean` at commit `9686881e014b`. No estimates of recurrence
amplitudes or finite-row checks are used.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A272471

/-- The quadratic equation for the factor coefficient. -/
def coefficientPolynomial (w p : ℝ) : ℝ :=
  w * p ^ 2 + (w ^ 2 - 2 * w - 1) * p - (3 * w ^ 2 - 2 * w + 1)

private theorem coefficientPolynomial_three (w : ℝ) : coefficientPolynomial w 3 = 5 * w - 4 := by
  unfold coefficientPolynomial; ring

private theorem lt_three_of_coefficientPolynomial_eq_zero {w p : ℝ}
    (hw : 1 < w) (hroot : coefficientPolynomial w p = 0) :
    p < 3 := by
  by_contra h
  rw [not_lt] at h
  have hexp : coefficientPolynomial w p
      = (5 * w - 4) + (p - 3) * (w ^ 2 + 4 * w - 1) + w * (p - 3) ^ 2 := by
    unfold coefficientPolynomial; ring
  have ht : 0 ≤ p - 3 := by linarith
  have h1 : (0 : ℝ) < 5 * w - 4 := by linarith
  have h2 : (0 : ℝ) < w ^ 2 + 4 * w - 1 := by nlinarith
  have h3 : (0 : ℝ) ≤ w * (p - 3) ^ 2 := by positivity
  have : 0 < coefficientPolynomial w p := by
    rw [hexp]; nlinarith [mul_nonneg ht h2.le]
  linarith [hroot]

private theorem coefficientPolynomial_neg {w a : ℝ} (hw : 1 < w) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    coefficientPolynomial w a < 0 := by
  unfold coefficientPolynomial
  nlinarith [mul_nonneg ha0 (by linarith : (0:ℝ) ≤ 2 - a), sq_nonneg (w - 1),
    hw, sq_nonneg w, mul_nonneg ha0 (le_of_lt (by linarith : (0:ℝ) < w))]

private def boundaryPolynomial (u : ℝ) : ℝ := 2 * u ^ 5 + u ^ 4 - 4 * u ^ 3 + 2 * u ^ 2 - 2 * u - 1

private theorem coefficientPolynomial_two_mul (u : ℝ) :
    coefficientPolynomial (u ^ 2) (2 * u) = boundaryPolynomial u := by
  unfold coefficientPolynomial boundaryPolynomial; ring

private theorem boundaryPolynomial_neg {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 49 / 40) :
    boundaryPolynomial u < 0 := by
  unfold boundaryPolynomial
  nlinarith [h1, h2, sq_nonneg (u - 1), sq_nonneg (u - 49/40),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ u) h2 3,
    pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ u) h2 4,
    pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ u) h2 5]

private theorem sqrt_gt_of_boundaryPolynomial_pos {w : ℝ} (hw : 1 < w)
    (hpos : 0 < boundaryPolynomial (Real.sqrt w)) : 49 / 40 < Real.sqrt w := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : (1 : ℝ) ≤ Real.sqrt w := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hw.le
  exact absurd hpos (not_lt.mpr (boundaryPolynomial_neg h1 hcon).le)

private theorem three_halves_lt_of_boundaryPolynomial_pos {w : ℝ} (hw : 1 < w)
    (hpos : 0 < boundaryPolynomial (Real.sqrt w)) : 3 / 2 < w := by
  have h := sqrt_gt_of_boundaryPolynomial_pos hw hpos
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt (by linarith)
  nlinarith [h, hs, Real.sqrt_nonneg w]

/-- The branch equation in the cosine and radius. -/
def branchPolynomial (c u : ℝ) : ℝ :=
  2 * c * u ^ 5 + (4 * c ^ 2 - 3) * u ^ 4 - 4 * c * u ^ 3 + 2 * u ^ 2 - 2 * c * u - 1

private theorem branchPolynomial_eq (c u : ℝ) :
    branchPolynomial c u = coefficientPolynomial (u ^ 2) (2 * c * u) := by
  unfold branchPolynomial coefficientPolynomial; ring

private theorem branchPolynomial_one (c : ℝ) : branchPolynomial c 1 = 4 * c ^ 2 - 4 * c - 2 := by
  unfold branchPolynomial; ring

private theorem branchPolynomial_one_neg {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    branchPolynomial c 1 < 0 := by
  rw [branchPolynomial_one]
  nlinarith [sq_nonneg (2 * c - 1)]

private theorem branchPolynomial_six_div (c : ℝ) (hc : c ≠ 0) :
    branchPolynomial c (6 / c) = 9 * (6 / c) ^ 4 + 122 * (6 / c) ^ 2 - 13 := by
  unfold branchPolynomial
  field_simp
  ring

private theorem branchPolynomial_six_div_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < branchPolynomial c (6 / c) := by
  rw [branchPolynomial_six_div c (ne_of_gt hc0)]
  have h6 : (6 : ℝ) ≤ 6 / c := by
    rw [le_div_iff₀ hc0]; nlinarith
  nlinarith [h6, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) h6 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) h6 4]

private theorem exists_branchPolynomial_root {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ u, 1 < u ∧ branchPolynomial c u = 0 := by
  have h6 : (1 : ℝ) < 6 / c := by
    rw [lt_div_iff₀ hc0]; nlinarith
  have hcont : ContinuousOn (fun t => branchPolynomial c t) (Set.Icc 1 (6 / c)) := by
    unfold branchPolynomial; fun_prop
  have hneg : branchPolynomial c 1 < 0 := branchPolynomial_one_neg hc0.le hc1
  have hpos : 0 < branchPolynomial c (6 / c) := branchPolynomial_six_div_pos hc0 hc1
  obtain ⟨u, hmem, hu0⟩ :=
    intermediate_value_Icc h6.le hcont (Set.mem_Icc.mpr ⟨hneg.le, hpos.le⟩)
  refine ⟨u, ?_, hu0⟩
  rcases lt_or_eq_of_le hmem.1 with h | h
  · exact h
  · exact absurd (h ▸ hu0) (ne_of_lt hneg)

private theorem mul_sub_one_sq {w p : ℝ} (hroot : coefficientPolynomial w p = 0) :
    w * (p - 1) ^ 2 = 3 * w ^ 2 - w + 1 - p * (w ^ 2 - 1) := by
  unfold coefficientPolynomial at hroot
  linear_combination hroot

private theorem coordinate_numerator_neg {w p : ℝ} (hw : 3 / 2 < w) (hp2 : 2 < p)
    (hroot : coefficientPolynomial w p = 0) : p * (w ^ 2 - 1) > 2 * w ^ 2 - w := by
  by_contra hcon
  rw [gt_iff_lt, not_lt] at hcon
  have hd : 0 < w ^ 2 - 1 := by nlinarith
  have h1 : 0 < w ^ 3 + w - 1 := by nlinarith
  have h2 : 0 < w ^ 3 - w ^ 2 - 1 := by
    nlinarith [mul_pos (by linarith : 0 < w - 1) (by linarith : 0 < w ^ 2)]
  have hq : 2 * (w ^ 2 - 1) < p * (w ^ 2 - 1) := by nlinarith
  have hF : w * (p * (w ^ 2 - 1)) ^ 2 + (w ^ 2 - 2 * w - 1) * (w ^ 2 - 1) * (p * (w ^ 2 - 1))
      - (3 * w ^ 2 - 2 * w + 1) * (w ^ 2 - 1) ^ 2 = 0 := by
    unfold coefficientPolynomial at hroot
    linear_combination (w ^ 2 - 1) ^ 2 * hroot
  have hbr : 0 < w * ((2 * w ^ 2 - w) + p * (w ^ 2 - 1))
      + (w ^ 2 - 2 * w - 1) * (w ^ 2 - 1) := by
    nlinarith [mul_pos (by linarith : 0 < w) hd]
  have hid : w * (2 * w ^ 2 - w) ^ 2 + (w ^ 2 - 2 * w - 1) * (w ^ 2 - 1) * (2 * w ^ 2 - w)
      - (3 * w ^ 2 - 2 * w + 1) * (w ^ 2 - 1) ^ 2 = -((w ^ 3 + w - 1) * (w ^ 3 - w ^ 2 - 1)) := by
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hcon) hbr.le, mul_pos h1 h2]

/-- The cubic equation for the reciprocal pair product. -/
def resolventPolynomial (x z : ℝ) : ℝ :=
  z ^ 3 + (x - 1) * z ^ 2 + 2 * (x - 1) * z - (x ^ 2 + 6 * x + 1)

private theorem resolventPolynomial_eq_zero {w p : ℝ} (hw0 : w ≠ 0)
    (hroot : coefficientPolynomial w p = 0) :
    resolventPolynomial ((p - 1) ^ 2 - (w + 1 / w)) (w + 1 / w) = 0 := by
  have hid : w ^ 2 * resolventPolynomial ((p - 1) ^ 2 - (w + 1 / w)) (w + 1 / w)
      = (-(p ^ 2 * w) + p * w ^ 2 + 2 * p * w - p + w ^ 2 - 2 * w + 3)
        * coefficientPolynomial w p := by
    unfold resolventPolynomial coefficientPolynomial
    field_simp
    ring
  rw [hroot, mul_zero] at hid
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  exact (mul_eq_zero.mp hid).resolve_left hw2

/-- Every positive interior cosine supplies a negative node, with its factor data. -/
theorem exists_node_data {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ w p x : ℝ, 3 / 2 < w ∧ 2 < p ∧ p < 3 ∧ x < 0 ∧
      coefficientPolynomial w p = 0 ∧ x = (p - 1) ^ 2 - (w + 1 / w) ∧
      resolventPolynomial x (w + 1 / w) = 0 ∧ p = 2 * c * Real.sqrt w ∧
      branchPolynomial c (Real.sqrt w) = 0 ∧ 49 / 40 < Real.sqrt w := by
  obtain ⟨u, hu1, hurel⟩ := exists_branchPolynomial_root hc0 hc1.le
  have hu0 : (0 : ℝ) < u := by linarith
  have hw0 : (0 : ℝ) < u ^ 2 := by positivity
  have hdom : coefficientPolynomial (u ^ 2) (2 * c * u) = 0 := by
    rw [← branchPolynomial_eq]; exact hurel
  have hppos : (0 : ℝ) < 2 * c * u := by positivity
  have hw1 : (1 : ℝ) < u ^ 2 := by nlinarith
  have hp2 : 2 < 2 * c * u := by
    by_contra hcon
    rw [not_lt] at hcon
    exact absurd hdom (ne_of_lt (coefficientPolynomial_neg hw1 hppos.le hcon))
  have hp3 : 2 * c * u < 3 := lt_three_of_coefficientPolynomial_eq_zero hw1 hdom
  have hsqrt : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu0.le
  have hbq : 0 < boundaryPolynomial u := by
    have hfac : coefficientPolynomial (u ^ 2) (2 * u) - coefficientPolynomial (u ^ 2) (2 * c * u)
        = (2 * u - 2 * c * u)
          * (u ^ 2 * (2 * u + 2 * c * u) + u ^ 4 - 2 * u ^ 2 - 1) := by
      unfold coefficientPolynomial; ring
    have hd : 0 < 2 * u - 2 * c * u := by nlinarith
    have hb : 0 < u ^ 2 * (2 * u + 2 * c * u) + u ^ 4 - 2 * u ^ 2 - 1 := by
      nlinarith [hu1, hc0, hu0]
    have hmono : coefficientPolynomial (u ^ 2) (2 * c * u) <
        coefficientPolynomial (u ^ 2) (2 * u) := by
      nlinarith [hfac, hd, hb]
    rw [← coefficientPolynomial_two_mul u]
    linarith [hdom, hmono]
  have hw32 : 3 / 2 < u ^ 2 :=
    three_halves_lt_of_boundaryPolynomial_pos hw1 (by rw [hsqrt]; exact hbq)
  refine ⟨u ^ 2, 2 * c * u, (2 * c * u - 1) ^ 2 - (u ^ 2 + 1 / u ^ 2),
    hw32, hp2, hp3, ?_, hdom, rfl, resolventPolynomial_eq_zero (ne_of_gt hw0) hdom,
    by rw [hsqrt], by rw [hsqrt]; exact hurel,
    sqrt_gt_of_boundaryPolynomial_pos hw1 (by rw [hsqrt]; exact hbq)⟩
  have hneg := coordinate_numerator_neg hw32 hp2 hdom
  have hid := mul_sub_one_sq hdom
  have hkey : u ^ 2 * (2 * c * u - 1) ^ 2 - ((u ^ 2) ^ 2 + 1) < 0 := by
    nlinarith [hid, hneg]
  have hsplit : (2 * c * u - 1) ^ 2 - (u ^ 2 + 1 / u ^ 2)
      = (u ^ 2 * (2 * c * u - 1) ^ 2 - ((u ^ 2) ^ 2 + 1)) / u ^ 2 := by
    field_simp
  rw [hsplit]
  exact div_neg_of_neg_of_pos hkey hw0

/-- The reciprocal pair product increases strictly with the radius above one. -/
theorem sq_add_inv_sq_lt {u₁ u₂ : ℝ} (h1 : 1 < u₁) (h12 : u₁ < u₂) :
    u₁ ^ 2 + 1 / u₁ ^ 2 < u₂ ^ 2 + 1 / u₂ ^ 2 := by
  have h1' : (0 : ℝ) < u₁ := by linarith
  have h2' : (0 : ℝ) < u₂ := by linarith
  have hs1 : (1 : ℝ) < u₁ ^ 2 := by nlinarith
  have hs2 : u₁ ^ 2 < u₂ ^ 2 := by nlinarith
  have hp1 : (0 : ℝ) < u₁ ^ 2 := by positivity
  have hp2 : (0 : ℝ) < u₂ ^ 2 := by positivity
  have hfac : u₂ ^ 2 + 1 / u₂ ^ 2 - (u₁ ^ 2 + 1 / u₁ ^ 2)
      = (u₂ ^ 2 - u₁ ^ 2) * (1 - 1 / (u₁ ^ 2 * u₂ ^ 2)) := by
    field_simp; ring
  have hprod : (1 : ℝ) < u₁ ^ 2 * u₂ ^ 2 := by nlinarith
  have hsecond : (0 : ℝ) < 1 - 1 / (u₁ ^ 2 * u₂ ^ 2) := by
    have : 1 / (u₁ ^ 2 * u₂ ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  nlinarith [hfac, hs2, hsecond]

private theorem branchPolynomial_nonneg_of_root {c u v : ℝ} (hc : 0 < c) (hv : 1 ≤ c * v)
    (hvu : v ≤ u) (hrel : branchPolynomial c v = 0) : 0 ≤ branchPolynomial c u := by
  have hv0 : 0 < v := by nlinarith
  have hu0 : 0 < u := by linarith
  have hcu : 1 ≤ c * u := by nlinarith
  have hQ : 0 < 2 * c * u ^ 4 * v ^ 4 + 4 * c * u ^ 3 * v ^ 3 + 2 * c * u ^ 3 * v
      + 2 * c * u ^ 2 * v ^ 2 + 2 * c * u * v ^ 3 - 2 * u ^ 3 * v ^ 2 + u ^ 3
      - 2 * u ^ 2 * v ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 := by
    have h1 : u ^ 3 * v ^ 2 ≤ c * u ^ 3 * v ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℝ) ≤ u ^ 3 * v ^ 2)]
    have h2 : u ^ 2 * v ^ 3 ≤ u ^ 3 * v ^ 2 := by
      nlinarith [mul_pos (pow_pos hu0 2) (pow_pos hv0 2)]
    have hp : 0 < 2 * c * u ^ 4 * v ^ 4 + 2 * c * u ^ 3 * v + 2 * c * u ^ 2 * v ^ 2
        + 2 * c * u * v ^ 3 + u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 := by positivity
    nlinarith [h1, h2, hp]
  have hid : v ^ 4 * branchPolynomial c u - u ^ 4 * branchPolynomial c v
      = (u - v) * (2 * c * u ^ 4 * v ^ 4 + 4 * c * u ^ 3 * v ^ 3 + 2 * c * u ^ 3 * v
        + 2 * c * u ^ 2 * v ^ 2 + 2 * c * u * v ^ 3 - 2 * u ^ 3 * v ^ 2 + u ^ 3
        - 2 * u ^ 2 * v ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by
    unfold branchPolynomial; ring
  rw [hrel] at hid
  have : 0 ≤ v ^ 4 * branchPolynomial c u := by nlinarith [mul_nonneg (sub_nonneg.mpr hvu) hQ.le]
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- Smaller cosines have larger radii on the positive branch. -/
theorem lt_of_branchPolynomial_eq_zero {c₁ c₂ u₁ u₂ : ℝ} (hc₂0 : 0 < c₂) (hk₂ : 1 ≤ c₂ * u₂)
    (h₁ : branchPolynomial c₁ u₁ = 0) (h₂ : branchPolynomial c₂ u₂ = 0) (hc : c₂ < c₁) :
    u₁ < u₂ := by
  by_contra hcon
  have hge := branchPolynomial_nonneg_of_root hc₂0 (by linarith) (le_of_not_gt hcon) h₂
  have hc₁0 : 0 < c₁ := hc₂0.trans hc
  have key : c₁ * branchPolynomial c₂ u₁
      = (c₁ - c₂) * (-3 * u₁ ^ 4 + 2 * u₁ ^ 2 - 1 - 4 * u₁ ^ 4 * c₁ * c₂) := by
    unfold branchPolynomial at h₁ ⊢
    linear_combination c₂ * h₁
  have hneg : -3 * u₁ ^ 4 + 2 * u₁ ^ 2 - 1 - 4 * u₁ ^ 4 * c₁ * c₂ < 0 := by
    have : 0 ≤ 4 * u₁ ^ 4 * c₁ * c₂ := by positivity
    nlinarith [sq_nonneg (u₁ ^ 2 - 1 / 3)]
  have := mul_neg_of_pos_of_neg (sub_pos.mpr hc) hneg
  nlinarith [mul_nonneg hc₁0.le hge]

private theorem resolventPolynomial_pos_of_gt {x z t : ℝ} (hx : x < 0)
    (ht : 2 < t) (hroot : resolventPolynomial x t = 0) (hzt : t < z) :
    0 < resolventPolynomial x z := by
  let a := t - 2
  let b := z - 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : a < b := by dsimp [a, b]; linarith
  have hb0 : 0 < b := ha.trans hb
  have hsq : 0 < (x - 1) ^ 2 := by nlinarith
  by_cases hx1 : x ≤ -1
  · have hid : a ^ 2 * resolventPolynomial x z - b ^ 2 * resolventPolynomial x t =
        (b - a) * (a ^ 2 * b ^ 2 - 6 * (x + 1) * a * b +
          (x - 1) ^ 2 * (a + b)) := by
      dsimp [a, b, resolventPolynomial]
      ring
    have hbr : 0 < a ^ 2 * b ^ 2 - 6 * (x + 1) * a * b +
        (x - 1) ^ 2 * (a + b) := by
      have hn : 0 ≤ -(6 * (x + 1)) := by linarith
      have : 0 ≤ -(6 * (x + 1)) * a * b := by positivity
      nlinarith [mul_pos hsq (show 0 < a + b by linarith)]
    rw [hroot, mul_zero, sub_zero] at hid
    have hpos := mul_pos (sub_pos.mpr hb) hbr
    nlinarith [sq_nonneg a]
  · have hid : resolventPolynomial x z - resolventPolynomial x t =
        (b - a) * (a ^ 2 + a * b + b ^ 2 + (x + 5) * (a + b) + 6 * (x + 1)) := by
      dsimp [a, b, resolventPolynomial]
      ring
    have hbr : 0 < a ^ 2 + a * b + b ^ 2 + (x + 5) * (a + b) + 6 * (x + 1) := by
      have hx1' : -1 < x := lt_of_not_ge hx1
      have hx5 : 0 < x + 5 := by linarith
      have hx6 : 0 < 6 * (x + 1) := by linarith
      positivity
    nlinarith [mul_pos (sub_pos.mpr hb) hbr]

/-- Increasing reciprocal pair products give strictly decreasing negative node coordinates. -/
theorem coordinate_lt_of_resolventPolynomial_eq_zero {x₁ x₂ z₁ z₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : x₂ < 0) (hz₁ : 2 < z₁) (hz : z₁ < z₂)
    (e₁ : resolventPolynomial x₁ z₁ = 0) (e₂ : resolventPolynomial x₂ z₂ = 0) :
    x₂ < x₁ := by
  have hpos := resolventPolynomial_pos_of_gt hx₁ hz₁ e₁ hz
  have hid : resolventPolynomial x₁ z₂ - resolventPolynomial x₂ z₂ =
      (x₁ - x₂) * (z₂ ^ 2 + 2 * z₂ - x₁ - x₂ - 6) := by
    dsimp [resolventPolynomial]
    ring
  have hbr : 0 < z₂ ^ 2 + 2 * z₂ - x₁ - x₂ - 6 := by nlinarith
  have hmul : 0 < (x₁ - x₂) * (z₂ ^ 2 + 2 * z₂ - x₁ - x₂ - 6) := by
    rw [← hid, e₂, sub_zero]
    exact hpos
  have : 0 < x₁ - x₂ := (mul_pos_iff.mp hmul).resolve_right (by
    rintro ⟨_, h⟩
    exact (not_lt.mpr hbr.le) h) |>.1
  linarith

/-- The factor parameters of every interior branch node satisfy the strict
contraction and numerator bounds of the general coefficient theorem. -/
theorem contraction_parameters {r p : ℝ} (hr : 1 < r) (hp2 : 2 < p)
    (hp3 : p < 3) (hpr : p < 2 * r) :
    0 ≤ (p - 2) / r ∧ 0 ≤ 1 / r ^ 4 ∧
      (p - 2) / r + 1 / r ^ 4 < 1 ∧
      1 / r ^ 4 ≤ 1 / r ∧ 1 / r ≤ 1 ∧ 0 < 1 / r := by
  have hr0 : 0 < r := by linarith
  have hr4 : 0 < r ^ 4 := by positivity
  refine ⟨by positivity, by positivity, ?_, ?_,
    by simpa using one_div_le_one_div_of_le zero_lt_one hr.le, by positivity⟩
  · by_cases hr3 : r ≤ 3 / 2
    · let s := r - 1
      have hs0 : 0 < s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 / 2 := by dsimp [s]; linarith
      have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
      have hs3 : s ^ 3 ≤ 1 / 8 := by
        nlinarith [mul_le_mul_of_nonneg_right hs2 hs0.le]
      have hpoly : r ^ 4 - 2 * r ^ 3 + 1 < 0 := by
        have hid : r ^ 4 - 2 * r ^ 3 + 1 = s * (s ^ 3 + 2 * s ^ 2 - 2) := by
          dsimp [s]
          ring
        rw [hid]
        exact mul_neg_of_pos_of_neg hs0 (by linarith)
      have heq : (p - 2) / r + 1 / r ^ 4 = ((p - 2) * r ^ 3 + 1) / r ^ 4 := by
        field_simp
      rw [heq, div_lt_one hr4]
      nlinarith [mul_lt_mul_of_pos_right hpr (pow_pos hr0 3)]
    · have hbig : 3 / 2 ≤ r := le_of_lt (lt_of_not_ge hr3)
      have ha : (p - 2) / r < 2 / 3 := by
        rw [div_lt_iff₀ hr0]
        linarith
      have hb : 1 / r ^ 4 ≤ 16 / 81 := by
        rw [div_le_iff₀ hr4]
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hbig 4
        norm_num at this
        linarith
      linarith
  · apply one_div_le_one_div_of_le hr0
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hr.le 3,
      mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg r)]

end RealRooted.Applications.OEIS.A272471
