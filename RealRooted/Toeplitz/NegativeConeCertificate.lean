module

public import RealRooted.Toeplitz.NegativeConeCorner
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# The separation certificate for the seven-diagonal negative cone

Let `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³`, `U = δ + 6A + 3B`, `V = δ + 3A + 6B`, `L = 8(A + B) + 2δ`
and `f(z) = z³ (b(z) - x)` (RealRooted issue #2157, comment "Paper theorem completed: the
entire negative cone"). For a nonreal root `w = ρ (cos θ + i sin θ)` of `f`, written with
`c = cos θ` and `s = sin θ`, this file proves:

* `cos_pos_of_negativeCone_root`: for `x > 0`, `cos θ > 0`;
* `radial_lt_of_negativeCone_root`: for `x < L` and `cos θ ≥ 0`, the radial bound
  `3 (ρ² - 1)² < 4 sin² θ`, i.e. `F > 0`;
* `eval_pos_of_negativeCone_root`: for `x < L`, `ρ ≥ 1` and `0 < θ < π / 2`, the explicit
  certificate `f(ρ / k) > 0` and `f(ρ k) > 0`, `k = cos θ + sin θ`.

The radial bound replaces the issue's continuity argument along the central root branch by an
exact polynomial identity. The certificate follows the issue: the substitution
`t = tan (θ / 2)`, `a = (ρ² - 1)(1 + t²) / t`, the Bernstein polynomial `P` and the formula for
`N₊ - N₋`. Since `f > 0` exactly between the positive roots `r₊ < s₊` of `f`, the certificate gives
the separation inequalities `ρ / r₊ > cos θ + sin θ` and `s₊ / ρ > cos θ + sin θ`; see
`RealRooted.Toeplitz.NegativeConeSeparation`.
-/

public section

noncomputable section

namespace RealRooted.Toeplitz

open Polynomial Complex

/-- `ρ³ Re b(ρ e^{iθ})` in terms of `c = cos θ` and `q = ρ²`. -/
private def ncX3 (A B δ c q : ℝ) : ℝ :=
  -A * (4 * c ^ 3 - 3 * c) + (δ + 6 * A + 3 * B) * q * c + (δ + 3 * A + 6 * B) * q ^ 2 * c -
    B * q ^ 3 * (4 * c ^ 3 - 3 * c)

/-- The imaginary part equation `E = 0` of the issue, divided by `ρ³ sin θ`, in terms of
`c = cos θ` and `q = ρ²`. -/
private def ncE (A B δ c q : ℝ) : ℝ :=
  A * (4 * c ^ 2 - 1) - (δ + 6 * A + 3 * B) * q + (δ + 3 * A + 6 * B) * q ^ 2 -
    B * q ^ 3 * (4 * c ^ 2 - 1)

/-- The real and imaginary parts of the root equation `f(ρ (c + i s)) = 0`, `c² + s² = 1`. -/
private theorem negativeCone_root_eqs {A B δ x ρ c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hw : aeval ((ρ : ℂ) * (c + s * I)) (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) :
    x * ρ ^ 3 = ncX3 A B δ c (ρ ^ 2) ∧ s * ncE A B δ c (ρ ^ 2) = 0 := by
  set e : ℂ := c + s * I with he_def
  have he : e * (c - s * I) = 1 := by
    have h : ((c ^ 2 + s ^ 2 : ℝ) : ℂ) = 1 := by rw [hcs, ofReal_one]
    push_cast at h
    linear_combination (-(s : ℂ) ^ 2) * I_sq + h
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hinv : e⁻¹ = c - s * I := (eq_inv_of_mul_eq_one_right he).symm
  have key : e⁻¹ ^ 3 * aeval ((ρ : ℂ) * e) (negativeConeSexticReal A B δ - C x * X ^ 3) =
      ((-A : ℝ) : ℂ) * e⁻¹ ^ 3 + (((δ + 6 * A + 3 * B) * ρ ^ 2 : ℝ) : ℂ) * e⁻¹ +
        (((δ + 3 * A + 6 * B) * ρ ^ 4 : ℝ) : ℂ) * e + ((-B * ρ ^ 6 : ℝ) : ℂ) * e ^ 3 +
        ((-x * ρ ^ 3 : ℝ) : ℂ) := by
    simp only [negativeConeSexticReal, map_sub, map_add, map_mul, aeval_C, aeval_X, map_pow,
      Complex.coe_algebraMap]
    push_cast
    field_simp
    ring
  rw [hw, mul_zero, hinv] at key
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [he_def, pow_succ, pow_zero, one_mul, mul_re, mul_im, add_re, add_im, sub_re, sub_im,
    ofReal_re, ofReal_im, I_re, I_im, zero_re, zero_im] at hre him
  simp only [ncX3, ncE]
  constructor
  · linear_combination hre + 3 * c * (A + B * ρ ^ 6) * hcs
  · linear_combination -him + (A - B * ρ ^ 6) * s * hcs

/-- **The central root lies in the right half-plane.** If `ρ (c + i s)` with `ρ > 0`,
`c² + s² = 1` and `s ≠ 0` is a root of `z³ (b(z) - x)` with `x > 0`, then `c = cos θ > 0`.
This is the condition `0 < θ < π / 2` of the root geometry in RealRooted issue #2157. -/
theorem cos_pos_of_negativeCone_root {A B δ x ρ c s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hx : 0 < x) (hρ : 0 < ρ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hw : aeval ((ρ : ℂ) * (c + s * I)) (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) :
    0 < c := by
  obtain ⟨hre, him⟩ := negativeCone_root_eqs hcs hw
  have hE : ncE A B δ c (ρ ^ 2) = 0 := (mul_eq_zero.mp him).resolve_left hs
  simp only [ncX3, ncE] at hre hE
  set q := ρ ^ 2
  have hq0 : 0 < q := by positivity
  have hxr : 0 < x * ρ ^ 3 := by positivity
  set U := δ + 6 * A + 3 * B
  set V := δ + 3 * A + 6 * B
  have hX : x * ρ ^ 3 = c * ((3 - 4 * c ^ 2) * (A + B * q ^ 3) + U * q + V * q ^ 2) := by
    rw [hre]
    ring
  by_contra hc
  push Not at hc
  have hBr : (3 - 4 * c ^ 2) * (A + B * q ^ 3) + U * q + V * q ^ 2 < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc h]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hAB : 0 < A + B * q ^ 3 := by positivity
  have hUq : 0 < U * q := by positivity
  have hVq : 0 < V * q ^ 2 := by positivity
  have h3 : 3 < 4 * c ^ 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 4 * c ^ 2) hAB.le]
  have hle : U * q + V * q ^ 2 < A + B * q ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 4 * c ^ 2) hAB.le]
  rcases le_total q 1 with hq1 | hq1
  · have hlow : 2 * (A - B * q ^ 3) ≤ U * q := by
      rcases le_total (A - B * q ^ 3) 0 with h | h
      · linarith
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c ^ 2 - 3) h]
    have hq3 : q ^ 3 ≤ q ^ 2 := by nlinarith [mul_pos hq0 hq0]
    nlinarith [mul_le_mul_of_nonneg_left hq3 hB.le]
  · have hlow : 2 * (B * q ^ 3 - A) ≤ V * q ^ 2 := by
      rcases le_total (B * q ^ 3 - A) 0 with h | h
      · linarith
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c ^ 2 - 3) h]
    nlinarith [mul_le_mul_of_nonneg_left hq1 hA.le]

/-- **Radial bound** (RealRooted issue #2157, "radial zero barrier"). If `ρ (c + i s)`, with
`ρ > 0`, `c ≥ 0`, `c² + s² = 1` and `s ≠ 0`, is a root of `z³ (b(z) - x)` with `x < L`, then
`F = 4 sin² θ - 3 (ρ² - 1)² > 0`. The issue obtains this from a continuity argument along the
central root branch; here it follows from the exact identity
`(L - x) ρ³ F = 2 ρ² (ρ² - 2 c ρ + 1)² K₋` modulo the imaginary part equation, with an
explicitly positive `K₋`. -/
theorem radial_lt_of_negativeCone_root {A B δ x ρ c s : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hρ : 0 < ρ) (hc : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hxL : x < 8 * (A + B) + 2 * δ)
    (hw : aeval ((ρ : ℂ) * (c + s * I)) (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) :
    3 * (ρ ^ 2 - 1) ^ 2 < 4 * s ^ 2 := by
  obtain ⟨hre, him⟩ := negativeCone_root_eqs hcs hw
  have hE : ncE A B δ c (ρ ^ 2) = 0 := (mul_eq_zero.mp him).resolve_left hs
  have hs2 : 0 < s ^ 2 := by positivity
  have hid : (8 * (A + B) + 2 * δ - x) * ρ ^ 3 * (4 * s ^ 2 - 3 * (ρ ^ 2 - 1) ^ 2) =
      2 * ρ ^ 2 * ((ρ - c) ^ 2 + s ^ 2) ^ 2 * (B * (4 * ρ * (1 + ρ ^ 2) * s ^ 2 +
        c * (3 * (ρ ^ 2 - 1) ^ 2 + 4 * s ^ 2 * ρ ^ 2)) + δ * (c + ρ)) := by
    have hs' : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [hs']
    simp only [ncX3, ncE] at hre hE
    linear_combination (-(4 * (1 - c ^ 2) - 3 * (ρ ^ 2 - 1) ^ 2)) * hre +
      (-4 * c ^ 3 + 3 * c * ρ ^ 4 + 6 * c * ρ ^ 2 + 3 * c - 8 * ρ ^ 3) * hE
  have hpos : 0 < 2 * ρ ^ 2 * ((ρ - c) ^ 2 + s ^ 2) ^ 2 * (B * (4 * ρ * (1 + ρ ^ 2) * s ^ 2 +
      c * (3 * (ρ ^ 2 - 1) ^ 2 + 4 * s ^ 2 * ρ ^ 2)) + δ * (c + ρ)) := by positivity
  rw [← hid] at hpos
  have hL : 0 < (8 * (A + B) + 2 * δ - x) * ρ ^ 3 := mul_pos (by linarith) (by positivity)
  linarith [(pos_iff_pos_of_mul_pos hpos).mp hL]

/-- `N₋ k³ = k⁶ f(ρ / k)` in terms of `c = cos θ`, `k = cos θ + sin θ`, `q = ρ²`, after the
real part equation `x ρ³ = X₃`. -/
private def ncNm (A B δ c k q : ℝ) : ℝ :=
  -A * k ^ 6 + (δ + 6 * A + 3 * B) * q * k ^ 4 - ncX3 A B δ c q * k ^ 3 +
    (δ + 3 * A + 6 * B) * q ^ 2 * k ^ 2 - B * q ^ 3

/-- `N₊ k³ = f(ρ k)`, in the same variables. -/
private def ncNp (A B δ c k q : ℝ) : ℝ :=
  -A + (δ + 6 * A + 3 * B) * q * k ^ 2 - ncX3 A B δ c q * k ^ 3 +
    (δ + 3 * A + 6 * B) * q ^ 2 * k ^ 4 - B * q ^ 3 * k ^ 6

/-- The degree-eight Bernstein polynomial `P(a, t)` of the issue's certificate. -/
private def ncP (a t : ℝ) : ℝ :=
  3 * a ^ 2 * (3 * a ^ 2 - 16 * a + 48) * (1 - t) ^ 8 +
  8 * (3 * (7 * a ^ 4 - 28 * a ^ 3 + 120 * a ^ 2 + 128) / 2) * t * (1 - t) ^ 7 +
  28 * ((87 * a ^ 4 - 180 * a ^ 3 + 1560 * a ^ 2 + 768 * a + 3200) / 7) * t ^ 2 * (1 - t) ^ 6 +
  56 * ((105 * a ^ 4 + 24 * a ^ 3 + 2136 * a ^ 2 + 2816 * a + 5760) / 7) * t ^ 3 * (1 - t) ^ 5 +
  70 * (8 * (81 * a ^ 4 + 210 * a ^ 3 + 2144 * a ^ 2 + 4160 * a + 6016) / 35) * t ^ 4 *
    (1 - t) ^ 4 +
  56 * (2 * (81 * a ^ 4 + 396 * a ^ 3 + 2936 * a ^ 2 + 6656 * a + 7808) / 7) * t ^ 5 *
    (1 - t) ^ 3 +
  28 * (4 * (51 * a ^ 4 + 348 * a ^ 3 + 2424 * a ^ 2 + 6016 * a + 6272) / 7) * t ^ 6 *
    (1 - t) ^ 2 +
  8 * (4 * (9 * a ^ 4 + 72 * a ^ 3 + 520 * a ^ 2 + 1408 * a + 1408)) * t ^ 7 * (1 - t) +
  16 * (3 * a ^ 4 + 24 * a ^ 3 + 176 * a ^ 2 + 512 * a + 512) * t ^ 8

/-- The quadratic factor `Q` of the issue's certificate. -/
private def ncQ (a t : ℝ) : ℝ :=
  3 * a ^ 2 * (1 + t ^ 2) + 8 * a * (t ^ 2 + 3 * t - 1) + 16 * (1 + t ^ 2)

/-- Positivity of the Bernstein polynomial `P` for `a ≥ 0` and `0 < t < 1`. -/
private theorem ncP_pos {a t : ℝ} (ha : 0 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) : 0 < ncP a t := by
  have hu : 0 < 1 - t := by linarith
  have b0 : 0 ≤ 3 * a ^ 2 * (3 * a ^ 2 - 16 * a + 48) * (1 - t) ^ 8 :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith [sq_nonneg (3 * a - 8)])) (by positivity)
  have b1 : 0 < 8 * (3 * (7 * a ^ 4 - 28 * a ^ 3 + 120 * a ^ 2 + 128) / 2) * t * (1 - t) ^ 7 := by
    have : 0 < 7 * a ^ 4 - 28 * a ^ 3 + 120 * a ^ 2 + 128 := by
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (a - 2)), sq_nonneg a]
    positivity
  have b2 : 0 ≤ 28 * ((87 * a ^ 4 - 180 * a ^ 3 + 1560 * a ^ 2 + 768 * a + 3200) / 7) * t ^ 2 *
      (1 - t) ^ 6 := by
    have : 0 ≤ 87 * a ^ 4 - 180 * a ^ 3 + 1560 * a ^ 2 + 768 * a + 3200 := by
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (87 * a - 90)), sq_nonneg a]
    positivity
  unfold ncP
  have hu' : 0 ≤ 1 - t := hu.le
  have b3 : 0 ≤ 56 * ((105 * a ^ 4 + 24 * a ^ 3 + 2136 * a ^ 2 + 2816 * a + 5760) / 7) * t ^ 3 *
      (1 - t) ^ 5 := by positivity
  have b4 : 0 ≤ 70 * (8 * (81 * a ^ 4 + 210 * a ^ 3 + 2144 * a ^ 2 + 4160 * a + 6016) / 35) *
      t ^ 4 * (1 - t) ^ 4 := by positivity
  have b5 : 0 ≤ 56 * (2 * (81 * a ^ 4 + 396 * a ^ 3 + 2936 * a ^ 2 + 6656 * a + 7808) / 7) *
      t ^ 5 * (1 - t) ^ 3 := by positivity
  have b6 : 0 ≤ 28 * (4 * (51 * a ^ 4 + 348 * a ^ 3 + 2424 * a ^ 2 + 6016 * a + 6272) / 7) *
      t ^ 6 * (1 - t) ^ 2 := by positivity
  have b7 : 0 ≤ 8 * (4 * (9 * a ^ 4 + 72 * a ^ 3 + 520 * a ^ 2 + 1408 * a + 1408)) * t ^ 7 *
      (1 - t) := by positivity
  have b8 : 0 ≤ 16 * (3 * a ^ 4 + 24 * a ^ 3 + 176 * a ^ 2 + 512 * a + 512) * t ^ 8 := by
    positivity
  linarith

/-- Positivity of `Q` for `a, t ≥ 0`. -/
private theorem ncQ_pos {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 < ncQ a t := by
  have h : ncQ a t = (1 + t ^ 2) * ((3 * a - 4) ^ 2 + 32) / 3 + 8 * a * t * (2 * t + 3) := by
    unfold ncQ
    ring
  rw [h]
  positivity

/-- The certificate identity for `N₋` (the issue's `N₋ = C (B t² P + δ D³ K² Q)`), with
`c, s, q` written in terms of `t = tan (θ / 2)` and `a`. -/
private theorem cert_minus (t a A B δ : ℝ) :
    (16 - 3 * a ^ 2) * (1 + t ^ 2) ^ 9 * ncNm A B δ ((1 - t ^ 2) / (1 + t ^ 2))
      ((1 - t ^ 2) / (1 + t ^ 2) + 2 * t / (1 + t ^ 2)) ((1 + t ^ 2 + a * t) / (1 + t ^ 2)) =
    8 * t ^ 2 * (1 + t ^ 2 + a * t) * (B * t ^ 2 * ncP a t +
      δ * (1 + t ^ 2) ^ 3 * (1 + 2 * t - t ^ 2) ^ 2 * ncQ a t) -
    2 * t * (1 + 2 * t - t ^ 2) ^ 2 * (3 * a ^ 2 * t ^ 2 + 6 * a ^ 2 * t - 3 * a ^ 2 +
      24 * a * t ^ 2 + 24 * a + 16 * t ^ 2 + 64 * t - 16) * (1 + t ^ 2) ^ 5 *
      ncE A B δ ((1 - t ^ 2) / (1 + t ^ 2)) ((1 + t ^ 2 + a * t) / (1 + t ^ 2)) := by
  have hD : (1 + t ^ 2) ≠ 0 := by positivity
  simp only [ncNm, ncX3, ncE, ncP, ncQ]
  field_simp
  ring

/-- The certificate identity for `N₊ - N₋`. -/
private theorem cert_diff (t a A B δ : ℝ) :
    (16 - 3 * a ^ 2) * (1 + t ^ 2) ^ 9 * (ncNp A B δ ((1 - t ^ 2) / (1 + t ^ 2))
      ((1 - t ^ 2) / (1 + t ^ 2) + 2 * t / (1 + t ^ 2)) ((1 + t ^ 2 + a * t) / (1 + t ^ 2)) -
      ncNm A B δ ((1 - t ^ 2) / (1 + t ^ 2))
      ((1 - t ^ 2) / (1 + t ^ 2) + 2 * t / (1 + t ^ 2)) ((1 + t ^ 2 + a * t) / (1 + t ^ 2))) =
    8 * t ^ 2 * (1 + t ^ 2 + a * t) * (16 * a * (1 - t ^ 2) * (1 + t ^ 4 + 2 * t * (1 - t ^ 2)) *
      (3 * B * t ^ 2 * a ^ 2 * (a * t + 2 * (1 + t ^ 2)) + δ * (1 + t ^ 2) ^ 3)) +
    4 * t * (t - 1) * (t + 1) * (3 * a ^ 2 * t ^ 4 - 12 * a ^ 2 * t ^ 3 + 6 * a ^ 2 * t ^ 2 +
      12 * a ^ 2 * t + 3 * a ^ 2 + 16 * t ^ 4 - 32 * t ^ 2 + 16) * (1 + t ^ 2) ^ 5 *
      ncE A B δ ((1 - t ^ 2) / (1 + t ^ 2)) ((1 + t ^ 2 + a * t) / (1 + t ^ 2)) := by
  have hD : (1 + t ^ 2) ≠ 0 := by positivity
  simp only [ncNm, ncNp, ncX3, ncE]
  field_simp
  ring

/-- **Explicit positive separation certificate** (RealRooted issue #2157). Let `B > 0`,
`δ ≥ 0`, `x < L = 8(A + B) + 2δ`, and let `ρ (cos θ + i sin θ)` with `ρ ≥ 1` and
`0 < θ < π / 2` (here `c = cos θ`, `s = sin θ`) be a root of `f = z³ (b(z) - x)`. With
`k = cos θ + sin θ`, both `f(ρ / k)` and `f(ρ k)` are positive. The proof substitutes
`t = tan (θ / 2)`, `a = (ρ² - 1)(1 + t²) / t`, eliminates `A` with the imaginary part equation and
uses the issue's Bernstein form of `N₋` and its formula for `N₊ - N₋`. -/
theorem eval_pos_of_negativeCone_root {A B δ x ρ c s : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hρ : 1 ≤ ρ) (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hxL : x < 8 * (A + B) + 2 * δ)
    (hw : aeval ((ρ : ℂ) * (c + s * I)) (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) :
    0 < eval (ρ / (c + s)) (negativeConeSexticReal A B δ - C x * X ^ 3) ∧
      0 < eval (ρ * (c + s)) (negativeConeSexticReal A B δ - C x * X ^ 3) := by
  obtain ⟨hre, him⟩ := negativeCone_root_eqs hcs hw
  have hE : ncE A B δ c (ρ ^ 2) = 0 := (mul_eq_zero.mp him).resolve_left hs.ne'
  have hF := radial_lt_of_negativeCone_root hB hδ (by linarith) hc.le hcs hs.ne' hxL hw
  set t := s / (1 + c) with ht_def
  have ht0 : 0 < t := by positivity
  have hD : 0 < 1 + t ^ 2 := by positivity
  have hc1 : 0 < 1 + c := by linarith
  have hc' : c = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [eq_div_iff hD.ne', ht_def]
    field_simp
    linear_combination (1 + c) * hcs
  have hs' : s = 2 * t / (1 + t ^ 2) := by
    rw [eq_div_iff hD.ne', ht_def]
    field_simp
    linear_combination hcs
  have ht1 : t < 1 := by
    have : 0 < (1 - t ^ 2) / (1 + t ^ 2) := hc' ▸ hc
    have h2 : 0 < 1 - t ^ 2 := by
      by_contra h
      push Not at h
      exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h hD.le))
    nlinarith
  set a := (ρ ^ 2 - 1) * (1 + t ^ 2) / t with ha_def
  have ha : 0 ≤ a := by
    have : 0 ≤ ρ ^ 2 - 1 := by nlinarith
    positivity
  have hq : ρ ^ 2 = (1 + t ^ 2 + a * t) / (1 + t ^ 2) := by
    rw [eq_div_iff hD.ne', ha_def]
    field_simp
    ring
  have hE0 : 0 < 16 - 3 * a ^ 2 := by
    have h1 : ρ ^ 2 - 1 = a * (t / (1 + t ^ 2)) := by
      rw [ha_def]
      field_simp
    have e1 : 3 * (ρ ^ 2 - 1) ^ 2 = 3 * a ^ 2 * (t / (1 + t ^ 2)) ^ 2 := by
      rw [h1]
      ring
    have e2 : 4 * s ^ 2 = 16 * (t / (1 + t ^ 2)) ^ 2 := by
      rw [hs']
      ring
    rw [e1, e2] at hF
    linarith [lt_of_mul_lt_mul_right hF (by positivity)]
  have hk : 0 < c + s := by linarith
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hW : 0 ≤ 1 + t ^ 4 + 2 * t * (1 - t ^ 2) := by positivity
  have hP := ncP_pos ha ht0 ht1
  have hQ := ncQ_pos ha ht0.le
  have hr1 : 0 < 8 * t ^ 2 * (1 + t ^ 2 + a * t) * (B * t ^ 2 * ncP a t +
      δ * (1 + t ^ 2) ^ 3 * (1 + 2 * t - t ^ 2) ^ 2 * ncQ a t) := by
    have : 0 < B * t ^ 2 * ncP a t + δ * (1 + t ^ 2) ^ 3 * (1 + 2 * t - t ^ 2) ^ 2 * ncQ a t :=
      add_pos_of_pos_of_nonneg (mul_pos (by positivity) hP)
        (mul_nonneg (by positivity) hQ.le)
    positivity
  have hr2 : 0 ≤ 8 * t ^ 2 * (1 + t ^ 2 + a * t) * (16 * a * (1 - t ^ 2) *
      (1 + t ^ 4 + 2 * t * (1 - t ^ 2)) * (3 * B * t ^ 2 * a ^ 2 * (a * t + 2 * (1 + t ^ 2)) +
        δ * (1 + t ^ 2) ^ 3)) := by
    have : 0 ≤ 16 * a * (1 - t ^ 2) * (1 + t ^ 4 + 2 * t * (1 - t ^ 2)) *
        (3 * B * t ^ 2 * a ^ 2 * (a * t + 2 * (1 + t ^ 2)) + δ * (1 + t ^ 2) ^ 3) := by
      positivity
    positivity
  have hpos : 0 < (16 - 3 * a ^ 2) * (1 + t ^ 2) ^ 9 := by positivity
  have h1 := cert_minus t a A B δ
  have h2 := cert_diff t a A B δ
  rw [← hc', ← hs', ← hq, hE, mul_zero, sub_zero] at h1
  rw [← hc', ← hs', ← hq, hE, mul_zero, add_zero] at h2
  rw [← h1] at hr1
  rw [← h2] at hr2
  have hm : 0 < ncNm A B δ c (c + s) (ρ ^ 2) := pos_of_mul_pos_right hr1 hpos.le
  have hd : 0 ≤ ncNp A B δ c (c + s) (ρ ^ 2) - ncNm A B δ c (c + s) (ρ ^ 2) :=
    nonneg_of_mul_nonneg_right hr2 hpos
  constructor
  · have hev : eval (ρ / (c + s)) (negativeConeSexticReal A B δ - C x * X ^ 3) * (c + s) ^ 6 =
        ncNm A B δ c (c + s) (ρ ^ 2) := by
      simp only [ncNm, ← hre, negativeConeSexticReal, eval_sub, eval_add, eval_mul, eval_C,
        eval_pow, eval_X]
      field_simp
      ring
    rw [← hev] at hm
    exact pos_of_mul_pos_left hm (by positivity)
  · have hev : eval (ρ * (c + s)) (negativeConeSexticReal A B δ - C x * X ^ 3) =
        ncNp A B δ c (c + s) (ρ ^ 2) := by
      simp only [ncNp, ← hre, negativeConeSexticReal, eval_sub, eval_add, eval_mul, eval_C,
        eval_pow, eval_X]
      ring
    rw [hev]
    linarith

end RealRooted.Toeplitz
