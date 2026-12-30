/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitCubeRootEdge
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import all RealRooted.Interlacing.QuadraticOrbitCubeRootEdge
import all RealRooted.Interlacing.QuadraticOrbitCriticalStrip
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import all RealRooted.Interlacing.QuadraticOrbitFullSupport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The complex cube-root density at `ρ_*`

For `0 ≤ ρ < 2` the analytic inverse of the moment series of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` is `φ = q H` with `q(x) = 1 - ρ x + x²` and the
arctangent primitive `H = quadraticOrbitIntegral ρ` of `1 / q` (`quadraticOrbitInverse`).  At
`ρ_* = 2 sin (π / 4 + 1 / 2)` RealRooted issue #2114, §5, says that `φ' = φ'' = 0` and
`φ''' = 4 / δ² > 0` at the critical point `a` (`δ² = 4 - ρ_*²`) give a positive cube-root density.
`QuadraticOrbitCubeRootEdge` proves the real-variable part: `φ` is strictly increasing at `ρ_*`
and its real inverse satisfies `u(y) - a ~ c (y - τ)^{1/3}`, `τ = 1 / b(ρ_*)`,
`c = (3 δ² / 2)^{1/3}`.  The density, however, is `-(1 / π) Im` of the root of `φ(u) = 1 / y` in
the lower half-plane, so it needs a complex `φ`.  This file supplies it and proves the complex
cube-root law.

* `quadraticOrbitStripLogPrimitive`, `quadraticOrbitStripComplexInverse`: the complex primitive
  `H(u) = (log (1 - u / r) - log (1 - u / conj r)) / (i δ)`, `r = (ρ + i δ) / 2`, and
  `φ = q H`; they are holomorphic near the real axis, and on `ℝ` they are the real `H` and `φ`
  (`quadraticOrbitStripLogPrimitive_ofReal`, `quadraticOrbitStripComplexInverse_ofReal`);
* `exists_stripComplexInverse_lowerBranch`: at `ρ_*` there is a branch `u` of solutions of
  `φ(u(y)) = y` with `Im u(y) < 0` and `u(y) → a` as `y → τ`;
* `tendsto_sub_div_rpow_of_stripComplexInverse`,
  `tendsto_sub_div_rpow_of_stripComplexInverse_left`: **complex cube-root inversion**, for every
  such branch `(u(y) - a) / (y - τ)^{1/3} → c e^{-2πi/3}` as `y ↓ τ` and
  `(u(y) - a) / (τ - y)^{1/3} → c e^{-πi/3}` as `y ↑ τ`;
* `tendsto_im_div_rpow_of_stripComplexInverse`: hence `Im u(y) ~ -(√3 / 2) c |y - τ|^{1/3}` on
  both sides, and `tendsto_density_div_rpow_of_stripComplexInverse`: the density
  `-(1 / π) Im u(y)` vanishes like `(√3 / (2 π)) c |y - τ|^{1/3}` (positive cube-root density);
* `exists_stripComplexInverse_lowerBranch_tendsto_im`: the two statements combined.

As in `QuadraticOrbitCriticalStrip`, nothing here asserts that a limiting root measure exists on
the strip; in the conditional setting of §5 its Cauchy transform would satisfy
`G(y + i0) = u(1 / y)` near `b(ρ_*)`.

## Proof

`H' = 1 / q` on the open set where both logarithms are holomorphic, which contains `ℝ`; on `ℝ`
the difference of `H` and the real primitive has derivative `0` and vanishes at `0`.  Hence the
complex `φ`, `φ' = (2 u - ρ) H + 1`, `φ''` and `φ''' = 2 / q + (2 q - (2 u - ρ)²) / q²` take
their real values at `a`.

*Two-point estimate* (`two_point`).  Integrating `φ'''` three times by the mean value inequality
on balls around `a` gives, for `z`, `w` near `a`,
`φ(z) - φ(w) = (φ'''(a) / 6) ((z - a)³ - (w - a)³) + o(max (|z - a|, |w - a|)² |z - w|)`.

*Inversion.*  Let `x(y)` be the real inverse of `QuadraticOrbitCubeRootEdge`.  For a lower branch
`u`, `φ(u) = φ(x) = y` and `u ≠ x`, so dividing by `u - x` gives
`X² + X Y + Y² = o(max (|X|, |Y|)²)` with `X = u - a`, `Y = x - a`.  In the scale
`c |y - τ|^{1/3}` we have `Y → ±1`, so `v = X / (c |y - τ|^{1/3})` satisfies `v² ± v + 1 → 0`, and
`Im v < 0` selects the root `e^{-2πi/3}` (resp. `e^{-πi/3}`).

*Existence.*  `ψ = (φ - τ) / (z - a)³` has a removable singularity at `a` with value
`φ'''(a) / 6 > 0`, so `h = (z - a) ψ^{1/3}` is holomorphic with `h³ = φ - τ` and `h'(a) ≠ 0`.  The
branch is `u(y) = h⁻¹(ω |y - τ|^{1/3})`, `ω³ = sign (y - τ)`, `Im ω < 0`, with `h⁻¹` the local
inverse of the inverse function theorem.

The real-variable facts at `ρ_*` (the critical values and the real local inverse) are the private
API of `QuadraticOrbitCriticalStrip`, `QuadraticOrbitPringsheim` and `QuadraticOrbitCubeRootEdge`,
and the algebra `deriv_algebra` of `QuadraticOrbitFullSupport`, imported with `import all`.
-/

public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace RealRooted

/-! ### The complex primitive for `ρ < 2` -/

/-- For `0 ≤ ρ < 2`, the complex logarithmic primitive of `1 / q(u)`, `q(u) = 1 - ρ u + u²`
(RealRooted issue #2114, §5): `H(u) = (log (1 - u / r) - log (1 - u / conj r)) / (i δ)` with
`δ = √(4 - ρ²)` and `r = (ρ + i δ) / 2`, `conj r = (ρ - i δ) / 2` the roots of `q`, using the
principal branch of `Complex.log`.  It is holomorphic near the real axis with `H' = 1 / q`, and
on `ℝ` it is the real primitive `quadraticOrbitIntegral`
(`quadraticOrbitStripLogPrimitive_ofReal`). -/
def quadraticOrbitStripLogPrimitive (ρ : ℝ) (u : ℂ) : ℂ :=
  (log (1 - u / ((ρ + √(4 - ρ ^ 2) * I) / 2)) - log (1 - u / ((ρ - √(4 - ρ ^ 2) * I) / 2))) /
    (√(4 - ρ ^ 2) * I)

/-- For `0 ≤ ρ < 2`, the complex form `φ(u) = q(u) H(u)` of the analytic inverse of the moment
series (RealRooted issue #2114, §5), with `H = quadraticOrbitStripLogPrimitive ρ`.  On `ℝ` it is
`quadraticOrbitInverse ρ` (`quadraticOrbitStripComplexInverse_ofReal`). -/
def quadraticOrbitStripComplexInverse (ρ : ℝ) (u : ℂ) : ℂ :=
  (1 - ρ * u + u ^ 2) * quadraticOrbitStripLogPrimitive ρ u

/-- The roots `r = (ρ + i δ) / 2` and `conj r`: `r * conj r = 1`, `r + conj r = ρ`,
`r - conj r = i δ ≠ 0`. -/
private lemma stripRoot_facts {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) :
    ((ρ + √(4 - ρ ^ 2) * I) / 2) * ((ρ - √(4 - ρ ^ 2) * I) / 2) = (1 : ℂ) ∧
      (ρ + √(4 - ρ ^ 2) * I) / 2 - (ρ - √(4 - ρ ^ 2) * I) / 2 = (√(4 - ρ ^ 2) * I : ℂ) ∧
      (√(4 - ρ ^ 2) * I : ℂ) ≠ 0 := by
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have hδsq : ((√(4 - ρ ^ 2) : ℝ) : ℂ) ^ 2 = 4 - (ρ : ℂ) ^ 2 := by
    have h : √(4 - ρ ^ 2) ^ 2 = 4 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
    exact_mod_cast h
  refine ⟨?_, by ring, mul_ne_zero (ofReal_ne_zero.2 hδ.ne') I_ne_zero⟩
  linear_combination (1 / 4 : ℂ) * hδsq + (-(√(4 - ρ ^ 2) : ℂ) ^ 2 / 4) * I_sq

/-- `q(u) = (u - r) (u - conj r)`. -/
private lemma strip_q_factor {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (u : ℂ) :
    1 - ρ * u + u ^ 2 = (u - (ρ + √(4 - ρ ^ 2) * I) / 2) * (u - (ρ - √(4 - ρ ^ 2) * I) / 2) := by
  obtain ⟨h, -, -⟩ := stripRoot_facts hρ0 hρ2
  linear_combination -h

/-- The open set where both logarithms are holomorphic. -/
private def stripDomain (ρ : ℝ) : Set ℂ :=
  {u | 1 - u / ((ρ + √(4 - ρ ^ 2) * I) / 2) ∈ slitPlane ∧
    1 - u / ((ρ - √(4 - ρ ^ 2) * I) / 2) ∈ slitPlane}

private lemma isOpen_stripDomain (ρ : ℝ) : IsOpen (stripDomain ρ) :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter (isOpen_slitPlane.preimage (by fun_prop))

/-- Every real point lies in the domain. -/
private lemma ofReal_mem_stripDomain {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    (x : ℂ) ∈ stripDomain ρ := by
  obtain ⟨h, -, -⟩ := stripRoot_facts hρ0 hρ2
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have e1 : ((ρ + √(4 - ρ ^ 2) * I) / 2 : ℂ)⁻¹ = (ρ - √(4 - ρ ^ 2) * I) / 2 :=
    inv_eq_of_mul_eq_one_right h
  have e2 : ((ρ - √(4 - ρ ^ 2) * I) / 2 : ℂ)⁻¹ = (ρ + √(4 - ρ ^ 2) * I) / 2 :=
    inv_eq_of_mul_eq_one_left h
  refine ⟨?_, ?_⟩ <;> rw [div_eq_mul_inv, mem_slitPlane_iff]
  · rw [e1]
    rcases eq_or_ne x 0 with rfl | hx
    · left
      simp
    · right
      simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im,
        sub_re, mul_re, I_re, I_im]
      norm_num
      exact ⟨hx, hδ.ne'⟩
  · rw [e2]
    rcases eq_or_ne x 0 with rfl | hx
    · left
      simp
    · right
      simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im,
        add_re, mul_re, I_re, I_im, add_im]
      norm_num
      exact ⟨hx, hδ.ne'⟩


/-- `q ≠ 0` on the domain. -/
private lemma strip_q_ne {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) {u : ℂ} (hu : u ∈ stripDomain ρ) :
    1 - ρ * u + u ^ 2 ≠ 0 := by
  obtain ⟨h, -, -⟩ := stripRoot_facts hρ0 hρ2
  simp only [stripDomain, mem_ofPred_eq] at hu
  have hne : ∀ r : ℂ, 1 - u / r ∈ slitPlane → r ≠ 0 → u - r ≠ 0 := fun r hr hr0 h0 => by
    rw [sub_eq_zero.1 h0, div_self hr0, sub_self] at hr
    exact slitPlane_ne_zero hr rfl
  rw [strip_q_factor hρ0 hρ2 u]
  exact mul_ne_zero (hne _ hu.1 (left_ne_zero_of_mul_eq_one h))
    (hne _ hu.2 (right_ne_zero_of_mul_eq_one h))

/-- `H' = 1 / q` on the domain. -/
private lemma hasDerivAt_stripLogPrimitive {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) {u : ℂ}
    (hu : u ∈ stripDomain ρ) :
    HasDerivAt (quadraticOrbitStripLogPrimitive ρ) (1 / (1 - ρ * u + u ^ 2)) u := by
  obtain ⟨h, hk, hk0⟩ := stripRoot_facts hρ0 hρ2
  simp only [stripDomain, mem_ofPred_eq] at hu
  have hd : ∀ r : ℂ, HasDerivAt (fun u : ℂ => 1 - u / r) (-(1 / r)) u := fun r => by
    simpa using ((hasDerivAt_id u).div_const r).const_sub 1
  have hH := (((hd _).clog hu.1).sub ((hd _).clog hu.2)).div_const (√(4 - ρ ^ 2) * I : ℂ)
  refine hH.congr_deriv ?_
  have hne : ∀ r : ℂ, 1 - u / r ∈ slitPlane → r ≠ 0 → u - r ≠ 0 := fun r hr hr0 h0 => by
    rw [sub_eq_zero.1 h0, div_self hr0, sub_self] at hr
    exact slitPlane_ne_zero hr rfl
  rw [strip_q_factor hρ0 hρ2 u]
  exact deriv_algebra (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h) hk0
    (hne _ hu.1 (left_ne_zero_of_mul_eq_one h)) (hne _ hu.2 (right_ne_zero_of_mul_eq_one h)) hk

private lemma hasDerivAt_strip_q (ρ : ℝ) (u : ℂ) :
    HasDerivAt (fun u : ℂ => 1 - ρ * u + u ^ 2) (2 * u - ρ) u := by
  have h := ((hasDerivAt_const u (1 : ℂ)).sub ((hasDerivAt_id' u).const_mul (ρ : ℂ))).add
    (hasDerivAt_pow 2 u)
  exact h.congr_deriv (by simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring)

/-- `φ' = (2 u - ρ) H + 1` on the domain. -/
private lemma hasDerivAt_stripPhi {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) {u : ℂ}
    (hu : u ∈ stripDomain ρ) :
    HasDerivAt (quadraticOrbitStripComplexInverse ρ)
      ((2 * u - ρ) * quadraticOrbitStripLogPrimitive ρ u + 1) u := by
  have hq0 := strip_q_ne hρ0 hρ2 hu
  exact ((hasDerivAt_strip_q ρ u).mul (hasDerivAt_stripLogPrimitive hρ0 hρ2 hu)).congr_deriv
    (by rw [mul_one_div_cancel hq0])

/-- `φ'' = 2 H + (2 u - ρ) / q` on the domain. -/
private lemma hasDerivAt_stripPhi1 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) {u : ℂ}
    (hu : u ∈ stripDomain ρ) :
    HasDerivAt (fun u => (2 * u - ρ) * quadraticOrbitStripLogPrimitive ρ u + 1)
      (2 * quadraticOrbitStripLogPrimitive ρ u + (2 * u - ρ) / (1 - ρ * u + u ^ 2)) u := by
  refine ((((hasDerivAt_id u).const_mul 2).sub_const (ρ : ℂ)).mul
    (hasDerivAt_stripLogPrimitive hρ0 hρ2 hu)).add_const 1 |>.congr_deriv ?_
  simp only [id]
  ring

/-- `φ''' = 2 / q + (2 q - (2 u - ρ)²) / q²` on the domain. -/
private lemma hasDerivAt_stripPhi2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) {u : ℂ}
    (hu : u ∈ stripDomain ρ) :
    HasDerivAt
      (fun u => 2 * quadraticOrbitStripLogPrimitive ρ u + (2 * u - ρ) / (1 - ρ * u + u ^ 2))
      (2 / (1 - ρ * u + u ^ 2) +
        (2 * (1 - ρ * u + u ^ 2) - (2 * u - ρ) ^ 2) / (1 - ρ * u + u ^ 2) ^ 2) u := by
  have hq0 := strip_q_ne hρ0 hρ2 hu
  refine (((hasDerivAt_stripLogPrimitive hρ0 hρ2 hu).const_mul 2).add
    ((((hasDerivAt_id u).const_mul 2).sub_const (ρ : ℂ)).div (hasDerivAt_strip_q ρ u)
      hq0)).congr_deriv ?_
  simp only [id, mul_one]
  field_simp

/-- **On `ℝ`, `H` is the real primitive** `quadraticOrbitIntegral` (both have derivative `1 / q`
and vanish at `0`). -/
theorem quadraticOrbitStripLogPrimitive_ofReal {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    quadraticOrbitStripLogPrimitive ρ x = (quadraticOrbitIntegral ρ x : ℂ) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => quadraticOrbitStripLogPrimitive ρ y -
      (quadraticOrbitIntegral ρ y : ℂ)) 0 y := fun y => by
    have h1 :=
      (hasDerivAt_stripLogPrimitive hρ0 hρ2 (ofReal_mem_stripDomain hρ0 hρ2 y)).comp_ofReal
    have h2 := (hasDerivAt_quadraticOrbitIntegral hρ0 hρ2 y).ofReal_comp
    convert h1.sub h2 using 1
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv)
    x 0
  have h0 : quadraticOrbitStripLogPrimitive ρ 0 = 0 := by simp [quadraticOrbitStripLogPrimitive]
  have h0' : quadraticOrbitIntegral ρ 0 = 0 := by
    simp [quadraticOrbitIntegral, neg_div, Real.arctan_neg]
  simp only [ofReal_zero, h0, h0', sub_zero] at hc
  exact sub_eq_zero.1 hc

/-- **On `ℝ`, `φ` is the real inverse** `quadraticOrbitInverse`. -/
theorem quadraticOrbitStripComplexInverse_ofReal {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    quadraticOrbitStripComplexInverse ρ x = (quadraticOrbitInverse ρ x : ℂ) := by
  rw [quadraticOrbitStripComplexInverse, quadraticOrbitStripLogPrimitive_ofReal hρ0 hρ2,
    quadraticOrbitInverse]
  push_cast
  ring


/-! ### A two-point cubic estimate -/

/-- `(z - a)^(n + 1)` has derivative `(n + 1) (z - a)^n`. -/
private lemma hasDerivAt_sub_pow (a z : ℂ) (n : ℕ) :
    HasDerivAt (fun z => (z - a) ^ (n + 1)) ((n + 1) * (z - a) ^ n) z := by
  exact (((hasDerivAt_id' z).sub_const a).pow (n + 1)).congr_deriv
    (by rw [Nat.add_sub_cancel]; push_cast; ring)

/-- The mean value inequality on a closed ball, for a function with a derivative there. -/
private lemma norm_sub_le_closedBall {g g' : ℂ → ℂ} {a z w : ℂ} {R C : ℝ}
    (hd : ∀ ζ ∈ Metric.closedBall a R, HasDerivAt g (g' ζ) ζ)
    (hb : ∀ ζ ∈ Metric.closedBall a R, ‖g' ζ‖ ≤ C) (hz : z ∈ Metric.closedBall a R)
    (hw : w ∈ Metric.closedBall a R) : ‖g z - g w‖ ≤ C * ‖z - w‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun ζ hζ => (hd ζ hζ).hasDerivWithinAt) hb
    (convex_closedBall a R) hw hz

/-- **Two-point cubic estimate at a degenerate critical point.**  If `f' = F₁`, `F₁' = F₂`,
`F₂' = F₃` near `a`, with `F₁(a) = F₂(a) = 0` and `F₃` continuous at `a`, then for every `ε > 0`
and `z`, `w` close to `a`, `f(z) - f(w) = F₃(a) / 6 ((z - a)³ - (w - a)³)` up to
`ε max (|z - a|, |w - a|)² |z - w|`. -/
private lemma two_point {f F1 F2 F3 : ℂ → ℂ} {a : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h0 : ∀ z ∈ Metric.ball a r₀, HasDerivAt f (F1 z) z)
    (h1 : ∀ z ∈ Metric.ball a r₀, HasDerivAt F1 (F2 z) z)
    (h2 : ∀ z ∈ Metric.ball a r₀, HasDerivAt F2 (F3 z) z)
    (hF1 : F1 a = 0) (hF2 : F2 a = 0) (hc : ContinuousAt F3 a) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ Metric.ball a r, ∀ w ∈ Metric.ball a r,
      ‖f z - f w - F3 a / 6 * ((z - a) ^ 3 - (w - a) ^ 3)‖ ≤
        ε * max ‖z - a‖ ‖w - a‖ ^ 2 * ‖z - w‖ := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min r₀ δ, lt_min hr₀ hδ, ?_⟩
  have hsub : ∀ {R : ℝ}, R < min r₀ δ → ∀ ζ ∈ Metric.closedBall a R,
      ζ ∈ Metric.ball a r₀ ∧ ‖ζ - a‖ < min r₀ δ := fun {R} hR ζ hζ => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    refine ⟨?_, hζ.trans_lt hR⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hζ.trans_lt (hR.trans_le (min_le_left _ _))
  have hnorm : ∀ z ∈ Metric.ball a (min r₀ δ), ‖z - a‖ < min r₀ δ := fun z hz => by
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hmem : ∀ z : ℂ, z ∈ Metric.closedBall a ‖z - a‖ := fun z => by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hself : ∀ R : ℝ, 0 ≤ R → a ∈ Metric.closedBall a R := fun R hR =>
    Metric.mem_closedBall_self hR
  -- `‖F₂ z - F₃(a) (z - a)‖ ≤ ε ‖z - a‖`
  have hA : ∀ z ∈ Metric.ball a (min r₀ δ), ‖F2 z - F3 a * (z - a)‖ ≤ ε * ‖z - a‖ := by
    intro z hz
    have h := norm_sub_le_closedBall (g := fun ζ => F2 ζ - F3 a * (ζ - a))
      (g' := fun ζ => F3 ζ - F3 a) (C := ε)
      (fun ζ hζ => ((h2 ζ (hsub (hnorm z hz) ζ hζ).1).sub
        (((hasDerivAt_id ζ).sub_const a).const_mul (F3 a))).congr_deriv (by simp))
      (fun ζ hζ => by
        rw [← dist_eq_norm]
        exact (hδc ((dist_eq_norm ζ a).trans_lt
          ((hsub (hnorm z hz) ζ hζ).2.trans_le (min_le_right _ _)))).le)
      (hmem z) (hself _ (norm_nonneg _))
    simpa [hF2] using h
  -- `‖F₁ z - F₃(a) / 2 (z - a)²‖ ≤ ε ‖z - a‖²`
  have hB : ∀ z ∈ Metric.ball a (min r₀ δ), ‖F1 z - F3 a / 2 * (z - a) ^ 2‖ ≤ ε * ‖z - a‖ ^ 2 := by
    intro z hz
    have h := norm_sub_le_closedBall (g := fun ζ => F1 ζ - F3 a / 2 * (ζ - a) ^ 2)
      (g' := fun ζ => F2 ζ - F3 a * (ζ - a)) (C := ε * ‖z - a‖)
      (fun ζ hζ => ((h1 ζ (hsub (hnorm z hz) ζ hζ).1).sub
        ((hasDerivAt_sub_pow a ζ 1).const_mul (F3 a / 2))).congr_deriv (by push_cast; ring))
      (fun ζ hζ => by
        have hζ' : ζ ∈ Metric.ball a (min r₀ δ) := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact (hsub (hnorm z hz) ζ hζ).2
        rw [Metric.mem_closedBall, dist_eq_norm] at hζ
        exact (hA ζ hζ').trans (mul_le_mul_of_nonneg_left hζ hε.le))
      (hmem z) (hself _ (norm_nonneg _))
    simp only [hF1, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at h
    rwa [mul_assoc, ← pow_two] at h
  -- the two-point estimate
  intro z hz w hw
  have hM : max ‖z - a‖ ‖w - a‖ < min r₀ δ := max_lt (hnorm z hz) (hnorm w hw)
  have hM0 : 0 ≤ max ‖z - a‖ ‖w - a‖ := le_max_of_le_left (norm_nonneg _)
  have h := norm_sub_le_closedBall (g := fun ζ => f ζ - F3 a / 6 * (ζ - a) ^ 3)
    (g' := fun ζ => F1 ζ - F3 a / 2 * (ζ - a) ^ 2) (C := ε * max ‖z - a‖ ‖w - a‖ ^ 2)
    (fun ζ hζ => ((h0 ζ (hsub hM ζ hζ).1).sub
      ((hasDerivAt_sub_pow a ζ 2).const_mul (F3 a / 6))).congr_deriv (by push_cast; ring))
    (fun ζ hζ => by
      have hζ' : ζ ∈ Metric.ball a (min r₀ δ) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (hsub hM ζ hζ).2
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      exact (hB ζ hζ').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hζ 2) hε.le))
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
  convert h using 2
  ring

/-! ### The quadratic limit -/

/-- If `v² + v w + w² = o(max (|v|, |w|)²)`, `w → σ = ±1` and `Im v < 0`, then `v` tends to the root
`σ (-1 / 2) - (√3 / 2) i` of `v² + σ v + 1` in the lower half-plane. -/
private lemma tendsto_of_quadratic {l : Filter ℝ} {v w : ℝ → ℂ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hw : Tendsto w l (𝓝 (σ : ℂ))) (hv : ∀ᶠ y in l, (v y).im < 0)
    (hq : ∀ ε > 0, ∀ᶠ y in l, ‖v y ^ 2 + v y * w y + w y ^ 2‖ ≤ ε * max ‖v y‖ ‖w y‖ ^ 2) :
    Tendsto v l (𝓝 (σ * (-1 / 2) - √3 / 2 * I)) := by
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]
    have h := sq_abs σ
    nlinarith [abs_nonneg σ]
  -- boundedness
  have hw2 : ∀ᶠ y in l, ‖w y‖ ≤ 2 := by
    filter_upwards [hw.eventually_mem (Metric.ball_mem_nhds _ one_pos)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' (w y) (σ : ℂ)
    linarith
  have hb : ∀ᶠ y in l, max ‖v y‖ ‖w y‖ ≤ 4 := by
    filter_upwards [hw2, hq (1 / 8) (by norm_num)] with y h2 h8
    refine max_le ?_ (by linarith)
    by_contra hv4
    push Not at hv4
    rw [max_eq_left (by linarith)] at h8
    have htri : ‖v y‖ ^ 2 ≤ ‖v y ^ 2 + v y * w y + w y ^ 2‖ + ‖v y‖ * ‖w y‖ + ‖w y‖ ^ 2 := by
      have e : v y ^ 2 = (v y ^ 2 + v y * w y + w y ^ 2) - v y * w y - w y ^ 2 := by ring
      calc ‖v y‖ ^ 2 = ‖(v y ^ 2 + v y * w y + w y ^ 2) - v y * w y - w y ^ 2‖ := by
            rw [← e, norm_pow]
        _ ≤ ‖v y ^ 2 + v y * w y + w y ^ 2‖ + ‖v y * w y‖ + ‖w y ^ 2‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ = _ := by rw [norm_mul, norm_pow]
    have e1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (v y))
    have e2 := pow_le_pow_left₀ (norm_nonneg (w y)) h2 2
    nlinarith
  -- `P = v² + v w + w² → 0`
  have hP : Tendsto (fun y => v y ^ 2 + v y * w y + w y ^ 2) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hb, hq (ε / 32) (by positivity)] with y hb hq
    rw [dist_zero_right]
    have hm0 : 0 ≤ max ‖v y‖ ‖w y‖ := le_max_of_le_left (norm_nonneg _)
    have : max ‖v y‖ ‖w y‖ ^ 2 ≤ 16 := by nlinarith
    nlinarith
  -- `Q = v² + σ v + 1 → 0`
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hQ : Tendsto (fun y => v y ^ 2 + σ * v y + 1) l (𝓝 0) := by
    have hR : Tendsto (fun y => ‖v y ^ 2 + v y * w y + w y ^ 2‖ + 4 * ‖(σ : ℂ) - w y‖ +
        ‖(σ : ℂ) ^ 2 - w y ^ 2‖) l (𝓝 0) := by
      have := ((hP.norm).add (((tendsto_const_nhds (x := (σ : ℂ))).sub hw).norm.const_mul 4)).add
        (((tendsto_const_nhds (x := (σ : ℂ) ^ 2)).sub (hw.pow 2)).norm)
      simpa using this
    refine squeeze_zero_norm' ?_ hR
    filter_upwards [hb] with y hb
    have e : v y ^ 2 + σ * v y + 1 =
        (v y ^ 2 + v y * w y + w y ^ 2) + v y * (σ - w y) + (σ ^ 2 - w y ^ 2) := by
      linear_combination (-1 : ℂ) * hσC
    rw [e]
    have hv4 : ‖v y‖ ≤ 4 := (le_max_left _ _).trans hb
    have h4 := mul_le_mul_of_nonneg_right hv4 (norm_nonneg ((σ : ℂ) - w y))
    calc _ ≤ ‖v y ^ 2 + v y * w y + w y ^ 2‖ + ‖v y * (σ - w y)‖ + ‖(σ : ℂ) ^ 2 - w y ^ 2‖ :=
          norm_add₃_le
      _ ≤ _ := by
          rw [norm_mul]
          linarith
  -- `v → ω`
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [← tendsto_sub_nhds_zero_iff]
  have hT : Tendsto (fun y => 2 / √3 * ‖v y ^ 2 + σ * v y + 1‖) l (𝓝 0) := by
    simpa using hQ.norm.const_mul (2 / √3)
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [hv] with y hy
  have hfac : v y ^ 2 + σ * v y + 1 =
      (v y - (σ * (-1 / 2) - √3 / 2 * I)) * (v y - (σ * (-1 / 2) + √3 / 2 * I)) := by
    linear_combination (-1 / 4 : ℂ) * hσC + ((√3 : ℂ) ^ 2 / 4) * I_sq - (1 / 4 : ℂ) * h3
  have hlow : √3 / 2 ≤ ‖v y - (σ * (-1 / 2) + √3 / 2 * I)‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    have him : (v y - (σ * (-1 / 2) + √3 / 2 * I)).im = (v y).im - √3 / 2 := by simp
    rw [him, abs_of_neg (by linarith)]
    linarith
  calc ‖v y - (σ * (-1 / 2) - √3 / 2 * I)‖ =
        2 / √3 * (‖v y - (σ * (-1 / 2) - √3 / 2 * I)‖ * (√3 / 2)) := by
        field_simp
    _ ≤ 2 / √3 * (‖v y - (σ * (-1 / 2) - √3 / 2 * I)‖ *
        ‖v y - (σ * (-1 / 2) + √3 / 2 * I)‖) := by gcongr
    _ = 2 / √3 * ‖v y ^ 2 + σ * v y + 1‖ := by rw [hfac, norm_mul]


/-- Cancelling `X - Y` in the two-point estimate. -/
private lemma quad_bound {X Y : ℂ} {L ε M : ℝ} (hL : 0 < L) (hne : X - Y ≠ 0)
    (h : ‖(L : ℂ) / 6 * (X ^ 3 - Y ^ 3)‖ ≤ ε * (L / 6) * M ^ 2 * ‖X - Y‖) :
    ‖X ^ 2 + X * Y + Y ^ 2‖ ≤ ε * M ^ 2 := by
  have hfac : (L : ℂ) / 6 * (X ^ 3 - Y ^ 3) =
      (L : ℂ) / 6 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2)) := by
    ring
  have hLn : ‖(L : ℂ) / 6‖ = L / 6 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hL]
    norm_num
  rw [hfac, norm_mul, norm_mul, hLn] at h
  have hpos : 0 < L / 6 * ‖X - Y‖ := mul_pos (by positivity) (norm_pos_iff.2 hne)
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

/-- The quadratic estimate is homogeneous. -/
private lemma quad_scale {X Y : ℂ} {s ε : ℝ} (hs : 0 < s)
    (h : ‖X ^ 2 + X * Y + Y ^ 2‖ ≤ ε * max ‖X‖ ‖Y‖ ^ 2) :
    ‖(X / s) ^ 2 + X / s * (Y / s) + (Y / s) ^ 2‖ ≤ ε * max ‖X / s‖ ‖Y / s‖ ^ 2 := by
  have hsn : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have e : (X / s) ^ 2 + X / s * (Y / s) + (Y / s) ^ 2 = (X ^ 2 + X * Y + Y ^ 2) / (s : ℂ) ^ 2 := by
    have : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    field_simp
  rw [e, norm_div, norm_pow, norm_div, norm_div, hsn, max_div_div_right hs.le, div_pow,
    mul_div_assoc']
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The two-point estimate for the complex `φ` at the degenerate critical point `a` of `ρ_*`. -/
private lemma strip_two_point {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ Metric.ball (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ) r,
      ∀ w ∈ Metric.ball (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ) r,
      ‖quadraticOrbitStripComplexInverse quadraticOrbitRhoStar z -
          quadraticOrbitStripComplexInverse quadraticOrbitRhoStar w -
          ((4 / (4 - quadraticOrbitRhoStar ^ 2) : ℝ) : ℂ) / 6 *
            ((z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3 -
              (w - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3)‖ ≤
        ε * max ‖z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar‖
          ‖w - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar‖ ^ 2 * ‖z - w‖ := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts le_rfl rhoStar_lt_two
  have hρ2 := rhoStar_lt_two
  obtain ⟨-, h1a, h2a, h3a⟩ :=
    critical_values le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
  set ρ := quadraticOrbitRhoStar
  set a := quadraticOrbitStripCriticalPoint ρ
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_stripDomain ρ) (a : ℂ)
    (ofReal_mem_stripDomain hρ0.le hρ2 a)
  have hH := quadraticOrbitStripLogPrimitive_ofReal hρ0.le hρ2 a
  have hqC : 1 - ρ * (a : ℂ) + (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (q_pos hρ0.le hρ2 a).ne'
  have e1 : (2 * (a : ℂ) - ρ) * quadraticOrbitStripLogPrimitive ρ a + 1 = 0 := by
    rw [hH]
    exact_mod_cast h1a
  have e2 : 2 * quadraticOrbitStripLogPrimitive ρ a +
      (2 * (a : ℂ) - ρ) / (1 - ρ * a + a ^ 2) = 0 := by
    rw [hH]
    exact_mod_cast h2a
  have e3 : 2 / (1 - ρ * (a : ℂ) + a ^ 2) +
      (2 * (1 - ρ * a + a ^ 2) - (2 * a - ρ) ^ 2) / (1 - ρ * a + a ^ 2) ^ 2 =
        ((4 / (4 - ρ ^ 2) : ℝ) : ℂ) := by
    exact_mod_cast h3a
  have hqc : ContinuousAt (fun u : ℂ => 1 - ρ * u + u ^ 2) a := by fun_prop
  have hc : ContinuousAt (fun u : ℂ => 2 / (1 - ρ * u + u ^ 2) +
      (2 * (1 - ρ * u + u ^ 2) - (2 * u - ρ) ^ 2) / (1 - ρ * u + u ^ 2) ^ 2) a :=
    (continuousAt_const.div hqc hqC).add ((by fun_prop : ContinuousAt
      (fun u : ℂ => 2 * (1 - ρ * u + u ^ 2) - (2 * u - ρ) ^ 2) a).div (hqc.pow 2)
        (pow_ne_zero 2 hqC))
  obtain ⟨r, hr, h⟩ := two_point hr₀ (fun z hz => hasDerivAt_stripPhi hρ0.le hρ2 (hball hz))
    (fun z hz => hasDerivAt_stripPhi1 hρ0.le hρ2 (hball hz))
    (fun z hz => hasDerivAt_stripPhi2 hρ0.le hρ2 (hball hz)) e1 e2 hc hε
  refine ⟨r, hr, fun z hz w hw => ?_⟩
  have := h z hz w hw
  beta_reduce at this
  rwa [e3] at this

/-- One side of the cube-root inversion: comparison with a real local inverse `x` and a scale `ℓ`
with `(x - a) / ℓ → σ c`. -/
private lemma tendsto_side {l : Filter ℝ} {u : ℝ → ℂ} {x ℓ : ℝ → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hu : Tendsto u l (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)))
    (hsol : ∀ᶠ y in l, (u y).im < 0 ∧
      quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y)
    (hx : Tendsto x l (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar)))
    (hxs : ∀ᶠ y in l, quadraticOrbitInverse quadraticOrbitRhoStar (x y) = y)
    (hℓ : ∀ᶠ y in l, 0 < ℓ y)
    (hw : Tendsto (fun y => (x y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) / ℓ y) l
      (𝓝 (σ * (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ)))) :
    Tendsto (fun y => (u y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) / (ℓ y : ℂ))
      l (𝓝 (((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) : ℝ) *
        (σ * (-1 / 2) - √3 / 2 * I))) := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts le_rfl rhoStar_lt_two
  have hρ2 := rhoStar_lt_two
  have hpos := rhoStar_sq_lt_four
  set ρ := quadraticOrbitRhoStar
  set a := quadraticOrbitStripCriticalPoint ρ
  set c := (3 * (4 - ρ ^ 2) / 2) ^ (1 / 3 : ℝ) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hL0 : 0 < 4 / (4 - ρ ^ 2) := by positivity
  have hwC : Tendsto (fun y => ((x y : ℂ) - a) / ((ℓ y * c : ℝ) : ℂ)) l (𝓝 (σ : ℂ)) := by
    have h := hw.div_const c
    rw [mul_div_assoc, div_self hc.ne', mul_one] at h
    refine ((continuous_ofReal.tendsto _).comp h).congr fun y => ?_
    simp only [Function.comp_apply, div_div]
    push_cast
    ring
  have hv : ∀ᶠ y in l, ((u y - a) / ((ℓ y * c : ℝ) : ℂ)).im < 0 := by
    filter_upwards [hsol, hℓ] with y hy hℓy
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact div_neg_of_neg_of_pos hy.1 (mul_pos hℓy hc)
  have hq : ∀ ε > 0, ∀ᶠ y in l,
      ‖((u y - a) / ((ℓ y * c : ℝ) : ℂ)) ^ 2 +
          (u y - a) / ((ℓ y * c : ℝ) : ℂ) * (((x y : ℂ) - a) / ((ℓ y * c : ℝ) : ℂ)) +
          (((x y : ℂ) - a) / ((ℓ y * c : ℝ) : ℂ)) ^ 2‖ ≤
        ε * max ‖(u y - a) / ((ℓ y * c : ℝ) : ℂ)‖ ‖((x y : ℂ) - a) / ((ℓ y * c : ℝ) : ℂ)‖ ^ 2 := by
    intro ε hε
    obtain ⟨r, hr, hest⟩ := strip_two_point (ε := ε * (4 / (4 - ρ ^ 2) / 6)) (by positivity)
    have hxC : Tendsto (fun y => (x y : ℂ)) l (𝓝 (a : ℂ)) :=
      (continuous_ofReal.tendsto _).comp hx
    filter_upwards [hu.eventually_mem (Metric.ball_mem_nhds _ hr),
      hxC.eventually_mem (Metric.ball_mem_nhds _ hr), hsol, hxs, hℓ] with y hu1 hx1 hs hxe hℓy
    have key := hest (u y) hu1 (x y) hx1
    rw [hs.2, quadraticOrbitStripComplexInverse_ofReal hρ0.le hρ2, hxe, sub_self, zero_sub,
      norm_neg, show u y - (x y : ℂ) = (u y - a) - ((x y : ℂ) - a) by ring] at key
    have hne : (u y - a) - ((x y : ℂ) - a) ≠ 0 := fun h0 => by
      have := congrArg im h0
      simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
      linarith [hs.1]
    exact quad_scale (mul_pos hℓy hc) (quad_bound hL0 hne (by linarith))
  have hvlim := tendsto_of_quadratic hσ hwC hv hq
  refine (hvlim.const_mul (c : ℂ)).congr' ?_
  filter_upwards [hℓ] with y hℓy
  have h1 : (ℓ y : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓy.ne'
  have h2 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  push_cast
  field_simp


/-- **Complex cube-root inversion from the right (issue #2114, §5).**  At `ρ = ρ_*`, with
`φ = quadraticOrbitStripComplexInverse ρ_*`, `a = quadraticOrbitStripCriticalPoint ρ_*` and
`τ = 1 / b(ρ_*)`, let `u` be a branch of solutions of `φ(u(y)) = y` with `Im u(y) < 0` and
`u(y) → a` as `y ↓ τ`.  Then `(u(y) - a) / (y - τ)^{1/3} → c e^{-2πi/3}`, where
`c = (3 δ² / 2)^{1/3}`, `δ² = 4 - ρ_*²`, and `e^{-2πi/3} = -1 / 2 - (√3 / 2) i`. -/
theorem tendsto_sub_div_rpow_of_stripComplexInverse {u : ℝ → ℂ}
    (hu : Tendsto u (𝓝[>] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)))
    (hsol : ∀ᶠ y in 𝓝[>] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹, (u y).im < 0 ∧
      quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => (u y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) /
        ((y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹) ^ (1 / 3 : ℝ) : ℝ))
      (𝓝[>] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) : ℝ) *
        (-1 / 2 - √3 / 2 * I))) := by
  have hx := eventually_quadraticOrbitInverse_invFun
  have h := tendsto_side (σ := 1)
    (x := Function.invFun (quadraticOrbitInverse quadraticOrbitRhoStar))
    (ℓ := fun y => (y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹) ^ (1 / 3 : ℝ))
    (by norm_num) hu hsol
    (((tendsto_localInverse hx).mono_left (nhdsGT_le_nhdsNE _)).mono_right nhdsWithin_le_nhds)
    (nhdsWithin_le_nhds hx)
    (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact Real.rpow_pos_of_pos (sub_pos.2 hy) _)
    (by
      rw [one_mul]
      exact tendsto_sub_div_rpow_of_quadraticOrbitInverse hx)
  convert h using 2
  push_cast
  ring

/-- **Complex cube-root inversion from the left (issue #2114, §5).**  At `ρ = ρ_*`, with
`φ = quadraticOrbitStripComplexInverse ρ_*`, `a = quadraticOrbitStripCriticalPoint ρ_*` and
`τ = 1 / b(ρ_*)`, let `u` be a branch of solutions of `φ(u(y)) = y` with `Im u(y) < 0` and
`u(y) → a` as `y ↑ τ`.  Then `(u(y) - a) / (τ - y)^{1/3} → c e^{-πi/3}`, where
`c = (3 δ² / 2)^{1/3}`, `δ² = 4 - ρ_*²`, and `e^{-πi/3} = 1 / 2 - (√3 / 2) i`. -/
theorem tendsto_sub_div_rpow_of_stripComplexInverse_left {u : ℝ → ℂ}
    (hu : Tendsto u (𝓝[<] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)))
    (hsol : ∀ᶠ y in 𝓝[<] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹, (u y).im < 0 ∧
      quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => (u y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) /
        (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ - y) ^ (1 / 3 : ℝ) : ℝ))
      (𝓝[<] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) : ℝ) *
        (1 / 2 - √3 / 2 * I))) := by
  have hx := eventually_quadraticOrbitInverse_invFun
  have hw := (tendsto_sub_div_rpow_of_quadraticOrbitInverse_left hx).neg
  have h := tendsto_side (σ := -1)
    (x := Function.invFun (quadraticOrbitInverse quadraticOrbitRhoStar))
    (ℓ := fun y => ((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ - y) ^ (1 / 3 : ℝ))
    (by norm_num) hu hsol
    (((tendsto_localInverse hx).mono_left (nhdsLT_le_nhdsNE _)).mono_right nhdsWithin_le_nhds)
    (nhdsWithin_le_nhds hx)
    (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact Real.rpow_pos_of_pos (sub_pos.2 hy) _)
    (by
      rw [neg_one_mul]
      refine hw.congr fun y => ?_
      rw [← neg_div, neg_sub])
  convert h using 2
  push_cast
  ring

/-- **The cube-root vanishing of `Im u` at `ρ_*` (issue #2114, §5).**  At `ρ = ρ_*`, with
`φ = quadraticOrbitStripComplexInverse ρ_*`, `a = quadraticOrbitStripCriticalPoint ρ_*` and
`τ = 1 / b(ρ_*)`, every branch `u` of solutions of `φ(u(y)) = y` in the lower half-plane with
`u(y) → a` as `y → τ` satisfies `Im u(y) ~ -(√3 / 2) c |y - τ|^{1/3}` on both sides, with
`c = (3 δ² / 2)^{1/3}`, `δ² = 4 - ρ_*²`. -/
theorem tendsto_im_div_rpow_of_stripComplexInverse {u : ℝ → ℂ}
    (hu : Tendsto u (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)))
    (hsol : ∀ᶠ y in 𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹, (u y).im < 0 ∧
      quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => (u y).im /
        |y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹| ^ (1 / 3 : ℝ))
      (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (-(√3 / 2) * (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ))) := by
  rw [← nhdsLT_sup_nhdsGT] at hu hsol ⊢
  refine Tendsto.sup ?_ ?_
  · have h := (continuous_im.tendsto _).comp (tendsto_sub_div_rpow_of_stripComplexInverse_left
      (hu.mono_left le_sup_left) (hsol.filter_mono le_sup_left))
    have hlim : (((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) : ℝ) *
        (1 / 2 - √3 / 2 * I) : ℂ).im =
          -(√3 / 2) * (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) := by
      simp
      ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < _)
    simp only [Function.comp_apply, div_ofReal_im, sub_im, ofReal_im, sub_zero]
    rw [abs_of_neg (sub_neg.2 hy), neg_sub]
  · have h := (continuous_im.tendsto _).comp (tendsto_sub_div_rpow_of_stripComplexInverse
      (hu.mono_left le_sup_right) (hsol.filter_mono le_sup_right))
    have hlim : (((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) : ℝ) *
        (-1 / 2 - √3 / 2 * I) : ℂ).im =
          -(√3 / 2) * (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ) := by
      simp
      ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : _ < y)
    simp only [Function.comp_apply, div_ofReal_im, sub_im, ofReal_im, sub_zero]
    rw [abs_of_pos (sub_pos.2 hy)]

/-- **Positive cube-root density at `ρ_*` (issue #2114, §5).**  In the setting of
`tendsto_im_div_rpow_of_stripComplexInverse`, the density `-(1 / π) Im u(y)` that a limiting
measure would have (conditionally on its existence, see `QuadraticOrbitCriticalStrip`) vanishes
exactly like a cube root: `-(1 / π) Im u(y) ~ (√3 / (2 π)) c |y - τ|^{1/3}`. -/
theorem tendsto_density_div_rpow_of_stripComplexInverse {u : ℝ → ℂ}
    (hu : Tendsto u (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)))
    (hsol : ∀ᶠ y in 𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹, (u y).im < 0 ∧
      quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => -π⁻¹ * (u y).im /
        |y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹| ^ (1 / 3 : ℝ))
      (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (√3 / (2 * π) * (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ))) := by
  have h := (tendsto_im_div_rpow_of_stripComplexInverse hu hsol).const_mul (-π⁻¹)
  convert h using 1
  · ext y
    ring
  · field_simp


/-! ### Existence of the lower branch at `ρ_*` -/

/-- `φ(a) = τ` for the complex `φ` at `ρ_*`. -/
private lemma strip_phi_critical :
    quadraticOrbitStripComplexInverse quadraticOrbitRhoStar
      (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) =
      (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts le_rfl rhoStar_lt_two
  obtain ⟨hφa, -, -, -⟩ :=
    critical_values le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
  rw [quadraticOrbitStripComplexInverse_ofReal hρ0.le rhoStar_lt_two, hφa]

/-- `(φ(z) - τ) / (z - a)³ → φ'''(a) / 6` for the complex `φ` at `ρ_*`. -/
private lemma strip_cubic_limit :
    Tendsto (fun z => (quadraticOrbitStripComplexInverse quadraticOrbitRhoStar z -
        (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ : ℝ) : ℂ)) /
        (z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3)
      (𝓝[≠] (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ))
      (𝓝 (((4 / (4 - quadraticOrbitRhoStar ^ 2) : ℝ) : ℂ) / 6)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, h⟩ := strip_two_point (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr), self_mem_nhdsWithin]
    with z hz (hza : z ≠ _)
  have key := h z hz _ (Metric.mem_ball_self hr)
  rw [strip_phi_critical, sub_self, zero_pow three_ne_zero, sub_zero, norm_zero,
    max_eq_left (norm_nonneg _)] at key
  have hz0 : z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar ≠ 0 := sub_ne_zero.2 hza
  have hn := norm_pos_iff.2 hz0
  have e0 : ∀ X L D : ℂ, D ≠ 0 → X / D - L = (X - L * D) / D := fun X L D hD => by
    field_simp
  rw [dist_eq_norm, e0 _ _ _ (pow_ne_zero 3 hz0), norm_div, norm_pow,
    div_lt_iff₀ (pow_pos hn 3)]
  have e : ε / 2 * ‖z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar‖ ^ 2 *
      ‖z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar‖ =
        ε / 2 * ‖z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar‖ ^ 3 := by ring
  rw [mul_comm _ (_ ^ 3)] at key ⊢
  nlinarith [pow_pos hn 3]

open scoped Classical in
/-- `ψ(z) = (φ(z) - τ) / (z - a)³`, extended by `φ'''(a) / 6` at `z = a`. -/
private def stripPsi (z : ℂ) : ℂ :=
  if z = quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar then
    ((4 / (4 - quadraticOrbitRhoStar ^ 2) : ℝ) : ℂ) / 6
  else (quadraticOrbitStripComplexInverse quadraticOrbitRhoStar z -
      (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ : ℝ) : ℂ)) /
      (z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3

/-- `ψ` is holomorphic near `a` (removable singularity) and `φ - τ = (z - a)³ ψ`. -/
private lemma stripPsi_facts :
    ∃ r > 0, DifferentiableOn ℂ stripPsi
        (Metric.ball (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ) r) ∧
      (∀ z, quadraticOrbitStripComplexInverse quadraticOrbitRhoStar z -
        (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ : ℝ) : ℂ) =
          (z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3 * stripPsi z) ∧
      stripPsi (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) =
        ((4 / (4 - quadraticOrbitRhoStar ^ 2) : ℝ) : ℂ) / 6 := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts le_rfl rhoStar_lt_two
  have hρ2 := rhoStar_lt_two
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_stripDomain quadraticOrbitRhoStar)
    (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)
    (ofReal_mem_stripDomain hρ0.le hρ2 _)
  have hψa : stripPsi (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) =
      ((4 / (4 - quadraticOrbitRhoStar ^ 2) : ℝ) : ℂ) / 6 := by simp [stripPsi]
  have hψne : ∀ z, z ≠ (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ) →
      stripPsi z = (quadraticOrbitStripComplexInverse quadraticOrbitRhoStar z -
        (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ : ℝ) : ℂ)) /
        (z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3 := fun z hz => by
    simp [stripPsi, hz]
  refine ⟨r₀, hr₀, ?_, fun z => ?_, hψa⟩
  · refine (differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds _ hr₀)).1 ⟨fun z hz => ?_, ?_⟩
    · have hza : z ≠ _ := hz.2
      have hd : DifferentiableAt ℂ (fun z => (quadraticOrbitStripComplexInverse
          quadraticOrbitRhoStar z -
            (((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ : ℝ) : ℂ)) /
          (z - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3) z :=
        ((hasDerivAt_stripPhi hρ0.le hρ2 (hball hz.1)).differentiableAt.sub_const _).div
          ((differentiableAt_id.sub_const _).pow 3) (pow_ne_zero 3 (sub_ne_zero.2 hza))
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [eventually_ne_nhds hza] with w hw
      exact hψne w hw
    · refine continuousWithinAt_compl_self.1 ?_
      rw [ContinuousWithinAt, hψa]
      refine strip_cubic_limit.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ _)
      exact (hψne w hw).symm
  · by_cases hz : z = (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)
    · rw [hz, strip_phi_critical, sub_self, sub_self, zero_pow three_ne_zero, zero_mul]
    · rw [hψne z hz]
      field_simp [sub_ne_zero.2 hz]


/-- `ω₊³ = 1` and `ω₋³ = -1` for `ω₊ = -1 / 2 - (√3 / 2) i` and `ω₋ = 1 / 2 - (√3 / 2) i`. -/
private lemma cubeRootUnit_cube :
    (-1 / 2 - √3 / 2 * I : ℂ) ^ 3 = 1 ∧ (1 / 2 - √3 / 2 * I : ℂ) ^ 3 = -1 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor
  · linear_combination (-(3 * (√3 : ℂ) ^ 2 / 8) - ((√3 : ℂ) ^ 3 / 8) * I) * I_sq +
      (3 / 8 + (√3 : ℂ) / 8 * I) * h3
  · linear_combination ((3 * (√3 : ℂ) ^ 2 / 8) - ((√3 : ℂ) ^ 3 / 8) * I) * I_sq +
      (-3 / 8 + (√3 : ℂ) / 8 * I) * h3

/-- **Existence of the lower branch at `ρ_*` (issue #2114, §5).**  At `ρ = ρ_*`, with
`φ = quadraticOrbitStripComplexInverse ρ_*`, `a = quadraticOrbitStripCriticalPoint ρ_*` and
`τ = 1 / b(ρ_*)`, there is a branch `u` of solutions of `φ(u(y)) = y` with `Im u(y) < 0` for
`y ≠ τ` near `τ` and `u(y) → a` as `y → τ`.  It is `u(y) = h⁻¹(ω(y) |y - τ|^{1/3})`, where `h` is
a holomorphic cube root of `φ - τ` at `a` (`φ - τ = h³`, `h'(a) ≠ 0`) and `ω(y)` is the cube root
of `sign (y - τ)` in the lower half-plane. -/
theorem exists_stripComplexInverse_lowerBranch :
    ∃ u : ℝ → ℂ, Tendsto u (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
        (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)) ∧
      ∀ᶠ y in 𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹, (u y).im < 0 ∧
        quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y := by
  obtain ⟨r, hr, hdiff, hfac, hψa⟩ := stripPsi_facts
  have hpos := rhoStar_sq_lt_four
  obtain ⟨hp3, hm3⟩ := cubeRootUnit_cube
  set a : ℂ := (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ) with hadef
  set τ : ℝ := (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ with hτdef
  set φ := quadraticOrbitStripComplexInverse quadraticOrbitRhoStar with hφdef
  set L : ℝ := 4 / (4 - quadraticOrbitRhoStar ^ 2) / 6 with hLdef
  have hL : 0 < L := by positivity
  have hψa' : stripPsi a = (L : ℂ) := by
    rw [hψa, hLdef]
    push_cast
    ring
  have hslit : stripPsi a ∈ slitPlane := by
    rw [hψa']
    exact ofReal_mem_slitPlane.2 hL
  have hU : IsOpen (Metric.ball a r ∩ stripPsi ⁻¹' slitPlane) :=
    hdiff.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_slitPlane
  have haU : a ∈ Metric.ball a r ∩ stripPsi ⁻¹' slitPlane := ⟨Metric.mem_ball_self hr, hslit⟩
  have hψd : ∀ z ∈ Metric.ball a r, DifferentiableAt ℂ stripPsi z := fun z hz =>
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  -- the holomorphic cube root `h` of `φ - τ`
  set h : ℂ → ℂ := fun z => (z - a) * stripPsi z ^ (3 : ℂ)⁻¹ with hhdef
  have hdU : DifferentiableOn ℂ h (Metric.ball a r ∩ stripPsi ⁻¹' slitPlane) := fun z hz =>
    ((differentiableAt_id.sub_const a).mul
      ((hψd z hz.1).cpow_const hz.2)).differentiableWithinAt
  have hda : HasDerivAt h (stripPsi a ^ (3 : ℂ)⁻¹) a := by
    have := ((hasDerivAt_id' a).sub_const a).mul
      ((hψd a haU.1).hasDerivAt.cpow_const (c := (3 : ℂ)⁻¹) hslit)
    exact this.congr_deriv (by simp)
  have hstrict : HasStrictDerivAt h (stripPsi a ^ (3 : ℂ)⁻¹) a := by
    have := (hdU.analyticAt (hU.mem_nhds haU)).hasStrictDerivAt
    rwa [hda.deriv] at this
  have hd : stripPsi a ^ (3 : ℂ)⁻¹ = ((L ^ (3⁻¹ : ℝ) : ℝ) : ℂ) := by
    rw [hψa', ofReal_cpow hL.le]
    push_cast
    rfl
  have hd0 : stripPsi a ^ (3 : ℂ)⁻¹ ≠ 0 := by
    rw [hd]
    exact ofReal_ne_zero.2 (Real.rpow_pos_of_pos hL _).ne'
  have ha0 : h a = 0 := by simp [hhdef]
  have hright := hstrict.eventually_right_inverse hd0
  have hleft := hstrict.eventually_left_inverse hd0
  have hgd := hstrict.to_localInverse hd0
  set g := hstrict.localInverse h _ a hd0 with hgdef
  have hg0 : g 0 = a := by
    have := hleft.self_of_nhds
    rwa [ha0] at this
  rw [ha0] at hright
  have hgd' : HasStrictDerivAt g (stripPsi a ^ (3 : ℂ)⁻¹)⁻¹ 0 := ha0 ▸ hgd
  have hcube : ∀ z ∈ Metric.ball a r ∩ stripPsi ⁻¹' slitPlane, φ z - τ = h z ^ 3 :=
    fun z _ => by
      have hc := cpow_nat_inv_pow (stripPsi z) (n := 3) (by norm_num)
      push_cast at hc
      change _ = ((z - a) * stripPsi z ^ (3 : ℂ)⁻¹) ^ 3
      rw [mul_pow, hc, hfac z]
  -- the branch `k(y) = ω(y) |y - τ|^{1/3}` of `(y - τ)^{1/3}` in the lower half-plane
  set ℓ : ℝ → ℝ := fun y => |y - τ| ^ (1 / 3 : ℝ) with hℓdef
  set ω : ℝ → ℂ := fun y => if τ < y then -1 / 2 - √3 / 2 * I else 1 / 2 - √3 / 2 * I
    with hωdef
  set k : ℝ → ℂ := fun y => ω y * (ℓ y : ℂ) with hkdef
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hℓ3 : ∀ y, ℓ y ^ 3 = |y - τ| := fun y => by
    simp only [hℓdef]
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (abs_nonneg _) three_ne_zero
  have hk3 : ∀ y, k y ^ 3 = (y : ℂ) - τ := fun y => by
    have hℓ3C : ((ℓ y : ℂ)) ^ 3 = ((|y - τ| : ℝ) : ℂ) := by exact_mod_cast hℓ3 y
    simp only [hkdef, mul_pow]
    rw [hℓ3C]
    simp only [hωdef]
    split_ifs with hy
    · rw [hp3, one_mul, abs_of_pos (sub_pos.2 hy)]
      push_cast
      ring
    · rw [hm3, abs_of_nonpos (by linarith)]
      push_cast
      ring
  have hℓpos : ∀ y, y ≠ τ → 0 < ℓ y := fun y hy =>
    Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hy)) _
  have hωim : ∀ y, (ω y).im = -(√3 / 2) := fun y => by
    simp only [hωdef]
    split_ifs <;> simp
  have hωn : ∀ y, ‖ω y‖ ≤ 2 := fun y => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hre : |(ω y).re| = 1 / 2 := by
      simp only [hωdef]
      split_ifs <;> norm_num
    rw [hre, hωim, abs_neg, abs_of_pos (by positivity)]
    nlinarith
  have hℓ0 : Tendsto ℓ (𝓝 τ) (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => |y - τ|) (𝓝 τ) (𝓝 0) := by
      have := ((continuous_sub_right τ).abs).tendsto τ
      simpa using this
    have h2 :=
      (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp h1
    rwa [Real.zero_rpow (by norm_num)] at h2
  have hk0 : Tendsto k (𝓝[≠] τ) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun y => 2 * ℓ y) (fun y => ?_) ?_
    · simp only [hkdef]
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right (hωn y) (Real.rpow_nonneg (abs_nonneg _) _)
    · simpa using (hℓ0.const_mul 2).mono_left nhdsWithin_le_nhds
  have hkne : ∀ y, y ≠ τ → k y ≠ 0 := fun y hy => by
    simp only [hkdef]
    refine mul_ne_zero (fun h0 => ?_) (ofReal_ne_zero.2 (hℓpos y hy).ne')
    have := hωim y
    rw [h0, zero_im] at this
    linarith
  have hk0' : Tendsto k (𝓝[≠] τ) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨hk0, by filter_upwards [self_mem_nhdsWithin] with y hy; exact hkne y hy⟩
  have hgk : Tendsto (fun y => g (k y)) (𝓝[≠] τ) (𝓝 a) := by
    have := (HasStrictDerivAt.hasDerivAt hgd').continuousAt.tendsto.comp hk0
    rwa [hg0] at this
  refine ⟨fun y => g (k y), hgk, ?_⟩
  -- the slope `(g(k) - a) / k → 1 / h'(a) = c₀ > 0`
  set c₀ : ℝ := (L ^ (3⁻¹ : ℝ))⁻¹ with hc₀
  have hc₀pos : 0 < c₀ := inv_pos.2 (Real.rpow_pos_of_pos hL _)
  have hslope : Tendsto (fun y => (g (k y) - a) / k y) (𝓝[≠] τ) (𝓝 (c₀ : ℂ)) := by
    have := (hasDerivAt_iff_tendsto_slope.1 (HasStrictDerivAt.hasDerivAt hgd')).comp hk0'
    rw [hd, ← ofReal_inv] at this
    refine this.congr fun y => ?_
    simp only [Function.comp_apply, slope_def_field, hg0, sub_zero]
  have hslope' : ∀ᶠ y in 𝓝[≠] τ, ‖(g (k y) - a) / k y - c₀‖ < c₀ * √3 / 4 := by
    filter_upwards [hslope.eventually_mem
      (Metric.ball_mem_nhds (c₀ : ℂ) (show (0 : ℝ) < c₀ * √3 / 4 by positivity))] with y hy
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  filter_upwards [hslope', hgk.eventually_mem (hU.mem_nhds haU), hk0.eventually hright,
    self_mem_nhdsWithin] with y hsl hyU hyr (hyτ : y ≠ τ)
  refine ⟨?_, ?_⟩
  · have hsk : g (k y) - a = (g (k y) - a) / k y * ω y * ℓ y := by
      rw [mul_assoc, ← (show k y = ω y * (ℓ y : ℂ) from rfl), div_mul_cancel₀ _ (hkne y hyτ)]
    have him : (g (k y)).im = ((g (k y) - a) / k y * ω y).im * ℓ y := by
      have := congrArg im hsk
      rwa [sub_im, hadef, ofReal_im, sub_zero, im_mul_ofReal] at this
    have hbound : ((g (k y) - a) / k y * ω y).im < 0 := by
      have e : (g (k y) - a) / k y * ω y =
          (c₀ : ℂ) * ω y + ((g (k y) - a) / k y - c₀) * ω y := by ring
      rw [e, add_im, im_ofReal_mul, hωim]
      have h1 : |(((g (k y) - a) / k y - c₀) * ω y).im| ≤ ‖(g (k y) - a) / k y - c₀‖ * 2 :=
        (abs_im_le_norm _).trans (by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hωn y) (norm_nonneg _))
      have h2 := le_abs_self (((g (k y) - a) / k y - c₀) * ω y).im
      nlinarith
    rw [him]
    exact mul_neg_of_neg_of_pos hbound (hℓpos y hyτ)
  · have := hcube _ hyU
    rw [hyr, hk3] at this
    linear_combination this


/-- **The lower solution at `ρ_*` and its cube-root law (issue #2114, §5).**  At `ρ = ρ_*` there
is a branch `u` of solutions of `φ(u(y)) = y`, `φ = quadraticOrbitStripComplexInverse ρ_*`, with
`Im u(y) < 0` and `u(y) → a = quadraticOrbitStripCriticalPoint ρ_*` as `y → τ = 1 / b(ρ_*)`, and
every such branch satisfies `Im u(y) / |y - τ|^{1/3} → -(√3 / 2) c`, `c = (3 δ² / 2)^{1/3}`,
`δ² = 4 - ρ_*²`. -/
theorem exists_stripComplexInverse_lowerBranch_tendsto_im :
    ∃ u : ℝ → ℂ, Tendsto u (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
        (𝓝 (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar : ℂ)) ∧
      (∀ᶠ y in 𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹, (u y).im < 0 ∧
        quadraticOrbitStripComplexInverse quadraticOrbitRhoStar (u y) = y) ∧
      Tendsto (fun y => (u y).im /
          |y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹| ^ (1 / 3 : ℝ))
        (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
        (𝓝 (-(√3 / 2) * (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ))) := by
  obtain ⟨u, hu, hsol⟩ := exists_stripComplexInverse_lowerBranch
  exact ⟨u, hu, hsol, tendsto_im_div_rpow_of_stripComplexInverse hu hsol⟩

end RealRooted
