/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.Legendre.Basic
public import RealRooted.NarayanaTransformation.Coefficients
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
public import Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.Legendre.CubicCentral
import RealRooted.Legendre.CubicEnergy
import RealRooted.Legendre.CubicLowering
import RealRooted.Legendre.CubicNarayana
import RealRooted.Legendre.CubicSections
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Legendre polynomials on `[-1, 1]`

`legendreReal n` is the Legendre polynomial `Pₙ` with `Pₙ(1) = 1`, defined from Mathlib's shifted
Legendre polynomial by the affine change of variable `x ↦ (1 - x) / 2`.  We transfer the
three-term recurrence, the derivative identities and the differential equation from the shifted
family and prove two classical inequalities:

* `legendreReal_wronskian_pos`: the Christoffel--Darboux Wronskian
  `Pₙ Pₙ₊₁' - Pₙ' Pₙ₊₁` is positive on `ℝ`;
* `legendreReal_turan_pos`: Turán's inequality `Pₙ₊₁² - Pₙ₊₂ Pₙ > 0` on `(-1, 1)`.

We also identify the type `B` Narayana polynomial `∑ₖ C(n, k)² tᵏ` with the Möbius transform
`(1 - t)ⁿ Pₙ((1 + t) / (1 - t))`.

The two inequalities follow Section 3 of Khaled Abdelli's preprint on the genus-zero two-point
monotone Hurwitz numbers, formalized in the MIT-licensed file `MonotoneHurwitz02.lean` of
https://github.com/1khvled/monotone-hurwitz-02, commit
`d44eb57277216d0b13654f7314c8e86175930d89`; they are used for Conjectures 3.13 and 3.14 of
Coulter--Do--Moskovsky, arXiv:2308.04015.  The Wronskian recursion and the critical-point form of
the Turán argument here are shorter variants of the source proofs.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The Legendre polynomial `Pₙ` on `[-1, 1]`, normalized by `Pₙ(1) = 1`.  Mathlib's shifted
Legendre polynomial `Polynomial.shiftedLegendre n` is `Pₙ(1 - 2y)`; we compose it with
`x ↦ (1 - x) / 2`. -/
def legendreReal (n : ℕ) : ℝ[X] :=
  (shiftedLegendreReal n).comp (C (-2⁻¹) * X + C 2⁻¹)

private theorem eval_legendreReal (n : ℕ) (x : ℝ) :
    (legendreReal n).eval x = (shiftedLegendreReal n).eval ((1 - x) / 2) := by
  rw [legendreReal, eval_comp]
  congr 1
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem eval_derivative_legendreReal (n : ℕ) (x : ℝ) :
    (legendreReal n).derivative.eval x =
      -2⁻¹ * (shiftedLegendreReal n).derivative.eval ((1 - x) / 2) := by
  rw [legendreReal, derivative_comp, eval_mul, eval_comp]
  simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C, eval_add,
    eval_mul, eval_X]
  ring_nf

private theorem eval_derivative_derivative_legendreReal (n : ℕ) (x : ℝ) :
    (legendreReal n).derivative.derivative.eval x =
      4⁻¹ * (shiftedLegendreReal n).derivative.derivative.eval ((1 - x) / 2) := by
  rw [legendreReal, derivative_comp, derivative_mul, derivative_comp]
  simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, zero_mul, zero_add,
    eval_mul, eval_C, eval_comp, eval_add, eval_X]
  ring_nf

/-- `P₀ = 1`. -/
@[simp] theorem legendreReal_zero : legendreReal 0 = 1 := by
  simp [legendreReal]

/-- `P₁ = X`. -/
@[simp] theorem legendreReal_one : legendreReal 1 = X := by
  refine Polynomial.funext fun x => ?_
  rw [eval_legendreReal, shiftedLegendreReal_one]
  simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]
  ring

/-- The degree of `Pₙ` is `n`. -/
@[simp] theorem legendreReal_natDegree (n : ℕ) : (legendreReal n).natDegree = n := by
  rw [legendreReal, natDegree_comp, shiftedLegendreReal_natDegree, natDegree_linear (by norm_num),
    mul_one]

/-- `Pₙ` has positive leading coefficient `C(2n, n) / 2ⁿ`. -/
theorem legendreReal_hasPosLeadingCoeff (n : ℕ) : HasPosLeadingCoeff (legendreReal n) := by
  have hq : (C (-2⁻¹ : ℝ) * X + C 2⁻¹).natDegree ≠ 0 := by
    rw [natDegree_linear (by norm_num)]
    norm_num
  rw [HasPosLeadingCoeff, legendreReal, leadingCoeff_comp hq, shiftedLegendreReal_leadingCoeff,
    shiftedLegendreReal_natDegree, leadingCoeff_linear (by norm_num), mul_comm ((-1 : ℝ) ^ n),
    mul_assoc, ← mul_pow, show (-1 : ℝ) * -2⁻¹ = 2⁻¹ by norm_num]
  exact mul_pos (by exact_mod_cast Nat.choose_pos (by lia)) (by positivity)

/-- `Pₙ(1) = 1`. -/
@[simp] theorem legendreReal_eval_one (n : ℕ) : (legendreReal n).eval 1 = 1 := by
  rw [eval_legendreReal, sub_self, zero_div, ← coeff_zero_eq_eval_zero, coeff_shiftedLegendreReal,
    coeff_shiftedLegendre]
  simp

/-- Parity: `Pₙ(-x) = (-1)ⁿ Pₙ(x)`. -/
theorem legendreReal_eval_neg (n : ℕ) (x : ℝ) :
    (legendreReal n).eval (-x) = (-1) ^ n * (legendreReal n).eval x := by
  have hS (y : ℝ) : (shiftedLegendreReal n).eval y = aeval y (shiftedLegendre n) := by
    rw [shiftedLegendreReal, ← algebraMap_int_eq, eval_map_algebraMap]
  rw [eval_legendreReal, eval_legendreReal, hS, hS, shiftedLegendre_eval_symm]
  congr 3
  ring

/-- Parity of `Pₙ` as a polynomial identity. -/
theorem legendreReal_comp_neg_X (n : ℕ) :
    (legendreReal n).comp (-X) = C ((-1) ^ n) * legendreReal n :=
  Polynomial.funext fun x => by simp [legendreReal_eval_neg]

/-- Bonnet's three-term recurrence `(n + 2) Pₙ₊₂ = (2n + 3) x Pₙ₊₁ - (n + 1) Pₙ`. -/
theorem legendreReal_succ_succ (n : ℕ) :
    C ((n : ℝ) + 2) * legendreReal (n + 2) =
      C (2 * (n : ℝ) + 3) * X * legendreReal (n + 1) - C ((n : ℝ) + 1) * legendreReal n := by
  refine Polynomial.funext fun x => ?_
  have h := congrArg (eval ((1 - x) / 2)) (LegendrePerturbation.shiftedLegendreReal_recurrence n)
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_ofNat] at h
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_legendreReal]
  linear_combination h

/-- The lowering identity `(1 - x²) Pₙ' = (n + 1) (x Pₙ - Pₙ₊₁)`. -/
theorem one_sub_X_sq_mul_derivative_legendreReal (n : ℕ) :
    (1 - X ^ 2) * (legendreReal n).derivative =
      C ((n : ℝ) + 1) * (X * legendreReal n - legendreReal (n + 1)) := by
  refine Polynomial.funext fun x => ?_
  have h := congrArg (eval ((1 - x) / 2)) (LegendrePerturbation.shiftedLegendreReal_raise n)
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_ofNat] at h
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one, eval_legendreReal,
    eval_derivative_legendreReal]
  linear_combination h

/-- The raising identity `(1 - x²) Pₙ₊₁' = (n + 1) (Pₙ - x Pₙ₊₁)`. -/
theorem one_sub_X_sq_mul_derivative_legendreReal_succ (n : ℕ) :
    (1 - X ^ 2) * (legendreReal (n + 1)).derivative =
      C ((n : ℝ) + 1) * (legendreReal n - X * legendreReal (n + 1)) := by
  refine Polynomial.funext fun x => ?_
  have h := congrArg (eval ((1 - x) / 2)) (LegendrePerturbation.shiftedLegendreReal_lower n)
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_ofNat] at h
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one, eval_legendreReal,
    eval_derivative_legendreReal]
  linear_combination -h

/-- Legendre's differential equation `(1 - x²) Pₙ'' - 2 x Pₙ' + n (n + 1) Pₙ = 0`. -/
theorem legendreReal_differential_equation (n : ℕ) :
    (1 - X ^ 2) * (legendreReal n).derivative.derivative - 2 * X * (legendreReal n).derivative +
      C ((n : ℝ) * (n + 1)) * legendreReal n = 0 := by
  refine Polynomial.funext fun x => ?_
  have h := congrArg (eval ((1 - x) / 2))
    (LegendrePerturbation.shiftedLegendreReal_differential_equation n)
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_ofNat, eval_zero] at h
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one, eval_ofNat,
    eval_zero, eval_legendreReal, eval_derivative_legendreReal,
    eval_derivative_derivative_legendreReal]
  linear_combination h

/-! ### Christoffel--Darboux positivity -/

/-- The Christoffel--Darboux recursion
`(n + 2) W(Pₙ₊₁, Pₙ₊₂) = (2n + 3) Pₙ₊₁² + (n + 1) W(Pₙ, Pₙ₊₁)` for the Wronskians. -/
private theorem legendreReal_wronskian_succ (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 2) * (wronskian (legendreReal (n + 1)) (legendreReal (n + 2))).eval x =
      (2 * (n : ℝ) + 3) * (legendreReal (n + 1)).eval x ^ 2 +
        ((n : ℝ) + 1) * (wronskian (legendreReal n) (legendreReal (n + 1))).eval x := by
  have hr := congrArg (eval x) (legendreReal_succ_succ n)
  have hd := congrArg (fun p => p.derivative.eval x) (legendreReal_succ_succ n)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at hr
  simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_add, eval_mul, eval_sub, eval_C, eval_X] at hd
  simp only [wronskian, eval_mul, eval_sub]
  linear_combination (legendreReal (n + 1)).eval x * hd -
    (legendreReal (n + 1)).derivative.eval x * hr

/-- **Christoffel--Darboux positivity**: the Wronskian `Pₙ Pₙ₊₁' - Pₙ' Pₙ₊₁` of consecutive
Legendre polynomials is positive on the whole real line.  Equivalently
`(n + 1) W(Pₙ, Pₙ₊₁) = ∑_{k ≤ n} (2k + 1) Pₖ²` (Szegő, *Orthogonal polynomials*, §3.2); here we
use the one-step form of this identity. -/
theorem legendreReal_wronskian_pos (n : ℕ) (x : ℝ) :
    0 < (wronskian (legendreReal n) (legendreReal (n + 1))).eval x := by
  induction n with
  | zero => simp [wronskian]
  | succ n ih =>
    have h := legendreReal_wronskian_succ n x
    have h0 : 0 ≤ (2 * (n : ℝ) + 3) * (legendreReal (n + 1)).eval x ^ 2 := by positivity
    have h1 : 0 < ((n : ℝ) + 1) * (wronskian (legendreReal n) (legendreReal (n + 1))).eval x :=
      mul_pos (by positivity) ih
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2) hle]

/-! ### Turán's inequality -/

/-- The Turán quotient `Pₙ₊₁² - x Pₙ₊₁ Pₙ₊₁' / λ + (1 - x²) Pₙ₊₁'² / λ`, `λ = (n + 1)(n + 2)`. -/
private def turanQuotient (n : ℕ) : ℝ[X] :=
  legendreReal (n + 1) ^ 2 -
    C (((n : ℝ) + 1) * (n + 2))⁻¹ * X * legendreReal (n + 1) * (legendreReal (n + 1)).derivative +
    C (((n : ℝ) + 1) * (n + 2))⁻¹ * (1 - X ^ 2) * (legendreReal (n + 1)).derivative ^ 2

/-- The Turán expression factors as `Pₙ₊₁² - Pₙ₊₂ Pₙ = (1 - x²) Qₙ`. -/
private theorem turan_eq_mul_turanQuotient (n : ℕ) (x : ℝ) :
    (legendreReal (n + 1)).eval x ^ 2 - (legendreReal (n + 2)).eval x * (legendreReal n).eval x =
      (1 - x ^ 2) * (turanQuotient n).eval x := by
  have h1 := congrArg (eval x) (one_sub_X_sq_mul_derivative_legendreReal_succ n)
  have h2 := congrArg (eval x) (one_sub_X_sq_mul_derivative_legendreReal (n + 1))
  simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at h1 h2
  simp only [turanQuotient, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  push_cast at h2
  have hc : (((n : ℝ) + 1) * (n + 2))⁻¹ * (((n : ℝ) + 1) * (n + 2)) = 1 :=
    inv_mul_cancel₀ (by positivity)
  set c := (((n : ℝ) + 1) * (n + 2))⁻¹
  set p := (legendreReal (n + 1)).eval x
  set d := (legendreReal (n + 1)).derivative.eval x
  linear_combination c * ((n : ℝ) + 2) * (legendreReal (n + 2)).eval x * h1 -
    c * ((1 - x ^ 2) * d + ((n : ℝ) + 1) * x * p) * h2 -
    (x ^ 2 * p ^ 2 - (legendreReal (n + 2)).eval x * (legendreReal n).eval x) * hc

/-- The identity `(1 + x²) Qₙ = Pₙ₊₁² + (1 - x²) Pₙ₊₁'² / λ + x (1 - x²) Qₙ'`. -/
private theorem turanQuotient_identity (n : ℕ) (x : ℝ) :
    (1 + x ^ 2) * (turanQuotient n).eval x =
      (legendreReal (n + 1)).eval x ^ 2 +
        (((n : ℝ) + 1) * (n + 2))⁻¹ * (1 - x ^ 2) * (legendreReal (n + 1)).derivative.eval x ^ 2 +
        x * (1 - x ^ 2) * (turanQuotient n).derivative.eval x := by
  have hode := congrArg (eval x) (legendreReal_differential_equation (n + 1))
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_one, eval_X, eval_C, eval_ofNat,
    eval_zero] at hode
  push_cast at hode
  have hc : (((n : ℝ) + 1) * (n + 2))⁻¹ * (((n : ℝ) + 1) * (n + 2)) = 1 :=
    inv_mul_cancel₀ (by positivity)
  simp only [turanQuotient, derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_C, derivative_X, derivative_one, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X, eval_one, eval_zero]
  set c := (((n : ℝ) + 1) * (n + 2))⁻¹
  set p := (legendreReal (n + 1)).eval x
  set d := (legendreReal (n + 1)).derivative.eval x
  linear_combination (c * x ^ 2 * p - 2 * c * x * (1 - x ^ 2) * d) * hode -
    (x ^ 2 * p ^ 2 - 2 * x * (1 - x ^ 2) * p * d) * hc

/-- `Pₙ₊₁² + (1 - x²) Pₙ₊₁'² / λ` is positive on `[-1, 1]`. -/
private theorem turan_energy_pos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (legendreReal (n + 1)).eval x ^ 2 +
      (((n : ℝ) + 1) * (n + 2))⁻¹ * (1 - x ^ 2) * (legendreReal (n + 1)).derivative.eval x ^ 2 := by
  have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  by_cases hp : (legendreReal (n + 1)).eval x = 0
  · have hx1 : x ≠ 1 := by rintro rfl; simp at hp
    have hxm1 : x ≠ -1 := by rintro rfl; simp [legendreReal_eval_neg] at hp
    have hs' : 0 < 1 - x ^ 2 := by
      have := lt_of_le_of_ne hx.1 (Ne.symm hxm1)
      have := lt_of_le_of_ne hx.2 hx1
      nlinarith
    have hd : (legendreReal (n + 1)).derivative.eval x ≠ 0 := by
      intro hd
      have hW := legendreReal_wronskian_pos n x
      simp [wronskian, hp, hd] at hW
    rw [hp]
    positivity
  · have hp' : (legendreReal (n + 1)).eval x ≠ 0 := hp
    positivity

/-- The Turán quotient is positive on `[-1, 1]`: at a minimum `z` of `Qₙ` on `[-1, 1]`, the
term `z (1 - z²) Qₙ'(z)` of `turanQuotient_identity` vanishes. -/
private theorem turanQuotient_pos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (turanQuotient n).eval x := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
    (Set.nonempty_Icc.2 (by norm_num)) (turanQuotient n).continuous.continuousOn
  refine lt_of_lt_of_le ?_ (hmin hx)
  have hcrit : z * (1 - z ^ 2) * (turanQuotient n).derivative.eval z = 0 := by
    rcases eq_or_lt_of_le hz.1 with h | h
    · simp [← h]
    rcases eq_or_lt_of_le hz.2 with h' | h'
    · simp [h']
    have hloc : IsLocalMin (fun t => (turanQuotient n).eval t) z :=
      hmin.isLocalMin (Icc_mem_nhds h h')
    rw [hloc.hasDerivAt_eq_zero ((turanQuotient n).hasDerivAt z), mul_zero]
  have hid := turanQuotient_identity n z
  have hE := turan_energy_pos n hz
  nlinarith [sq_nonneg z]

/-- **Turán's inequality** for the Legendre polynomials (Turán 1950; Szegő 1948, *On an inequality
of P. Turán concerning Legendre polynomials*): `Pₙ₊₁(x)² - Pₙ₊₂(x) Pₙ(x) > 0` for `-1 < x < 1`. -/
theorem legendreReal_turan_pos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < (legendreReal (n + 1)).eval x ^ 2 -
      (legendreReal (n + 2)).eval x * (legendreReal n).eval x := by
  rw [turan_eq_mul_turanQuotient]
  have hs : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_pos hs (turanQuotient_pos n ⟨hx.1.le, hx.2.le⟩)

/-! ### Type `B` Narayana polynomials -/

/-- `P_n(x)` is the shifted Legendre polynomial at `(1 - x) / 2`, as a Möbius transform with
`c = 0`. -/
private theorem legendreReal_eq_mobiusTransform (n : ℕ) :
    legendreReal n = mobiusTransform n (-2⁻¹) 2⁻¹ 0 1 (shiftedLegendreReal n) := by
  refine Polynomial.funext fun x => ?_
  rw [eval_mobiusTransform _ _ _ _ _ (shiftedLegendreReal_natDegree n).le (by simp), legendreReal,
    eval_comp]
  simp

/-- The type `B` Narayana polynomial `narayanaPolynomial 0 n = ∑ₖ C(n, k)² tᵏ` is the Möbius
transform `(1 - t)ⁿ Pₙ((1 + t) / (1 - t))` of the Legendre polynomial. -/
theorem narayanaPolynomial_zero_eq_mobiusTransform (n : ℕ) :
    narayanaPolynomial 0 n = mobiusTransform n 1 1 (-1) 1 (legendreReal n) := by
  have hB := natDegree_narayanaPolynomial_le 0 n
  have hS : shiftedLegendreReal n =
      mobiusTransform n (-1) 0 (-1) 1 (narayanaPolynomial 0 n) := by
    rw [← LegendrePerturbation.transformedSection_zero, LegendrePerturbation.transformedSection,
      LegendrePerturbation.binomialSection_zero_eq_narayanaPolynomial]
    simp
  rw [legendreReal_eq_mobiusTransform,
    mobiusTransform_mobiusTransform _ _ _ _ _ _ _ _ _ (shiftedLegendreReal_natDegree n).le, hS,
    show (-2⁻¹ * 1 + 2⁻¹ * -1 : ℝ) = -1 by norm_num, show (-2⁻¹ * 1 + 2⁻¹ * 1 : ℝ) = 0 by norm_num,
    show (0 * 1 + 1 * -1 : ℝ) = -1 by norm_num, show (0 * 1 + 1 * 1 : ℝ) = 1 by norm_num,
    mobiusTransform_mobiusTransform _ _ _ _ _ _ _ _ _ hB]
  norm_num
  exact (mobiusTransform_one_zero_zero_one n hB).symm

end RealRooted
