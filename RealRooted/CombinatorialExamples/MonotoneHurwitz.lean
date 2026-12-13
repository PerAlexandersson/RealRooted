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

public import RealRooted.Legendre.Unshifted
public import RealRooted.RootLocation.Basic
public import RealRooted.SimpleRoots
import RealRooted.Derivative.Algebra
import RealRooted.Derivative.Interlacing
import RealRooted.DerivativeRecurrence.EndpointWindow
import RealRooted.Interlacing.MobiusTransform
import RealRooted.MaWang.Strong
import RealRooted.RootLocation.Mobius
import Mathlib.Tactic

/-!
# Genus-zero two-point deformed monotone Hurwitz numbers

Coulter, Do and Moskovsky (arXiv:2308.04015, Conjectures 3.13 and 3.14) conjectured that the
deformed monotone Hurwitz numbers `H^t_{g,n}(μ)` are real-rooted in `t` and that their roots
interlace strictly when one part `μᵢ` increases.  Khaled Abdelli proved the case
`(g, n) = (0, 2)`.  This module ports his MIT-licensed formalization, file
`src/MonotoneHurwitz02.lean` of https://github.com/1khvled/monotone-hurwitz-02, commit
`d44eb57277216d0b13654f7314c8e86175930d89`, onto the RealRooted library.

Write `Pₙ = legendreReal n` and `μ₁ = a + 1`, `μ₂ = b + 1`.  The proof has three steps.

* The Legendre quotient `U_{a,b} = (P_{a+1} P_{b+1} - P_a P_b) / (x² - 1)` has degree `a + b`.
  At every root `x ∈ (-1, 1)` of `U_{a,b}`, the values `U_{a+1,b}(x)` and `U_{a,b}'(x)` have
  opposite signs (`legendreQuotient_eval_mul_derivative_neg`); the proof uses Christoffel--Darboux
  positivity and Turán's inequality.  The Ma--Wang criterion then gives `U_{a,b} ≺ U_{a+1,b}`
  and, by induction, that all roots are simple and lie in `(-1, 1)`.
* The Möbius transform `t ↦ (1 + t) / (1 - t)` maps `(-∞, 0)` onto `(-1, 1)` increasingly, and
  `∑ₖ C(n, k)² tᵏ = (1 - t)ⁿ Pₙ((1 + t) / (1 - t))`.  Hence
  `H^t_{0,2}(a + 1, b + 1) = t · 2 / (a + b + 2) · (1 - t)^{a+b} U_{a,b}((1 + t) / (1 - t))`.
* Real-rootedness, negativity of the roots and strict interlacing are transported through
  `Polynomial.mobiusTransform`.

The closed form `monotoneHurwitzPolynomial` is the model boundary of this formalization.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.MonotoneHurwitz

local notation "P" => legendreReal

/-! ### The Legendre quotient -/

private theorem monic_X_sq_sub_one : (X ^ 2 - 1 : ℝ[X]).Monic := by
  rw [← C_1]
  exact monic_X_pow_sub_C 1 two_ne_zero

private theorem natDegree_X_sq_sub_one : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
  rw [← C_1, natDegree_X_pow_sub_C]

/-- The Legendre quotient `U_{a,b} = (P_{a+1} P_{b+1} - P_a P_b) / (x² - 1)` of Abdelli's
preprint, a polynomial of degree `a + b` by `X_sq_sub_one_mul_legendreQuotient`. -/
def legendreQuotient (a b : ℕ) : ℝ[X] :=
  (P (a + 1) * P (b + 1) - P a * P b) /ₘ (X ^ 2 - 1)

private theorem X_sq_sub_one_dvd (a b : ℕ) : X ^ 2 - 1 ∣ P (a + 1) * P (b + 1) - P a * P b := by
  have h1 : X - C 1 ∣ P (a + 1) * P (b + 1) - P a * P b := by
    rw [dvd_iff_isRoot]
    simp
  have h2 : X - C (-1) ∣ P (a + 1) * P (b + 1) - P a * P b := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp only [eval_sub, eval_mul, legendreReal_eval_neg, legendreReal_eval_one]
    ring
  rw [show (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) by simp only [map_neg, map_one]; ring]
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (by norm_num))).mul_dvd h1 h2

/-- The defining identity `(x² - 1) U_{a,b} = P_{a+1} P_{b+1} - P_a P_b`. -/
theorem X_sq_sub_one_mul_legendreQuotient (a b : ℕ) :
    (X ^ 2 - 1) * legendreQuotient a b = P (a + 1) * P (b + 1) - P a * P b := by
  have h := modByMonic_add_div (P (a + 1) * P (b + 1) - P a * P b) (X ^ 2 - 1)
  rwa [(modByMonic_eq_zero_iff_dvd monic_X_sq_sub_one).2 (X_sq_sub_one_dvd a b), zero_add] at h

/-- `U_{a,b}` is symmetric in `a` and `b`. -/
theorem legendreQuotient_comm (a b : ℕ) : legendreQuotient a b = legendreQuotient b a := by
  rw [legendreQuotient, legendreQuotient, mul_comm (P (a + 1)), mul_comm (P a)]

private theorem eval_legendreQuotient (a b : ℕ) (x : ℝ) :
    (x ^ 2 - 1) * (legendreQuotient a b).eval x =
      (P (a + 1)).eval x * (P (b + 1)).eval x - (P a).eval x * (P b).eval x := by
  simpa using congrArg (eval x) (X_sq_sub_one_mul_legendreQuotient a b)

private theorem eval_derivative_legendreQuotient (a b : ℕ) (x : ℝ) :
    2 * x * (legendreQuotient a b).eval x +
        (x ^ 2 - 1) * (legendreQuotient a b).derivative.eval x =
      (P (a + 1)).derivative.eval x * (P (b + 1)).eval x +
        (P (a + 1)).eval x * (P (b + 1)).derivative.eval x -
        ((P a).derivative.eval x * (P b).eval x + (P a).eval x * (P b).derivative.eval x) := by
  have h := congrArg (fun p => p.derivative.eval x) (X_sq_sub_one_mul_legendreQuotient a b)
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, eval_add,
    eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_zero] at h
  norm_num at h
  linear_combination h

/-- `U_{a,b}(1) = (W(P_a, P_{a+1})(1) + W(P_b, P_{b+1})(1)) / 2 > 0`. -/
theorem legendreQuotient_eval_one_pos (a b : ℕ) : 0 < (legendreQuotient a b).eval 1 := by
  have h := eval_derivative_legendreQuotient a b 1
  have ha := legendreReal_wronskian_pos a 1
  have hb := legendreReal_wronskian_pos b 1
  simp only [wronskian, eval_sub, eval_mul, legendreReal_eval_one] at h ha hb
  norm_num at h
  linarith

private theorem legendreQuotient_comp_neg_X (a b : ℕ) :
    (legendreQuotient a b).comp (-X) = C ((-1) ^ (a + b)) * legendreQuotient a b := by
  refine mul_left_cancel₀ monic_X_sq_sub_one.ne_zero ?_
  have h := congrArg (fun p => p.comp (-X)) (X_sq_sub_one_mul_legendreQuotient a b)
  simp only [mul_comp, sub_comp, pow_comp, X_comp, one_comp, neg_sq, legendreReal_comp_neg_X] at h
  rw [h, mul_left_comm (X ^ 2 - 1 : ℝ[X]), X_sq_sub_one_mul_legendreQuotient]
  simp only [map_pow, map_neg, map_one]
  ring

/-- Parity: `U_{a,b}(-x) = (-1)^(a+b) U_{a,b}(x)`. -/
theorem legendreQuotient_eval_neg (a b : ℕ) (x : ℝ) :
    (legendreQuotient a b).eval (-x) = (-1) ^ (a + b) * (legendreQuotient a b).eval x := by
  simpa using congrArg (eval x) (legendreQuotient_comp_neg_X a b)

private theorem natDegree_leadingCoeff_legendreNumerator (a b : ℕ) :
    (P (a + 1) * P (b + 1) - P a * P b).natDegree = a + b + 2 ∧
      0 < (P (a + 1) * P (b + 1) - P a * P b).leadingCoeff := by
  have hne (n : ℕ) : P n ≠ 0 := (legendreReal_hasPosLeadingCoeff n).ne_zero
  have h1 : (P (a + 1) * P (b + 1)).natDegree = a + b + 2 := by
    rw [natDegree_mul (hne _) (hne _), legendreReal_natDegree, legendreReal_natDegree]
    lia
  have h2 : (P a * P b).natDegree < (P (a + 1) * P (b + 1)).natDegree := by
    rw [h1, natDegree_mul (hne _) (hne _), legendreReal_natDegree, legendreReal_natDegree]
    lia
  refine ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt h2, h1], ?_⟩
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h2), leadingCoeff_mul]
  exact mul_pos (legendreReal_hasPosLeadingCoeff _) (legendreReal_hasPosLeadingCoeff _)

/-- `U_{a,b}` has degree `a + b`. -/
theorem legendreQuotient_natDegree (a b : ℕ) : (legendreQuotient a b).natDegree = a + b := by
  rw [legendreQuotient, natDegree_divByMonic _ monic_X_sq_sub_one,
    (natDegree_leadingCoeff_legendreNumerator a b).1, natDegree_X_sq_sub_one]
  lia

/-- `U_{a,b}` has positive leading coefficient. -/
theorem legendreQuotient_hasPosLeadingCoeff (a b : ℕ) :
    HasPosLeadingCoeff (legendreQuotient a b) := by
  have h := congrArg leadingCoeff (X_sq_sub_one_mul_legendreQuotient a b)
  rw [leadingCoeff_monic_mul monic_X_sq_sub_one] at h
  rw [HasPosLeadingCoeff, h]
  exact (natDegree_leadingCoeff_legendreNumerator a b).2

/-! ### The sign flip -/

/-- The sign flip when `P_{a+1}(x) ≠ 0`, in terms of the values `p_k = P_k(x)`, `d_k = P_k'(x)`,
`s = x² - 1`, `F = U_{a+1,b}(x)` and `U' = U_{a,b}'(x)`. -/
private theorem sign_flip_of_ne_zero {s F U' pa pa1 pa2 pb pb1 da da1 db db1 : ℝ}
    (hpa1 : pa1 ≠ 0) (hE : 0 = pa1 * pb1 - pa * pb)
    (hD : s * U' = da1 * pb1 + pa1 * db1 - (da * pb + pa * db))
    (hF : s * F = pa2 * pb1 - pa1 * pb) (hWa : 0 < pa * da1 - da * pa1)
    (hWb : 0 < pb * db1 - db * pb1) (hT : 0 < pa1 ^ 2 - pa2 * pa) : F * U' < 0 := by
  have hpb : pb ≠ 0 := by
    rintro rfl
    have : pb1 = 0 := by simpa [hpa1] using hE
    simp [this] at hWb
  have h1 : pa1 * (s * F) = -(pb * (pa1 ^ 2 - pa2 * pa)) := by
    linear_combination pa1 * hF - pa2 * hE
  have h2 : pa1 * pb * (s * U') =
      pb ^ 2 * (pa * da1 - da * pa1) + pa1 ^ 2 * (pb * db1 - db * pb1) := by
    linear_combination pa1 * pb * hD - (pb * da1 + pa1 * db) * hE
  have hQ : 0 < pb ^ 2 * (pa * da1 - da * pa1) + pa1 ^ 2 * (pb * db1 - db * pb1) := by positivity
  have hkey : (pa1 * pb * s) ^ 2 * (F * U') =
      -(pb ^ 2 * (pa1 ^ 2 - pa2 * pa) * (pb ^ 2 * (pa * da1 - da * pa1) +
        pa1 ^ 2 * (pb * db1 - db * pb1))) := by
    linear_combination pb * (pa1 * pb * (s * U')) * h1 - pb ^ 2 * (pa1 ^ 2 - pa2 * pa) * h2
  refine neg_of_mul_neg_right ?_ (sq_nonneg (pa1 * pb * s))
  rw [hkey, neg_lt_zero]
  positivity

/-- The sign flip when `P_{a+1}(x) = 0`; then `P_b(x) = 0` and the recurrence
`(a + 2) P_{a+2} = (2a + 3) x P_{a+1} - (a + 1) P_a` replaces Turán's inequality. -/
private theorem sign_flip_of_eq_zero {s F U' n pa pa2 pb pb1 da da1 db db1 : ℝ} (hn : 0 ≤ n)
    (hE : 0 = 0 * pb1 - pa * pb)
    (hD : s * U' = da1 * pb1 + 0 * db1 - (da * pb + pa * db)) (hF : s * F = pa2 * pb1 - 0 * pb)
    (hWa : 0 < pa * da1 - da * 0) (hWb : 0 < pb * db1 - db * pb1)
    (hR : (n + 2) * pa2 = -((n + 1) * pa)) : F * U' < 0 := by
  have hpa : pa ≠ 0 := by
    rintro rfl
    simp at hWa
  have hpb : pb = 0 := by simpa [hpa] using hE
  subst hpb
  have hpb1 : pb1 ≠ 0 := by
    rintro rfl
    simp at hWb
  have h1 : (n + 2) * (s * F) = -((n + 1) * (pa * pb1)) := by
    linear_combination (n + 2) * hF + pb1 * hR
  have h2 : pa * pb1 * (s * U') = pb1 ^ 2 * (pa * da1) + pa ^ 2 * (-(db * pb1)) := by
    linear_combination pa * pb1 * hD
  have hQ : 0 < pb1 ^ 2 * (pa * da1) + pa ^ 2 * (-(db * pb1)) := by
    have hWb' : 0 < -(db * pb1) := by linarith
    have hWa' : 0 < pa * da1 := by linarith
    positivity
  have hkey : (n + 2) * (pa * pb1 * s) ^ 2 * (F * U') =
      -((n + 1) * (pa * pb1) ^ 2 * (pb1 ^ 2 * (pa * da1) + pa ^ 2 * (-(db * pb1)))) := by
    linear_combination pa * pb1 * (pa * pb1 * (s * U')) * h1 -
      (n + 1) * (pa * pb1) ^ 2 * h2
  refine neg_of_mul_neg_right ?_ (by positivity : 0 ≤ (n + 2) * (pa * pb1 * s) ^ 2)
  rw [hkey, neg_lt_zero]
  positivity

/-- **Sign flip** (Abdelli, Lemma 4.1): at every root `x ∈ (-1, 1)` of `U_{a,b}`, the values
`U_{a+1,b}(x)` and `U_{a,b}'(x)` have opposite signs. -/
theorem legendreQuotient_eval_mul_derivative_neg {a b : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : (legendreQuotient a b).IsRoot x) :
    (legendreQuotient (a + 1) b).eval x * (legendreQuotient a b).derivative.eval x < 0 := by
  have hE := eval_legendreQuotient a b x
  have hD := eval_derivative_legendreQuotient a b x
  rw [hroot.eq_zero, mul_zero] at hE hD
  rw [zero_add] at hD
  have hF := eval_legendreQuotient (a + 1) b x
  have hWa := legendreReal_wronskian_pos a x
  have hWb := legendreReal_wronskian_pos b x
  simp only [wronskian, eval_sub, eval_mul] at hWa hWb
  by_cases hpa1 : (P (a + 1)).eval x = 0
  · have hR := congrArg (eval x) (legendreReal_succ_succ a)
    simp only [eval_mul, eval_sub, eval_C, eval_X, hpa1, mul_zero, zero_sub] at hR
    rw [hpa1] at hE hD hF hWa
    exact sign_flip_of_eq_zero (Nat.cast_nonneg a) hE hD hF hWa hWb hR
  · exact sign_flip_of_ne_zero hpa1 hE hD hF hWa hWb (legendreReal_turan_pos a hx)

/-! ### Interlacing of the Legendre quotients -/

/-- One induction step: if `U_{a,b}` is rooted in `(-1, 1)`, then `U_{a,b} ≺ U_{a+1,b}` and
`U_{a+1,b}` is rooted in `(-1, 1)`. -/
private theorem legendreQuotient_step {a b : ℕ}
    (h : IsRealRootedIn (Set.Ioo (-1) 1) (legendreQuotient a b)) :
    StrictInterl (legendreQuotient a b) (legendreQuotient (a + 1) b) ∧
      IsRealRootedIn (Set.Ioo (-1) 1) (legendreQuotient (a + 1) b) := by
  have hFpos := legendreQuotient_hasPosLeadingCoeff (a + 1) b
  have hdeg : (legendreQuotient (a + 1) b).natDegree = (legendreQuotient a b).natDegree + 1 := by
    rw [legendreQuotient_natDegree, legendreQuotient_natDegree]
    lia
  have hint : StrictInterl (legendreQuotient a b) (legendreQuotient (a + 1) b) := by
    rcases Nat.eq_zero_or_pos (legendreQuotient a b).natDegree with h0 | h0
    · exact StrictInterl.of_degree_zero_right_of_degree_one h.ne_zero h.splits hFpos.ne_zero
        (Splits.of_natDegree_le_one (by lia)) h0 (by lia)
    · exact MaWang.strictInterl_of_interlaces_eval_mul_neg_succ
        (derivative_interlaces_of_natDegree_ne_zero h.splits h0.ne')
        ((legendreQuotient_hasPosLeadingCoeff a b).derivative h0.ne') hFpos hdeg
        fun r hr => legendreQuotient_eval_mul_derivative_neg (h.mem_of_isRoot hr) hr
  have hlt : ∀ t ∈ (legendreQuotient (a + 1) b).roots, t < 1 :=
    (roots_lt_iff_eval_pos_of_interlaces (hint.toInterlaces hdeg.symm) hFpos
      fun t ht => (h.mem_of_mem_roots ht).2).2 (legendreQuotient_eval_one_pos _ _)
  refine ⟨hint, hFpos.ne_zero, hint.2.1.2, fun t ht => ⟨?_, hlt t ht⟩⟩
  have hneg : -t ∈ (legendreQuotient (a + 1) b).roots := by
    rw [mem_roots hFpos.ne_zero, IsRoot.def, legendreQuotient_eval_neg,
      ((mem_roots hFpos.ne_zero).1 ht).eq_zero, mul_zero]
  linarith [hlt _ hneg]

private theorem legendreQuotient_zero_zero :
    IsRealRootedIn (Set.Ioo (-1) 1) (legendreQuotient 0 0) := by
  have h := legendreQuotient_natDegree 0 0
  refine ⟨(legendreQuotient_hasPosLeadingCoeff 0 0).ne_zero, Splits.of_natDegree_le_one (by lia),
    fun r hr => ?_⟩
  have := card_roots' (legendreQuotient 0 0)
  have := Multiset.card_pos_iff_exists_mem.2 ⟨r, hr⟩
  lia

/-- All roots of `U_{a,b}` lie in `(-1, 1)`. -/
theorem legendreQuotient_isRealRootedIn (a b : ℕ) :
    IsRealRootedIn (Set.Ioo (-1) 1) (legendreQuotient a b) := by
  have h0 (b : ℕ) : IsRealRootedIn (Set.Ioo (-1) 1) (legendreQuotient 0 b) := by
    rw [legendreQuotient_comm]
    induction b with
    | zero => exact legendreQuotient_zero_zero
    | succ b ih => exact (legendreQuotient_step ih).2
  induction a with
  | zero => exact h0 b
  | succ a ih => exact (legendreQuotient_step ih).2

/-- Consecutive Legendre quotients strictly interlace: `U_{a,b} ≺ U_{a+1,b}`. -/
theorem legendreQuotient_strictInterl_succ (a b : ℕ) :
    StrictInterl (legendreQuotient a b) (legendreQuotient (a + 1) b) :=
  (legendreQuotient_step (legendreQuotient_isRealRootedIn a b)).1

/-- `U_{a,b}` has simple roots. -/
theorem legendreQuotient_hasSimpleRoots (a b : ℕ) : HasSimpleRoots (legendreQuotient a b) := by
  refine ((legendreQuotient_strictInterl_succ a b).hasSimpleRoots_of_no_common_root
    fun r ⟨hf, hF⟩ => ?_).1
  have := legendreQuotient_eval_mul_derivative_neg
    ((legendreQuotient_isRealRootedIn a b).mem_of_isRoot hf) hf
  rw [hF.eq_zero, zero_mul] at this
  exact lt_irrefl 0 this

/-! ### Monotone Hurwitz polynomials -/

/-- The genus-zero two-point deformed monotone Hurwitz polynomial
`H^t_{0,2}(μ₁, μ₂) = (B_{μ₁} B_{μ₂} - (1 - t)² B_{μ₁ - 1} B_{μ₂ - 1}) / (2 (μ₁ + μ₂))` for
`μ₁, μ₂ ≥ 1`, where `B_m(t) = ∑ⱼ C(m, j)² tʲ = narayanaPolynomial 0 m`.

This closed form is the model boundary of the formalization: Abdelli's preprint (Proposition
2.1) derives it from the Coulter--Do--Moskovsky topological recursion (spectral curve and
Bergman kernel); that derivation, and the combinatorial definition via monotone transposition
factorizations, are not formalized. -/
def monotoneHurwitzPolynomial (μ₁ μ₂ : ℕ) : ℝ[X] :=
  C (1 / (2 * ((μ₁ : ℝ) + μ₂))) * (narayanaPolynomial 0 μ₁ * narayanaPolynomial 0 μ₂ -
    (1 - X) ^ 2 * narayanaPolynomial 0 (μ₁ - 1) * narayanaPolynomial 0 (μ₂ - 1))

/-- The reduced monotone Hurwitz polynomial `H^t_{0,2}(μ₁, μ₂) / t`. -/
def monotoneHurwitzReduced (μ₁ μ₂ : ℕ) : ℝ[X] :=
  monotoneHurwitzPolynomial μ₁ μ₂ /ₘ X

/-- The closed form is symmetric in `μ₁` and `μ₂`. -/
theorem monotoneHurwitzPolynomial_comm (μ₁ μ₂ : ℕ) :
    monotoneHurwitzPolynomial μ₁ μ₂ = monotoneHurwitzPolynomial μ₂ μ₁ := by
  rw [monotoneHurwitzPolynomial, monotoneHurwitzPolynomial, add_comm (μ₁ : ℝ)]
  ring

/-- The reduced polynomial is symmetric in `μ₁` and `μ₂`. -/
theorem monotoneHurwitzReduced_comm (μ₁ μ₂ : ℕ) :
    monotoneHurwitzReduced μ₁ μ₂ = monotoneHurwitzReduced μ₂ μ₁ := by
  rw [monotoneHurwitzReduced, monotoneHurwitzReduced, monotoneHurwitzPolynomial_comm]

private theorem mobiusTransform_X_sq_sub_one :
    mobiusTransform 2 1 1 (-1) 1 (X ^ 2 - 1 : ℝ[X]) = C 4 * X := by
  rw [mobiusTransform_sub, mobiusTransform_X_pow _ _ _ _ _ le_rfl, ← C_1, mobiusTransform_C]
  simp only [map_neg, map_one, map_ofNat]
  ring

private theorem mobiusTransform_legendreReal_mul (a b : ℕ) :
    mobiusTransform (a + b) 1 1 (-1) 1 (P a * P b) =
      narayanaPolynomial 0 a * narayanaPolynomial 0 b := by
  rw [mobiusTransform_mul _ _ _ _ (legendreReal_natDegree a).le (legendreReal_natDegree b).le,
    narayanaPolynomial_zero_eq_mobiusTransform, narayanaPolynomial_zero_eq_mobiusTransform]

private theorem mobiusTransform_legendreNumerator (a b : ℕ) :
    mobiusTransform (a + b + 2) 1 1 (-1) 1 (P (a + 1) * P (b + 1) - P a * P b) =
      narayanaPolynomial 0 (a + 1) * narayanaPolynomial 0 (b + 1) -
        (1 - X) ^ 2 * narayanaPolynomial 0 a * narayanaPolynomial 0 b := by
  have hd : (P a * P b).natDegree ≤ a + b :=
    natDegree_mul_le.trans (by rw [legendreReal_natDegree, legendreReal_natDegree])
  rw [mobiusTransform_sub, show a + b + 2 = a + 1 + (b + 1) by lia,
    mobiusTransform_legendreReal_mul, show a + 1 + (b + 1) = a + b + 2 by lia,
    ← mul_one (P a * P b), mobiusTransform_mul _ _ _ _ hd (by simp : (1 : ℝ[X]).natDegree ≤ 2),
    mobiusTransform_legendreReal_mul, ← C_1, mobiusTransform_C]
  simp only [map_neg, map_one]
  ring

/-- Möbius--Legendre bridge: `H^t_{0,2}(a + 1, b + 1)` is `t` times a positive multiple of the
Möbius transform `(1 - t)^{a+b} U_{a,b}((1 + t) / (1 - t))`. -/
private theorem monotoneHurwitzPolynomial_succ_succ (a b : ℕ) :
    monotoneHurwitzPolynomial (a + 1) (b + 1) = X * (C (2 / ((a : ℝ) + b + 2)) *
      mobiusTransform (a + b) 1 1 (-1) 1 (legendreQuotient a b)) := by
  have hN := mobiusTransform_legendreNumerator a b
  rw [← X_sq_sub_one_mul_legendreQuotient, show a + b + 2 = 2 + (a + b) by lia,
    mobiusTransform_mul _ _ _ _ natDegree_X_sq_sub_one.le (legendreQuotient_natDegree a b).le,
    mobiusTransform_X_sq_sub_one] at hN
  have hc : C (1 / (2 * (((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ)))) * C 4 =
      C (2 / ((a : ℝ) + b + 2)) := by
    rw [← C_mul]
    congr 1
    push_cast
    field_simp
    ring
  rw [monotoneHurwitzPolynomial, Nat.add_sub_cancel, Nat.add_sub_cancel]
  linear_combination (X * mobiusTransform (a + b) 1 1 (-1) 1 (legendreQuotient a b)) * hc -
    C (1 / (2 * (((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ)))) * hN

private theorem monotoneHurwitzReduced_succ_succ (a b : ℕ) :
    monotoneHurwitzReduced (a + 1) (b + 1) =
      C (2 / ((a : ℝ) + b + 2)) * mobiusTransform (a + b) 1 1 (-1) 1 (legendreQuotient a b) := by
  rw [monotoneHurwitzReduced, monotoneHurwitzPolynomial_succ_succ,
    mul_divByMonic_cancel_left _ monic_X]

/-- `H^t_{0,2}(μ₁, μ₂) = t · K(μ₁, μ₂)` with `K = monotoneHurwitzReduced μ₁ μ₂`. -/
theorem monotoneHurwitz_eq_X_mul_reduced (a b : ℕ) :
    monotoneHurwitzPolynomial (a + 1) (b + 1) = X * monotoneHurwitzReduced (a + 1) (b + 1) := by
  rw [monotoneHurwitzReduced_succ_succ, monotoneHurwitzPolynomial_succ_succ]

/-- **Coulter--Do--Moskovsky, Conjecture 3.13 for `(g, n) = (0, 2)`** (Abdelli): all roots of
`H^t_{0,2}(μ₁, μ₂) / t` are real and negative. -/
theorem monotoneHurwitzReduced_isRealRootedIn (a b : ℕ) :
    IsRealRootedIn (Set.Iio 0) (monotoneHurwitzReduced (a + 1) (b + 1)) := by
  rw [monotoneHurwitzReduced_succ_succ]
  refine IsRealRootedIn.C_mul (by positivity) <|
    ((legendreQuotient_isRealRootedIn a b).mobiusTransform_of_natDegree_eq (by norm_num)
      (legendreQuotient_natDegree a b)).mono ?_
  rintro x ⟨hx, h1, h2⟩
  rcases lt_or_gt_of_ne hx with h | h
  · rw [lt_div_iff_of_neg h] at h1
    linarith
  · rw [div_lt_iff₀ h] at h2
    exact (by linarith : x < 0)

/-- The roots of `H^t_{0,2}(μ₁, μ₂) / t` are simple. -/
theorem monotoneHurwitzReduced_hasSimpleRoots (a b : ℕ) :
    HasSimpleRoots (monotoneHurwitzReduced (a + 1) (b + 1)) := by
  have hU := legendreQuotient_isRealRootedIn a b
  have h := (legendreQuotient_hasSimpleRoots a b).mobiusTransform (a := 1) (b := 1) (c := -1)
    (d := 1) hU.splits (by norm_num) fun r hr => by
      have := (hU.mem_of_mem_roots hr).1
      intro h
      linarith
  rw [legendreQuotient_natDegree] at h
  rw [monotoneHurwitzReduced_succ_succ]
  exact h.C_mul (by positivity)

/-- `H^t_{0,2}(μ₁, μ₂) / t` has degree `μ₁ + μ₂ - 2`. -/
theorem monotoneHurwitzReduced_natDegree (a b : ℕ) :
    (monotoneHurwitzReduced (a + 1) (b + 1)).natDegree = a + b := by
  have hU := legendreQuotient_isRealRootedIn a b
  rw [monotoneHurwitzReduced_succ_succ, natDegree_C_mul (by positivity),
    natDegree_mobiusTransform_eq_of_ne_zero _ _ _ _ _ hU.splits hU.ne_zero
      (legendreQuotient_natDegree a b) (by norm_num) (by norm_num),
    rootMultiplicity_eq_zero fun h => by simpa using (hU.mem_of_isRoot h).1, Nat.sub_zero]

/-- `H^t_{0,2}(μ₁, μ₂) / t` has positive leading coefficient. -/
theorem monotoneHurwitzReduced_hasPosLeadingCoeff (a b : ℕ) :
    HasPosLeadingCoeff (monotoneHurwitzReduced (a + 1) (b + 1)) := by
  have hK := monotoneHurwitzReduced_isRealRootedIn a b
  have h0 : 0 < (monotoneHurwitzReduced (a + 1) (b + 1)).eval 0 := by
    rw [monotoneHurwitzReduced_succ_succ, eval_mul, eval_C,
      eval_mobiusTransform _ _ _ _ _ (legendreQuotient_natDegree a b).le (by norm_num)]
    simp only [mul_zero, zero_add, div_one, one_pow, one_mul]
    exact mul_pos (by positivity) (legendreQuotient_eval_one_pos a b)
  rw [hK.splits.eval_eq_prod_roots] at h0
  refine (pos_iff_pos_of_mul_pos h0).2 (Multiset.prod_pos fun y hy => ?_)
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  have : t < 0 := hK.mem_of_mem_roots ht
  linarith

/-- `H^t_{0,2}(μ₁, μ₂)` has degree `μ₁ + μ₂ - 1`. -/
theorem monotoneHurwitzPolynomial_natDegree (a b : ℕ) :
    (monotoneHurwitzPolynomial (a + 1) (b + 1)).natDegree = a + b + 1 := by
  rw [monotoneHurwitz_eq_X_mul_reduced, natDegree_mul X_ne_zero
    (monotoneHurwitzReduced_hasPosLeadingCoeff a b).ne_zero, natDegree_X,
    monotoneHurwitzReduced_natDegree]
  lia

/-- `H^t_{0,2}(μ₁, μ₂)` has positive leading coefficient. -/
theorem monotoneHurwitzPolynomial_hasPosLeadingCoeff (a b : ℕ) :
    HasPosLeadingCoeff (monotoneHurwitzPolynomial (a + 1) (b + 1)) := by
  rw [HasPosLeadingCoeff, monotoneHurwitz_eq_X_mul_reduced, leadingCoeff_monic_mul monic_X]
  exact monotoneHurwitzReduced_hasPosLeadingCoeff a b

/-- **Coulter--Do--Moskovsky, Conjecture 3.14 for `(g, n) = (0, 2)`, first part** (Abdelli): the
nonzero roots of `H^t_{0,2}(μ₁, μ₂)` and `H^t_{0,2}(μ₁ + 1, μ₂)` strictly interlace. -/
theorem monotoneHurwitzReduced_strictInterl_succ_left (a b : ℕ) :
    StrictInterl (monotoneHurwitzReduced (a + 1) (b + 1))
      (monotoneHurwitzReduced (a + 2) (b + 1)) := by
  have hU := legendreQuotient_isRealRootedIn
  have h := (legendreQuotient_strictInterl_succ a b).mobiusTransform (a := 1) (b := 1) (c := -1)
    (d := 1) (by norm_num) (fun r hr => by linarith [((hU a b).mem_of_mem_roots hr).1])
    (fun r hr => by linarith [((hU (a + 1) b).mem_of_mem_roots hr).1])
  rw [legendreQuotient_natDegree, legendreQuotient_natDegree] at h
  change StrictInterl _ (monotoneHurwitzReduced (a + 1 + 1) (b + 1))
  rw [monotoneHurwitzReduced_succ_succ, monotoneHurwitzReduced_succ_succ (a + 1)]
  exact (h.C_mul_left (by positivity)).C_mul_right (by positivity)

/-- **Coulter--Do--Moskovsky, Conjecture 3.14 for `(g, n) = (0, 2)`, second part** (Abdelli): the
nonzero roots of `H^t_{0,2}(μ₁, μ₂)` and `H^t_{0,2}(μ₁, μ₂ + 1)` strictly interlace. -/
theorem monotoneHurwitzReduced_strictInterl_succ_right (a b : ℕ) :
    StrictInterl (monotoneHurwitzReduced (a + 1) (b + 1))
      (monotoneHurwitzReduced (a + 1) (b + 2)) := by
  rw [monotoneHurwitzReduced_comm (a + 1), monotoneHurwitzReduced_comm (a + 1)]
  exact monotoneHurwitzReduced_strictInterl_succ_left b a

end RealRooted.MonotoneHurwitz
