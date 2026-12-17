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

public import RealRooted.Basic.ProperPosition
public import RealRooted.RootLocation.Basic
public import RealRooted.SimpleRoots
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
import RealRooted.DerivativeRecurrence.EndpointWindow
import RealRooted.Interlacing.MobiusTransform
import RealRooted.Interlacing.OuterDifference
import RealRooted.MaWang.CriticalSign
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.RootLocation.Mobius
import Mathlib.Tactic

/-!
# One-point deformed monotone Hurwitz polynomials

Coulter, Do and Moskovsky (arXiv:2308.04015) introduced the deformed monotone Hurwitz numbers
`H^t_{g,n}(μ)` and conjectured that they are real-rooted with nonpositive roots (Conjecture 3.13)
and that consecutive polynomials interlace (Conjecture 3.14).  In the one-point case `n = 1`
their Theorem 3.12 gives the recursion, for `d ≥ 3`,
`d² H_g(d) = (d - 1)(2d - 3)(t + 1) H_g(d - 1) - (d - 2)(d - 3)(t - 1)² H_g(d - 2)
  + [g ≥ 1] d² (d - 1)² H_{g-1}(d)`,
with `H_0(1) = 1`, `H_g(1) = 0` for `g ≥ 1` and `H_g(2) = t / 2`.  This recursion is the
definition `onePointHurwitz` and the model boundary of the formalization: its derivation from
the monotone transposition factorizations (through topological recursion) is not formalized.

Following Khaled Abdelli, the substitution `x = (1 + t) / (1 - t)` turns `H_g(n + 2)` into
`t / (n + 2) · (1 - t)ⁿ J_{g,n}(x)` (`onePointHurwitz_add_two`), where `J_{g,n} =
onePointTransformed g n` satisfies a three-term recursion in `n` with a source term from genus
`g - 1`.  This file proves the general facts:

* `J_{g,n}` has degree `n`, positive leading coefficient, positive value at `1` and parity `n`;
* **uniform in the genus** (`onePointTransformed_strictInterl_succ_of_cross`): strict
  cross-genus interlacing `J_{g+1,m} ≪ J_{g,m+1}` for all `m` implies strict consecutive
  interlacing `J_{g+1,m} ≪ J_{g+1,m+1}` for all `m`;
* consecutive interlacing places the roots of `J_{g,n}` in `(-1, 1)`;
* the Möbius map `x ↦ (x - 1) / (x + 1)` transports roots, simple roots and strict interlacing
  from the `J_{g,n}` to the reduced polynomials `H_g(n + 2) / t`, with all roots negative;
* the weighted discrete cross-genus Wronskian identity (`crossGenusWronskian_succ`).

Here "strict interlacing" is `StrictInterl f g` together with the absence of common roots.

This module ports the general part of Abdelli's MIT-licensed formalization
1khvled/symcat-open-problems @ 4c14afa, file `MonotoneHurwitzGeneral.lean` (also
`MonotoneHurwitzG2.lean`).  Changes: interlacing is RealRooted's `StrictInterl` instead of
explicit sorted root witnesses in `(-1, 1)`; the cross-to-consecutive step and the endpoint
root bounds use the Ma--Wang sign criterion (`strictInterl_of_eval_mul_derivative_neg`) and
`roots_lt_iff_eval_pos_of_interlaces`; the Möbius transfer uses `Polynomial.mobiusTransform`
and `StrictInterl.mobiusTransform`; positivity of `J_{g,n}(1)` is a new monotonicity argument.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.MonotoneHurwitz

/-- The one-point deformed monotone Hurwitz polynomial `H^t_{g,1}(d)`, defined by the recursion
of Coulter--Do--Moskovsky, Theorem 3.12:
`H_g(d + 3) = (d + 2)(2d + 3)/(d + 3)² (t + 1) H_g(d + 2) - (d + 1) d/(d + 3)² (t - 1)² H_g(d + 1)
  + [g ≥ 1] (d + 2)² H_{g-1}(d + 3)`, with `H_0(1) = 1`, `H_g(1) = 0` for `g ≥ 1`, `H_g(2) = t/2`.

This recursion is the model boundary: its derivation from the combinatorial definition by
monotone transposition factorizations is not formalized. -/
def onePointHurwitz : ℕ → ℕ → ℝ[X]
  | _, 0 => 0
  | 0, 1 => 1
  | _ + 1, 1 => 0
  | _, 2 => C (1 / 2) * X
  | 0, d + 3 =>
    C (((d : ℝ) + 2) * (2 * d + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * onePointHurwitz 0 (d + 2) -
      C (((d : ℝ) + 1) * d / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * onePointHurwitz 0 (d + 1)
  | g + 1, d + 3 =>
    C (((d : ℝ) + 2) * (2 * d + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) *
        onePointHurwitz (g + 1) (d + 2) -
      C (((d : ℝ) + 1) * d / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * onePointHurwitz (g + 1) (d + 1) +
      C (((d : ℝ) + 2) ^ 2) * onePointHurwitz g (d + 3)

/-- The transformed one-point polynomial `J_{g,n}`, with
`H^t_{g,1}(n + 2) = t (t - 1)ⁿ / (n + 2) · J_{g,n}((t + 1) / (t - 1))`:
`J_{g,0} = 1`, `J_{g,1} = (4^{g+1} - 1)/3 · x` and
`(n + 4) J_{g,n+2} = (2n + 5) x J_{g,n+1} - (n + 1) J_{g,n}
  + [g ≥ 1] (n + 4)(n + 3)² J_{g-1,n+2}`. -/
def onePointTransformed : ℕ → ℕ → ℝ[X]
  | _, 0 => 1
  | g, 1 => C (((4 : ℝ) ^ (g + 1) - 1) / 3) * X
  | 0, n + 2 =>
    C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * onePointTransformed 0 (n + 1) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * onePointTransformed 0 n
  | g + 1, n + 2 =>
    C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * onePointTransformed (g + 1) (n + 1) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * onePointTransformed (g + 1) n +
      C (((n : ℝ) + 3) ^ 2) * onePointTransformed g (n + 2)

/-- The reduced polynomial `H^t_{g,1}(d) / t`. -/
def onePointHurwitzReduced (g d : ℕ) : ℝ[X] :=
  onePointHurwitz g d /ₘ X

local notation "J" => onePointTransformed

/-- Push `C` through the ring operations and casts, then close the goal by `ring1`. -/
local macro "ring_C" : tactic =>
  `(tactic| ((try simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, map_ofNat,
    map_one, map_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero]); ring1))

/-! ### The recursion for `J_{g,n}` -/

/-- `J_{g,0} = 1`. -/
@[simp] theorem onePointTransformed_apply_zero (g : ℕ) : J g 0 = 1 := by
  simp [onePointTransformed]

/-- `J_{g,1} = (4^{g+1} - 1)/3 · x`. -/
theorem onePointTransformed_apply_one (g : ℕ) :
    J g 1 = C (((4 : ℝ) ^ (g + 1) - 1) / 3) * X := by
  simp [onePointTransformed]

private theorem one_le_coeff_apply_one (g : ℕ) : 1 ≤ ((4 : ℝ) ^ (g + 1) - 1) / 3 := by
  have : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

/-- The genus-zero recursion `(n + 4) J_{0,n+2} = (2n + 5) x J_{0,n+1} - (n + 1) J_{0,n}`. -/
theorem onePointTransformed_zero_add_two (n : ℕ) :
    C ((n : ℝ) + 4) * J 0 (n + 2) =
      C (2 * (n : ℝ) + 5) * X * J 0 (n + 1) - C ((n : ℝ) + 1) * J 0 n := by
  have hn : (n : ℝ) + 4 ≠ 0 := by positivity
  have h1 : C (2 * (n : ℝ) + 5) = C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) := by
    rw [← C_mul, mul_div_cancel₀ _ hn]
  have h2 : C ((n : ℝ) + 1) = C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4)) := by
    rw [← C_mul, mul_div_cancel₀ _ hn]
  rw [h1, h2]
  simp only [onePointTransformed]
  ring

/-- The recursion `(n + 4) J_{g+1,n+2} = (2n + 5) x J_{g+1,n+1} - (n + 1) J_{g+1,n}
+ (n + 4)(n + 3)² J_{g,n+2}`. -/
theorem onePointTransformed_succ_add_two (g n : ℕ) :
    C ((n : ℝ) + 4) * J (g + 1) (n + 2) =
      C (2 * (n : ℝ) + 5) * X * J (g + 1) (n + 1) - C ((n : ℝ) + 1) * J (g + 1) n +
        C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J g (n + 2) := by
  have hn : (n : ℝ) + 4 ≠ 0 := by positivity
  have h1 : C (2 * (n : ℝ) + 5) = C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) := by
    rw [← C_mul, mul_div_cancel₀ _ hn]
  have h2 : C ((n : ℝ) + 1) = C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4)) := by
    rw [← C_mul, mul_div_cancel₀ _ hn]
  rw [h1, h2, C_mul]
  simp only [onePointTransformed]
  ring

/-! ### Degree, leading coefficient, value at `1` and parity -/

/-- One step of the degree induction: the recursion with a source term `R` of degree at most
`n + 2` and nonnegative coefficient of `x^{n+2}` produces degree `n + 2` with positive top
coefficient. -/
private theorem natDegree_le_and_coeff_pos_of_recurrence {n : ℕ} {Q A B R : ℝ[X]}
    (hrec : C ((n : ℝ) + 4) * Q = C (2 * (n : ℝ) + 5) * X * A - C ((n : ℝ) + 1) * B + R)
    (hA : A.natDegree ≤ n + 1 ∧ 0 < A.coeff (n + 1)) (hB : B.natDegree ≤ n)
    (hR : R.natDegree ≤ n + 2 ∧ 0 ≤ R.coeff (n + 2)) :
    Q.natDegree ≤ n + 2 ∧ 0 < Q.coeff (n + 2) := by
  have hn : (n : ℝ) + 4 ≠ 0 := by positivity
  have hdeg : (C ((n : ℝ) + 4) * Q).natDegree ≤ n + 2 := by
    rw [hrec, mul_assoc]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
        ((natDegree_C_mul_le _ _).trans (by lia)))) hR.1)
    have := natDegree_X_le (R := ℝ)
    lia
  rw [natDegree_C_mul hn] at hdeg
  have hX : (X * A).coeff (n + 2) = A.coeff (n + 1) := coeff_X_mul A (n + 1)
  have hcoeff := congrArg (fun p => p.coeff (n + 2)) hrec
  simp only [coeff_add, coeff_sub, coeff_C_mul, mul_assoc, hX,
    coeff_eq_zero_of_natDegree_lt (show B.natDegree < n + 2 by lia), mul_zero, sub_zero]
    at hcoeff
  refine ⟨hdeg, pos_of_mul_pos_right (a := (n : ℝ) + 4) ?_ (by positivity)⟩
  rw [hcoeff]
  have := hA.2
  have := hR.2
  positivity

private theorem natDegree_le_and_coeff_pos (g n : ℕ) :
    (J g n).natDegree ≤ n ∧ 0 < (J g n).coeff n := by
  induction g generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 =>
        rw [onePointTransformed_apply_one]
        exact ⟨(natDegree_C_mul_le _ _).trans natDegree_X_le, by
          rw [coeff_C_mul, coeff_X_one, mul_one]
          linarith [one_le_coeff_apply_one 0]⟩
      | n + 2 =>
        refine natDegree_le_and_coeff_pos_of_recurrence (R := 0) (by
          rw [add_zero]; exact onePointTransformed_zero_add_two n) (ih (n + 1) (by lia))
          (ih n (by lia)).1 (by simp)
  | succ g ihg =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 =>
        rw [onePointTransformed_apply_one]
        exact ⟨(natDegree_C_mul_le _ _).trans natDegree_X_le, by
          rw [coeff_C_mul, coeff_X_one, mul_one]
          linarith [one_le_coeff_apply_one (g + 1)]⟩
      | n + 2 =>
        refine natDegree_le_and_coeff_pos_of_recurrence (onePointTransformed_succ_add_two g n)
          (ih (n + 1) (by lia)) (ih n (by lia)).1
          ⟨(natDegree_C_mul_le _ _).trans (ihg (n + 2)).1, ?_⟩
        rw [coeff_C_mul]
        exact mul_nonneg (by positivity) (ihg (n + 2)).2.le

/-- `J_{g,n}` has degree `n`. -/
theorem natDegree_onePointTransformed (g n : ℕ) : (J g n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_and_coeff_pos g n).1
    (natDegree_le_and_coeff_pos g n).2.ne'

/-- `J_{g,n}` has positive leading coefficient. -/
theorem onePointTransformed_hasPosLeadingCoeff (g n : ℕ) : HasPosLeadingCoeff (J g n) := by
  rw [HasPosLeadingCoeff, leadingCoeff, natDegree_onePointTransformed]
  exact (natDegree_le_and_coeff_pos g n).2

/-- `J_{g,n}(1)` is positive and nondecreasing in `n`. -/
private theorem eval_one_pos_and_le (g n : ℕ) :
    0 < (J g n).eval 1 ∧ (J g n).eval 1 ≤ (J g (n + 1)).eval 1 := by
  induction g generalizing n with
  | zero =>
    induction n with
    | zero => simpa [onePointTransformed_apply_one] using one_le_coeff_apply_one 0
    | succ n ih =>
      have h := congrArg (eval 1) (onePointTransformed_zero_add_two n)
      simp only [eval_mul, eval_sub, eval_C, eval_X, mul_one] at h
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      nlinarith [ih.1, ih.2]
  | succ g ihg =>
    induction n with
    | zero => simpa [onePointTransformed_apply_one] using one_le_coeff_apply_one (g + 1)
    | succ n ih =>
      have h := congrArg (eval 1) (onePointTransformed_succ_add_two g n)
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, mul_one] at h
      have hR : 0 < ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * (J g (n + 2)).eval 1 :=
        mul_pos (by positivity) (ihg (n + 2)).1
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      nlinarith [ih.1, ih.2]

/-- `J_{g,n}(1) > 0`. -/
theorem onePointTransformed_eval_one_pos (g n : ℕ) : 0 < (J g n).eval 1 :=
  (eval_one_pos_and_le g n).1

/-- Parity: `J_{g,n}(-x) = (-1)ⁿ J_{g,n}(x)`. -/
theorem onePointTransformed_eval_neg (g n : ℕ) (x : ℝ) :
    (J g n).eval (-x) = (-1) ^ n * (J g n).eval x := by
  induction g generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp [onePointTransformed_apply_one]
      | n + 2 =>
        have h1 := congrArg (eval (-x)) (onePointTransformed_zero_add_two n)
        have h2 := congrArg (eval x) (onePointTransformed_zero_add_two n)
        simp only [eval_mul, eval_sub, eval_C, eval_X] at h1 h2
        rw [ih (n + 1) (by lia), ih n (by lia)] at h1
        refine mul_left_cancel₀ (show (n : ℝ) + 4 ≠ 0 by positivity) ?_
        linear_combination h1 - (-1) ^ (n + 2) * h2
  | succ g ihg =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp [onePointTransformed_apply_one]
      | n + 2 =>
        have h1 := congrArg (eval (-x)) (onePointTransformed_succ_add_two g n)
        have h2 := congrArg (eval x) (onePointTransformed_succ_add_two g n)
        simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at h1 h2
        rw [ih (n + 1) (by lia), ih n (by lia), ihg (n + 2)] at h1
        refine mul_left_cancel₀ (show (n : ℝ) + 4 ≠ 0 by positivity) ?_
        linear_combination h1 - (-1) ^ (n + 2) * h2

/-! ### The Möbius relation between `H` and `J` -/

/-- The genus-zero recursion of Coulter--Do--Moskovsky, Theorem 3.12, for `d + 3 ≥ 3`. -/
theorem onePointHurwitz_zero_add_three (d : ℕ) :
    onePointHurwitz 0 (d + 3) =
      C (((d : ℝ) + 2) * (2 * d + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * onePointHurwitz 0 (d + 2) -
        C (((d : ℝ) + 1) * d / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * onePointHurwitz 0 (d + 1) := by
  simp only [onePointHurwitz]

/-- The recursion of Coulter--Do--Moskovsky, Theorem 3.12, in genus `g + 1 ≥ 1`, `d + 3 ≥ 3`. -/
theorem onePointHurwitz_succ_add_three (g d : ℕ) :
    onePointHurwitz (g + 1) (d + 3) =
      C (((d : ℝ) + 2) * (2 * d + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) *
          onePointHurwitz (g + 1) (d + 2) -
        C (((d : ℝ) + 1) * d / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * onePointHurwitz (g + 1) (d + 1) +
        C (((d : ℝ) + 2) ^ 2) * onePointHurwitz g (d + 3) := by
  simp only [onePointHurwitz]

/-- Abdelli's Möbius relation: `H_g(n + 2)(t) = t (t - 1)ⁿ / (n + 2) · J_{g,n}((t + 1)/(t - 1))`
for `t ≠ 1`. -/
private theorem eval_onePointHurwitz_add_two (g n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    (onePointHurwitz g (n + 2)).eval t =
      t * (t - 1) ^ n / ((n : ℝ) + 2) * (J g n).eval ((t + 1) / (t - 1)) := by
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 ht
  induction g generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        simp only [Nat.reduceAdd, onePointHurwitz, eval_mul, eval_C, eval_X, pow_zero,
          Nat.cast_zero, onePointTransformed_apply_zero, eval_one]
        ring
      | 1 =>
        simp only [onePointHurwitz, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X,
          eval_one, Nat.cast_zero, Nat.reduceAdd, onePointTransformed_apply_one]
        field_simp
        ring
      | n + 2 =>
        have hJ := congrArg (eval ((t + 1) / (t - 1))) (onePointTransformed_zero_add_two n)
        simp only [eval_mul, eval_sub, eval_C, eval_X] at hJ
        rw [show n + 2 + 2 = n + 1 + 3 from rfl, onePointHurwitz_zero_add_three]
        simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
        rw [ih (n + 1) (by lia), show n + 1 + 1 = n + 2 from rfl, ih n (by lia)]
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        rw [show (J 0 (n + 2)).eval ((t + 1) / (t - 1)) =
            ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) * (J 0 (n + 1)).eval ((t + 1) / (t - 1)) -
              ((n : ℝ) + 1) * (J 0 n).eval ((t + 1) / (t - 1))) / ((n : ℝ) + 4) by
          rw [eq_div_iff hn4]
          linarith]
        push_cast
        field_simp
        ring
  | succ g ihg =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        simp only [Nat.reduceAdd, onePointHurwitz, eval_mul, eval_C, eval_X, pow_zero,
          Nat.cast_zero, onePointTransformed_apply_zero, eval_one]
        ring
      | 1 =>
        have hprev := ihg 1
        simp only [Nat.reduceAdd, onePointTransformed_apply_one, eval_mul, eval_C, eval_X] at hprev
        simp only [onePointHurwitz, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
          eval_one, eval_zero, Nat.cast_zero, Nat.reduceAdd, onePointTransformed_apply_one]
        rw [hprev, pow_succ (4 : ℝ) (g + 1)]
        field_simp
        ring
      | n + 2 =>
        have hJ := congrArg (eval ((t + 1) / (t - 1))) (onePointTransformed_succ_add_two g n)
        simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hJ
        rw [show n + 2 + 2 = n + 1 + 3 from rfl, onePointHurwitz_succ_add_three]
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        rw [ih (n + 1) (by lia), show n + 1 + 1 = n + 2 from rfl, ih n (by lia),
          show n + 1 + 3 = n + 2 + 2 from rfl, ihg (n + 2)]
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        rw [show (J (g + 1) (n + 2)).eval ((t + 1) / (t - 1)) =
            ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) *
                (J (g + 1) (n + 1)).eval ((t + 1) / (t - 1)) -
              ((n : ℝ) + 1) * (J (g + 1) n).eval ((t + 1) / (t - 1)) +
              ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * (J g (n + 2)).eval ((t + 1) / (t - 1))) /
                ((n : ℝ) + 4) by
          rw [eq_div_iff hn4]
          linarith]
        push_cast
        field_simp
        ring

/-- **Möbius--Legendre bridge** (Abdelli): `H^t_{g,1}(n + 2)` is `t / (n + 2)` times the
degree-`n` Möbius transform `(1 - t)ⁿ J_{g,n}((1 + t)/(1 - t))`. -/
theorem onePointHurwitz_add_two (g n : ℕ) :
    onePointHurwitz g (n + 2) =
      X * (C (1 / ((n : ℝ) + 2)) * mobiusTransform n 1 1 (-1) 1 (J g n)) := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun t ht => ?_)
    (Set.finite_singleton (1 : ℝ)).infinite_compl)
  have ht : t ≠ 1 := Set.mem_compl_singleton_iff.1 ht
  have h1 : -1 * t + 1 ≠ 0 := fun h => ht (by linarith)
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 ht
  change (onePointHurwitz g (n + 2)).eval t = _
  rw [eval_onePointHurwitz_add_two g n ht, eval_mul, eval_X, eval_mul, eval_C,
    eval_mobiusTransform _ _ _ _ _ (natDegree_onePointTransformed g n).le h1]
  have hx : (t + 1) / (t - 1) = -((1 * t + 1) / (-1 * t + 1)) := by
    rw [show -1 * t + 1 = -(t - 1) by ring, div_neg, neg_neg, one_mul]
  have hp : (t - 1) ^ n = (-1) ^ n * (-1 * t + 1) ^ n := by
    rw [← mul_pow]
    ring_nf
  have hs : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hx, onePointTransformed_eval_neg, hp]
  linear_combination t * (-1 * t + 1) ^ n *
    (J g n).eval ((1 * t + 1) / (-1 * t + 1)) / ((n : ℝ) + 2) * hs

/-- The reduced polynomial is the Möbius transform of `J_{g,n}`, up to the factor `1/(n + 2)`. -/
theorem onePointHurwitzReduced_add_two (g n : ℕ) :
    onePointHurwitzReduced g (n + 2) =
      C (1 / ((n : ℝ) + 2)) * mobiusTransform n 1 1 (-1) 1 (J g n) := by
  rw [onePointHurwitzReduced, onePointHurwitz_add_two, mul_divByMonic_cancel_left _ monic_X]

/-- `H^t_{g,1}(d) = t · (H^t_{g,1}(d) / t)` for `d ≥ 2`. -/
theorem onePointHurwitz_eq_X_mul_reduced (g n : ℕ) :
    onePointHurwitz g (n + 2) = X * onePointHurwitzReduced g (n + 2) := by
  rw [onePointHurwitzReduced_add_two, onePointHurwitz_add_two]

/-! ### Transfer to the reduced polynomials -/

/-- If `J_{g,n}` is rooted in `(-1, 1)`, then `H^t_{g,1}(n + 2) / t` has only negative roots. -/
theorem onePointHurwitzReduced_isRealRootedIn {g n : ℕ}
    (h : IsRealRootedIn (Set.Ioo (-1) 1) (J g n)) :
    IsRealRootedIn (Set.Iio 0) (onePointHurwitzReduced g (n + 2)) := by
  rw [onePointHurwitzReduced_add_two]
  refine IsRealRootedIn.C_mul (by positivity) <|
    (h.mobiusTransform_of_natDegree_eq (by norm_num) (natDegree_onePointTransformed g n)).mono ?_
  rintro x ⟨hx, h1, h2⟩
  rcases lt_or_gt_of_ne hx with h | h
  · rw [lt_div_iff_of_neg h] at h1
    linarith
  · rw [div_lt_iff₀ h] at h2
    exact (by linarith : x < 0)

/-- If `J_{g,n}` is rooted in `(-1, 1)`, then `H^t_{g,1}(n + 2)` is real-rooted with all roots
nonpositive. -/
theorem onePointHurwitz_isRealRootedIn {g n : ℕ} (h : IsRealRootedIn (Set.Ioo (-1) 1) (J g n)) :
    IsRealRootedIn (Set.Iic 0) (onePointHurwitz g (n + 2)) := by
  rw [onePointHurwitz_eq_X_mul_reduced]
  exact (IsRealRootedIn.X (by simp)).mul
    ((onePointHurwitzReduced_isRealRootedIn h).mono Set.Iio_subset_Iic_self)

/-- If `J_{g,n}` is rooted in `(-1, 1)` with simple roots, then so is `H^t_{g,1}(n + 2) / t`. -/
theorem onePointHurwitzReduced_hasSimpleRoots {g n : ℕ}
    (h : IsRealRootedIn (Set.Ioo (-1) 1) (J g n)) (hs : HasSimpleRoots (J g n)) :
    HasSimpleRoots (onePointHurwitzReduced g (n + 2)) := by
  have h' := hs.mobiusTransform (a := 1) (b := 1) (c := -1) (d := 1) h.splits (by norm_num)
    fun r hr => by
      have := (h.mem_of_mem_roots hr).1
      intro h
      linarith
  rw [natDegree_onePointTransformed] at h'
  rw [onePointHurwitzReduced_add_two]
  exact h'.C_mul (by positivity)

/-- If `J_{g,n}` is rooted in `(-1, 1)`, then `H^t_{g,1}(n + 2) / t` has degree `n`. -/
theorem natDegree_onePointHurwitzReduced {g n : ℕ}
    (h : IsRealRootedIn (Set.Ioo (-1) 1) (J g n)) :
    (onePointHurwitzReduced g (n + 2)).natDegree = n := by
  rw [onePointHurwitzReduced_add_two, natDegree_C_mul (by positivity),
    natDegree_mobiusTransform_eq_of_ne_zero _ _ _ _ _ h.splits h.ne_zero
      (natDegree_onePointTransformed g n) (by norm_num) (by norm_num),
    rootMultiplicity_eq_zero fun hr => by simpa using (h.mem_of_isRoot hr).1, Nat.sub_zero]

/-- If `J_{g,n}` is rooted in `(-1, 1)`, then `H^t_{g,1}(n + 2) / t` has positive leading
coefficient. -/
theorem onePointHurwitzReduced_hasPosLeadingCoeff {g n : ℕ}
    (h : IsRealRootedIn (Set.Ioo (-1) 1) (J g n)) :
    HasPosLeadingCoeff (onePointHurwitzReduced g (n + 2)) := by
  have hK := onePointHurwitzReduced_isRealRootedIn h
  have h0 : 0 < (onePointHurwitzReduced g (n + 2)).eval 0 := by
    rw [onePointHurwitzReduced_add_two, eval_mul, eval_C,
      eval_mobiusTransform _ _ _ _ _ (natDegree_onePointTransformed g n).le (by norm_num)]
    simp only [mul_zero, zero_add, div_one, one_pow, one_mul]
    exact mul_pos (by positivity) (onePointTransformed_eval_one_pos g n)
  rw [hK.splits.eval_eq_prod_roots] at h0
  refine (pos_iff_pos_of_mul_pos h0).2 (Multiset.prod_pos fun y hy => ?_)
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  have : t < 0 := hK.mem_of_mem_roots ht
  linarith

/-- **Möbius transfer of interlacing.**  If `J_{g,n} ≪ J_{g',n+1}` with both rooted in
`(-1, 1)`, then `H^t_{g,1}(n + 2) / t ≪ H^t_{g',1}(n + 3) / t`. -/
theorem onePointHurwitzReduced_strictInterl {g g' n : ℕ}
    (h : StrictInterl (J g n) (J g' (n + 1)))
    (hJ : IsRealRootedIn (Set.Ioo (-1) 1) (J g n))
    (hJ' : IsRealRootedIn (Set.Ioo (-1) 1) (J g' (n + 1))) :
    StrictInterl (onePointHurwitzReduced g (n + 2)) (onePointHurwitzReduced g' (n + 3)) := by
  have h' := h.mobiusTransform (a := 1) (b := 1) (c := -1) (d := 1) (by norm_num)
    (fun r hr => by linarith [(hJ.mem_of_mem_roots hr).1])
    (fun r hr => by linarith [(hJ'.mem_of_mem_roots hr).1])
  rw [natDegree_onePointTransformed, natDegree_onePointTransformed] at h'
  rw [onePointHurwitzReduced_add_two, show n + 3 = n + 1 + 2 by lia,
    onePointHurwitzReduced_add_two]
  exact (h'.C_mul_left (by positivity)).C_mul_right (by positivity)

/-- If `J_{g,n}` and `J_{g',n'}` are rooted in `(-1, 1)` without common roots, then
`H^t_{g,1}(n + 2) / t` and `H^t_{g',1}(n' + 2) / t` have no common roots. -/
theorem onePointHurwitzReduced_not_isRoot {g g' n n' : ℕ}
    (hJ : IsRealRootedIn (Set.Ioo (-1) 1) (J g n))
    (hno : ∀ x, (J g n).IsRoot x → ¬ (J g' n').IsRoot x) {t : ℝ}
    (ht : (onePointHurwitzReduced g (n + 2)).IsRoot t) :
    ¬ (onePointHurwitzReduced g' (n' + 2)).IsRoot t := by
  have hneg : t < 0 := (onePointHurwitzReduced_isRealRootedIn hJ).mem_of_isRoot ht
  have h1 : -1 * t + 1 ≠ 0 := by linarith
  have hval {g n : ℕ} (hr : (onePointHurwitzReduced g (n + 2)).IsRoot t) :
      (J g n).IsRoot ((1 * t + 1) / (-1 * t + 1)) := by
    rw [IsRoot, onePointHurwitzReduced_add_two, eval_mul, eval_C,
      eval_mobiusTransform _ _ _ _ _ (natDegree_onePointTransformed g n).le h1] at hr
    have h2 : (1 / ((n : ℝ) + 2)) * (-1 * t + 1) ^ n ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero _ h1)
    exact (mul_eq_zero.1 (by rw [← mul_assoc] at hr; exact hr)).resolve_left h2
  exact fun ht' => hno _ (hval ht) (hval ht')

/-! ### Roots of `J_{g,n}` -/

/-- Consecutive interlacing places all roots of every `J_{g,n}` in `(-1, 1)`: the value at `1`
is positive, so the roots stay below `1`, and parity gives the lower bound. -/
theorem onePointTransformed_isRealRootedIn_of_strictInterl {g : ℕ}
    (h : ∀ m, StrictInterl (J g m) (J g (m + 1))) (n : ℕ) :
    IsRealRootedIn (Set.Ioo (-1) 1) (J g n) := by
  have hlt : ∀ n, ∀ t ∈ (J g n).roots, t < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      exact (roots_lt_iff_eval_pos_of_interlaces ((h n).toInterlaces (by
        rw [natDegree_onePointTransformed, natDegree_onePointTransformed]))
        (onePointTransformed_hasPosLeadingCoeff g (n + 1)) ih).2
        (onePointTransformed_eval_one_pos g (n + 1))
  have hne := (onePointTransformed_hasPosLeadingCoeff g n).ne_zero
  refine ⟨hne, (h n).1.2, fun t ht => ⟨?_, hlt n t ht⟩⟩
  have hneg : -t ∈ (J g n).roots := by
    rw [mem_roots hne, IsRoot.def, onePointTransformed_eval_neg,
      ((mem_roots hne).1 ht).eq_zero, mul_zero]
  linarith [hlt n _ hneg]

/-- **Cross-genus interlacing implies consecutive interlacing, uniformly in the genus**
(Abdelli): if `J_{g+1,m} ≪ J_{g,m+1}` strictly for every `m`, then `J_{g+1,m} ≪ J_{g+1,m+1}`
strictly for every `m`.  At a root `r` of `J_{g+1,m+1}`, the recursion gives
`(m + 4) J_{g+1,m+2}(r) = -(m + 1) J_{g+1,m}(r) + (m + 4)(m + 3)² J_{g,m+2}(r)`, and both terms
have the sign opposite to `J_{g+1,m+1}'(r)`. -/
theorem onePointTransformed_strictInterl_succ_of_cross (g : ℕ)
    (hcross : ∀ m, StrictInterl (J (g + 1) m) (J g (m + 1)) ∧
      ∀ x, (J (g + 1) m).IsRoot x → ¬ (J g (m + 1)).IsRoot x) (m : ℕ) :
    StrictInterl (J (g + 1) m) (J (g + 1) (m + 1)) ∧
      ∀ x, (J (g + 1) m).IsRoot x → ¬ (J (g + 1) (m + 1)).IsRoot x := by
  have hpos := onePointTransformed_hasPosLeadingCoeff
  induction m with
  | zero =>
    refine ⟨StrictInterl.of_natDegree_eq_zero_left (by simp) (by simp)
      (hpos _ 1).ne_zero (natDegree_onePointTransformed _ 1).le, fun x hx => ?_⟩
    simp at hx
  | succ m ih =>
    obtain ⟨hcons, hno⟩ := ih
    obtain ⟨hcr, hnocr⟩ := hcross (m + 1)
    have hsign (r : ℝ) (hr : (J (g + 1) (m + 1)).IsRoot r) :
        (J (g + 1) (m + 2)).eval r * (J (g + 1) (m + 1)).derivative.eval r < 0 := by
      have h1 := hcons.eval_mul_derivative_pos_of_right_root_of_no_common (hpos _ _) (hpos _ _)
        hno hr
      have h2 := hcr.eval_mul_derivative_neg_of_left_root_of_no_common (hpos _ _) (hpos _ _)
        hnocr hr
      have hrec := congrArg (eval r) (onePointTransformed_succ_add_two g m)
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, hr.eq_zero, mul_zero,
        zero_sub] at hrec
      have hm : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      refine neg_of_mul_neg_right (a := (m : ℝ) + 4) ?_ hm.le
      have h3 : 0 < ((m : ℝ) + 1) *
          ((J (g + 1) m).eval r * (J (g + 1) (m + 1)).derivative.eval r) :=
        mul_pos (by positivity) h1
      have h4 : ((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 *
          ((J g (m + 2)).eval r * (J (g + 1) (m + 1)).derivative.eval r) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) h2
      linear_combination (J (g + 1) (m + 1)).derivative.eval r * hrec + h3 + h4
    refine ⟨strictInterl_of_eval_mul_derivative_neg hcons.2.1.2 (hpos _ _) (hpos _ _)
      (by rw [natDegree_onePointTransformed]; lia)
      (by rw [natDegree_onePointTransformed, natDegree_onePointTransformed]; lia)
      (by rw [natDegree_onePointTransformed, natDegree_onePointTransformed]) hsign,
      fun r hr hr' => ?_⟩
    have := hsign r hr
    rw [hr'.eq_zero, zero_mul] at this
    exact lt_irrefl 0 this

/-! ### The weighted cross-genus Wronskian -/

/-- The weighted discrete cross-genus Wronskian
`D̃_{g+1,n} = (n + 3)(2n + 5) J_{g+1,n+1} J_{g,n+1} - (n + 4)(2n + 3) J_{g+1,n} J_{g,n+2}`. -/
def crossGenusWronskian (g n : ℕ) : ℝ[X] :=
  C (((n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * J (g + 1) (n + 1) * J g (n + 1) -
    C (((n : ℝ) + 4) * (2 * (n : ℝ) + 3)) * J (g + 1) n * J g (n + 2)

/-- **Weighted discrete Wronskian identity** (Abdelli), for genus `g + 2 ≥ 2` and all `n`:
`(n + 3) D̃_{g+2,n+1} = (n + 2) D̃_{g+2,n} + 3 J_{g+2,n} J_{g+1,n+2}
  + (n + 3)(n + 4) ((2n + 7)(n + 3)² J_{g+1,n+2}² - (2n + 5)(n + 5)(n + 4) J_{g+2,n+1} J_{g,n+3})`.
-/
theorem crossGenusWronskian_succ (g n : ℕ) :
    C ((n : ℝ) + 3) * crossGenusWronskian (g + 1) (n + 1) =
      C ((n : ℝ) + 2) * crossGenusWronskian (g + 1) n + C 3 * J (g + 2) n * J (g + 1) (n + 2) +
        C (((n : ℝ) + 3) * ((n : ℝ) + 4)) *
          (C ((2 * (n : ℝ) + 7) * ((n : ℝ) + 3) ^ 2) * J (g + 1) (n + 2) ^ 2 -
            C ((2 * (n : ℝ) + 5) * ((n : ℝ) + 5) * ((n : ℝ) + 4)) * J (g + 2) (n + 1) *
              J g (n + 3)) := by
  have h1 := onePointTransformed_succ_add_two (g + 1) n
  have h2 := onePointTransformed_succ_add_two g (n + 1)
  rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at h2
  simp only [crossGenusWronskian]
  linear_combination (norm := ring_C)
    (C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 3) * J (g + 1) (n + 2)) * h1 -
      (C ((n : ℝ) + 3) * C (2 * (n : ℝ) + 5) * J (g + 2) (n + 1)) * h2

end RealRooted.MonotoneHurwitz
