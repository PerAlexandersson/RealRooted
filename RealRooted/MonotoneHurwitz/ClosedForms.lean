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

public import RealRooted.MonotoneHurwitz.OnePoint
public import RealRooted.Legendre.Unshifted
public import RealRooted.Legendre.IteratedDerivative
import Mathlib.Tactic

/-!
# Closed forms for the transformed one-point Hurwitz polynomials

For genus `g ≤ 3` the transformed polynomials `J_{g,n} = onePointTransformed g n` are short
combinations of derivatives of Legendre polynomials `P_m = legendreReal m`:

* `(n + 1)(n + 2) J_{0,n} = 2 P'_{n+1}`;
* `3 J_{1,n} = P''_{n+2}`;
* `180 J_{2,n} = (5n² + 27n + 40) P'''_{n+3} - 4 P^{(4)}_{n+4}`;
* `22680 J_{3,n} = (35n⁴ + 462n³ + 2329n² + 5238n + 4536) P^{(4)}_{n+4}
    - 12 (7n² + 41n + 84) P^{(5)}_{n+5} + 48 P^{(6)}_{n+6}`.

Each is proved by strong induction on `n` from the recursion of `J_{g,n}`, the closed form in
genus `g - 1`, and the Legendre identities of `RealRooted.Legendre.IteratedDerivative`.

This module ports the closed forms `J0_eq`, `J1_eq`, `J2_eq` and `J3_eq` of Khaled Abdelli's
MIT-licensed formalization 1khvled/symcat-open-problems @ 4c14afa (`MonotoneHurwitzGeneral.lean`).
Changes: denominators are cleared in the statements, and each inductive step is a single
`linear_combination` whose coefficients were found by solving a linear system offline.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.MonotoneHurwitz

local notation "P" => legendreReal
local notation "J" => onePointTransformed

/-- Push `C` through ring operations and casts, normalise indices, then close by `ring1`. -/
local macro "ring_C" : tactic =>
  `(tactic| ((try simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, map_ofNat,
    map_one, map_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, add_assoc,
    Nat.reduceAdd, Function.iterate_one]); ring1))

/-- Genus zero: `(n + 1)(n + 2) J_{0,n} = 2 P'_{n+1}`. -/
theorem onePointTransformed_zero_eq (n : ℕ) :
    C (((n : ℝ) + 1) * ((n : ℝ) + 2)) * J 0 n = C 2 * derivative (P (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have h := iterate_derivative_legendreReal_succ_self 1
      rw [Function.iterate_one] at h
      rw [onePointTransformed_apply_one, show ((4 : ℝ) ^ (0 + 1) - 1) / 3 = 1 by norm_num]
      simp only [h, Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_one, Nat.cast_zero]
      ring_C
    | n + 2 =>
      have h1 := ih (n + 1) (by lia)
      have h0 := ih n (by lia)
      refine mul_left_cancel₀ (C_ne_zero.2 (by positivity : ((n : ℝ) + 2) ≠ 0)) ?_
      linear_combination (norm := ring_C)
        (C (((n : ℝ) + 2) * ((n : ℝ) + 3))) * onePointTransformed_zero_add_two n +
        (C (2 * (n : ℝ) + 5) * X) * h1 +
        (C (-(n : ℝ) - 3)) * h0 +
        (C (-2)) * iterate_derivative_legendreReal_add_two 1 (n + 1)

/-- Genus one: `3 J_{1,n} = P''_{n+2}`. -/
theorem onePointTransformed_one_eq (n : ℕ) :
    C 3 * J 1 n = derivative^[2] (P (n + 2)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [zero_add, Nat.cast_zero, onePointTransformed_apply_zero,
        iterate_derivative_legendreReal_self, Finset.prod_range_succ, Finset.prod_range_zero]
      ring_C
    | 1 =>
      rw [onePointTransformed_apply_one, show ((4 : ℝ) ^ (1 + 1) - 1) / 3 = 5 by norm_num]
      simp only [Nat.reduceAdd, Nat.cast_one, iterate_derivative_legendreReal_succ_self,
        Finset.prod_range_succ, Finset.prod_range_zero]
      ring_C
    | n + 2 =>
      have h1 := ih (n + 1) (by lia)
      have h0 := ih n (by lia)
      refine mul_left_cancel₀
        (C_ne_zero.2 (by positivity : ((n : ℝ) + 4) * (2 * (n : ℝ) + 7) ≠ 0)) ?_
      linear_combination (norm := ring_C)
        (C (3 * (2 * (n : ℝ) + 7))) * onePointTransformed_succ_add_two 0 n +
        (C ((2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 7)) * X) * h1 +
        (C (-((n : ℝ) + 1) * (2 * (n : ℝ) + 7))) * h0 +
        (C (3 * ((n : ℝ) + 3) * (2 * (n : ℝ) + 7))) * onePointTransformed_zero_eq (n + 2) +
        (C (-6 * ((n : ℝ) + 3))) * iterate_derivative_legendreReal_add_two_sub 1 (n + 2) +
        (C (-2 * (n : ℝ) - 5)) * iterate_derivative_legendreReal_add_two 2 (n + 2)

/-- Genus two: `180 J_{2,n} = (5n² + 27n + 40) P'''_{n+3} - 4 P^{(4)}_{n+4}`. -/
theorem onePointTransformed_two_eq (n : ℕ) :
    C 180 * J 2 n = C (5 * (n : ℝ) ^ 2 + 27 * n + 40) * derivative^[3] (P (n + 3)) -
      C 4 * derivative^[4] (P (n + 4)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [zero_add, Nat.cast_zero, onePointTransformed_apply_zero,
        iterate_derivative_legendreReal_self, Finset.prod_range_succ, Finset.prod_range_zero]
      ring_C
    | 1 =>
      rw [onePointTransformed_apply_one, show ((4 : ℝ) ^ (2 + 1) - 1) / 3 = 21 by norm_num]
      simp only [Nat.reduceAdd, Nat.cast_one, iterate_derivative_legendreReal_succ_self,
        Finset.prod_range_succ, Finset.prod_range_zero]
      ring_C
    | n + 2 =>
      have h1 := ih (n + 1) (by lia)
      have h0 := ih n (by lia)
      refine mul_left_cancel₀ (C_ne_zero.2 (by positivity :
        ((n : ℝ) + 4) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11) ≠ 0)) ?_
      linear_combination (norm := ring_C)
        (C (180 * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11))) * onePointTransformed_succ_add_two 1 n +
        (C ((2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) * X) * h1 +
        (C (-((n : ℝ) + 1) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11))) * h0 +
        (C (60 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11))) *
          onePointTransformed_one_eq (n + 2) +
        (C (-(2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 11) * (5 * (n : ℝ) ^ 2 + 37 * (n : ℝ) + 72))) *
          iterate_derivative_legendreReal_add_two 3 (n + 3) +
        (C (4 * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 9))) * iterate_derivative_legendreReal_add_two
          4 (n + 4) +
        (C (-60 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) * (2 * (n : ℝ) + 11))) *
          iterate_derivative_legendreReal_add_two_sub 2 (n + 3) +
        (C (8 * (2 * (n : ℝ) + 9) * (5 * (n : ℝ) + 17))) *
          iterate_derivative_legendreReal_add_two_sub 3 (n + 4)

/-- Genus three: `22680 J_{3,n} = (35n⁴ + 462n³ + 2329n² + 5238n + 4536) P^{(4)}_{n+4}
- 12 (7n² + 41n + 84) P^{(5)}_{n+5} + 48 P^{(6)}_{n+6}`. -/
theorem onePointTransformed_three_eq (n : ℕ) :
    C 22680 * J 3 n =
      C (35 * (n : ℝ) ^ 4 + 462 * n ^ 3 + 2329 * n ^ 2 + 5238 * n + 4536) *
          derivative^[4] (P (n + 4)) -
        C (12 * (7 * (n : ℝ) ^ 2 + 41 * n + 84)) * derivative^[5] (P (n + 5)) +
        C 48 * derivative^[6] (P (n + 6)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [zero_add, Nat.cast_zero, onePointTransformed_apply_zero,
        iterate_derivative_legendreReal_self, Finset.prod_range_succ, Finset.prod_range_zero]
      ring_C
    | 1 =>
      rw [onePointTransformed_apply_one, show ((4 : ℝ) ^ (3 + 1) - 1) / 3 = 85 by norm_num]
      simp only [Nat.reduceAdd, Nat.cast_one, iterate_derivative_legendreReal_succ_self,
        Finset.prod_range_succ, Finset.prod_range_zero]
      ring_C
    | n + 2 =>
      have h1 := ih (n + 1) (by lia)
      have h0 := ih n (by lia)
      refine mul_left_cancel₀ (C_ne_zero.2 (by positivity : ((n : ℝ) + 4) * (2 * (n : ℝ) + 11) *
        (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15) ≠ 0)) ?_
      linear_combination (norm := ring_C)
        (C (22680 * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15))) *
          onePointTransformed_succ_add_two 2 n +
        (C ((2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
          X) * h1 +
        (C (-((n : ℝ) + 1) * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15))) * h0 +
        (C (126 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) *
          (2 * (n : ℝ) + 15))) * onePointTransformed_two_eq (n + 2) +
        (C (-(2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15) * (35 * (n : ℝ) ^ 4 +
          602 * (n : ℝ) ^ 3 + 3925 * (n : ℝ) ^ 2 + 11422 * (n : ℝ) + 12600))) *
          iterate_derivative_legendreReal_add_two 4 (n + 4) +
        (C (12 * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 15) * (7 * (n : ℝ) ^ 2 +
          55 * (n : ℝ) + 132))) * iterate_derivative_legendreReal_add_two 5 (n + 5) +
        (C (-48 * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13))) *
          iterate_derivative_legendreReal_add_two 6 (n + 6) +
        (C (-126 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15) *
          (5 * (n : ℝ) ^ 2 + 47 * (n : ℝ) + 114))) * iterate_derivative_legendreReal_add_two_sub
          3 (n + 4) +
        (C (48 * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 15) * (28 * (n : ℝ) ^ 3 + 315 * (n : ℝ) ^ 2
          + 1199 * (n : ℝ) + 1542))) * iterate_derivative_legendreReal_add_two_sub 4 (n + 5) +
        (C (-96 * (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (7 * (n : ℝ) + 25))) *
          iterate_derivative_legendreReal_add_two_sub 5 (n + 6)

end RealRooted.MonotoneHurwitz
