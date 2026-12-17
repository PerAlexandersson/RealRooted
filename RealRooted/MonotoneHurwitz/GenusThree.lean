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
public import RealRooted.Legendre.IteratedDerivative
import RealRooted.MonotoneHurwitz.ClosedForms
import RealRooted.MonotoneHurwitz.GenusTwo
import RealRooted.Interlacing.OuterDifference
import RealRooted.MaWang.CriticalSign
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.MaWang.Weak.DerivativeSign
import Mathlib.Tactic

/-!
# Genus three: real roots and strict interlacing of `H^t_{3,1}(d)`

We prove Conjectures 3.13 and 3.14 of Coulter--Do--Moskovsky (arXiv:2308.04015) for the
one-point genus-three deformed monotone Hurwitz polynomials `H^t_{3,1}(d)`, `d ≥ 2`, as
`onePointHurwitz 3 d` (defined from their Theorem 3.12 recursion, see
`RealRooted.MonotoneHurwitz.OnePoint`), together with the cross-genus interlacing
`J_{3,m} ≪ J_{2,m+1}`:

* `onePointHurwitz_three_isRealRootedIn`: `H^t_{3,1}(d)` is real-rooted with nonpositive roots;
* `onePointHurwitzReduced_three_isRealRootedIn`, `onePointHurwitzReduced_three_hasSimpleRoots`;
* `onePointHurwitzReduced_three_strictInterl_succ`, `onePointHurwitzReduced_three_not_isRoot_succ`;
* `onePointTransformed_three_interlaces_two_succ` and
  `onePointHurwitzReduced_three_strictInterl_two_succ` (cross genus).

The proof follows Khaled Abdelli.  First `P^{(4)}_{n+4} ≪ J_{2,n+1}` by the Ma--Wang criterion,
using `180 J_{2,n+1} = (n + 5)(5n + 8) P'''_{n+4} - 4x P^{(4)}_{n+4}` and the differential
equation of `P'''_{n+4}`.  Then the master identity
`22680 (n + 5)(5n + 8)(1 - x²)² J_{3,n} + 2160 (n + 1)(n + 8) x ((7n² + 33n + 40) x² - (7n² + 33n))
J_{2,n+1} = Q_n(x) P^{(4)}_{n+4}` with a biquadratic `Q_n > 0` (negative discriminant) shows
that `J_{3,n}` has the sign of `P^{(4)}_{n+4}` at the roots of `J_{2,n+1}`, which gives
`J_{3,n} ≪ J_{2,n+1}`; the uniform cross-to-consecutive theorem finishes.

This module ports `g3A`, `g3B`, `g3C`, `g3_biquadratic_pos`, `J3_master_identity`, the genus-3
interlacing theorems and the genus-3 cases of `CDM25_Conj_3_13`, `CDM25_Conj_3_14` of Khaled
Abdelli's MIT-licensed formalization 1khvled/symcat-open-problems @ 4c14afa
(`MonotoneHurwitzGeneral.lean`).  Changes: the master identity is one `linear_combination`
with offline-computed coefficients; interlacing uses the Ma--Wang criteria and RealRooted's
`StrictInterl` instead of sorted root witnesses.
-/

@[expose] public section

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

/-- The biquadratic multiplier `Q_n = A_n x⁴ + B_n x² + C_n` of the genus-three master
identity. -/
def genusThreeMultiplier (n : ℕ) : ℝ[X] :=
  C (175 * (n : ℝ) ^ 6 + 3045 * n ^ 5 + 22783 * n ^ 4 + 93339 * n ^ 3 + 219322 * n ^ 2 +
      278376 * n + 146880) * X ^ 4 -
    C (2 * (175 * (n : ℝ) ^ 6 + 3045 * n ^ 5 + 21151 * n ^ 4 + 74763 * n ^ 3 + 136714 * n ^ 2 +
      103272 * n + 8640)) * X ^ 2 +
    C (175 * (n : ℝ) ^ 6 + 3045 * n ^ 5 + 19519 * n ^ 4 + 56187 * n ^ 3 + 71386 * n ^ 2 +
      37608 * n + 8640)

/-- `Q_n(x) > 0` for every real `x`: its discriminant `B_n² - 4 A_n C_n` is negative. -/
theorem genusThreeMultiplier_eval_pos (n : ℕ) (x : ℝ) : 0 < (genusThreeMultiplier n).eval x := by
  set a : ℝ := 175 * (n : ℝ) ^ 6 + 3045 * n ^ 5 + 22783 * n ^ 4 + 93339 * n ^ 3 +
    219322 * n ^ 2 + 278376 * n + 146880
  set b : ℝ := 2 * (175 * (n : ℝ) ^ 6 + 3045 * n ^ 5 + 21151 * n ^ 4 + 74763 * n ^ 3 +
    136714 * n ^ 2 + 103272 * n + 8640)
  set c : ℝ := 175 * (n : ℝ) ^ 6 + 3045 * n ^ 5 + 19519 * n ^ 4 + 56187 * n ^ 3 +
    71386 * n ^ 2 + 37608 * n + 8640
  have ha : 0 < a := by positivity
  have hdisc : 0 < 4 * a * c - b ^ 2 := by
    have h : 4 * a * c - b ^ 2 = 4608 * (313 * (n : ℝ) ^ 8 + 9668 * n ^ 7 + 118426 * n ^ 6 +
        769634 * n ^ 5 + 2928529 * n ^ 4 + 6640838 * n ^ 3 + 8525832 * n ^ 2 + 5333760 * n +
        1036800) := by
      ring
    rw [h]
    positivity
  have hval : (genusThreeMultiplier n).eval x = a * x ^ 4 - b * x ^ 2 + c := by
    simp [genusThreeMultiplier, a, b, c]
  rw [hval]
  have hsq : 4 * a * (a * x ^ 4 - b * x ^ 2 + c) =
      (2 * a * x ^ 2 - b) ^ 2 + (4 * a * c - b ^ 2) := by
    ring
  nlinarith [sq_nonneg (2 * a * x ^ 2 - b)]

/-- **Master identity in genus three** (Abdelli):
`22680 (n + 5)(5n + 8)(1 - x²)² J_{3,n} + 2160 (n + 1)(n + 8) x ((7n² + 33n + 40) x² - (7n² + 33n))
J_{2,n+1} = Q_n P^{(4)}_{n+4}`. -/
theorem onePointTransformed_three_master_identity (n : ℕ) :
    C (22680 * ((n : ℝ) + 5) * (5 * n + 8)) * (1 - X ^ 2) ^ 2 * J 3 n +
      C (2160 * ((n : ℝ) + 1) * (n + 8)) * X *
        (C (7 * (n : ℝ) ^ 2 + 33 * n + 40) * X ^ 2 - C (7 * (n : ℝ) ^ 2 + 33 * n)) * J 2 (n + 1) =
      genusThreeMultiplier n * derivative^[4] (P (n + 4)) := by
  rw [genusThreeMultiplier]
  linear_combination (norm := ring_C)
    (C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) + C (-2 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * X ^ 2 +
      C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * X ^ 4) * onePointTransformed_three_eq n +
    (C (-12 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 8) * (7 * (n : ℝ) + 33)) * X + C (12 *
      ((n : ℝ) + 1) * ((n : ℝ) + 8) * (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ) + 40)) * X ^ 3) *
      onePointTransformed_two_eq (n + 1) +
    (C (48 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 8) * (7 * (n : ℝ) + 33)) * X + C (-48 *
      ((n : ℝ) + 1) * ((n : ℝ) + 8) * (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ) + 40)) * X ^ 3) *
      iterate_derivative_legendreReal_succ_sub_X_mul 3 (n + 4) +
    (C (-12 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (7 * (n : ℝ) ^ 2 + 37 * (n : ℝ) + 40)) + C (24
      * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (7 * (n : ℝ) ^ 2 + 37 * (n : ℝ) + 40)) * X ^ 2 +
      C (-12 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (7 * (n : ℝ) ^ 2 + 37 * (n : ℝ) + 40)) *
      X ^ 4) * iterate_derivative_legendreReal_succ_sub_X_mul 4 (n + 4) +
    (C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * X + C (-96 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8))
      * X ^ 3 + C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * X ^ 5) *
      iterate_derivative_legendreReal_succ_sub_X_mul 5 (n + 4) +
    (C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) + C (-96 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) *
      X ^ 2 + C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * X ^ 4) *
      iterate_derivative_legendreReal_succ_sub_X_mul 5 (n + 5) +
    (C (-12 * (n : ℝ) * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (7 * (n : ℝ) + 33)) * X + C (12 *
      ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ) + 40)) * X ^ 3) *
      iterate_derivative_legendreReal_differential_equation 3 (n + 4) +
    (C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * X ^ 2 + C (-48 * ((n : ℝ) + 5) * (5 * (n : ℝ) +
      8)) * X ^ 4) * iterate_derivative_legendreReal_differential_equation 4 (n + 4)

/-- `180 J_{2,n+1} = (n + 5)(5n + 8) P'''_{n+4} - 4x P^{(4)}_{n+4}`. -/
theorem onePointTransformed_two_succ_eq_reduced (n : ℕ) :
    C 180 * J 2 (n + 1) = C (((n : ℝ) + 5) * (5 * n + 8)) * derivative^[3] (P (n + 4)) -
      C 4 * X * derivative^[4] (P (n + 4)) := by
  linear_combination (norm := ring_C) onePointTransformed_two_eq_reduced (n + 1)

/-! ### `P^{(4)}_{n+4} ≪ J_{2,n+1}` -/

/-- The sign condition at the roots of `P^{(4)}_{n+4}`. -/
private theorem eval_two_succ_mul_derivative_neg (n : ℕ) {r : ℝ}
    (hr : (derivative^[4] (P (n + 4))).IsRoot r) :
    (J 2 (n + 1)).eval r * (derivative^[4] (P (n + 4))).derivative.eval r < 0 := by
  have hD := iterate_derivative_legendreReal_isRealRootedIn (k := 4) (n := n + 4) (by lia)
  have hS := iterate_derivative_legendreReal_hasSimpleRoots (k := 4) (n := n + 4) (by lia)
  have hr1 := hD.mem_of_isRoot hr
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr1.1, hr1.2]
  have hd5 : (derivative^[5] (P (n + 4))).eval r ≠ 0 := by
    have h := hS.eval_derivative_ne_zero hr
    rwa [← Function.iterate_succ_apply' derivative] at h
  rw [← Function.iterate_succ_apply' derivative]
  have hred := congrArg (eval r) (onePointTransformed_two_succ_eq_reduced n)
  have hode := congrArg (eval r) (iterate_derivative_legendreReal_differential_equation 3 (n + 4))
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow, eval_one, eval_zero,
    Nat.cast_add, Nat.cast_ofNat, Nat.reduceAdd] at hred hode
  have hr0 : (derivative^[4] (P (n + 4))).eval r = 0 := hr
  have hd3 : (derivative^[3] (P (n + 4))).eval r ≠ 0 := by
    intro h3
    rw [hr0, h3] at hode
    exact hd5 ((mul_eq_zero.1 (by linear_combination hode)).resolve_left h1r.ne')
  have hkey : 180 * (1 - r ^ 2) *
      ((J 2 (n + 1)).eval r * (derivative^[5] (P (n + 4))).eval r) =
      -(((n : ℝ) + 5) * (5 * n + 8) * ((n + 1) * (n + 8))) *
        (derivative^[3] (P (n + 4))).eval r ^ 2 := by
    linear_combination ((1 - r ^ 2) * (derivative^[5] (P (n + 4))).eval r) * hred +
      (((n : ℝ) + 5) * (5 * n + 8) * (derivative^[3] (P (n + 4))).eval r) * hode +
      (8 * r * (((n : ℝ) + 5) * (5 * n + 8)) * (derivative^[3] (P (n + 4))).eval r -
        4 * r * (1 - r ^ 2) * (derivative^[5] (P (n + 4))).eval r) * hr0
  have hneg : 180 * (1 - r ^ 2) *
      ((J 2 (n + 1)).eval r * (derivative^[5] (P (n + 4))).eval r) < 0 := by
    rw [hkey, neg_mul]
    exact neg_neg_of_pos (mul_pos (by positivity) (by positivity))
  exact neg_of_mul_neg_right hneg (by positivity)

/-- `P^{(4)}_{n+4}` and `J_{2,n+1}` have no common root. -/
theorem iterate_derivative_legendreReal_not_isRoot_two_succ (n : ℕ) {x : ℝ}
    (hx : (derivative^[4] (P (n + 4))).IsRoot x) : ¬ (J 2 (n + 1)).IsRoot x := fun h => by
  have h' := eval_two_succ_mul_derivative_neg n hx
  rw [IsRoot.def.1 h, zero_mul] at h'
  exact lt_irrefl 0 h'

/-- `P^{(4)}_{n+4} ≪ J_{2,n+1}` (Abdelli). -/
theorem iterate_derivative_legendreReal_strictInterl_two_succ (n : ℕ) :
    StrictInterl (derivative^[4] (P (n + 4))) (J 2 (n + 1)) := by
  have hpos := hasPosLeadingCoeff_iterate_derivative_legendreReal (k := 4) (n := n + 4) (by lia)
  have hdeg := natDegree_iterate_derivative_legendreReal 4 (n + 4)
  have hJ := onePointTransformed_hasPosLeadingCoeff 2 (n + 1)
  have hJdeg := natDegree_onePointTransformed 2 (n + 1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact StrictInterl.of_natDegree_eq_zero_left hpos.ne_zero (by rw [hdeg]) hJ.ne_zero
      (by rw [hJdeg])
  · exact strictInterl_of_eval_mul_derivative_neg
      (iterate_derivative_legendreReal_isRealRootedIn (by lia)).splits hpos hJ
      (by rw [hdeg]; lia) (by rw [hdeg, hJdeg]; lia) (by rw [hdeg, hJdeg]; lia)
      fun r hr => eval_two_succ_mul_derivative_neg n hr

/-! ### Cross-genus and consecutive interlacing of `J_{3,n}` -/

/-- The sign condition at the roots of `J_{2,n+1}`. -/
private theorem eval_three_mul_derivative_two_succ_pos (n : ℕ) {r : ℝ}
    (hr : (J 2 (n + 1)).IsRoot r) :
    0 < (J 3 n).eval r * (J 2 (n + 1)).derivative.eval r := by
  have hr1 := (onePointTransformed_two_isRealRootedIn (n + 1)).mem_of_isRoot hr
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr1.1, hr1.2]
  have hG := (iterate_derivative_legendreReal_strictInterl_two_succ n)
    |>.eval_mul_derivative_pos_of_right_root_of_no_common
      (hasPosLeadingCoeff_iterate_derivative_legendreReal (by lia))
      (onePointTransformed_hasPosLeadingCoeff 2 (n + 1))
      (fun _ hx => iterate_derivative_legendreReal_not_isRoot_two_succ n hx) hr
  have hQ := genusThreeMultiplier_eval_pos n r
  have hm := congrArg (eval r) (onePointTransformed_three_master_identity n)
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_one] at hm
  have hr0 : (J 2 (n + 1)).eval r = 0 := hr
  rw [hr0, mul_zero, add_zero] at hm
  have hkey : 22680 * ((n : ℝ) + 5) * (5 * n + 8) * (1 - r ^ 2) ^ 2 *
      ((J 3 n).eval r * (J 2 (n + 1)).derivative.eval r) =
      (genusThreeMultiplier n).eval r *
        ((derivative^[4] (P (n + 4))).eval r * (J 2 (n + 1)).derivative.eval r) := by
    linear_combination (J 2 (n + 1)).derivative.eval r * hm
  have hpos : 0 < 22680 * ((n : ℝ) + 5) * (5 * n + 8) * (1 - r ^ 2) ^ 2 *
      ((J 3 n).eval r * (J 2 (n + 1)).derivative.eval r) := by
    rw [hkey]
    exact mul_pos hQ hG
  exact pos_of_mul_pos_right hpos (by positivity)

/-- **Cross-genus interlacing** (Abdelli): `J_{3,m}` interlaces `J_{2,m+1}`. -/
theorem onePointTransformed_three_interlaces_two_succ (m : ℕ) :
    Interlaces (J 3 m) (J 2 (m + 1)) :=
  interlaces_of_eval_mul_derivative_pos (onePointTransformed_two_isRealRootedIn (m + 1)).splits
    (onePointTransformed_hasPosLeadingCoeff 2 (m + 1))
    (by rw [natDegree_onePointTransformed, natDegree_onePointTransformed]; lia)
    fun _ hr => eval_three_mul_derivative_two_succ_pos m hr

/-- `J_{3,m}` and `J_{2,m+1}` have no common root. -/
theorem onePointTransformed_three_not_isRoot_two_succ (m : ℕ) {x : ℝ}
    (hx : (J 3 m).IsRoot x) : ¬ (J 2 (m + 1)).IsRoot x := fun h => by
  have h' := eval_three_mul_derivative_two_succ_pos m h
  rw [IsRoot.def.1 hx, zero_mul] at h'
  exact lt_irrefl 0 h'

/-- **Strict consecutive interlacing in genus three** (Abdelli): `J_{3,m} ≪ J_{3,m+1}` with no
common root. -/
theorem onePointTransformed_three_strictInterl_succ (m : ℕ) :
    StrictInterl (J 3 m) (J 3 (m + 1)) ∧
      ∀ x, (J 3 m).IsRoot x → ¬ (J 3 (m + 1)).IsRoot x :=
  onePointTransformed_strictInterl_succ_of_cross 2
    (fun m => ⟨(onePointTransformed_three_interlaces_two_succ m).toStrictInterl,
      fun _ hx => onePointTransformed_three_not_isRoot_two_succ m hx⟩) m

/-- `J_{3,n}` is real-rooted with all roots in `(-1, 1)`. -/
theorem onePointTransformed_three_isRealRootedIn (n : ℕ) :
    IsRealRootedIn (Set.Ioo (-1) 1) (J 3 n) :=
  onePointTransformed_isRealRootedIn_of_strictInterl
    (fun m => (onePointTransformed_three_strictInterl_succ m).1) n

/-- `J_{3,n}` has simple roots. -/
theorem onePointTransformed_three_hasSimpleRoots (n : ℕ) : HasSimpleRoots (J 3 n) :=
  ((onePointTransformed_three_strictInterl_succ n).1.hasSimpleRoots_of_no_common_root
    fun _ h => (onePointTransformed_three_strictInterl_succ n).2 _ h.1 h.2).1

/-! ### Genus three: the Hurwitz polynomials -/

/-- **Coulter--Do--Moskovsky, Conjecture 3.13 for `(g, n) = (3, 1)`** (Abdelli): for `d ≥ 2`,
`H^t_{3,1}(d)` is real-rooted with all roots nonpositive. -/
theorem onePointHurwitz_three_isRealRootedIn (n : ℕ) :
    IsRealRootedIn (Set.Iic 0) (onePointHurwitz 3 (n + 2)) :=
  onePointHurwitz_isRealRootedIn (onePointTransformed_three_isRealRootedIn n)

/-- For `d ≥ 2`, the roots of `H^t_{3,1}(d) / t` are real and negative. -/
theorem onePointHurwitzReduced_three_isRealRootedIn (n : ℕ) :
    IsRealRootedIn (Set.Iio 0) (onePointHurwitzReduced 3 (n + 2)) :=
  onePointHurwitzReduced_isRealRootedIn (onePointTransformed_three_isRealRootedIn n)

/-- For `d ≥ 2`, `H^t_{3,1}(d) / t` has simple roots. -/
theorem onePointHurwitzReduced_three_hasSimpleRoots (n : ℕ) :
    HasSimpleRoots (onePointHurwitzReduced 3 (n + 2)) :=
  onePointHurwitzReduced_hasSimpleRoots (onePointTransformed_three_isRealRootedIn n)
    (onePointTransformed_three_hasSimpleRoots n)

/-- `H^t_{3,1}(n + 2) / t` has degree `n`. -/
theorem natDegree_onePointHurwitzReduced_three (n : ℕ) :
    (onePointHurwitzReduced 3 (n + 2)).natDegree = n :=
  natDegree_onePointHurwitzReduced (onePointTransformed_three_isRealRootedIn n)

/-- **Coulter--Do--Moskovsky, Conjecture 3.14 for `(g, n) = (3, 1)`** (Abdelli): for `d ≥ 2`,
the nonzero roots of `H^t_{3,1}(d)` and `H^t_{3,1}(d + 1)` interlace. -/
theorem onePointHurwitzReduced_three_strictInterl_succ (n : ℕ) :
    StrictInterl (onePointHurwitzReduced 3 (n + 2)) (onePointHurwitzReduced 3 (n + 3)) :=
  onePointHurwitzReduced_strictInterl (onePointTransformed_three_strictInterl_succ n).1
    (onePointTransformed_three_isRealRootedIn n) (onePointTransformed_three_isRealRootedIn (n + 1))

/-- The interlacing of `onePointHurwitzReduced_three_strictInterl_succ` is strict. -/
theorem onePointHurwitzReduced_three_not_isRoot_succ (n : ℕ) {t : ℝ}
    (ht : (onePointHurwitzReduced 3 (n + 2)).IsRoot t) :
    ¬ (onePointHurwitzReduced 3 (n + 3)).IsRoot t :=
  onePointHurwitzReduced_not_isRoot (n' := n + 1) (onePointTransformed_three_isRealRootedIn n)
    (onePointTransformed_three_strictInterl_succ n).2 ht

/-- Cross-genus interlacing of the Hurwitz polynomials: for `d ≥ 2`, the nonzero roots of
`H^t_{3,1}(d)` and `H^t_{2,1}(d + 1)` strictly interlace. -/
theorem onePointHurwitzReduced_three_strictInterl_two_succ (n : ℕ) :
    StrictInterl (onePointHurwitzReduced 3 (n + 2)) (onePointHurwitzReduced 2 (n + 3)) :=
  onePointHurwitzReduced_strictInterl
    (onePointTransformed_three_interlaces_two_succ n).toStrictInterl
    (onePointTransformed_three_isRealRootedIn n) (onePointTransformed_two_isRealRootedIn (n + 1))

/-- The cross-genus interlacing is strict: no common root. -/
theorem onePointHurwitzReduced_three_not_isRoot_two_succ (n : ℕ) {t : ℝ}
    (ht : (onePointHurwitzReduced 3 (n + 2)).IsRoot t) :
    ¬ (onePointHurwitzReduced 2 (n + 3)).IsRoot t :=
  onePointHurwitzReduced_not_isRoot (n' := n + 1) (onePointTransformed_three_isRealRootedIn n)
    (fun _ hx => onePointTransformed_three_not_isRoot_two_succ n hx) ht

end RealRooted.MonotoneHurwitz
