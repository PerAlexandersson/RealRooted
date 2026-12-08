/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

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

public import RealRooted.CombinatorialExamples.BigDescents231321.Basic
public import RealRooted.CombinatorialExamples.BigDescents132.RootProperties
public import RealRooted.CombinatorialExamples.BigDescents132.Permutations
import RealRooted.CombinatorialExamples.BigDescents231321.Roots
/-!
Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.

# Properties for big-descent polynomials
-/

public section

open _root_.Polynomial
open RealRooted.BigDescents132

namespace RealRooted.BigDescents231321

/-- The recurrence family equals Lee's literal permutation enumerator. -/
theorem bigDescentPoly_eq_enumerator (n : ℕ) :
    (bigDescentPoly n : ℝ[X]) = Lee.bigDescentPoly n {Lee.pat231, Lee.pat321} := by
  change bigDescentPoly n = enumerator n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact bigDescentPoly_zero.trans enumerator_zero.symm
    | 1 => exact bigDescentPoly_one.trans enumerator_one.symm
    | 2 => exact bigDescentPoly_two.trans enumerator_two.symm
    | n + 3 => rw [bigDescentPoly_add_three, enumerator_add_three,
        ih (n + 2) (by lia), ih n (by lia)]

/-- The exact degree of the recurrence family. -/
theorem natDegree_bigDescentPoly (n : ℕ) :
    (bigDescentPoly n : ℝ[X]).natDegree = n / 3 := by
  rw [bigDescentPoly_eq_enumerator]
  exact (enumerator_deg_lc_eval0 n).1

/-- Every polynomial in the 231,321 family has simple strictly negative roots. -/
theorem hasSimpleNegativeRoots_bigDescentPoly (n : ℕ) :
    HasSimpleNegativeRoots (bigDescentPoly n : ℝ[X]) := by
  rw [bigDescentPoly_eq_enumerator]
  change HasSimpleNegativeRoots (enumerator n)
  by_cases hn : 3 ≤ n
  · exact (enumerator_roots_and_interlacing hn).1
  · apply HasSimpleNegativeRoots.of_natDegree_eq_zero (enumerator_deg_lc_eval0 n).2.1
    rw [(enumerator_deg_lc_eval0 n).1]
    lia

/-- Every polynomial in the family is nonzero and splits over the reals. -/
theorem isRealRooted_bigDescentPoly (n : ℕ) :
    (bigDescentPoly n : ℝ[X]) ≠ 0 ∧ (bigDescentPoly n : ℝ[X]).Splits :=
  (hasSimpleNegativeRoots_bigDescentPoly n).isRealRooted

/-- Every real root lies strictly below the cubic branch threshold. -/
theorem root_bigDescentPoly_lt (n : ℕ) {r : ℝ}
    (hr : (bigDescentPoly n : ℝ[X]).eval r = 0) : r < -(5 / 27 : ℝ) := by
  rw [bigDescentPoly_eq_enumerator] at hr
  change (enumerator n).eval r = 0 at hr
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · rw [enumerator_zero, eval_one] at hr
      norm_num at hr
    · rw [enumerator_one, eval_one] at hr
      norm_num at hr
    · rw [enumerator_two, eval_ofNat] at hr
      norm_num at hr
  · exact (enumerator_roots_and_interlacing hn).2.1 r hr

/-- The canonical polynomial has no repeated roots over any extension field. -/
theorem separable_bigDescentPoly (n : ℕ) : (bigDescentPoly n : ℝ[X]).Separable :=
  (hasSimpleNegativeRoots_bigDescentPoly n).separable

/-- Consecutive 231,321 polynomials strictly interlace from index three. -/
theorem strictInterlaces_bigDescentPoly_succ {n : ℕ} (hn : 3 ≤ n) :
    StrictInterlaces (bigDescentPoly n : ℝ[X]) (bigDescentPoly (n + 1)) := by
  rw [bigDescentPoly_eq_enumerator, bigDescentPoly_eq_enumerator]
  exact (enumerator_roots_and_interlacing hn).2.2

end RealRooted.BigDescents231321
