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

public import RealRooted.CombinatorialExamples.BigDescents132.Identification
import RealRooted.CombinatorialExamples.BigDescents132.Consecutive
import RealRooted.CombinatorialExamples.BigDescents132.FiniteCertificates
/-!
Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.

# Properties for big-descent polynomials
-/

public section

open _root_.Polynomial

namespace RealRooted.BigDescents132

/-- All canonical 132 big-descent polynomials have simple strictly negative roots.
This includes the constant cases at indices zero, one and two. -/
theorem hasSimpleNegativeRoots_bigDescentPoly (n : ℕ) :
    HasSimpleNegativeRoots (bigDescentPoly n : ℝ[X]) := by
  rw [← Lee.b132_eq_bigDescentPoly]
  by_cases hn : n ≤ 59
  · exact Lee.b132_hasSimpleNegativeRoots_of_le_59 n hn
  · exact Lee.b132_hasSimpleNegativeRoots_of_ge_60 (by lia)

/-- Every canonical 132 big-descent polynomial is nonzero and splits over the reals. -/
theorem isRealRooted_bigDescentPoly (n : ℕ) :
    (bigDescentPoly n : ℝ[X]) ≠ 0 ∧ (bigDescentPoly n : ℝ[X]).Splits :=
  (hasSimpleNegativeRoots_bigDescentPoly n).isRealRooted

/-- The canonical polynomial has no repeated roots over any extension field. -/
theorem separable_bigDescentPoly (n : ℕ) : (bigDescentPoly n : ℝ[X]).Separable :=
  (hasSimpleNegativeRoots_bigDescentPoly n).separable

/-- Every real zero of the canonical polynomial is strictly negative. -/
theorem root_bigDescentPoly_neg (n : ℕ) {r : ℝ}
    (hr : (bigDescentPoly n : ℝ[X]).eval r = 0) : r < 0 :=
  (hasSimpleNegativeRoots_bigDescentPoly n).root_neg hr

/-- Consecutive canonical polynomials have strictly alternating simple roots from index two.
The equal-degree and successor-degree root orders are both included. -/
theorem strictInterlaces_bigDescentPoly_succ {n : ℕ} (hn : 2 ≤ n) :
    StrictInterlaces (bigDescentPoly n : ℝ[X]) (bigDescentPoly (n + 1)) := by
  rw [← Lee.b132_eq_bigDescentPoly, ← Lee.b132_eq_bigDescentPoly]
  by_cases h : n ≤ 59
  · exact Lee.b132_strictInterlaces_of_le_59 n hn h
  · exact Lee.b132_strictInterlaces_of_ge_60 (by lia)

end RealRooted.BigDescents132
