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

public import Mathlib.Algebra.Polynomial.Basic
/-!
Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.

# Basic for big-descent polynomials
-/

@[expose] public section

open _root_.Polynomial

namespace RealRooted.BigDescents231321

variable {R : Type*} [CommRing R]

/-- The big-descent family for avoidance of 231 and 321, defined by its cubic recurrence. -/
noncomputable def bigDescentPoly : ℕ → R[X]
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 => 2 * bigDescentPoly (n + 2) - (1 - X) * bigDescentPoly n

@[simp]
theorem bigDescentPoly_zero : bigDescentPoly 0 = (1 : R[X]) := rfl

@[simp]
theorem bigDescentPoly_one : bigDescentPoly 1 = (1 : R[X]) := rfl

/-- The second seed of the cubic recurrence. -/
theorem bigDescentPoly_two : bigDescentPoly 2 = (2 : R[X]) := rfl

/-- The uniform recurrence, including the first nonconstant polynomial. -/
theorem bigDescentPoly_add_three (n : ℕ) :
    bigDescentPoly (n + 3) = 2 * bigDescentPoly (n + 2) -
      (1 - X) * (bigDescentPoly n : R[X]) := rfl

end RealRooted.BigDescents231321
