module

import RealRooted.Chebyshev.Combination
import RealRooted.CombinatorialExamples.Touchard
import RealRooted.NarayanaTransformation.Endpoints
import RealRooted.Tactic.RowInterlacing
import RealRooted.Transforms.BrandenE.ProperPosition

set_option linter.privateModule false

/-!
# Examples for named families in the `structural` row route

Rows built from Chebyshev, Narayana, Touchard and ordered Bell polynomials, combinations of
adjacent Chebyshev rows, and product recurrences with quadratic factors.  Then rows from the OEIS,
and rows that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

example (n : ℕ) : (C 5 * narayanaPolynomial 3 n * X ^ 2).Splits := by
  rr_row_splits

example (n : ℕ) : ((Polynomial.Chebyshev.U ℝ ((n : ℤ) + 3)).comp (C 3 * X + C 1)).Splits := by
  rr_row_splits

example (n : ℕ) : (C 2 * Polynomial.Chebyshev.S ℝ (n : ℤ) -
    C 3 * Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1)).Splits := by
  rr_row_splits

example (n : ℕ) : (X ^ 2 * touchard n * orderedBellPolynomial (n + 1)).Splits := by
  rr_row_splits

/-- Quadratic factors with a positive discriminant. -/
private def quadraticFactor (m : ℕ) : ℝ[X] := C ((m + 3 : ℕ) : ℝ) * X ^ 2 - C 2

private def quadraticProduct : ℕ → ℝ[X]
  | 0 => quadraticFactor 0
  | m + 1 => quadraticFactor (m + 1) * quadraticProduct m

private def quadraticParity (n : ℕ) : ℝ[X] :=
  if Even n then quadraticProduct (n / 2) else C 4 * X * quadraticProduct (n / 2)

example (n : ℕ) : (quadraticParity n).Splits := by
  rr_row_splits

/-! Rows from the OEIS. -/

-- A049310: Chebyshev `S` rows at a shifted index.
example (n : ℕ) : (Polynomial.Chebyshev.S ℝ ((n : ℤ) + 2)).Splits := by
  rr_row_splits

-- A053124: Chebyshev `S` rows composed with an affine polynomial.
example (n : ℕ) : ((Polynomial.Chebyshev.S ℝ (n : ℤ)).comp (C 4 * X - C 2)).Splits := by
  rr_row_splits

-- A118963: A scalar multiple of a Narayana row.
private def a118963 (n : ℕ) : ℝ[X] := C (((n : ℝ) + 2)) * narayanaPolynomial 1 n

example (n : ℕ) : (a118963 n).Splits := by
  rr_row_splits

-- A137477: Parity sections of a product recurrence with quadratic factors.
private def a137477Factor (m : ℕ) : ℝ[X] :=
  C (((2 * m + 2) * (2 * m + 3) : ℕ) : ℝ) * X ^ 2 - 1

private def a137477Even : ℕ → ℝ[X]
  | 0 => a137477Factor 0
  | m + 1 => a137477Factor (m + 1) * a137477Even m

private def a137477 (n : ℕ) : ℝ[X] :=
  if Even n then a137477Even (n / 2) else C (-((n : ℝ) + 3)) * X * a137477Even (n / 2)

example (n : ℕ) : (a137477 n).Splits := by
  rr_row_splits

/-! Rows that must be rejected: quadratic factors without real roots, and a composition with a
quadratic. -/

private def positiveFactor (m : ℕ) : ℝ[X] := C ((m + 1 : ℕ) : ℝ) * X ^ 2 + 1

private def positiveProduct (n : ℕ) : ℝ[X] := ∏ m ∈ Finset.range n, positiveFactor m

example : True := by
  fail_if_success
    have : ∀ n, (positiveProduct n).Splits := by rr_row_splits
  fail_if_success
    have : ∀ n, (C 3 * (Polynomial.Chebyshev.S ℝ (n : ℤ)).comp (X ^ 2 + C 3)).Splits := by
      rr_row_splits (via := structural)
  trivial
