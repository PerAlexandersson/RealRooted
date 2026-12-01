module

public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.PFPolynomial
public import RealRooted.Touchard
import RealRooted.Transforms.StirlingRootRegions.Parabolic

/-!
# Set partitions of a cycle

The rows of OEIS A261139 count set partitions with no adjacent vertices in a
common block, including the first and last vertices. For positive indices they
are the Touchard transforms of `(X - 1) ^ n + (-1) ^ n * (X - 1)`. The empty
row is `1`, and the one-vertex row is zero. This formula independently defines
the source family for the reverse-Hermite replay to A261318.

We prove its two-lag differential recurrence and use the library's cycle case
of Brenti--Royle--Wagner, Proposition 4.10, for the PF property. The recurrence
starts with row three; it must not be used to reconstruct row two from rows
zero and one.

Reference: <https://oeis.org/A261139>.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.CyclePartition

/-- The cycle chromatic polynomial formula, used at positive indices. -/
def sourcePolynomial (n : ℕ) : ℝ[X] :=
  (X - C 1) ^ n + C ((-1 : ℝ) ^ n) * (X - C 1)

/-- The polynomial formula satisfies an explicit order-two recurrence. -/
theorem sourcePolynomial_succ_succ (n : ℕ) :
    sourcePolynomial (n + 2) =
      (X - C 2) * sourcePolynomial (n + 1) +
        (X - C 1) * sourcePolynomial n := by
  simp only [sourcePolynomial, pow_succ, map_mul, map_neg, map_one, map_ofNat]
  ring

/-- The row polynomial of OEIS A261139, with its exceptional empty row. -/
def row : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => basisTransform touchard (sourcePolynomial (n + 1))

@[simp] theorem row_zero : row 0 = 1 := rfl

@[simp] theorem row_one : row 1 = 0 := by
  simp [row, sourcePolynomial]

@[simp] theorem row_two : row 2 = X ^ 2 := by
  have hsource : sourcePolynomial 2 = fallingFactorialPolynomial 2 := by
    norm_num [sourcePolynomial, fallingFactorialPolynomial, Finset.prod_range_succ]
    ring
  change basisTransform touchard (sourcePolynomial 2) = X ^ 2
  rw [hsource, basisTransform_touchard_fallingFactorialPolynomial]

/-- The native A261139 differential recurrence, valid from row three onward. -/
theorem row_succ_succ_succ (n : ℕ) :
    row (n + 3) =
      ((X - C 2) * row (n + 2) + X * (row (n + 2)).derivative) +
        ((X - C 1) * row (n + 1) + X * (row (n + 1)).derivative) := by
  simp only [row]
  rw [show n + 3 = (n + 1) + 2 by lia, sourcePolynomial_succ_succ,
    basisTransform_add]
  simpa only [map_neg, sub_eq_add_neg] using
    congrArg₂ (fun p q : ℝ[X] => p + q)
      (basisTransform_touchard_mul_X_add_C (-2) (sourcePolynomial (n + 2)))
      (basisTransform_touchard_mul_X_add_C (-1) (sourcePolynomial (n + 1)))

/-- Every cycle-partition row is PF, including the empty and zero rows. -/
theorem isPFPolynomial_row (n : ℕ) : IsPFPolynomial (row n) := by
  cases n with
  | zero => simpa only [row_zero] using IsPFPolynomial.one
  | succ n =>
      cases n with
      | zero =>
          change IsPFPolynomial (row 1)
          rw [row_one]
          exact IsPFPolynomial.zero
      | succ n =>
          exact StirlingRootRegion.isPFPolynomial_cycle (n + 2) (by lia)

end RealRooted.CyclePartition
