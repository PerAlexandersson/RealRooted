module

public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.Mathlib.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Laguerre identity for the Poisson upper endpoint kernel

The monic sign-reversed convention is `generalizedLaguerre r α = r! L_r^(α)(-X)`.
Thus the identity below is the upper envelope polynomial in RealRooted issue #2367.
Its coefficient formula is DLMF 18.5.12, https://dlmf.nist.gov/18.5.E12.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Poisson

/-- The Poisson product of monomials is `r! X^M L_r^(M-r)(-X)` for `r ≤ M`,
including constant factors. -/
theorem starC_one_X_pow {r M : ℕ} (hrM : r ≤ M) :
    starC 1 (X ^ r) (X ^ M) = X ^ M * generalizedLaguerre r ((M - r : ℕ) : ℝ) := by
  rw [starC_X_pow_eq_X_pow_mul 1 (X ^ r) M
    (by simpa only [natDegree_X_pow] using hrM), natDegree_X_pow]
  congr 1
  have hsum :
      (∑ j ∈ range (r + 1), C (1 ^ j / (j.factorial : ℝ)) *
        C (M.descFactorial j : ℝ) * (derivative^[j]) (X ^ r)) =
      ∑ j ∈ range (r + 1), C ((r.choose j : ℝ) * M.descFactorial j) * X ^ (r - j) := by
    apply sum_congr rfl
    intro j _
    rw [iterate_derivative_X_pow_eq_C_mul]
    have hc : (1 ^ j / (j.factorial : ℝ)) * M.descFactorial j * r.descFactorial j =
        (r.choose j : ℝ) * M.descFactorial j := by
      simp only [one_pow]
      rw [Nat.descFactorial_eq_factorial_mul_choose r j]
      push_cast
      field_simp
    rw [← mul_assoc, ← C_mul, ← C_mul, hc]
  rw [hsum, ← sum_range_reflect, generalizedLaguerre]
  apply sum_congr rfl
  intro k hk
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkr]
  rw [Nat.choose_symm hkr]
  have he : (M - r : ℕ) + (k : ℝ) + 1 = ((M - r + k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he, ascPochhammer_nat_eq_natCast_descFactorial]
  have hn : M - r + k + 1 + (r - k) - 1 = M := by lia
  rw [hn]

end RealRooted.Poisson
