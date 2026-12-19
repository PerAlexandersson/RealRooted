module

import RealRooted.WangYeh.PF
public import RealRooted.PFPolynomial

/-!
# Wang--Yeh bilinear triangular recurrences

This module derives the Pólya-frequency row conclusion of Wang and Yeh's
bilinear triangular-array corollary. Rows are represented by their generating
polynomials, with separate equations at coefficient zero and at successors so
that no truncated-subtraction boundary convention is hidden.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- **Wang--Yeh bilinear triangular-row criterion.** Suppose `P 0 = 1` and
the coefficients of successive rows satisfy

`P_(n+1,k) = (r(n+1)+sk+t) P_(n,k-1) + (a(n+1)+bk+c) P_(n,k)`.

If every row has nonnegative coefficients and the two Wang--Yeh determinant
inequalities hold, then every row-generating polynomial is PF. -/
theorem wangYeh_triangularRows_pf
    (P : ℕ → ℝ[X]) (r s t a b c : ℝ)
    (hbase : P 0 = 1)
    (hzero : ∀ n,
      (P (n + 1)).coeff 0 =
        (a * (n + 1 : ℝ) + c) * (P n).coeff 0)
    (hsucc : ∀ n k,
      (P (n + 1)).coeff (k + 1) =
        (r * (n + 1 : ℝ) + s * (k + 1 : ℝ) + t) * (P n).coeff k +
          (a * (n + 1 : ℝ) + b * (k + 1 : ℝ) + c) *
            (P n).coeff (k + 1))
    (hnonneg : ∀ n, HasNonnegCoeffs (P n))
    (hrb : a * s ≤ r * b)
    (hboundary : (a + c) * s ≤ (r + s + t) * b) :
    ∀ n, IsPFPolynomial (P n) := by
  refine fun n => n.rec (by simpa [hbase] using IsPFPolynomial.one) fun n ih => ?_
  have hstep : P (n + 1) = bidiagonalOperator (fun k => a * (n + 1 : ℝ) + c + b * (k : ℝ))
      (fun k => r * (n + 1 : ℝ) + s + t + s * (k : ℝ)) (P n) := by
    ext (_ | k) <;> simp [hzero, hsucc, coeff_bidiagonalOperator_succ]
    ring
  rw [hstep]
  exact ih.wangYeh_bidiagonal (by nlinarith [mul_nonneg n.cast_nonneg (sub_nonneg.2 hrb)])
    (hstep ▸ hnonneg _)

end RealRooted
