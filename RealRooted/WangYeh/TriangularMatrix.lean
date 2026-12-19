module

public import RealRooted.LowerTriangularMatrix
import RealRooted.WangYeh.TriangularArray

/-!
# Wang--Yeh lower-triangular matrix rows

This module transfers the polynomial Wang--Yeh triangular-row criterion to
infinite lower-triangular coefficient arrays. The conclusion is stated for the
full coefficient sequence of each finite row.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- **Wang--Yeh lower-triangular array criterion.** A lower-triangular array
satisfying the bilinear row recurrence, entrywise nonnegativity, and the two
Wang--Yeh determinant inequalities has a PF sequence in every row. -/
theorem wangYeh_triangularMatrix_rows_pf
    (A : LowerTriangularMatrix ℝ) (r s t a b c : ℝ)
    (hlower : LowerTriangularMatrix.IsLowerTriangular A)
    (hbase : A 0 0 = 1)
    (hzero : ∀ n,
      A (n + 1) 0 = (a * (n + 1 : ℝ) + c) * A n 0)
    (hsucc : ∀ n k,
      A (n + 1) (k + 1) =
        (r * (n + 1 : ℝ) + s * (k + 1 : ℝ) + t) * A n k +
          (a * (n + 1 : ℝ) + b * (k + 1 : ℝ) + c) * A n (k + 1))
    (hnonneg : ∀ n k, 0 ≤ A n k)
    (hrb : a * s ≤ r * b)
    (hboundary : (a + c) * s ≤ (r + s + t) * b) :
    ∀ n, IsPolyaFreqSeq (A n) := by
  have hc := fun n k => LowerTriangularMatrix.coeff_rowPolynomial hlower n k
  have hpf := wangYeh_triangularRows_pf (LowerTriangularMatrix.rowPolynomial A) r s t a b c
    (by ext (_ | k)
        · simpa [hc] using hbase
        · simpa [hc, coeff_one] using hlower (Nat.succ_pos k))
    (fun n => by simpa only [hc] using hzero n) (fun n k => by simpa only [hc] using hsucc n k)
    (fun n k => by simpa only [hc] using hnonneg n k) hrb hboundary
  exact fun n => by simpa only [hc] using (hpf n).to_sequence

end RealRooted

open Polynomial

namespace RealRooted

/-- **Wang–Yeh triangular arrays** (Wang–Yeh 2005, Corollary 3).  A nonnegative
lower-triangular array with `A 0 0 = 1` and the bilinear row recurrence has a PF sequence in
every row, provided `a * s ≤ r * b` and `(a + c) * s ≤ (r + s + t) * b`. -/
theorem IsPolyaFreqSeq.row_of_bilinear_recurrence (A : ℕ → ℕ → ℝ) (r s t a b c : ℝ)
    (hlower : ∀ i j, i < j → A i j = 0) (hbase : A 0 0 = 1)
    (hzero : ∀ n, A (n + 1) 0 = (a * (n + 1 : ℝ) + c) * A n 0)
    (hsucc : ∀ n k, A (n + 1) (k + 1) =
      (r * (n + 1 : ℝ) + s * (k + 1 : ℝ) + t) * A n k +
        (a * (n + 1 : ℝ) + b * (k + 1 : ℝ) + c) * A n (k + 1))
    (hnonneg : ∀ n k, 0 ≤ A n k) (hrb : a * s ≤ r * b)
    (hboundary : (a + c) * s ≤ (r + s + t) * b) (n : ℕ) :
    IsPolyaFreqSeq (A n) :=
  wangYeh_triangularMatrix_rows_pf A r s t a b c (fun h ↦ hlower _ _ h) hbase hzero hsucc
    hnonneg hrb hboundary n

end RealRooted
