module

public import RealRooted.PFPolynomial
import RealRooted.TotallyNonnegPencil
public import RealRooted.Mathlib.LinearAlgebra.Matrix.Checkerboard
import RealRooted.Mathlib.LinearAlgebra.Matrix.Charpoly.DeterminantPencil
import RealRooted.Mathlib.LinearAlgebra.Matrix.JacobiComplementaryMinor
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Mul

/-! # Pólya-frequency determinant pencils with checkerboard signs -/

public section

open Polynomial

namespace Matrix

/-- A totally nonnegative constant matrix with positive determinant and a
checkerboard-signed totally nonnegative variable matrix give a PF determinant. -/
theorem IsTotallyNonneg.isPFPolynomial_det_map_add_X_smul_checkerboard
    {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsTotallyNonneg) (hL : L.IsTotallyNonneg) (hdet : 0 < M.det) :
    RealRooted.IsPFPolynomial
      (det (M.map C + (X : ℝ[X]) • (checkerboard L).map C)) := by
  have hMB : M * M⁻¹ = 1 := M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hdet.ne')
  rw [checkerboard_eq_diagonal_mul L, det_map_add_X_smul_of_mul_eq_one M M⁻¹ L _ hMB,
    ← checkerboard_eq_diagonal_mul]
  exact (((IsTotallyNonneg.checkerboard_inverse M M⁻¹ hMB hdet hM).mul
    hL).isPFPolynomial_det_one_add_X_smul).const_mul hdet

end Matrix
