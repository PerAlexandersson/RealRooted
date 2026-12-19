module

public import RealRooted.BrandenLeite.WeightedDerivativeKernel.Basic
public import RealRooted.Mathlib.LinearAlgebra.Matrix.Checkerboard
import RealRooted.BrandenLeite.WeightedDerivativeKernel.Algebra
import Mathlib.Tactic.Ring

/-! # The affine polynomial pencil of a signed weighted kernel -/

public section

open Polynomial

open Matrix

namespace RealRooted.BrandenLeite

/-- The signed weighted kernel of the formal denominator `q - X b` is an
affine pencil with checkerboard signs on its variable part. -/
theorem weightedDerivativeKernel_signed_sub_X_mul (R : Type*) [CommRing R]
    (κ : R) (q b : ℕ → R) (n : ℕ) :
    ((weightedDerivativeKernel (C κ)
      (fun k ↦ (-1 : R[X]) ^ k * (C (q k) - X * C (b k)))).submatrix
      Fin.val Fin.val : Matrix (Fin n) (Fin n) R[X]) =
    (((weightedDerivativeKernel κ (fun k ↦ (-1 : R) ^ k * q k)).submatrix
      Fin.val Fin.val : Matrix (Fin n) (Fin n) R).map C) +
    (X : R[X]) • (checkerboard
      ((weightedDerivativeKernel κ b).submatrix Fin.val Fin.val :
        Matrix (Fin n) (Fin n) R)).map C := by
  have hseq : (fun k ↦ (-1 : R[X]) ^ k * (C (q k) - X * C (b k))) =
      (fun k ↦ C ((-1 : R) ^ k * q k)) - (X : R[X]) • fun k ↦ C ((-1 : R) ^ k * b k) := by
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_neg, map_one]
    ring
  have hc := weightedDerivativeKernel_signed_fin κ b n
  rw [hseq, weightedDerivativeKernel_sub, weightedDerivativeKernel_smul,
    ← weightedDerivativeKernel_map C κ, ← weightedDerivativeKernel_map C κ,
    neg_eq_iff_eq_neg.mp hc.symm]
  ext i j : 2
  simp [sub_eq_add_neg]

end RealRooted.BrandenLeite
