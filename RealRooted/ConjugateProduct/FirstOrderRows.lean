/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Normalized first-order Schur rows

The rows in `parametric::schur::first_order_minor_rows` are the coefficients in
`ε` of `det(G_k(R) + ε L_k(R)) / R^(k(k-1)/2)`. The radius variable `R` is
already squared. The linear variation is `L = 2 R G' - J G - G J`, with
`J = diag(0, ..., d-1)`; in entries its correction is `(i+j) G_ij`.

This file proves the coefficient identities and the degree bound, including
`E_{k,0} = D_k` used by `compile::first_order_query` for its radial fallback.
It does not assert the Schur boundary characterization. Source:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
-/

@[expose] public noncomputable section

namespace Polynomial

variable {K : Type*} [Field K] {k : ℕ}

/-- The normalized leading minor of the affine pencil, as a polynomial in `ε`.
At a nonzero squared radius this is exactly the division used in Polytool. -/
def firstOrderMinor (G L : Matrix (Fin k) (Fin k) K) (R : K) : K[X] :=
  C ((R ^ (k * (k - 1) / 2))⁻¹) *
    Matrix.det ((X : K[X]) • L.map C + G.map C)

/-- The constant coefficient of the first-order row is the normalized radial
minor `D_k`, with the same power of the squared radius and no extra scale. -/
theorem coeff_firstOrderMinor_zero (G L : Matrix (Fin k) (Fin k) K) (R : K) :
    (firstOrderMinor G L R).coeff 0 = G.det / R ^ (k * (k - 1) / 2) := by
  rw [firstOrderMinor, coeff_C_mul, coeff_det_X_add_C_zero, div_eq_mul_inv, mul_comm]

/-- A row of order `k` has at most `k+1` coefficients, even when some leading
coefficients or the entire row vanish after specialization. -/
theorem natDegree_firstOrderMinor_le (G L : Matrix (Fin k) (Fin k) K) (R : K) :
    (firstOrderMinor G L R).natDegree ≤ k := by
  exact (natDegree_C_mul_le _ _).trans (by
    simpa only [Fintype.card_fin] using natDegree_det_X_add_C_le L G)

/-- The coefficient of `ε^k` is the determinant of the linear variation,
with the same radial normalization as every other coefficient in the row. -/
theorem coeff_firstOrderMinor_card (G L : Matrix (Fin k) (Fin k) K) (R : K) :
    (firstOrderMinor G L R).coeff k = L.det / R ^ (k * (k - 1) / 2) := by
  simpa only [firstOrderMinor, coeff_C_mul, Fintype.card_fin, div_eq_mul_inv, mul_comm]
    using congrArg (fun z : K => (R ^ (k * (k - 1) / 2))⁻¹ * z)
      (coeff_det_X_add_C_card L G)

/-- Evaluation gives the normalized determinant of the actual affine matrix. -/
theorem eval_firstOrderMinor (G L : Matrix (Fin k) (Fin k) K) (R ε : K) :
    (firstOrderMinor G L R).eval ε =
      (G + ε • L).det / R ^ (k * (k - 1) / 2) := by
  rw [firstOrderMinor, eval_mul, eval_C]
  change (R ^ (k * (k - 1) / 2))⁻¹ * (evalRingHom ε) _ = _
  rw [RingHom.map_det]
  have he : ((evalRingHom ε).mapMatrix ((X : K[X]) • L.map C + G.map C)) = G + ε • L := by
    ext i j
    change (X * C (L i j) + C (G i j)).eval ε = G i j + ε * L i j
    simp only [eval_add, eval_mul, eval_X, eval_C, add_comm]
  rw [he, div_eq_mul_inv, mul_comm]

/-- Exact division by an epsilon-independent factor preserves the constant row.
Taking the coefficient ring to be the radius-polynomial ring and `q = R^(k(k-1)/2)`
proves `E_{k,0} = D_k` as a polynomial identity, including at radius zero. -/
theorem coeff_zero_eq_of_normalized_affine_det {S : Type*} [CommRing S] [IsDomain S]
    (G L : Matrix (Fin k) (Fin k) S) {q D : S} {E : S[X]} (hq : q ≠ 0)
    (hE : C q * E = Matrix.det ((X : S[X]) • L.map C + G.map C))
    (hD : q * D = G.det) : E.coeff 0 = D := by
  have he := congrArg (fun p : S[X] => p.coeff 0) hE
  rw [coeff_C_mul, coeff_det_X_add_C_zero] at he
  exact mul_left_cancel₀ hq (he.trans hD.symm)

/-- The entrywise first variation used in the code, for an arbitrary polynomial
matrix in the squared-radius variable. Indices start at zero. -/
def firstOrderSchurVariation {d : ℕ} (G : Matrix (Fin d) (Fin d) K[X]) (R : K) :
    Matrix (Fin d) (Fin d) K :=
  fun i j => 2 * R * (G i j).derivative.eval R - ((i : ℕ) + (j : ℕ) : K) * (G i j).eval R

/-- The entry formula is precisely `2 R G' - J G - G J`, with the diagonal
`J = diag(0, ..., d-1)` used in Polytool, rather than a shifted indexing. -/
theorem firstOrderSchurVariation_eq {d : ℕ} (G : Matrix (Fin d) (Fin d) K[X]) (R : K) :
    firstOrderSchurVariation G R =
      (2 * R) • ((G.map derivative).map (eval R)) -
        Matrix.diagonal (fun i : Fin d => (i : ℕ) : Fin d → K) *
          (G.map (eval R)) -
        (G.map (eval R)) *
          Matrix.diagonal (fun i : Fin d => (i : ℕ) : Fin d → K) := by
  ext i j
  simp only [firstOrderSchurVariation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, add_mul, sub_sub]
  rw [mul_comm ((G i j).eval R) (j : ℕ)]

end Polynomial
