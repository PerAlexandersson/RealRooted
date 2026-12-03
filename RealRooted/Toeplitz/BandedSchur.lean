/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.LaurentSection
public import TauCeti.Combinatorics.Young.Rect
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Rectangular Schur formulas for general banded Toeplitz sections

The symbol `Q(z) / z^r` allows arbitrary negative bandwidth. Its characteristic
polynomial is a rectangular Schur evaluation in the negatives of the reciprocal
roots of `Q(z) - t z^r`. This is the determinant step preceding the modified Widom
formula in Alexandersson, *Schur polynomials, banded Toeplitz matrices and Widom's
formula*, arXiv:1208.5607v1, Proposition 10 and Theorem 6; see issue #2529.
We reuse Tau Ceti's dual Jacobi--Trudi and bialternant identities.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Toeplitz

/-- The Laurent coefficient function of `Q(z) / z^r`. -/
def bandedSymbol {R : Type*} [CommRing R] (Q : R[X]) (r : ℕ) (k : ℤ) : R :=
  if k < -(r : ℤ) then 0 else Q.coeff (k + r).toNat

private theorem coeff_prod_linear {R : Type*} [CommRing R] {N : ℕ}
    (α : Fin N → R) (k : ℕ) :
    (∏ i, (1 + C (α i) * X)).coeff k =
      MvPolynomial.eval α (MvPolynomial.esymm (Fin N) R k) := by
  have hp : ((∏ i, (1 + C (α i) * X) : R[X]) : PowerSeries R) =
      ∏ i, (1 + PowerSeries.C (α i) * PowerSeries.X) := by
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [map_prod]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have h := congrArg (PowerSeries.map (MvPolynomial.eval α))
    (TauCeti.mk_esymm_eq_prod_one_add_X (σ := Fin N) R)
  have he := congrArg (PowerSeries.coeff k) h
  rw [← Polynomial.coeff_coe, hp]
  simpa only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_prod, map_add,
    map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
    MvPolynomial.eval_X] using he.symm

/-- The characteristic polynomial of a general banded section is a rectangular Schur
polynomial. The factorization lists the negative reciprocal inverse roots, with
multiplicity; no distinctness hypothesis is needed. -/
theorem eval_charpoly_bandedSymbol_eq_schur {R : Type*} [CommRing R] {N : ℕ}
    (Q : R[X]) (r : ℕ) (t a : R) (α : Fin N → R)
    (hf : Q - C t * X ^ r = C a * ∏ i, (1 + C (α i) * X)) (n : ℕ) :
    (laurentSection (bandedSymbol Q r) n).charpoly.eval t =
      (-a) ^ n * MvPolynomial.eval α
        (TauCeti.diagramSchurPoly N R (YoungDiagram.rect r n)) := by
  classical
  have he (k : ℕ) : (Q - C t * X ^ r).coeff k =
      a * MvPolynomial.eval α (MvPolynomial.esymm (Fin N) R k) := by
    rw [hf, coeff_C_mul, coeff_prod_linear]
  have hm : Matrix.scalar (Fin n) t - laurentSection (bandedSymbol Q r) n =
      (-a) • (Matrix.of fun i j : Fin n =>
        MvPolynomial.eval α (TauCeti.esymmInt (Fin N) R
          ((r : ℤ) - (j : ℕ) + (i : ℕ)))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      laurentSection, bandedSymbol, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases h : (i : ℤ) - (j : ℤ) < -(r : ℤ)
    · have hd : (r : ℤ) - (j : ℕ) + (i : ℕ) < 0 := by lia
      have hij : i ≠ j := by intro hij; subst j; lia
      simp only [h, ite_true, hij, ite_false, sub_zero,
        TauCeti.esymmInt_of_neg hd, map_zero, mul_zero]
    · have hd : 0 ≤ (r : ℤ) - (j : ℕ) + (i : ℕ) := by lia
      have hi : (i : ℤ) - (j : ℤ) + r = r - (j : ℕ) + (i : ℕ) := by ring
      rw [ite_eq_right h, hi, TauCeti.esymmInt_of_nonneg hd, neg_mul, ← he]
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow]
      by_cases hij : i = j
      · subst j
        simp only [sub_add_cancel, Int.toNat_natCast, ite_true]
        ring
      · have hk : ((r : ℤ) - (j : ℕ) + (i : ℕ)).toNat ≠ r := by
          intro hk
          have hk' := congrArg (fun x : ℕ => (x : ℤ)) hk
          rw [Int.toNat_of_nonneg hd] at hk'
          exact hij (Fin.ext (by lia))
        simp only [hij, ite_false, hk, mul_zero, sub_zero, zero_sub]
  rw [Matrix.eval_charpoly, hm, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [TauCeti.diagramSchurPoly_eq_det_esymmInt N (YoungDiagram.rect r n) (r := n)
    (by simp only [YoungDiagram.rowLen_rect]; split_ifs <;> lia), RingHom.map_det]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    YoungDiagram.colLen_rect, i.isLt, ite_true]

/-- The division-free bialternant formula for banded characteristic polynomials.
It remains valid at coincident roots, where the Vandermonde determinant vanishes. -/
theorem eval_charpoly_bandedSymbol_mul_vandermonde {R : Type*} [CommRing R]
    {N : ℕ} (Q : R[X]) {r : ℕ} (hr : r ≤ N) (t a : R) (α : Fin N → R)
    (hf : Q - C t * X ^ r = C a * ∏ i, (1 + C (α i) * X)) (n : ℕ) :
    (laurentSection (bandedSymbol Q r) n).charpoly.eval t *
        (Matrix.of fun i j : Fin N => α i ^ (N - 1 - j.val)).det =
      (-a) ^ n * (Matrix.of fun i j : Fin N =>
        α i ^ ((if j.val < r then n else 0) + (N - 1 - j.val))).det := by
  have h := congrArg (MvPolynomial.eval α)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) N (YoungDiagram.rect r n)
      (by simp only [YoungDiagram.colLen_rect]; split_ifs <;> lia))
  simp only [map_mul, TauCeti.alternant_def, RingHom.map_det,
    YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rect] at h
  have hm (e : Fin N → ℕ) :
      (MvPolynomial.eval α).mapMatrix (Matrix.of fun i j : Fin N =>
        (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ e j) =
      Matrix.of (fun i j : Fin N => α i ^ e j) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
      MvPolynomial.eval_X]
  rw [hm, hm] at h
  rw [eval_charpoly_bandedSymbol_eq_schur Q r t a α hf, mul_assoc, h]

end RealRooted.Toeplitz
