module

public import RealRooted.AissenSchoenbergWhitneyBase
public import RealRooted.MultivariateStability.BinaryLorentzian.Basic
import RealRooted.MultivariateStability.BinaryLorentzian.MainTheorems

/-!
Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
The interface follows `Papers/arxiv_2602_09976/Basic.lean` and `MainTheorems.lean`;
the integration proofs in this file are new. Reference: Pedro Macias Marques,
Chris McDaniel, Alexandra Seceleanu, *Corrigendum to Higher Lorentzian polynomials,
higher Hessians, and the Hodge-Riemann relations for graded oriented Artinian
Gorenstein algebras in codimension two*, arXiv:2602.09976v1.

# Pólya-frequency sequences and higher Lorentzian binary forms

The paper's upper Toeplitz convention is the transpose of the existing
`RealRooted.toeplitz` convention. Thus a Pólya-frequency normalized coefficient
sequence makes the binary form higher Lorentzian at every admissible order.
-/

public section

namespace RealRooted.BinaryLorentzian

/-- The paper's upper Toeplitz matrix is the transpose of the existing lower one. -/
theorem biInfToeplitz_eq_transpose_toeplitz (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    biInfToeplitz d F = (toeplitz (normCoeffNat d F)).transpose := by
  ext p q
  simp only [biInfToeplitz_apply, Matrix.transpose_apply, toeplitz_apply]

/-- A Pólya-frequency normalized coefficient sequence yields every finite Toeplitz criterion. -/
theorem isTotallyNonnegRect_of_isPolyaFreqSeq {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (h : IsPolyaFreqSeq (normCoeffNat d F)) (i : ℕ) :
    (toeplitzMatrix d i F).IsTotallyNonnegRect := by
  have hB : (biInfToeplitz d F).IsTotallyNonneg := by
    rw [biInfToeplitz_eq_transpose_toeplitz]
    exact h.transpose
  have heq : toeplitzMatrix d i F =
      (biInfToeplitz d F).submatrix Fin.val (fun q ↦ q.1 + i) := by
    ext p q
    exact toeplitzMatrix_eq_biInfToeplitz d i F p q
  rw [heq]
  exact hB.toRect.submatrix (fun _ _ h ↦ h) (fun _ _ h ↦ Nat.add_lt_add_right h i)

/-- Normally stable binary forms are higher Lorentzian at every admissible order. -/
theorem isHigherLorentzian_of_isPolyaFreqSeq {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) (h : IsPolyaFreqSeq (normCoeffNat d F)) :
    IsHigherLorentzian d i F :=
  (isTotallyNonnegRect_iff_higherLorentzian_and_mixedHRR hF hi).2.2.mp
    (isTotallyNonnegRect_of_isPolyaFreqSeq h i)

end RealRooted.BinaryLorentzian
