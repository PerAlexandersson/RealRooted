/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.LinearAlgebra.Matrix.Signature
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import RealRooted.Hadamard.SchurSzegoSigns
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Coefficient signs compute Hermitian signatures

The coefficient-sign step in Section 3 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
Descartes' rule is exact for real-rooted characteristic polynomials. Zero
coefficients are omitted by `Polynomial.signVariations`; zero eigenvalues
contribute to neither inertia count, so singular matrices are included.
-/

@[expose] public section

namespace Polynomial

/-- The signed difference of coefficient sign variations of a polynomial and
its reflection. For a real-rooted polynomial this counts positive roots minus
negative roots, with multiplicity; zero roots do not contribute. -/
noncomputable def coefficientSignature (p : ℝ[X]) : ℤ :=
  (p.signVariations : ℤ) - ((p.comp (-X)).signVariations : ℤ)

/-- The coefficient signature depends only on the signs of the coefficients,
including their vanishing. -/
theorem coefficientSignature_eq_of_sign_coeff {p q : ℝ[X]}
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    p.coefficientSignature = q.coefficientSignature := by
  have hp := RealRooted.signVariations_eq_of_sign_coeff h
  have hn : (p.comp (-X)).signVariations = (q.comp (-X)).signVariations := by
    apply RealRooted.signVariations_eq_of_sign_coeff
    intro i
    simp only [coeff_comp_neg_X, sign_mul, h]
  rw [coefficientSignature, coefficientSignature, hp, hn]

end Polynomial

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The signature of a real symmetric matrix is the difference of the
coefficient sign variations of its characteristic polynomial and its reflection.
No nonsingularity hypothesis is required. -/
theorem signature_eq_signVariations (hA : A.IsHermitian) :
    Matrix.signature A = (A.charpoly.signVariations : ℤ) -
      ((A.charpoly.comp (-Polynomial.X)).signVariations : ℤ) := by
  classical
  obtain ⟨hp, hn⟩ := RealRooted.countP_roots_eq_signVariations_of_splits hA.splits_charpoly
  rw [← hp, ← hn]
  have he : A.charpoly.roots = Finset.univ.val.map hA.eigenvalues :=
    hA.roots_charpoly_eq_eigenvalues
  rw [he, Multiset.countP_map, Multiset.countP_map]
  have hdet : IsUnit (hA.eigenvectorUnitary : Matrix ι ι ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.signature_congr hdet,
    Matrix.signature_diagonal]
  simp only [Function.comp_def, ← Finset.filter_val]
  change (∑ i, if 0 < hA.eigenvalues i then (1 : ℤ)
      else if hA.eigenvalues i < 0 then -1 else 0) =
    ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card : ℤ) -
      ((Finset.univ.filter fun i => hA.eigenvalues i < 0).card : ℤ)
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < hA.eigenvalues i
  · have hn : ¬hA.eigenvalues i < 0 := by linarith
    simp only [hp, hn, ite_true, ite_false, Nat.cast_one, Nat.cast_zero, sub_zero]
  · by_cases hn : hA.eigenvalues i < 0
    · simp only [hp, hn, ite_true, ite_false, Nat.cast_one, Nat.cast_zero, zero_sub]
    · simp only [hp, hn, ite_false, Nat.cast_zero, sub_zero]

/-- The positive and negative characteristic-root counts are exactly the
Descartes variations, using the monic reflected characteristic polynomial in
the negative-root formula. Zero roots and zero coefficients are allowed. -/
theorem charpoly_roots_countP_eq_signVariations (hA : A.IsHermitian) :
    A.charpoly.roots.countP (0 < ·) = A.charpoly.signVariations ∧
      A.charpoly.roots.countP (· < 0) =
        (Polynomial.C ((-1 : ℝ) ^ Fintype.card ι) *
          A.charpoly.comp (-Polynomial.X)).signVariations := by
  rw [Polynomial.signVariations_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  exact RealRooted.countP_roots_eq_signVariations_of_splits hA.splits_charpoly

end Matrix.IsHermitian
