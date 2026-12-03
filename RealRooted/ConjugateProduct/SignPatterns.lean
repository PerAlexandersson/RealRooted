/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.SignCompilation
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite coefficient-sign patterns

The finite Boolean compilation requested in Section 3 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
Accepted sign words depend only on a degree bound and a target signature.
Matching a sign word is a finite conjunction of polynomial comparisons, and
membership in the finite set of accepted words is a finite disjunction.
Zero signs are retained throughout, including singular matrices.
-/

@[expose] public noncomputable section

namespace Polynomial

/-- The polynomial whose ascending coefficients are a finite word of signs. -/
def signPolynomial {n : ℕ} (s : Fin (n + 1) → SignType) : ℝ[X] :=
  ∑ i, monomial i.val (s i : ℝ)

/-- A sign word gives exactly the corresponding coefficients. -/
theorem coeff_signPolynomial {n : ℕ} (s : Fin (n + 1) → SignType) (i : Fin (n + 1)) :
    (signPolynomial s).coeff i.val = (s i : ℝ) := by
  simp only [signPolynomial, finsetSum_coeff, coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (by intro h; exact hji (Fin.ext h))
  · simp

/-- A sign polynomial has no coefficients beyond its word. -/
theorem coeff_signPolynomial_eq_zero {n : ℕ} (s : Fin (n + 1) → SignType) {i : ℕ}
    (hi : n < i) : (signPolynomial s).coeff i = 0 := by
  rw [signPolynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial_apply]
  exact ite_eq_right (by have := j.isLt; lia)

/-- The finite set of sign words producing a given coefficient signature. -/
def signatureSignPatterns (n : ℕ) (k : ℤ) : Finset (Fin (n + 1) → SignType) :=
  Finset.univ.filter fun s => (signPolynomial s).coefficientSignature = k

private theorem sign_coe_real (s : SignType) : SignType.sign (s : ℝ) = s := by
  fin_cases s <;> norm_num

/-- Matching an accepted finite sign word is equivalent to the prescribed
coefficient signature. This is a finite disjunction of finite sign tests. -/
theorem coefficientSignature_eq_iff_signPattern {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (k : ℤ) :
    p.coefficientSignature = k ↔
      ∃ s ∈ signatureSignPatterns n k,
        ∀ i : Fin (n + 1), SignType.sign (p.coeff i.val) = s i := by
  have he (s : Fin (n + 1) → SignType)
      (h : ∀ i : Fin (n + 1), SignType.sign (p.coeff i.val) = s i) :
      p.coefficientSignature = (signPolynomial s).coefficientSignature := by
    apply coefficientSignature_eq_of_sign_coeff
    intro i
    by_cases hi : i ≤ n
    · have hi' : i < n + 1 := by lia
      have hc := coeff_signPolynomial s ⟨i, hi'⟩
      rw [hc, sign_coe_real]
      exact h ⟨i, hi'⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hi)),
        coeff_signPolynomial_eq_zero s (lt_of_not_ge hi)]
  constructor
  · intro hk
    let s : Fin (n + 1) → SignType := fun i => SignType.sign (p.coeff i.val)
    refine ⟨s, ?_, fun _ => rfl⟩
    simp only [signatureSignPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (he s fun _ => rfl).symm.trans hk
  · rintro ⟨s, hs, h⟩
    exact (he s h).trans (Finset.mem_filter.mp hs).2

/-- Each sign test is a Boolean combination of strict inequalities and equality. -/
theorem sign_eq_iff_comparisons (a : ℝ) (s : SignType) :
    SignType.sign a = s ↔
      (s = -1 ∧ a < 0) ∨ (s = 0 ∧ a = 0) ∨ (s = 1 ∧ 0 < a) := by
  fin_cases s <;> simp [sign_eq_neg_one_iff, sign_eq_one_iff]

/-- A finite word specifies coefficient signs by polynomial comparisons. -/
def HasCoefficientSigns {n : ℕ} (p : ℝ[X]) (s : Fin (n + 1) → SignType) : Prop :=
  ∀ i : Fin (n + 1), (s i = -1 ∧ p.coeff i.val < 0) ∨
    (s i = 0 ∧ p.coeff i.val = 0) ∨ (s i = 1 ∧ 0 < p.coeff i.val)

/-- The comparison predicate is exactly agreement with the coefficient signs. -/
theorem hasCoefficientSigns_iff {n : ℕ} (p : ℝ[X]) (s : Fin (n + 1) → SignType) :
    p.HasCoefficientSigns s ↔
      ∀ i : Fin (n + 1), SignType.sign (p.coeff i.val) = s i := by
  simp only [HasCoefficientSigns, sign_eq_iff_comparisons]

/-- Accepted pairs of sign words for a sum of two coefficient signatures. -/
def signatureSumSignPatterns (n : ℕ) (k : ℤ) :
    Finset ((Fin (n + 1) → SignType) × (Fin (n + 1) → SignType)) :=
  Finset.univ.filter fun s =>
    (signPolynomial s.1).coefficientSignature + (signPolynomial s.2).coefficientSignature = k

/-- A sum of two coefficient signatures compiles to finitely many conjunctions
of polynomial comparisons. Both polynomials may have zero coefficients. -/
theorem coefficientSignatures_add_eq_iff_signPatterns {p q : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (k : ℤ) :
    p.coefficientSignature + q.coefficientSignature = k ↔
      ∃ s ∈ signatureSumSignPatterns n k,
        p.HasCoefficientSigns s.1 ∧ q.HasCoefficientSigns s.2 := by
  have he (r : ℝ[X]) (hr : r.natDegree ≤ n) (s : Fin (n + 1) → SignType)
      (hs : r.HasCoefficientSigns s) :
      r.coefficientSignature = (signPolynomial s).coefficientSignature := by
    apply (coefficientSignature_eq_iff_signPattern hr _).mpr
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      (hasCoefficientSigns_iff r s).mp hs⟩
  constructor
  · intro hk
    let s : Fin (n + 1) → SignType := fun i => SignType.sign (p.coeff i.val)
    let t : Fin (n + 1) → SignType := fun i => SignType.sign (q.coeff i.val)
    have hs : p.HasCoefficientSigns s := (hasCoefficientSigns_iff p s).mpr fun _ => rfl
    have ht : q.HasCoefficientSigns t := (hasCoefficientSigns_iff q t).mpr fun _ => rfl
    refine ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hs, ht⟩
    change (signPolynomial s).coefficientSignature + (signPolynomial t).coefficientSignature = k
    rwa [← he p hp s hs, ← he q hq t ht]
  · rintro ⟨s, hs, hps, hqs⟩
    rw [he p hp s.1 hps, he q hq s.2 hqs]
    exact (Finset.mem_filter.mp hs).2

end Polynomial

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The signature predicate for a real symmetric matrix is a finite Boolean
combination of comparisons of characteristic coefficients, including zeros. -/
theorem signature_eq_iff_signPattern (hA : A.IsHermitian) (k : ℤ) :
    Matrix.signature A = k ↔
      ∃ s ∈ Polynomial.signatureSignPatterns (Fintype.card ι) k,
        ∀ i : Fin (Fintype.card ι + 1),
          (s i = -1 ∧ A.charpoly.coeff i.val < 0) ∨
          (s i = 0 ∧ A.charpoly.coeff i.val = 0) ∨
          (s i = 1 ∧ 0 < A.charpoly.coeff i.val) := by
  rw [hA.signature_eq_signVariations]
  change A.charpoly.coefficientSignature = k ↔ _
  rw [Polynomial.coefficientSignature_eq_iff_signPattern (n := Fintype.card ι) (by simp)]
  simp only [Polynomial.sign_eq_iff_comparisons]

end Matrix.IsHermitian
