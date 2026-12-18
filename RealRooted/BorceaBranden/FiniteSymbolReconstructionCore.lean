module

import RealRooted.BorceaBranden.FiniteSymbolBasis
import RealRooted.BorceaBranden.FiniteSymbolCoefficient
public import RealRooted.Mathlib.Algebra.MvPolynomial.Stability.DegreeBox
public import RealRooted.LiebSokalOperator
public import RealRooted.MultivariateStability

/-!
# Reconstruction coefficients for the finite-symbol argument

This module isolates two algebraic steps from Borcea--Branden,
arXiv:0809.0401, Lemma 2.2: squarefree derivatives evaluated at zero recover
coefficients, and specializing an independent right block to zero evaluates
that block at zero.  Target variables remain unrestricted.
-/

public section

namespace RealRooted.BorceaBranden

noncomputable section

/-- For a multiaffine polynomial, the squarefree derivative indexed by `m`,
evaluated at zero, is the coefficient of the monomial indexed by `m`.  This is
the derivative-at-zero coefficient step in Borcea--Branden, Lemma 2.2. -/
theorem eval_zero_applyMonomialDifferential_oneBox
    {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial.degreeOfLE sigma ℂ (fun _ => 1))
    (m : {m : sigma →₀ ℕ // ∀ i, m i ≤ 1}) :
    MvPolynomial.eval (fun _ : sigma => 0)
        (applyMonomialDifferential m.1 f.1) =
      f.1.coeff m.1 := by
  classical
  let lhs : MvPolynomial.degreeOfLE sigma ℂ (fun _ => 1) →ₗ[ℂ] ℂ :=
    { toFun := fun g => MvPolynomial.eval (fun _ => 0) (applyMonomialDifferential m.1 g.1)
      map_add' := by intros; simp [applyMonomialDifferential_add]
      map_smul' := by intros; simp [Algebra.smul_def, applyMonomialDifferential_C_mul] }
  let rhs : MvPolynomial.degreeOfLE sigma ℂ (fun _ => 1) →ₗ[ℂ] ℂ :=
    { toFun := fun g => g.1.coeff m.1
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  change lhs f = rhs f
  apply LinearMap.congr_fun ?_ f
  apply (MvPolynomial.basisDegreeOfLE (R := ℂ) (fun _ : sigma => 1)).ext
  intro n
  let b := MvPolynomial.basisDegreeOfLE (R := ℂ) (fun _ : sigma => 1) n
  change MvPolynomial.eval (fun _ => 0) (applyMonomialDifferential m.1 b.1) = b.1.coeff m.1
  unfold b
  simp only [MvPolynomial.coe_basisDegreeOfLE, MvPolynomial.coeff_monomial,
    finsupp_eq_iff_support_eq_of_le_one n.1 m.1 n.2 m.2]
  have hi (s : Finset sigma) :
      Finsupp.indicator s (fun _ _ => 1) = (0 : sigma →₀ ℕ) ↔ s = ∅ := by
    constructor
    · intro he
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := DFunLike.congr_fun he i
      simp [Finsupp.indicator_of_mem hi] at this
    · rintro rfl; ext; simp
  conv_lhs =>
    rw [finsupp_eq_indicator_support_of_le_one m.1 m.2,
      finsupp_eq_indicator_support_of_le_one n.1 n.2,
      applyMonomialDifferential_indicator_monomial]
  rw [MvPolynomial.eval_zero']
  split
  next h =>
    simp only [MvPolynomial.constantCoeff_monomial, hi, Finset.sdiff_eq_empty_iff_subset]
    simp [show n.1.support ⊆ m.1.support ↔ n.1.support = m.1.support from
      ⟨fun h' => Finset.Subset.antisymm h' h, fun e => e.le⟩]
  next h =>
    have hne : n.1.support ≠ m.1.support := fun e => h e.ge
    simp [hne]

/-- Specializing the right block to zero evaluates a polynomial supported in
that block at zero, while leaving an unrestricted target polynomial unchanged.
-/
theorem specializeRight_zero_targetMul_input
    {sigma tau : Type*}
    (A : MvPolynomial tau ℂ) (D : MvPolynomial sigma ℂ) :
    specializeRight (fun _ : sigma => 0)
        (MvPolynomial.rename Sum.inl A *
          MvPolynomial.rename Sum.inr D) =
      A * MvPolynomial.C
        (MvPolynomial.eval (fun _ : sigma => 0) D) := by
  classical
  unfold specializeRight
  rw [map_mul]
  congr 1
  · rw [MvPolynomial.aeval_rename]
    have h (P : MvPolynomial tau ℂ) :
        MvPolynomial.aeval MvPolynomial.X P = P := by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add P Q hP hQ => rw [map_add, hP, hQ]
      | mul_X P i hP =>
          rw [map_mul, MvPolynomial.aeval_X, hP]
    exact h A
  · rw [MvPolynomial.aeval_rename]
    have h (P : MvPolynomial sigma ℂ) :
        MvPolynomial.aeval
            (MvPolynomial.C ∘ (fun _ : sigma => 0)) P =
          MvPolynomial.C (σ := tau)
            (MvPolynomial.eval (fun _ : sigma => 0) P) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add P Q hP hQ =>
          rw [map_add, hP, hQ, map_add]
          exact (map_add MvPolynomial.C _ _).symm
      | mul_X P i hP =>
          rw [map_mul, MvPolynomial.aeval_X, hP, map_mul,
            MvPolynomial.eval_X]
          simp
    simpa using h D

end

end RealRooted.BorceaBranden
