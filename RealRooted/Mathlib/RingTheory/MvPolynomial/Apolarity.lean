/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.Mathlib.Analysis.MvPolynomial.FischerInner.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic


/-!
# Higher Lorentzian binary forms: Apolarity

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/RingTheory/MvPolynomial/Apolarity.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section

namespace MvPolynomial

section DegreeCalculus

variable {σ R : Type*} [CommSemiring R]

private lemma isHomogeneous_hasseDeriv {α : σ →₀ ℕ} {F : MvPolynomial σ R} {a d : ℕ}
    (hα : α.degree = a) (hF : F.IsHomogeneous d) (had : a ≤ d) :
    (hasseDeriv α F).IsHomogeneous (d - a) := fun β hβ ↦ by
  rw [hasseDeriv_coeff] at hβ
  have hdeg : (β + α).degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (right_ne_zero_of_mul hβ)
  rw [map_add, hα] at hdeg
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]; lia

private lemma hasseDeriv_eq_zero_of_lt {α : σ →₀ ℕ} {F : MvPolynomial σ R} {a d : ℕ}
    (hα : α.degree = a) (hF : F.IsHomogeneous d) (hda : d < a) :
    hasseDeriv α F = 0 := by
  ext β
  rw [hasseDeriv_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    hF.coeff_eq_zero (by rw [map_add, hα]; lia), mul_zero]

theorem isHomogeneous_diffOp {g F : MvPolynomial σ R} {a d : ℕ}
    (hg : g.IsHomogeneous a) (hF : F.IsHomogeneous d) (had : a ≤ d) :
    (diffOp g F).IsHomogeneous (d - a) := by
  rw [g.as_sum, map_sum, LinearMap.sum_apply]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  rw [diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul R]
  have hdeg : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hα)
  exact (homogeneousSubmodule σ R (d - a)).smul_mem _
    ((homogeneousSubmodule σ R (d - a)).smul_mem _ (isHomogeneous_hasseDeriv hdeg hF had))

theorem diffOp_eq_zero_of_lt {g F : MvPolynomial σ R} {a d : ℕ}
    (hg : g.IsHomogeneous a) (hF : F.IsHomogeneous d) (hda : d < a) :
    diffOp g F = 0 := by
  rw [g.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hα)
  rw [diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
    hasseDeriv_eq_zero_of_lt hdeg hF hda, smul_zero, smul_zero]

end DegreeCalculus

section ApolarAnnihilator

variable {σ R : Type*} [CommRing R]

/-- apolarAnnihilator; adapted from `PaperLib.RingTheory.MvPolynomial.Apolarity`. -/
noncomputable def apolarAnnihilator (F : MvPolynomial σ R) : Ideal (MvPolynomial σ R) where
  carrier := { g | diffOp g F = 0 }
  add_mem' {g₁ g₂} h₁ h₂ := by
    change diffOp (g₁ + g₂) F = 0; rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  zero_mem' := by change diffOp (0 : MvPolynomial σ R) F = 0; rw [map_zero, LinearMap.zero_apply]
  smul_mem' h {g} hg := by
    change diffOp (h * g) F = 0; rw [diffOp_mul, mul_apply_eq_comp, hg, map_zero]

@[simp, grind =]
theorem mem_apolarAnnihilator_iff {F g : MvPolynomial σ R} :
    g ∈ apolarAnnihilator F ↔ diffOp g F = 0 := Iff.rfl


end ApolarAnnihilator

section Nondegeneracy

variable {σ K : Type*} [Field K] [CharZero K]

theorem eq_zero_of_forall_fischerBilin_eq_zero {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d)
    (h : ∀ g : MvPolynomial σ K, g.IsHomogeneous d → fischerBilin σ K g F = 0) : F = 0 := by
  classical
  ext α
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hdeg : α.degree = d
  · have hzero := h (monomial α 1) (isHomogeneous_monomial 1 hdeg)
    rw [fischerBilin_def, support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton,
      coeff_monomial, ite_eq_left rfl, mul_one] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))
  · exact hF.coeff_eq_zero hdeg

end Nondegeneracy

end MvPolynomial
