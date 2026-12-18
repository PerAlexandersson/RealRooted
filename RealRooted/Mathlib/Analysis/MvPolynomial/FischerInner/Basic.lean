/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Tactic

/-!
# Higher Lorentzian binary forms: Basic

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/MvPolynomial/FischerInner/Basic.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section


namespace MvPolynomial

section MultiFactorial
variable {σ : Type*}

/-- multiFactorial; adapted from `PaperLib.Analysis.MvPolynomial.FischerInner.Basic`. -/
def multiFactorial (α : σ →₀ ℕ) : ℕ := α.prod fun _ k ↦ k.factorial

theorem multiFactorial_def (α : σ →₀ ℕ) :
    multiFactorial α = α.prod fun _ k ↦ k.factorial := rfl

@[simp, grind =] theorem multiFactorial_zero : multiFactorial (0 : σ →₀ ℕ) = 1 := rfl

@[simp, grind =] theorem multiFactorial_single (i : σ) (k : ℕ) :
    multiFactorial (Finsupp.single i k) = k.factorial :=
  Finsupp.prod_single_index Nat.factorial_zero

@[simp, grind =] theorem multiFactorial_add_single (α : σ →₀ ℕ) (i : σ) :
    multiFactorial (α + Finsupp.single i 1) = (α i + 1) * multiFactorial α := by
  classical
  have hs : (α + Finsupp.single i 1).support ⊆ insert i α.support :=
    Finsupp.support_add.trans (Finset.union_subset (Finset.subset_insert i _)
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self i _))))
  rw [multiFactorial_def, multiFactorial_def,
    Finsupp.prod_of_support_subset _ hs _ (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset _ (Finset.subset_insert i _) _ (fun _ _ ↦ Nat.factorial_zero)]
  by_cases hi : i ∈ α.support
  · rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase _ _ hi,
      ← Finset.mul_prod_erase α.support (fun j ↦ (α j).factorial) hi]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun _ hj ↦ by
      rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  · rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hi,
      zero_add, Nat.factorial_one, Nat.factorial_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Finsupp.single_eq_of_ne (show j ≠ i from fun h ↦ hi (h.symm ▸ hj)), add_zero]

theorem multiFactorial_pos (α : σ →₀ ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

theorem multiFactorial_ne_zero (α : σ →₀ ℕ) : multiFactorial α ≠ 0 := (multiFactorial_pos α).ne'

end MultiFactorial

section Bilinear
variable {σ R : Type*} [CommSemiring R]

private lemma sum_multiFactorial_coeff_eq_of_subset {s : Finset (σ →₀ ℕ)}
    (p q : MvPolynomial σ R) (hs : p.support ⊆ s) :
    (∑ α ∈ p.support, (multiFactorial α : R) * p.coeff α * q.coeff α) =
      ∑ α ∈ s, (multiFactorial α : R) * p.coeff α * q.coeff α :=
  Finset.sum_subset hs fun α _ hα ↦ by rw [notMem_support_iff.mp hα, mul_zero, zero_mul]

variable (σ R) in
/-- fischerBilin; adapted from `PaperLib.Analysis.MvPolynomial.FischerInner.Basic`. -/
noncomputable def fischerBilin : MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] R :=
  LinearMap.mk₂ R (fun p q ↦ ∑ α ∈ p.support, (multiFactorial α : R) * p.coeff α * q.coeff α)
    (fun p₁ p₂ q ↦ by
      classical
      rw [sum_multiFactorial_coeff_eq_of_subset (p₁ + p₂) q support_add,
        sum_multiFactorial_coeff_eq_of_subset p₁ q Finset.subset_union_left,
        sum_multiFactorial_coeff_eq_of_subset p₂ q Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        change (multiFactorial α : R) * (p₁.coeff α + p₂.coeff α) * q.coeff α = _; ring)
    (fun r p q ↦ by
      classical
      rw [sum_multiFactorial_coeff_eq_of_subset (r • p) q support_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        change (multiFactorial α : R) * p.coeff α * (q₁.coeff α + q₂.coeff α) = _; ring)
    (fun r p q ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)

theorem fischerBilin_def (p q : MvPolynomial σ R) :
    fischerBilin σ R p q = ∑ α ∈ p.support, (multiFactorial α : R) * p.coeff α * q.coeff α := rfl

theorem fischerBilin_comm (p q : MvPolynomial σ R) :
    fischerBilin σ R p q = fischerBilin σ R q p := by
  classical
  rw [fischerBilin_def, fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset p q Finset.subset_union_left,
    sum_multiFactorial_coeff_eq_of_subset q p Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fischerBilin_monomial [DecidableEq σ] (α β : σ →₀ ℕ) (a b : R) :
    fischerBilin σ R (monomial α a) (monomial β b) =
      if α = β then (multiFactorial α : R) * a * b else 0 := by
  classical
  rw [fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset (monomial α a) (monomial β b) support_monomial_subset,
    Finset.sum_singleton, coeff_monomial, ite_eq_left rfl, coeff_monomial]
  by_cases h : α = β <;> simp [h, eq_comm]

@[simp, grind =] theorem fischerBilin_C_left (a : R) (q : MvPolynomial σ R) :
    fischerBilin σ R (C a) q = a * constantCoeff q := by
  classical
  rw [← monomial_zero', fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset (monomial 0 a) q support_monomial_subset]
  simp [constantCoeff_eq, mul_comm]

@[simp, grind =] theorem fischerBilin_C_right (p : MvPolynomial σ R) (b : R) :
    fischerBilin σ R p (C b) = constantCoeff p * b := by
  rw [fischerBilin_comm, fischerBilin_C_left, mul_comm]

theorem IsHomogeneous.fischerBilin_eq_zero_of_ne {p q : MvPolynomial σ R} {d e : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e) (hde : d ≠ e) :
    fischerBilin σ R p q = 0 := by
  rw [fischerBilin_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : α.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hα)
  rw [hq.coeff_eq_zero (hdeg ▸ hde), mul_zero]

/-- diffOp; adapted from `PaperLib.Analysis.MvPolynomial.FischerInner.Basic`. -/
noncomputable def diffOp : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  let L : MvPolynomial σ R →ₗ[R] Module.End R (MvPolynomial σ R) :=
    Finsupp.lsum R (fun α ↦ LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
      (multiFactorial α • hasseDeriv α)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hL : ∀ (α : σ →₀ ℕ) (a : R), L (monomial α a) = a • (multiFactorial α • hasseDeriv α) :=
    fun α a ↦ by simp [L]
  AlgHom.ofLinearMap L (by rw [show (1 : MvPolynomial σ R) = monomial 0 1 from rfl, hL]; simp; rfl)
    (fun p q ↦ by
      refine MvPolynomial.induction_on' p (fun α a ↦ ?_)
        (fun _ _ hp₁ hp₂ ↦ by simp [add_mul, hp₁, hp₂])
      refine MvPolynomial.induction_on' q (fun β b ↦ ?_)
        (fun _ _ hq₁ hq₂ ↦ by simp [mul_add, hq₁, hq₂])
      rw [monomial_mul_monomial, hL, hL, hL]
      have hcomb : multiFactorial (α + β) =
          multiFactorial α * (multiFactorial β * α.prod fun j k ↦ (k + β j).choose k) := by
        classical
        have hu : α.support ⊆ α.support ∪ β.support := Finset.subset_union_left
        rw [multiFactorial_def, multiFactorial_def, multiFactorial_def,
          Finsupp.prod_of_support_subset α hu _ (fun _ _ ↦ Nat.factorial_zero),
          Finsupp.prod_of_support_subset β Finset.subset_union_right _
            (fun _ _ ↦ Nat.factorial_zero),
          Finsupp.prod_of_support_subset (α + β) Finsupp.support_add _
            (fun _ _ ↦ Nat.factorial_zero),
          Finsupp.prod_of_support_subset α hu (fun j k ↦ (k + β j).choose k)
            (fun _ _ ↦ Nat.choose_zero_right _),
          ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Finsupp.add_apply, mul_comm ((α i).factorial * (β i).factorial), ← mul_assoc,
            Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
      refine LinearMap.ext fun r ↦ ?_
      rw [mul_apply_eq_comp]; simp only [LinearMap.smul_apply, map_smul, map_nsmul]
      have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) α β) r
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
      rw [hcomp, hcomb]; simp only [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_mul]
      exact congrArg (· • (hasseDeriv (α + β)) r) (by ring))

@[simp, grind =] theorem diffOp_monomial (α : σ →₀ ℕ) (a : R) :
    diffOp (monomial α a) = a • (multiFactorial α • hasseDeriv α) := by simp [diffOp]

@[grind =] theorem diffOp_C (a : R) : diffOp (C a : MvPolynomial σ R) = a • 1 := by
  rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem diffOp_X (i : σ) :
    diffOp (X i : MvPolynomial σ R) = (pderiv i).toLinearMap := by
  rw [show (X i : MvPolynomial σ R) = monomial (Finsupp.single i 1) 1 from rfl,
    diffOp_monomial, one_smul, multiFactorial_single, Nat.factorial_one]
  exact LinearMap.ext fun p ↦ by simpa using factorial_smul_hasseDeriv_single i 1 p

theorem diffOp_mul (p q : MvPolynomial σ R) : diffOp (p * q) = diffOp p * diffOp q :=
  map_mul diffOp p q

theorem constantCoeff_diffOp_eq_fischerBilin (p q : MvPolynomial σ R) :
    constantCoeff (diffOp p q) = fischerBilin σ R p q := by
  classical
  refine MvPolynomial.induction_on' p (fun α a ↦ ?_) (fun _ _ hp₁ hp₂ ↦ by
    rw [map_add diffOp, LinearMap.add_apply, map_add constantCoeff, hp₁, hp₂,
      ← LinearMap.add_apply, ← map_add (fischerBilin σ R)])
  refine MvPolynomial.induction_on' q (fun β b ↦ ?_) (fun _ _ hq₁ hq₂ ↦ by
    rw [map_add (diffOp (monomial α a)), map_add constantCoeff, hq₁, hq₂,
      ← map_add (fischerBilin σ R (monomial α a))])
  rw [fischerBilin_monomial, diffOp_monomial]
  simp only [LinearMap.smul_apply, constantCoeff_eq, MvPolynomial.coeff_smul,
    ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, hasseDeriv_coeff, Finsupp.coe_zero,
    Pi.zero_apply, zero_add, coeff_monomial]
  by_cases h : α = β
  · subst h
    have hch : (α.prod fun _ k ↦ k.choose k) = 1 := Finset.prod_eq_one fun _ _ ↦ Nat.choose_self _
    rw [ite_eq_left rfl, ite_eq_left rfl, hch, Nat.cast_one, one_mul]; ring
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero, mul_zero, mul_zero]

end Bilinear

end MvPolynomial
