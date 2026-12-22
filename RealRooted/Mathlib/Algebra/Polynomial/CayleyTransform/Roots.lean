/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Algebra
import RealRooted.Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Root geometry of the finite-degree Cayley transform

Transport from the vertical line of real part minus one half to the unit circle,
with the resulting degree, leading-coefficient, and coefficient estimates.
-/

public section

open Polynomial

noncomputable section

namespace Polynomial

private lemma one_add_ne_zero_of_re_eq_neg_half {r : ℂ}
    (hr : r.re = -1 / 2) : 1 + r ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  simp at hre
  linarith

/-- Cayley homogenization sends every root on `re z = -1/2` to a root on
the unit circle. -/
theorem cayleyTransform_root_norm_eq_one
    {p : ℂ[X]} {n : ℕ} (hp0 : p ≠ 0) (hp : p.Splits)
    (hdeg : p.natDegree = n)
    (hline : ∀ r ∈ p.roots, r.re = -1 / 2)
    {z : ℂ} (hz : z ∈ (cayleyTransform n p).roots) :
    ‖z‖ = 1 := by
  rw [cayleyTransform_eq_rootFactorProduct hp hdeg,
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hp0)] at hz
  have hfactors : 0 ∉ p.roots.map (fun r => (1 + C r) * X - C r) := by
    intro hzero
    obtain ⟨r, hr, heq⟩ := Multiset.mem_map.mp hzero
    simp_all
  rw [roots_multiset_prod _ hfactors] at hz
  obtain ⟨f, hf, hzf⟩ := Multiset.mem_bind.mp hz
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hf
  have hden := one_add_ne_zero_of_re_eq_neg_half (hline r hr)
  rw [show (1 + C r) * X - C r = C (1 + r) * X - C r by simp, roots_C_mul_X_sub_C r hden] at hzf
  have hnorm : ‖r‖ = ‖1 + r‖ := by
    norm_num [Complex.norm_def, Complex.normSq_apply, hline r hr]
  rw [show z = (1 + r)⁻¹ * r by simpa using hzf, norm_mul, norm_inv, hnorm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hden)]

theorem cayleyTransform_splits
    {p : ℂ[X]} {n : ℕ} (hp : p.Splits) (hdeg : p.natDegree = n) :
    (cayleyTransform n p).Splits :=
  hp.cayleyTransform hdeg.le

theorem cayleyTransform_coeff_zero
    {p : ℂ[X]} {n : ℕ} (hp : p.Splits) (hdeg : p.natDegree = n) :
    (cayleyTransform n p).coeff 0 = p.coeff 0 := by
  rw [cayleyTransform_eq_rootFactorProduct hp hdeg]
  rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
    eval_mul, eval_C, eval_multiset_prod]
  rw [hp.eval_eq_prod_roots]
  simp

theorem cayleyTransform_natDegree
    {p : ℂ[X]} {n : ℕ} (hp0 : p ≠ 0) (hp : p.Splits)
    (hdeg : p.natDegree = n)
    (hline : ∀ r ∈ p.roots, r.re = -1 / 2) :
    (cayleyTransform n p).natDegree = n := by
  have hdeg1 : ∀ r ∈ p.roots, ((1 + C r) * X - C r : ℂ[X]).natDegree = 1 := by
    intro r hr
    have hden := one_add_ne_zero_of_re_eq_neg_half (hline r hr)
    compute_degree!
  have hfactors : 0 ∉ p.roots.map (fun r ↦ (1 + C r) * X - C r) := by
    intro hzero
    obtain ⟨r, hr, heq⟩ := Multiset.mem_map.mp hzero
    simpa [heq] using hdeg1 r hr
  rw [cayleyTransform_eq_rootFactorProduct hp hdeg,
    natDegree_C_mul (leadingCoeff_ne_zero.mpr hp0), natDegree_multiset_prod _ hfactors,
    Multiset.map_map, Function.comp_def, Multiset.map_congr rfl hdeg1]
  simp [← hp.natDegree_eq_card_roots, hdeg]

/-- Unit-circle roots and a unit constant coefficient force the Cayley
homogenization to have unit-norm leading coefficient. -/
theorem cayleyTransform_leadingCoeff_norm_eq_one
    {p : ℂ[X]} {n : ℕ} (hp0 : p ≠ 0) (hp : p.Splits)
    (hdeg : p.natDegree = n)
    (hline : ∀ r ∈ p.roots, r.re = -1 / 2)
    (hconst : ‖p.coeff 0‖ = 1) :
    ‖(cayleyTransform n p).leadingCoeff‖ = 1 := by
  have hprod : ‖(cayleyTransform n p).roots.prod‖ = 1 := by
    rw [Multiset.norm_prod]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    exact cayleyTransform_root_norm_eq_one hp0 hp hdeg hline hz
  have hqconst := congrArg norm
    (cayleyTransform_splits hp hdeg).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [cayleyTransform_coeff_zero hp hdeg, hconst] at hqconst
  simpa [hprod] using hqconst.symm

/-- Coefficient bound obtained by transporting a vertical-line polynomial to
the unit circle and applying the Mahler/Vieta estimate. -/
theorem norm_coeff_cayleyTransform_le_choose
    {p : ℂ[X]} {n k : ℕ} (hp0 : p ≠ 0) (hp : p.Splits)
    (hdeg : p.natDegree = n)
    (hline : ∀ r ∈ p.roots, r.re = -1 / 2)
    (hconst : ‖p.coeff 0‖ = 1) :
    ‖(cayleyTransform n p).coeff k‖ ≤ Nat.choose n k := by
  apply norm_coeff_le_choose_of_leadingCoeff_norm_one_of_roots_norm_le_one
    (cayleyTransform_leadingCoeff_norm_eq_one hp0 hp hdeg hline hconst)
    (cayleyTransform_natDegree hp0 hp hdeg hline)
  exact fun z hz => (cayleyTransform_root_norm_eq_one hp0 hp hdeg hline hz).le


end Polynomial
