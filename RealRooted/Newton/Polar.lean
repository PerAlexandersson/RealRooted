/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import RealRooted.PolarDerivative
import RealRooted.CoefficientShape
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination

/-!
# Normalized polar derivatives and Newton inequalities

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `HomogeneousRealRoots.lean` and `SymmetricSlice.lean` for
Shuqi Hu, Changyu Ren and Ziyi Wang, *Newton-Maclaurin type inequalities for
linear combinations of elementary symmetric functions*, arXiv:2410.13913.

We use the existing univariate polar-derivative and Newton APIs in place of
bivariate homogeneous polynomials. Degree bounds retain roots at infinity,
so cancellation of a leading coefficient needs no perturbation argument.
-/

@[expose] public section

open Polynomial

namespace RealRooted.Newton

/-- A normalized directional derivative at degree bound `n`. On binomially
normalized coefficients it sends `E k` to `E (k + 1) + a * E k`. -/
noncomputable def meanPolarStep (n : ℕ) (a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (n : ℝ)⁻¹ * (derivative p + C a * (C (n : ℝ) * p - X * derivative p))

/-- The polar derivative with any valid degree bound splits over the reals. -/
private theorem splits_bound_polar {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hs : p.Splits) (a : ℝ) :
    (C (n : ℝ) * p + (C a - X) * derivative p).Splits := by
  let g := p.comp (X + C a)
  have hg : g.natDegree ≤ n := by simpa [g, natDegree_comp] using hp
  have hgs : g.Splits := hs.comp_X_add_C a
  have hzero : (C (n : ℝ) * g - X * derivative g).Splits := by
    rw [C_mul_sub_X_mul_derivative_eq_reflect hg]
    apply (hgs.reflect hg).derivative.reflect
    exact (natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right (natDegree_reflect_le.trans (max_le le_rfl hg)) 1)
  have hcomp : (C (n : ℝ) * p + (C a - X) * derivative p).comp (X + C a) =
      C (n : ℝ) * g - X * derivative g := by
    simp only [g, add_comp, mul_comp, C_comp, sub_comp, X_comp, derivative_comp,
      derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    ring
  have ht : ((C (n : ℝ) * p + (C a - X) * derivative p).comp (X + C a)).Splits :=
    hcomp ▸ hzero
  have he : (X + C a : ℝ[X]).comp (X - C a) = X := by simp
  have ht' := ht.comp_X_sub_C a
  rwa [comp_assoc, he, comp_X] at ht'

/-- Normalized polar steps preserve real splitting, including degree drops. -/
theorem splits_meanPolarStep {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hs : p.Splits) (a : ℝ) : (meanPolarStep n a p).Splits := by
  unfold meanPolarStep
  apply (Polynomial.Splits.C _).mul
  by_cases ha : a = 0
  · simpa [ha] using hs.derivative
  · have heq : derivative p + C a * (C (n : ℝ) * p - X * derivative p) =
        C a * (C (n : ℝ) * p + (C a⁻¹ - X) * derivative p) := by
      have h : (C a : ℝ[X]) * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      linear_combination -(derivative p) * h
    rw [heq]
    exact (Polynomial.Splits.C a).mul (splits_bound_polar hp hs a⁻¹)

/-- A polar step reduces its degree bound by one. -/
theorem natDegree_meanPolarStep_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (a : ℝ) : (meanPolarStep n a p).natDegree ≤ n - 1 := by
  unfold meanPolarStep
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hp 1)
  · apply (natDegree_C_mul_le _ _).trans
    rw [C_mul_sub_X_mul_derivative_eq_reflect hp]
    exact natDegree_reflect_le.trans (max_le le_rfl
      ((natDegree_derivative_le _).trans
        (Nat.sub_le_sub_right (natDegree_reflect_le.trans (max_le le_rfl hp)) 1)))

/-- Coefficients of a normalized polar step at a valid binomial level. -/
theorem coeff_meanPolarStep_div_choose {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (a : ℝ) (p : ℝ[X]) :
    (meanPolarStep n a p).coeff k / ((n - 1).choose k : ℝ) =
      p.coeff (k + 1) / (n.choose (k + 1) : ℝ) + a * (p.coeff k / (n.choose k : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : ((n - 1).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (by lia)).ne'
  have hc0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk.le).ne'
  have hc1 : (n.choose (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos hk).ne'
  have h1 : (n.choose (k + 1) : ℝ) * (k + 1) = ((n - 1).choose k : ℝ) * n := by
    have h := Nat.add_one_mul_choose_eq (n - 1) k
    rw [Nat.sub_add_cancel hn] at h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using
      congrArg (Nat.cast (R := ℝ)) h.symm
  have h0 : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have h := Nat.choose_mul_succ_eq (n - 1) k
    rw [Nat.sub_add_cancel hn] at h
    have hnat : (n - 1).choose k * n = n.choose k * (n - k) := by lia
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub hk.le] at hcast
    exact hcast
  simp only [meanPolarStep, coeff_C_mul, coeff_add, coeff_sub, coeff_derivative,
    coeff_X_mul_derivative]
  field_simp
  linear_combination p.coeff (k + 1) * (n.choose k : ℝ) * h1 -
    a * p.coeff k * (n.choose (k + 1) : ℝ) * h0

/-- Newton's inequality for binomially normalized coefficients at any degree bound. -/
theorem normalized_coeff_mul_le_sq {n j : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hs : p.Splits) (hj : 0 < j) (hjn : j < n) :
    p.coeff (j - 1) / (n.choose (j - 1) : ℝ) *
        (p.coeff (j + 1) / (n.choose (j + 1) : ℝ)) ≤
      (p.coeff j / (n.choose j : ℝ)) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  simp only [zero_add, Nat.add_sub_cancel] at hjn ⊢
  have hN := coeffUltraLogConcaveUpTo_of_natDegree_le hp (Or.inr hs)
    (j + 1) (by lia) hjn
  simp only [Nat.add_sub_cancel] at hN
  rw [show n - (j + 1) + 1 = n - j by lia] at hN
  have hA : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by lia)
  have hB : (0 : ℝ) < n.choose (j + 1) := by exact_mod_cast Nat.choose_pos (by lia)
  have hC : (0 : ℝ) < n.choose (j + 1 + 1) := by exact_mod_cast Nat.choose_pos (by lia)
  have hd : (0 : ℝ) < ((n - (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by lia : 0 < n - (j + 1))
  have hAB : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      n.choose j * ((n - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have hBC : (n.choose (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) =
      n.choose (j + 1) * ((n - (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n (j + 1)
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_right ?_
    (mul_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)) hd)
  push_cast at hN hAB hBC ⊢
  calc
    p.coeff j * p.coeff (j + 1 + 1) * (n.choose (j + 1) : ℝ) ^ 2 *
        ((j + 1) * ((n - (j + 1) : ℕ) : ℝ)) =
        n.choose j * n.choose (j + 1 + 1) * (p.coeff j * p.coeff (j + 1 + 1) *
          ((j + 1 + 1) * ((n - j : ℕ) : ℝ))) := by
      linear_combination p.coeff j * p.coeff (j + 1 + 1) *
        (n.choose (j + 1) : ℝ) * ((n - (j + 1) : ℕ) : ℝ) * hAB -
        p.coeff j * p.coeff (j + 1 + 1) * (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) * hBC
    _ ≤ (n.choose j : ℝ) * n.choose (j + 1 + 1) *
        (p.coeff (j + 1) ^ 2 * ((j + 1) * ((n - (j + 1) : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hN (mul_nonneg hA.le hC.le)
    _ = _ := by ring

end RealRooted.Newton
