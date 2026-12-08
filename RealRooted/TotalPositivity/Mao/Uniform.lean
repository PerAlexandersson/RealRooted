/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.LowerTriangularFekete
public import Mathlib.Algebra.Polynomial.Derivative
import RealRooted.TotalPositivity.Mao.LocalCoefficients
import RealRooted.MaWang.DerivativeStep
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.CoefficientShape
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Uniform order-three total nonnegativity

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
Source: `Papers/arxiv_2608_29224/UniformExtensions.lean`.
-/

public section

open scoped BigOperators Matrix Polynomial
open Polynomial

namespace RealRooted.Mao

section UniformHelpers

variable {B : Matrix ℕ ℕ ℝ} {P : ℕ → ℝ[X]} {α : ℕ → ℝ} {β : ℝ}
variable (hB_lt : B.IsLowerTriangular)
variable (hP_eq : ∀ n, P n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (B n k) * Polynomial.X ^ k)
variable (hP0 : P 0 = 1)
variable (hrec : ∀ n, P (n + 1) =
  (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
    Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative)
variable (hβ : 0 < β) (hα : ∀ n, 0 < α n) (hcond : ∀ n, 0 ≤ α (n + 1) - α n + β)

include hB_lt hP_eq in
private lemma uniform_coeff_eq (n k : ℕ) : (P n).coeff k = B n k := by
  rw [hP_eq n]
  change Polynomial.lcoeff ℝ k
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (B n j) * Polynomial.X ^ j) = B n k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    exact (hB_lt (by lia : n < k)).symm

include hB_lt hP_eq hP0 hrec in
private lemma uniform_entry_zero_right (n : ℕ) : B n 0 = 1 := by
  induction n with
  | zero => rw [← uniform_coeff_eq hB_lt hP_eq 0 0, hP0]; simp
  | succ n ih =>
    rw [← uniform_coeff_eq hB_lt hP_eq (n + 1) 0, hrec n]
    have hsplit :
        (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
            Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative =
          P n + Polynomial.X * (Polynomial.C ((n : ℝ) * β + α n) * P n +
            Polynomial.C β * (1 - Polynomial.X) * (P n).derivative) := by ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero,
      uniform_coeff_eq hB_lt hP_eq n 0, ih]

include hB_lt hP_eq hrec in
private lemma uniform_entry_recurrence_succ (n k : ℕ) :
    B (n + 1) (k + 1) =
      (1 + β * ((k + 1 : ℕ) : ℝ)) * B n (k + 1) +
        (α n + β * ((n : ℝ) - (k : ℝ))) * B n k := by
  rw [← uniform_coeff_eq hB_lt hP_eq (n + 1) (k + 1), hrec n]
  have hsplit :
      (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
          Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative =
        P n + Polynomial.C ((n : ℝ) * β + α n) * (Polynomial.X * P n) +
          Polynomial.C β * (Polynomial.X * (P n).derivative) -
          Polynomial.C β * (Polynomial.X * (Polynomial.X * (P n).derivative)) := by ring
  rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_derivative]
  have hlast : (Polynomial.X * (P n).derivative).coeff k = (k : ℝ) * (P n).coeff k := by
    cases k with
    | zero => simp
    | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [hlast, uniform_coeff_eq hB_lt hP_eq n (k + 1), uniform_coeff_eq hB_lt hP_eq n k]
  push_cast; ring

include hB_lt hP_eq hrec in
private lemma uniform_entry_recurrence_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    B (n + 1) k =
      (1 + β * (k : ℝ)) * B n k +
        (α n + β * ((n : ℝ) + 1 - (k : ℝ))) * B n (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := uniform_entry_recurrence_succ hB_lt hP_eq hrec n k'
  simp only [Nat.add_sub_cancel]
  rw [h]; push_cast; ring

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_entry_pos : ∀ {n k : ℕ}, k ≤ n → 0 < B n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by lia
    subst hk0
    rw [uniform_entry_zero_right hB_lt hP_eq hP0 hrec 0]; norm_num
  | succ n ih =>
    intro k hk
    cases k with
    | zero => rw [uniform_entry_zero_right hB_lt hP_eq hP0 hrec (n + 1)]; norm_num
    | succ j =>
      rw [uniform_entry_recurrence_succ hB_lt hP_eq hrec n j]
      have hj_le : j ≤ n := by lia
      have hB_prev : 0 < B n j := ih hj_le
      have hB_cur : 0 ≤ B n (j + 1) := by
        by_cases hj1 : j + 1 ≤ n
        · exact (ih hj1).le
        · rw [hB_lt (by lia : n < j + 1)]
      have hsub : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
        have hle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
        linarith
      have hterm1 : 0 ≤ (1 + β * ((j + 1 : ℕ) : ℝ)) * B n (j + 1) :=
        mul_nonneg (by positivity) hB_cur
      have hterm2 : 0 < (α n + β * ((n : ℝ) - (j : ℝ))) * B n j := by
        have hαn := hα n
        have : 0 ≤ β * ((n : ℝ) - (j : ℝ)) := mul_nonneg hβ.le hsub
        exact mul_pos (by linarith) hB_prev
      linarith

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_coeff_nonneg (n k : ℕ) : 0 ≤ (P n).coeff k := by
  rw [uniform_coeff_eq hB_lt hP_eq n k]
  by_cases hk : k ≤ n
  · exact (uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk).le
  · rw [hB_lt (by lia : n < k)]

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_natDegree (n : ℕ) : (P n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [uniform_coeff_eq hB_lt hP_eq n k, hB_lt hk]
  · rw [uniform_coeff_eq hB_lt hP_eq n n]
    exact ne_of_gt (uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα le_rfl)

include hB_lt hP_eq hP0 hrec in
private lemma uniform_eval_zero (n : ℕ) : (P n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, uniform_coeff_eq hB_lt hP_eq n 0]
  exact uniform_entry_zero_right hB_lt hP_eq hP0 hrec n

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_splits (n : ℕ) : (P n).Splits := by
  induction n with
  | zero => rw [hP0]; exact Polynomial.Splits.one
  | succ n ih =>
    have hnn (m : ℕ) : HasNonnegCoeffs (P m) :=
      uniform_coeff_nonneg hB_lt hP_eq hP0 hrec hβ hα m
    have hne (m : ℕ) : P m ≠ 0 := by
      intro hz
      have h := uniform_eval_zero hB_lt hP_eq hP0 hrec m
      rw [hz, Polynomial.eval_zero] at h
      exact zero_ne_one h
    have hstep := MaWang.strictInterl_derivative_of_nonpos_of_recurrence_of_splits ih (hrec n)
      ((hnn (n + 1)).pos_leadingCoeff (hne (n + 1)))
      (by rw [uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα n,
        uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα (n + 1)]; lia)
      (by rw [uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα n,
        uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα (n + 1)])
      ((hnn n).pos_leadingCoeff (hne n)) ?_
    · rw [hrec n]; exact hstep.2.1.2
    · intro r hr
      have hr0 := roots_nonpos_of_hasNonnegCoeffs (hnn n) r ((Polynomial.mem_roots (hne n)).mpr hr)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ.le hr0)
        (by linarith)

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_factorization (n : ℕ) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ P n = rootDeletionPoly r ∅ := by
  obtain ⟨r, hr, hfac⟩ :=
    exists_eq_prod_one_add_C_mul_X_of_splits
      (uniform_coeff_nonneg hB_lt hP_eq hP0 hrec hβ hα n)
      (by rw [Polynomial.coeff_zero_eq_eval_zero];
          exact uniform_eval_zero hB_lt hP_eq hP0 hrec n)
      (uniform_splits hB_lt hP_eq hP0 hrec hβ hα n)
  let e : Fin n ≃ Fin (P n).natDegree :=
    finCongr (uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα n).symm
  refine ⟨fun i ↦ r (e i), fun i ↦ hr (e i), ?_⟩
  rw [rootDeletionPoly_empty]
  exact hfac.trans
    (Fintype.prod_equiv e (fun i ↦ 1 + Polynomial.C (r (e i)) * Polynomial.X)
      (fun j ↦ 1 + Polynomial.C (r j) * Polynomial.X) fun _ ↦ rfl).symm

include hB_lt hP_eq hP0 hrec hβ hα in
/-- Newton's inequality and the coefficient recurrence give strict positivity in the
interior of a two-row minor. -/
private lemma uniform_contiguous_two_pos_interior {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    0 < B n k * B (n + 1) (k + 1) - B n (k + 1) * B (n + 1) k := by
  have hnewt0 := coeffUltraLogConcaveUpTo_of_natDegree_le
    (p := P n) (n := n) (by rw [uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα n])
    (Or.inr (uniform_splits hB_lt hP_eq hP0 hrec hβ hα n)) k (by lia) (by lia)
  have hnewt :
      (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) *
          (P n).coeff (k - 1) * (P n).coeff (k + 1) ≤
        (k : ℝ) * ((n - k : ℕ) : ℝ) * ((P n).coeff k) ^ 2 := by
    push_cast at hnewt0 ⊢
    nlinarith only [hnewt0]
  simp only [uniform_coeff_eq hB_lt hP_eq n] at hnewt
  set m : ℕ := n - k with hm_def
  have hm1 : 1 ≤ m := by lia
  have hnk_cast : (n : ℝ) - (k : ℝ) = (m : ℝ) := by
    have h' : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by lia : m + k = n)
    linarith
  have hnk1_cast : (n : ℝ) + 1 - (k : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hB_prev : 0 < B n (k - 1) := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα (by lia)
  have hB_cur : 0 < B n k := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα (by lia)
  have hB_next : 0 < B n (k + 1) := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk2
  have hαn : 0 < α n := hα n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by lia : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by lia : 0 < m)
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ) := mul_pos hk_pos hm_pos
  have hcoef_pos : 0 < α n + β * (m : ℝ) := by positivity
  have hratio_lt :
      (α n + β * ((m + 1 : ℕ) : ℝ)) * ((k : ℝ) * (m : ℝ)) <
        (α n + β * (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have hdiff :
        (α n + β * (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) -
            (α n + β * ((m + 1 : ℕ) : ℝ)) * ((k : ℝ) * (m : ℝ)) =
          α n * ((k : ℝ) + (m : ℝ) + 1) + β * (m : ℝ) * ((m : ℝ) + 1) := by
      push_cast; ring
    have hpos : 0 < α n * ((k : ℝ) + (m : ℝ) + 1) + β * (m : ℝ) * ((m : ℝ) + 1) := by
      positivity
    linarith
  have hstep1 := mul_lt_mul_of_pos_right hratio_lt (mul_pos hB_prev hB_next)
  have hstep2 :
      (α n + β * (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
          (B n (k - 1) * B n (k + 1)) ≤
        (α n + β * (m : ℝ)) * ((k : ℝ) * (m : ℝ) * (B n k) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hnewt hcoef_pos.le
    linarith
  have hstrict :
      (α n + β * ((m + 1 : ℕ) : ℝ)) * B n (k - 1) * B n (k + 1) <
        (α n + β * (m : ℝ)) * (B n k) ^ 2 :=
    lt_of_mul_lt_mul_left (by linarith :
      ((k : ℝ) * (m : ℝ)) * ((α n + β * ((m + 1 : ℕ) : ℝ)) * B n (k - 1) * B n (k + 1)) <
        ((k : ℝ) * (m : ℝ)) * ((α n + β * (m : ℝ)) * (B n k) ^ 2)) hkm_pos.le
  have hexpand :
      B n k * B (n + 1) (k + 1) - B n (k + 1) * B (n + 1) k =
        β * B n k * B n (k + 1) + (α n + β * (m : ℝ)) * (B n k) ^ 2 -
          (α n + β * ((m + 1 : ℕ) : ℝ)) * B n (k - 1) * B n (k + 1) := by
    rw [uniform_entry_recurrence_succ hB_lt hP_eq hrec n k,
      uniform_entry_recurrence_of_pos hB_lt hP_eq hrec n hk1, hnk_cast, hnk1_cast]
    push_cast; ring
  rw [hexpand]
  have hlead : 0 < β * B n k * B n (k + 1) := mul_pos (mul_pos hβ hB_cur) hB_next
  linarith

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_contiguous_two_pos {n k : ℕ} (hk : k ≤ n) :
    0 < B n k * B (n + 1) (k + 1) - B n (k + 1) * B (n + 1) k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [uniform_entry_zero_right hB_lt hP_eq hP0 hrec n,
      uniform_entry_zero_right hB_lt hP_eq hP0 hrec (n + 1),
      one_mul, mul_one, uniform_entry_recurrence_succ hB_lt hP_eq hrec n 0,
      uniform_entry_zero_right hB_lt hP_eq hP0 hrec n, mul_one]
    have hB1 : 0 ≤ B n 1 := by
      rw [← uniform_coeff_eq hB_lt hP_eq n 1]
      exact uniform_coeff_nonneg hB_lt hP_eq hP0 hrec hβ hα n 1
    have hαn := hα n
    have hβB1 : 0 ≤ β * B n 1 := mul_nonneg hβ.le hB1
    have hβn : 0 ≤ β * (n : ℝ) := by positivity
    push_cast; linarith
  · by_cases hkn : k = n
    · subst k
      rw [hB_lt (Nat.lt_succ_self n), zero_mul, sub_zero,
        uniform_entry_recurrence_succ hB_lt hP_eq hrec n n,
        hB_lt (Nat.lt_succ_self n), mul_zero, zero_add, sub_self, mul_zero, add_zero]
      have hBnn : 0 < B n n := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα le_rfl
      have hαn := hα n
      positivity
    · exact uniform_contiguous_two_pos_interior hB_lt hP_eq hP0 hrec hβ hα (by lia) (by lia)

private lemma one_sub_X_mul_deriv_rootDeletionSum_one {n : ℕ} (r : Fin n → ℝ) :
    (1 - Polynomial.X) * (rootDeletionSum r 1).derivative =
      Polynomial.C (2 : ℝ) * rootDeletionSum r 2 -
        Polynomial.C ((n : ℝ) - 1) * rootDeletionSum r 1 := by
  cases n with
  | zero =>
    rw [rootDeletionSum_of_gt r (by lia : 0 < 1),
      rootDeletionSum_of_gt r (by lia : 0 < 2)]
    simp
  | succ m =>
    have h := two_mul_rootDeletionSum_two_eq r
    have hsub : ((m + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by simp
    rw [hsub] at h
    linear_combination -h

include hrec in
private lemma uniform_step_one_and_two
    {n : ℕ} (r : Fin n → ℝ) (hf : P n = rootDeletionPoly r ∅) :
    let f := rootDeletionPoly r ∅
    let G₁ := rootDeletionSum r 1
    let G₂ := rootDeletionSum r 2
    let V := Polynomial.C (α n) * f + Polynomial.C β * G₁
    let Q := Polynomial.C (α n * α (n + 1)) * f +
      Polynomial.C (β * (α n + α (n + 1) + β)) * G₁ + Polynomial.C (2 * β ^ 2) * G₂
    P (n + 1) = f + Polynomial.X * V ∧
      P (n + 2) = f + Polynomial.C (β + 2) * (Polynomial.X * V) +
        Polynomial.C (α (n + 1) - α n + β) * (Polynomial.X * f) + Polynomial.X ^ 2 * Q := by
  intro f G₁ G₂ V Q
  have hf' : (1 - Polynomial.X) * f.derivative = G₁ - Polynomial.C (n : ℝ) * f := by
    have h := rootDeletionSum_one_eq r
    linear_combination -h
  have hG1' : (1 - Polynomial.X) * G₁.derivative =
      Polynomial.C (2 : ℝ) * G₂ - Polynomial.C ((n : ℝ) - 1) * G₁ :=
    one_sub_X_mul_deriv_rootDeletionSum_one r
  have h1 : P (n + 1) = f + Polynomial.X * V := by
    rw [hrec n, hf]
    have hmul :
        Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * f.derivative =
          Polynomial.C β * Polynomial.X * ((1 - Polynomial.X) * f.derivative) := by ring
    rw [hmul, hf']
    simp only [V, map_add, map_mul]; ring
  refine ⟨h1, ?_⟩
  rw [hrec (n + 1), h1]
  have hderiv :
      (f + Polynomial.X * V).derivative =
        f.derivative + V +
          Polynomial.X * (Polynomial.C (α n) * f.derivative + Polynomial.C β * G₁.derivative) := by
    simp only [V, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, zero_mul, zero_add, one_mul]
    ring
  have hmul2 :
      Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (f + Polynomial.X * V).derivative =
        Polynomial.C β * Polynomial.X * ((1 - Polynomial.X) * f.derivative) +
          Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * V +
          Polynomial.C β * Polynomial.X ^ 2 *
            (Polynomial.C (α n) * ((1 - Polynomial.X) * f.derivative) +
              Polynomial.C β * ((1 - Polynomial.X) * G₁.derivative)) := by
    rw [hderiv]; ring
  rw [hmul2, hf', hG1']
  simp only [V, Q, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Nat.cast_add, Nat.cast_one]
  ring

include hrec in
private lemma uniform_coeffMinor_split
    {n : ℕ} (r : Fin n → ℝ) (hf : P n = rootDeletionPoly r ∅)
    (K : Fin 3 → ℕ) :
    let f := rootDeletionPoly r ∅
    let G₁ := rootDeletionSum r 1
    let G₂ := rootDeletionSum r 2
    let V := Polynomial.C (α n) * f + Polynomial.C β * G₁
    let Q := Polynomial.C (α n * α (n + 1)) * f +
      Polynomial.C (β * (α n + α (n + 1) + β)) * G₁ + Polynomial.C (2 * β ^ 2) * G₂
    coeffMinor ![P n, P (n + 1), P (n + 2)] K =
      β * (α (n + 1) - α n + β) * coeffMinor ![f, Polynomial.X * G₁, Polynomial.X * f] K +
        coeffMinor ![f, Polynomial.X * V, Polynomial.X ^ 2 * Q] K := by
  intro f G₁ G₂ V Q
  obtain ⟨h1, h2⟩ := uniform_step_one_and_two hrec r hf
  have h1' : P (n + 1) = Polynomial.X * V + Polynomial.C (1 : ℝ) * f := by
    rw [h1, map_one, one_mul, add_comm]
  have h2' : P (n + 2) =
      (Polynomial.C (α (n + 1) - α n + β) * (Polynomial.X * f) + Polynomial.X ^ 2 * Q +
        Polynomial.C (β + 2) * (Polynomial.X * V)) + Polynomial.C (1 : ℝ) * f := by
    rw [h2, map_one, one_mul]; ring
  rw [hf, h1', h2', coeffMinor_three_add_smul_fst_to_snd 1,
    coeffMinor_three_add_smul_fst_to_thd 1, coeffMinor_three_add_smul_snd_to_thd (β + 2),
    coeffMinor_three_add_thd, coeffMinor_three_C_mul_thd]
  have hfirst :
      coeffMinor ![f, Polynomial.X * V, Polynomial.X * f] K =
        β * coeffMinor ![f, Polynomial.X * G₁, Polynomial.X * f] K := by
    have hXV : Polynomial.X * V =
        Polynomial.C β * (Polynomial.X * G₁) + Polynomial.C (α n) * (Polynomial.X * f) := by
      simp only [V]; ring
    rw [hXV, coeffMinor_three_add_snd, coeffMinor_three_C_mul_snd, coeffMinor_three_C_mul_snd,
      coeffMinor_three_snd_eq_thd_eq_zero, mul_zero, add_zero]
  rw [hfirst]; ring

include hB_lt hP_eq hP0 hrec hβ hα hcond in
private lemma uniform_contiguous_three_pos {n k : ℕ} (hk : k ≤ n) :
    0 < (B.submatrix (fun a : Fin 3 ↦ n + a.1) (fun b : Fin 3 ↦ k + b.1)).det := by
  have hdet_eq :
      (B.submatrix (fun a : Fin 3 ↦ n + a.1) (fun b : Fin 3 ↦ k + b.1)).det =
        coeffMinor ![P n, P (n + 1), P (n + 2)] ![k, k + 1, k + 2] := by
    rw [coeffMinor_eq_det]
    congr 1; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.submatrix_apply, uniform_coeff_eq hB_lt hP_eq]
  rw [hdet_eq]
  obtain ⟨r, hr, hf⟩ := uniform_factorization hB_lt hP_eq hP0 hrec hβ hα n
  rw [uniform_coeffMinor_split hrec r hf ![k, k + 1, k + 2]]
  have hK : StrictMono (![k, k + 1, k + 2] : Fin 3 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hfirst_nonneg :
      0 ≤ β * (α (n + 1) - α n + β) *
        coeffMinor ![rootDeletionPoly r ∅,
          Polynomial.X * rootDeletionSum r 1,
          Polynomial.X * rootDeletionPoly r ∅] ![k, k + 1, k + 2] :=
    mul_nonneg (mul_nonneg hβ.le (hcond n)) (coeffMinor_first_summand_nonneg hr hK)
  have hsecond_pos :
      0 < coeffMinor ![rootDeletionPoly r ∅,
        Polynomial.X * (Polynomial.C (α n) * rootDeletionPoly r ∅ +
          Polynomial.C β * rootDeletionSum r 1),
        Polynomial.X ^ 2 * (Polynomial.C (α n * α (n + 1)) * rootDeletionPoly r ∅ +
          Polynomial.C (β * (α n + α (n + 1) + β)) * rootDeletionSum r 1 +
          Polynomial.C (2 * β ^ 2) * rootDeletionSum r 2)] ![k, k + 1, k + 2] := by
    refine coeffMinor_second_summand_pos hr (hα n) hβ.le (mul_pos (hα n) (hα (n + 1))) ?_ ?_ ?_ hk
    · have h1 := hα n; have h2 := hα (n + 1); positivity
    · positivity
    · have hc := hcond n; have hsq : 0 ≤ β ^ 2 := sq_nonneg β; nlinarith
  linarith

end UniformHelpers

section UniformTheorem

/-- Uniform sufficient criterion for total positivity of order `3`: any lower-triangular matrix `B`
whose row generating polynomials `P n` satisfy `P 0 = 1` and the differential recurrence
`P (n + 1) = (1 + (n * β + α n) * X) * P n + β * X * (1 - X) * (P n)'` with `β > 0`, `α n > 0`,
and `α (n + 1) - α n + β ≥ 0` is totally nonnegative of order `3` with every admissible minor of
order at most `3` strictly positive. -/
theorem isTotallyNonnegOfOrder_three_of_recurrence
    {B : Matrix ℕ ℕ ℝ} {P : ℕ → ℝ[X]} {α : ℕ → ℝ} {β : ℝ}
    (hB_lt : B.IsLowerTriangular)
    (hP_eq : ∀ n, P n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (B n k) * Polynomial.X ^ k)
    (hP0 : P 0 = 1)
    (hrec : ∀ n, P (n + 1) =
      (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
        Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative)
    (hβ : 0 < β) (hα : ∀ n, 0 < α n) (hcond : ∀ n, 0 ≤ α (n + 1) - α n + β) :
    B.IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < (B.submatrix rows cols).det := by
  have hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ 3 → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (B.submatrix (fun a : Fin s ↦ n₀ + a.1) (fun b : Fin s ↦ k₀ + b.1)).det := by
    intro s hs1 hs3 n₀ k₀ hk
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by lia
    rcases hs_cases with rfl | rfl | rfl
    · rw [Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, Fin.val_zero, add_zero]
      exact uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk
    · rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, add_zero]
      exact uniform_contiguous_two_pos hB_lt hP_eq hP0 hrec hβ hα hk
    · exact uniform_contiguous_three_pos hB_lt hP_eq hP0 hrec hβ hα hcond hk
  exact ⟨hB_lt.isTotallyNonnegOfOrder_nat_of_contiguous_pos hcontig,
    hB_lt.admissible_minor_pos_nat_of_contiguous_pos hcontig⟩

end UniformTheorem

/-- The uniform recurrence has degree exactly `n` when each top factor `α n` is nonzero. -/
theorem natDegree_of_recurrence {P : ℕ → ℝ[X]} {α : ℕ → ℝ} {β : ℝ}
    (hP0 : P 0 = 1)
    (hrec : ∀ n, P (n + 1) =
      (1 + C ((n : ℝ) * β + α n) * X) * P n +
        C β * X * (1 - X) * (P n).derivative)
    (hα : ∀ n, α n ≠ 0) (n : ℕ) : (P n).natDegree = n := by
  have hrec' : ∀ n, P (n + 1) =
      (C β * X + C (-β) * X ^ 2) * (P n).derivative +
        (C 1 + C ((n : ℝ) * β + α n) * X) * P n + 0 := by
    intro n
    rw [hrec n]
    simp only [map_one, map_neg]
    ring
  have h := Polynomial.natDegree_and_leadingCoeff_quadratic_derivative_recurrence_of_ne_zero
    P (fun _ ↦ 0) (fun _ ↦ β) (fun _ ↦ -β) (fun _ ↦ 1)
    (fun n ↦ (n : ℝ) * β + α n) hrec' (by rw [hP0]; exact one_ne_zero)
    (fun _ ↦ by simp only [natDegree_zero]; exact Nat.zero_le _) ?_ n
  · simpa only [hP0, natDegree_one, zero_add] using h.1
  · intro n
    rw [hP0, natDegree_one, zero_add]
    convert hα n using 1
    ring

/-- Coefficient-matrix formulation of Mao's uniform theorem, with the support bound derived
from the recurrence. The base polynomial is explicitly `1`, so no real-rootedness assumption
is missing. -/
theorem coeff_isTotallyNonnegOfOrder_three_of_recurrence
    {P : ℕ → ℝ[X]} {α : ℕ → ℝ} {β : ℝ}
    (hP0 : P 0 = 1)
    (hrec : ∀ n, P (n + 1) =
      (1 + C ((n : ℝ) * β + α n) * X) * P n +
        C β * X * (1 - X) * (P n).derivative)
    (hβ : 0 < β) (hα : ∀ n, 0 < α n) (hcond : ∀ n, 0 ≤ α (n + 1) - α n + β) :
    Matrix.IsTotallyNonnegOfOrder 3 (fun n k ↦ (P n).coeff k : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3 (fun n k ↦ (P n).coeff k : Matrix ℕ ℕ ℝ) := by
  have hd := natDegree_of_recurrence hP0 hrec (fun n ↦ (hα n).ne')
  refine isTotallyNonnegOfOrder_three_of_recurrence (P := P) ?_ ?_ hP0 hrec hβ hα hcond
  · intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hij)
  · intro n
    exact (P n).as_sum_range_C_mul_X_pow' (by rw [hd]; exact Nat.lt_succ_self n)

end RealRooted.Mao
