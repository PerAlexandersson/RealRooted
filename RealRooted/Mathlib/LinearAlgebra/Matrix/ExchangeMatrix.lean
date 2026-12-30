/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Exchange matrices

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/SignRegularity/Basic.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section ExchangeMatrix

/-- exchangeMatrix; adapted from `PaperLib.Analysis.SignRegularity.Basic`. -/
def exchangeMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

@[simp, grind =] theorem exchangeMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    exchangeMatrix n R i j = if j = Fin.rev i then 1 else 0 := rfl

theorem exchangeMatrix_mul {m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    exchangeMatrix m R * A = A.submatrix Fin.rev id := by
  ext i j
  simp only [Matrix.mul_apply, exchangeMatrix_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro l _ hl
    simp [hl]
  · intro hi; exact absurd (Finset.mem_univ (Fin.rev i)) hi

private lemma neg_one_pow_choose_two (n : ℕ) : (-1 : ℤˣ) ^ n.choose 2 = (-1 : ℤˣ) ^ (n / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    have : (k + 2).choose 2 = k.choose 2 + (2 * k + 1) := by
      rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_succ_succ' k 1, Nat.choose_one_right,
        Nat.choose_one_right]
      lia
    rw [this, show (k + 2) / 2 = k / 2 + 1 by lia, pow_add, pow_add, ih, pow_succ, pow_succ,
      pow_mul, neg_one_sq]
    simp

@[simp] theorem det_exchangeMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (exchangeMatrix n R).det = (-1 : R) ^ (n / 2) := by
  have hex : exchangeMatrix n R = (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.revPerm id := by
    ext i j
    simp [Matrix.one_apply, Fin.revPerm_apply, eq_comm]
  rw [hex, det_permute, det_one, mul_one, Fin.sign_revPerm, neg_one_pow_choose_two]
  push_cast
  rfl

end ExchangeMatrix

end Matrix
