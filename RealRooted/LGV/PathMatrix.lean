/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import LGV.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Matrix.Basic

/-!
# Weighted exact-length paths and matrix powers

This file identifies the weighted sum of exact-length quiver paths with the
corresponding entry of a power of the weighted edge-sum matrix.  It is purely a
finite quiver calculation, independent of networks, rank functions, and any
positivity assumptions.
-/

@[expose] public section

open scoped BigOperators
open Quiver

universe u v w

namespace Quiver.Path

noncomputable section

variable {V : Type u} [Quiver.{v} V] {R : Type w}

/-- The matrix whose `(a, b)` entry is the sum of the weights of all arrows
from `a` to `b`. -/
def edgeSumMatrix [Semiring R] [∀ a b : V, Fintype (a ⟶ b)]
    (w : ∀ {a b : V}, (a ⟶ b) → R) : Matrix V V R :=
  Matrix.of fun a b ↦ ∑ e : a ⟶ b, w e

/-- The sum of the weights of paths of length `n` is the corresponding entry
of the `n`th power of the weighted edge-sum matrix. -/
theorem sum_weight_exactLength_eq_edgeSumMatrix_pow
    [Semiring R] [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    (w : ∀ {a b : V}, (a ⟶ b) → R) (a b : V) (n : ℕ) :
    ∑ p : ExactLength a b n, p.1.weight w = (edgeSumMatrix w ^ n) a b := by
  classical
  induction n generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with hab
    · subst hab
      rw [Fintype.sum_eq_single (⟨Path.nil, rfl⟩ : ExactLength a a 0) fun p hp ↦
        absurd (Subtype.ext (p.1.eq_nil_of_length_zero p.2)) hp]
      simp
    · exact Finset.sum_eq_zero fun p _ ↦ absurd (p.1.eq_of_length_zero p.2) hab
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, ← (exactLengthSuccEquiv a b n).symm.sum_comp,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← ih, edgeSumMatrix, Matrix.of_apply, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [exactLengthSuccEquiv, weight_cons]

end

end Quiver.Path
