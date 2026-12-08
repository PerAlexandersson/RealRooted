/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The Schur complement identity for coefficient kernels

This algebraic identity supplies the Schur-transform induction for the radial
criterion in https://github.com/PerAlexandersson/RealRooted/issues/2708.
The two coefficient sequences retain their common scale.
-/

@[expose] public noncomputable section

namespace Polynomial

open scoped ComplexConjugate

/-- The coefficient kernel formed from the reversed and ascending sequences. -/
def schurKernelEntry (a b : ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ l ∈ Finset.range (min i j + 1),
    (conj (a (i - l)) * a (j - l) - b (i - l) * conj (b (j - l)))

/-- The leading coefficient kernel of order `k`. -/
def schurKernelMatrix (a b : ℕ → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => schurKernelEntry a b i.val j.val

/-- The displacement relation for a coefficient kernel. -/
theorem schurKernelEntry_succ_succ (a b : ℕ → ℂ) (i j : ℕ) :
    schurKernelEntry a b (i + 1) (j + 1) =
      conj (a (i + 1)) * a (j + 1) - b (i + 1) * conj (b (j + 1)) +
        schurKernelEntry a b i j := by
  unfold schurKernelEntry
  rw [min_add_add_right, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right]
  ring

/-- The Schur complement of the first coefficient is the kernel of the
transformed coefficient sequences. This identity does not divide by a pivot. -/
theorem schurKernelEntry_transform (a b : ℕ → ℂ) (i j : ℕ) :
    schurKernelEntry
        (fun k => conj (a 0) * a k - b 0 * conj (b k))
        (fun k => conj (a 0) * b (k + 1) - b 0 * conj (a (k + 1))) i j =
      (conj (a 0) * a 0 - b 0 * conj (b 0)) *
          schurKernelEntry a b (i + 1) (j + 1) -
        schurKernelEntry a b (i + 1) 0 * schurKernelEntry a b 0 (j + 1) := by
  induction i generalizing j with
  | zero =>
    rw [schurKernelEntry_succ_succ]
    simp only [schurKernelEntry, Nat.zero_min, Nat.min_zero, Finset.sum_range_one,
      Nat.sub_zero, Nat.zero_sub, zero_add, map_sub, map_mul, Complex.conj_conj]
    ring
  | succ i ih =>
    cases j with
    | zero =>
      rw [schurKernelEntry_succ_succ]
      simp only [schurKernelEntry, Nat.zero_min, Nat.min_zero, Finset.sum_range_one,
        Nat.sub_zero, Nat.zero_sub, zero_add, map_sub, map_mul, Complex.conj_conj]
      ring
    | succ j =>
      rw [schurKernelEntry_succ_succ, ih, schurKernelEntry_succ_succ a b (i + 1) (j + 1)]
      simp only [schurKernelEntry, Nat.zero_min, Nat.min_zero, Finset.sum_range_one,
        Nat.sub_zero, Nat.zero_sub, zero_add, map_sub, map_mul, Complex.conj_conj]
      ring

end Polynomial
