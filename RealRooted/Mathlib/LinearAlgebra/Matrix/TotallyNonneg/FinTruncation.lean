/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg

/-!
# Total nonnegativity from finite truncations

This file transfers total nonnegativity from a compatible family of finite
principal truncations to a matrix indexed by the natural numbers.
-/

public section

namespace Matrix

/-- Total nonnegativity of a matrix indexed by `ℕ` can be checked on a
compatible family of finite principal truncations. -/
protected theorem IsTotallyNonneg.of_fin_truncations
    {R : Type*} [CommRing R] [PartialOrder R] (M : Matrix ℕ ℕ R)
    (Mfin : (N : ℕ) → Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (hentry : ∀ (N : ℕ) (i j : Fin (N + 1)), Mfin N i j = M i.val j.val)
    (hfin : ∀ N, (Mfin N).IsTotallyNonneg) : M.IsTotallyNonneg := by
  intro n rows cols hrows hcols
  obtain ⟨B, hB⟩ : ∃ B, ∀ i : Fin n, rows i < B + 1 ∧ cols i < B + 1 :=
    ⟨∑ k, (rows k + cols k), fun i => by
      have := Finset.single_le_sum (f := fun k => rows k + cols k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact ⟨by lia, by lia⟩⟩
  have := hfin B (rows := fun i => ⟨rows i, (hB i).1⟩) (cols := fun i => ⟨cols i, (hB i).2⟩)
    (fun i j h => hrows h) (fun i j h => hcols h)
  convert this using 3
  ext i j
  simp [hentry]

end Matrix
