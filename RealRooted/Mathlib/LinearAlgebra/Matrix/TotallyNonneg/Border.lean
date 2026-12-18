/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Cryer
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-!
# Zero borders of totally nonnegative matrices

This file proves that adjoining a nonnegative scalar as an isolated first
coordinate preserves total nonnegativity.  The theorem is phrased in terms of
the first row, first column, and trailing block so clients need not commit to a
particular block-matrix encoding.
-/

public section

namespace Matrix

/-- A strictly monotone map into `Fin (N + 1)` avoiding `0` factors through `Fin.succ`. -/
private theorem exists_strictMono_eq_succ_comp {m N : ℕ} {f : Fin m → Fin (N + 1)}
    (hf : StrictMono f) (h0 : ∀ i, f i ≠ 0) :
    ∃ g : Fin m → Fin N, StrictMono g ∧ f = Fin.succ ∘ g :=
  ⟨fun i => (f i).pred (h0 i), fun _ _ hij => Fin.pred_lt_pred_iff.mpr (hf hij),
    funext fun _ => (Fin.succ_pred _ _).symm⟩

/-- A nonnegative isolated first coordinate and a totally nonnegative trailing
block give a totally nonnegative matrix. -/
theorem IsTotallyNonneg.of_zero_border
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (hrow : ∀ j : Fin N, A 0 j.succ = 0)
    (hcol : ∀ i : Fin N, A i.succ 0 = 0)
    (hpivot : 0 ≤ A 0 0)
    (htrail : (A.submatrix Fin.succ Fin.succ).IsTotallyNonneg) :
    A.IsTotallyNonneg := by
  intro n rows cols hrows hcols
  obtain _ | n := n
  · simp
  have hne {f : Fin (n + 1) → Fin (N + 1)} (hf : StrictMono f) (h0 : f 0 ≠ 0) (i) : f i ≠ 0 :=
    fun h => h0 (Fin.le_zero_iff.mp (h ▸ hf.monotone (Fin.zero_le i)))
  have htail {f : Fin (n + 1) → Fin (N + 1)} (hf : StrictMono f) (h0 : f 0 = 0) :
      ∃ g : Fin n → Fin N, StrictMono g ∧ f = Fin.cases 0 fun i => (g i).succ := by
    obtain ⟨g, hg, he⟩ := exists_strictMono_eq_succ_comp (hf.comp (Fin.strictMono_succ))
      fun i h => by simpa [h0, ← h] using hf i.succ_pos
    exact ⟨g, hg, funext fun i => Fin.cases h0 (congrFun he) i⟩
  by_cases hr0 : rows 0 = 0 <;> by_cases hc0 : cols 0 = 0
  · obtain ⟨rows', hrows', rfl⟩ := htail hrows hr0
    obtain ⟨cols', hcols', rfl⟩ := htail hcols hc0
    exact nonneg_of_isTotallyNonneg_trailing_zero_zero A rows' cols' hrow hpivot htrail
      hrows' hcols'
  · exact (det_eq_zero_of_row_eq_zero 0 fun j => by
      simpa [hr0] using hrow ((cols j).pred (hne hcols hc0 j))).ge
  · exact (det_eq_zero_of_column_eq_zero 0 fun i => by
      simpa [hc0] using hcol ((rows i).pred (hne hrows hr0 i))).ge
  · obtain ⟨rows', hrows', rfl⟩ := exists_strictMono_eq_succ_comp hrows (hne hrows hr0)
    obtain ⟨cols', hcols', rfl⟩ := exists_strictMono_eq_succ_comp hcols (hne hcols hc0)
    exact htrail hrows' hcols'

/-- A totally nonnegative leading block and a nonnegative isolated last
coordinate give a totally nonnegative matrix. -/
theorem IsTotallyNonneg.of_zero_last_border
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (hrow : ∀ j : Fin N, A (Fin.last N) j.castSucc = 0)
    (hcol : ∀ i : Fin N, A i.castSucc (Fin.last N) = 0)
    (hpivot : 0 ≤ A (Fin.last N) (Fin.last N))
    (hlead : (A.submatrix Fin.castSucc Fin.castSucc).IsTotallyNonneg) :
    A.IsTotallyNonneg := by
  let B := Matrix.reindex Fin.revPerm Fin.revPerm A
  have hB : B.IsTotallyNonneg := by
    apply IsTotallyNonneg.of_zero_border B
    · intro j
      simpa [B, Matrix.reindex_apply, Fin.rev_zero, Fin.rev_succ] using
        hrow j.rev
    · intro i
      simpa [B, Matrix.reindex_apply, Fin.rev_zero, Fin.rev_succ] using
        hcol i.rev
    · simpa [B, Matrix.reindex_apply, Fin.rev_zero] using hpivot
    · have htrail : B.submatrix Fin.succ Fin.succ =
          Matrix.reindex Fin.revPerm Fin.revPerm
            (A.submatrix Fin.castSucc Fin.castSucc) := by
        ext i j
        simp [B, Matrix.reindex_apply, Fin.rev_succ]
      rw [htrail]
      exact hlead.finRev
  have hrev := hB.finRev
  have hBB : Matrix.reindex Fin.revPerm Fin.revPerm B = A := by
    ext i j
    simp [B, Matrix.reindex_apply]
  rwa [hBB] at hrev

end Matrix
