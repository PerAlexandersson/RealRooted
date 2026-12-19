/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Plucker
import RealRooted.Mathlib.Order.Fin.Tuple
import RealRooted.Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Strict consecutive-column minors

This leaf derives strict positivity of every ordered minor of a rectangular
matrix from strict positivity on consecutive column intervals. It is the
strict algebraic component of the finite Cryer route; the non-strict limiting
argument remains separate.
-/

public section

namespace Matrix

private theorem det_delete_interior_pos_of_ordered_plucker
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {q : ℕ}
    (M : Matrix (Fin (q + 2)) (Fin (q + 3)) R) (b : Fin (q + 1))
    (hpivot : 0 < (M.submatrix Fin.castSucc
      (fun j : Fin (q + 1) => j.castSucc.succ)).det)
    (hdeleteLast : 0 < (M.submatrix id Fin.castSucc).det)
    (hdeleteZero : 0 < (M.submatrix id Fin.succ).det)
    (hAB : 0 < (M.submatrix Fin.castSucc
      (fun j : Fin (q + 1) => (b.castSucc.succAbove j).succ)).det)
    (hBC : 0 < (M.submatrix Fin.castSucc
      (fun j : Fin (q + 1) => (b.succ.succAbove j).castSucc)).det) :
    0 < (M.submatrix id b.castSucc.succ.succAbove).det := by
  have h := det_ordered_delete_column_plucker M b
  dsimp at h
  simp only [Fin.succAbove_last] at h
  have hsum : 0 <
      (M.submatrix id Fin.castSucc).det *
          (M.submatrix Fin.castSucc
            (fun j : Fin (q + 1) => (b.castSucc.succAbove j).succ)).det +
        (M.submatrix id Fin.succ).det *
          (M.submatrix Fin.castSucc
            (fun j : Fin (q + 1) => (b.succ.succAbove j).castSucc)).det :=
    add_pos (mul_pos hdeleteLast hAB) (mul_pos hdeleteZero hBC)
  have hprod : 0 < (M.submatrix id b.castSucc.succ.succAbove).det *
      (M.submatrix Fin.castSucc
        (fun j : Fin (q + 1) => j.castSucc.succ)).det := by
    rwa [h]
  rcases (mul_pos_iff.mp hprod) with hpos | hneg
  · exact hpos.1
  · exact (not_lt_of_ge hpivot.le hneg.2).elim

private theorem strict_gap_of_smaller_minors
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n N q : Nat} (A : Matrix (Fin n) (Fin N) R)
    (rows : Fin (q + 2) → Fin n) (cols : Fin (q + 2) → Fin N)
    (hrows : StrictMono rows)
    (u : Fin (q + 3) → Fin N) (r : Fin (q + 1))
    (hu : StrictMono u)
    (hdel : u ∘ r.castSucc.succ.succAbove = cols)
    (hsmall : ∀ (rows' : Fin (q + 1) → Fin n) (cols' : Fin (q + 1) → Fin N),
      StrictMono rows' → StrictMono cols' → 0 < (A.submatrix rows' cols').det)
    (hspan : ∀ (cols' : Fin (q + 2) → Fin N), StrictMono cols' →
      (cols' (Fin.last (q + 1))).val - (cols' 0).val <
        (cols (Fin.last (q + 1))).val - (cols 0).val →
      0 < (A.submatrix rows cols').det) :
    0 < (A.submatrix rows cols).det := by
  let M := A.submatrix rows u
  have hrowsSmall : StrictMono (rows ∘ Fin.castSucc) :=
    hrows.comp Fin.strictMono_castSucc
  have hsm (f : Fin (q + 1) → Fin (q + 3)) (hf : StrictMono f) :
      0 < (M.submatrix Fin.castSucc f).det := hsmall _ _ hrowsSmall (hu.comp hf)
  have hu0 : u 0 = cols 0 := by
    simpa only [Function.comp_apply, Fin.succ_castSucc, Fin.succAbove_zero_of_interior] using
      congrFun hdel 0
  have hulast : u (Fin.last (q + 2)) = cols (Fin.last (q + 1)) := by
    simpa only [Function.comp_apply, Fin.succ_castSucc, Fin.succAbove_last_of_interior] using
      congrFun hdel (Fin.last (q + 1))
  have hgap := det_delete_interior_pos_of_ordered_plucker M r
    (hsm _ (Fin.strictMono_succ.comp Fin.strictMono_castSucc))
    (hspan _ (hu.comp Fin.strictMono_castSucc)
      (by rw [← hu0, ← hulast]; exact hu.span_castSucc_last_lt))
    (hspan _ (hu.comp Fin.strictMono_succ) (by
      rw [← hu0, ← hulast]
      simpa only [Function.comp_apply, Fin.succ_last] using hu.span_succ_zero_lt))
    (hsm _ (Fin.strictMono_succ.comp (Fin.strictMono_succAbove _)))
    (hsm _ (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove _)))
  change (A.submatrix rows (u ∘ r.castSucc.succ.succAbove)).det > 0 at hgap
  rwa [hdel] at hgap

/-- Strict positivity of all arbitrary ordered minors follows from strict positivity on
consecutive column intervals. -/
theorem pos_minor_of_pos_consecutive_column_minors
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n N : Nat} (A : Matrix (Fin n) (Fin N) R)
    (hconsecutive : ∀ {k c : Nat} (hkc : c + k ≤ N)
      (rows : Fin k → Fin n), StrictMono rows →
      0 < (A.submatrix rows (fun j => Fin.castLE hkc (Fin.natAdd c j))).det) :
    ∀ {k : Nat} (rows : Fin k → Fin n) (cols : Fin k → Fin N),
      StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih rows cols hrows hcols
  cases k with
  | zero => simp
  | succ k =>
    have key (cols : Fin (k + 1) → Fin N)
        (hcon : ∀ j, (cols j).val = (cols 0).val + j.val) :
        0 < (A.submatrix rows cols).det := by
      have hkc : (cols 0).val + (k + 1) ≤ N := by
        have := hcon (Fin.last k)
        have := (cols (Fin.last k)).isLt
        rw [Fin.val_last] at *
        lia
      have hcols_eq : cols = fun j => Fin.castLE hkc (Fin.natAdd (cols 0).val j) :=
        funext fun j => Fin.ext (hcon j)
      rw [hcols_eq]
      exact hconsecutive hkc rows hrows
    cases k with
    | zero => exact key cols fun j => by fin_cases j; simp
    | succ q =>
      refine Nat.strongRecOn ((cols (Fin.last (q + 1))).val - (cols 0).val)
        (motive := fun span =>
          ∀ cols : Fin (q + 2) → Fin N, StrictMono cols →
            (cols (Fin.last (q + 1))).val - (cols 0).val = span →
              0 < (A.submatrix rows cols).det) ?_ cols hcols rfl
      intro span ihspan cols hcols hspan
      rcases hcols.consecutive_or_exists_missing_between with hcon | hgap
      · exact key cols hcon
      · obtain ⟨b, hleft, hright, hb⟩ := hgap
        obtain ⟨u, r, hu, _, hdel⟩ := hcols.exists_ordered_interior_insert hb hleft hright
        exact strict_gap_of_smaller_minors A rows cols hrows u r hu hdel
          (ih (q + 1) (by lia))
          fun cols' hcols' hspan' => ihspan _ (by simpa [hspan] using hspan') cols' hcols' rfl

end Matrix
