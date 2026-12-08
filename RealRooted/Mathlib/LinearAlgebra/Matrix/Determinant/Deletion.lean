/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RealRooted.Mathlib.LinearAlgebra.Matrix.DesnanotJacobi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Three-term determinant deletion identity

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/TotalPositivity/LowerTriangularFekete.lean`.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-- The existing Desnanot--Jacobi identity in deletion notation. -/
private lemma det_interiorCore_mul_det {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    (A.submatrix (fun i : Fin m ↦ i.castSucc.succ)
        (fun i : Fin m ↦ i.castSucc.succ)).det * A.det =
      (A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det *
        (A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove).det -
      (A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det *
        (A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove).det := by
  simpa only [Fin.succAbove_last, Fin.succAbove_zero, mul_comm] using A.det_mul_det_interior

section PluckerDeletion

private lemma det_appendSingleLastCol {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.1 + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma submatrix_appendSingle_dropFirstCol {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j
  simp only [submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : (Fin.last (s + 1)).succ = Fin.last (s + 2) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · have hcast : j'.castSucc.succ = j'.succ.castSucc := (Fin.succ_castSucc j').symm
    change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private lemma det_three_term_rows {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (s + 3) := q.castSucc.succ
  let M : Matrix (Fin (s + 3)) (Fin (s + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := det_interiorCore_mul_det M
  have hcore : M.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ)
      (fun i : Fin (s + 1) ↦ i.castSucc.succ) = B.submatrix (fun i : Fin (s + 1) ↦
        i.castSucc.succ) Fin.succ := by
    ext i j; simp only [M, Matrix.of_apply, submatrix_apply]
    have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.succ_castSucc j).symm
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [hcast, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.1 + 1 + (s + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol B p
  have hTL : M.submatrix (Fin.last (s + 2)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (s + 3)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.1 + (s + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (s + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.1 + 1 + (s + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (s + 3)).succAbove by
        ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.1 + (s + 1))
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.1 + 1 + (s + 2)) = σ := by
    dsimp [σ]
    rw [show q.1 + 1 + (s + 2) = q.1 + (s + 1) + 2 by lia, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.1 + 1 + (s + 1)) = -σ := by
    dsimp [σ]
    rw [show q.1 + 1 + (s + 1) = q.1 + (s + 1) + 1 by lia, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  have hmul := congrArg (σ * ·) hDJ
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix p.succAbove id).det
      = (σ * σ) * _ := by rw [hσ_sq, one_mul]
    _ = σ * ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
          (σ * (B.submatrix p.succAbove id).det)) := by ring
    _ = σ * ((B.submatrix Fin.castSucc id).det *
          (σ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) -
        (-σ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) *
          (B.submatrix Fin.succ id).det) := hmul
    _ = (σ * σ) * ((B.submatrix Fin.castSucc id).det *
            ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
          (B.submatrix Fin.succ id).det *
            ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by ring
    _ = _ := by rw [hσ_sq, one_mul]

private lemma det_submatrix_delete_three_term_zero {ι κ R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix ι κ R) (rows : Fin (s + 2) → ι) (cols : Fin (s + 3) → κ) (q : Fin (s + 1)) :
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
          (cols ∘ Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix rows (cols ∘ Fin.succ)).det *
          (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
            (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
        (M.submatrix rows (cols ∘ Fin.castSucc)).det *
          (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
            (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
  let B : Matrix (Fin (s + 3)) (Fin (s + 2)) R := (M.submatrix rows cols)ᵀ
  have hid := det_three_term_rows B q
  have h1 : (B.submatrix q.castSucc.succ.succAbove id).det =
      (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h2 : (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det =
      (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
        (cols ∘ Fin.succ ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h3 : (B.submatrix Fin.castSucc id).det = (M.submatrix rows (cols ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h4 : ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det =
      (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
        (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h5 : (B.submatrix Fin.succ id).det = (M.submatrix rows (cols ∘ Fin.succ)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h6 : ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det =
      (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
        (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [h1, h2, h3, h4, h5, h6] at hid
  rw [mul_comm]
  exact hid.trans (add_comm _ _)

private noncomputable def moveToZeroPerm {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases k k.succAbove) <| by
    rw [← Finite.injective_iff_bijective]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      exact (Fin.succAbove_ne k j' hij.symm).elim
    · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · exact (Fin.succAbove_ne k i' hij).elim
      · exact congrArg Fin.succ (k.succAbove_right_injective hij)

private lemma moveToZeroPerm_comp_zero_succAbove {n : ℕ} (k : Fin (n + 1)) :
    (moveToZeroPerm k : Fin (n + 1) → Fin (n + 1)) ∘ (0 : Fin (n + 1)).succAbove =
      k.succAbove := by
  ext i
  simp [moveToZeroPerm]

/-- Three-term positive-sign column-deletion Plücker identity over an arbitrary commutative ring
`R`: for an `(s + 2) × (s + 3)` submatrix, deleting an arbitrary row `k` and interior column
`q + 1` together with the two extreme columns `0` and `s + 2` satisfies the three-term
determinantal relation. -/
theorem det_submatrix_delete_three_term {ι κ R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix ι κ R) (rows : Fin (s + 2) → ι) (cols : Fin (s + 3) → κ)
    (k : Fin (s + 2)) (q : Fin (s + 1)) :
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix rows (cols ∘ Fin.succ)).det *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
        (M.submatrix rows (cols ∘ Fin.castSucc)).det *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
  let σ : Equiv.Perm (Fin (s + 2)) := moveToZeroPerm k
  have hcomp : (rows ∘ σ) ∘ (0 : Fin (s + 2)).succAbove = rows ∘ k.succAbove := by
    rw [Function.comp_assoc, moveToZeroPerm_comp_zero_succAbove]
  have hperm (c : Fin (s + 2) → κ) :
      (M.submatrix (rows ∘ σ) c).det =
        (Equiv.Perm.sign σ : R) * (M.submatrix rows c).det := by
    have hsub : M.submatrix (rows ∘ σ) c = (M.submatrix rows c).submatrix σ id := rfl
    rw [hsub, Matrix.det_permute]
  have hid := det_submatrix_delete_three_term_zero M (rows ∘ σ) cols q
  rw [hcomp, hperm, hperm, hperm] at hid
  set ε : R := (Equiv.Perm.sign σ : R)
  have hε_sq : ε * ε = 1 := by
    dsimp [ε]
    rw [← Int.cast_mul, ← Units.val_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hmul := congrArg (ε * ·) hid
  calc
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det
      = (ε * ε) * _ := by rw [hε_sq, one_mul]
    _ = ε * ((ε * (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det) *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det) := by ring
    _ = ε * ((ε * (M.submatrix rows (cols ∘ Fin.succ)).det) *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
          (ε * (M.submatrix rows (cols ∘ Fin.castSucc)).det) *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det) :=
          hmul
    _ = (ε * ε) * ((M.submatrix rows (cols ∘ Fin.succ)).det *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
          (M.submatrix rows (cols ∘ Fin.castSucc)).det *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det) := by
          ring
    _ = _ := by rw [hε_sq, one_mul]

end PluckerDeletion


end Matrix
