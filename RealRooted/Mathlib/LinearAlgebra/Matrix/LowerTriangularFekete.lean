/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.LowerTriangularMinor
public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.OfOrder
import RealRooted.Mathlib.LinearAlgebra.Matrix.Fekete
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Deletion
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Lower-triangular Fekete criterion

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/TotalPositivity/LowerTriangularFekete.lean`.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
-/

public section

open scoped Matrix BigOperators

namespace Matrix

section LowerTriangularFekete

private lemma strictMono_val_ge {N s : ℕ} {f : Fin s → Fin N} (hf : StrictMono f) (a : Fin s) :
    a.1 ≤ (f a).1 := by
  cases s with
  | zero => exact a.elim0
  | succ t =>
    have hstep := strictMono_fin_step_le hf (Nat.zero_le a.1) (by lia)
    change (f 0).1 + (a.1 - 0) ≤ (f a).1 at hstep
    lia

private lemma admissible_minor_pos_contiguous_cols {N r s : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hprev : ∀ ⦃t : ℕ⦄, t < s → ∀ ⦃rows cols : Fin t → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det)
    (hcontig : ∀ ⦃t : ℕ⦄, 1 ≤ t → t ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + t ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin t ↦ ⟨n₀ + a.1, by lia⟩)
        (fun b : Fin t ↦ ⟨k₀ + b.1, by lia⟩)).det)
    {rows : Fin s → Fin N} (hrows : StrictMono rows) {k₀ : ℕ} (hkN : k₀ + s ≤ N)
    (hk0 : k₀ ≤ (rows ⟨0, by lia⟩).1) :
    0 < (M.submatrix rows (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩)).det := by
  let A : Matrix (Fin (N - k₀)) (Fin s) ℝ :=
    M.submatrix (fun i : Fin (N - k₀) ↦ ⟨k₀ + i.1, by lia⟩)
      (fun j : Fin s ↦ ⟨k₀ + j.1, by lia⟩)
  have hA_prev : ∀ ⦃r' : Fin (s - 1) → Fin (N - k₀)⦄, StrictMono r' →
      0 < (A.submatrix r' (fun j : Fin (s - 1) ↦ ⟨j.1, by lia⟩)).det := by
    intro r' hr'
    let rowsM : Fin (s - 1) → Fin N := fun a ↦ ⟨k₀ + (r' a).1, by lia⟩
    let colsM : Fin (s - 1) → Fin N := fun b ↦ ⟨k₀ + b.1, by lia⟩
    have hsub : A.submatrix r' (fun j : Fin (s - 1) ↦ ⟨j.1, by lia⟩) =
        M.submatrix rowsM colsM := by
      ext a b; rfl
    rw [hsub]
    refine hprev (by lia) ?_ ?_ ?_
    · intro a b hab; exact Nat.add_lt_add_left (hr' hab) k₀
    · intro a b hab; exact Nat.add_lt_add_left hab k₀
    · intro a
      have hge := strictMono_val_ge hr' a
      change k₀ + a.1 ≤ k₀ + (r' a).1
      lia
  have hA_contig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ N - k₀),
      0 < (A.submatrix (fun a : Fin s ↦ ⟨i₀ + a.1, by lia⟩) id).det := by
    intro i₀ hi
    have hsub : A.submatrix (fun a : Fin s ↦ ⟨i₀ + a.1, by lia⟩) id =
        M.submatrix (fun a : Fin s ↦ ⟨(k₀ + i₀) + a.1, by lia⟩)
          (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩) := by
      ext a b; simp only [A, submatrix_apply, id_eq]; congr 1; ext; dsimp; lia
    rw [hsub]
    exact hcontig hs1 hsr (by lia) (by lia)
  let rowsA : Fin s → Fin (N - k₀) := fun a ↦ ⟨(rows a).1 - k₀, by lia⟩
  have hrowsA : StrictMono rowsA := by
    intro a b hab
    have hlt : (rows a).1 < (rows b).1 := hrows hab
    have h0a : (rows ⟨0, by lia⟩).1 ≤ (rows a).1 := hrows.monotone (Nat.zero_le a.1)
    change (rows a).1 - k₀ < (rows b).1 - k₀
    lia
  have hmat : M.submatrix rows (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩) =
      A.submatrix rowsA id := by
    ext a b
    have h0a : (rows ⟨0, by lia⟩).1 ≤ (rows a).1 := hrows.monotone (Nat.zero_le a.1)
    simp only [A, rowsA, submatrix_apply, id_eq]
    congr 1; ext; dsimp; lia
  rw [hmat]
  exact det_submatrix_pos_of_fekete hA_prev hA_contig hrowsA

/-- Inserting an interior column preserves admissibility when there is no zero cut. -/
private lemma inserted_columns_le_rows {N t : ℕ} {rows cols : Fin (t + 2) → Fin N}
    {cols' : Fin (t + 3) → Fin N} {q : Fin (t + 1)}
    (hadm : IsAdmissibleMinor rows cols)
    (hcut : ∀ l : Fin (t + 1), cols l.succ ≤ rows l.castSucc)
    (hcols' : StrictMono cols')
    (hcomp : cols' ∘ q.castSucc.succ.succAbove = cols) :
    ∀ a : Fin (t + 2), cols' a.succ ≤ rows a := by
  intro a
  have hcmp : a.1 < q.1 ∨ a.1 = q.1 ∨ q.1 < a.1 := by lia
  rcases hcmp with hlt | heq | hgt'
  · have hidx : a.succ = (q.castSucc.succ).succAbove ⟨a.1 + 1, by lia⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨a.1 + 1, by lia⟩ :
        Fin (t + 2)).castSucc < q.castSucc.succ by change a.1 + 1 < q.1 + 1; lia)]
      ext; simp
    have hval : cols' a.succ = cols ⟨a.1 + 1, by lia⟩ := by
      rw [hidx, ← Function.comp_apply (f := cols'), hcomp]
    rw [hval]
    exact hcut ⟨a.1, by lia⟩
  · have hlt' : cols' a.succ < cols' q.succ.succ := by
      apply hcols'
      change a.1 + 1 < q.1 + 2; lia
    have hidx : q.succ.succ = (q.castSucc.succ).succAbove q.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (show q.castSucc.succ ≤ q.succ.castSucc by
        change q.1 + 1 ≤ q.1 + 1; lia)]
    have hval : cols' q.succ.succ = cols q.succ := by
      rw [hidx, ← Function.comp_apply (f := cols'), hcomp]
    rw [hval] at hlt'
    have ha_eq : a = q.castSucc := by ext; exact heq
    rw [ha_eq] at hlt' ⊢
    exact le_trans (le_of_lt hlt') (hcut q)
  · have hidx : a.succ = (q.castSucc.succ).succAbove a := by
      rw [Fin.succAbove_of_le_castSucc _ _ (show q.castSucc.succ ≤ a.castSucc by
        change q.1 + 1 ≤ a.1; lia)]
    have hval : cols' a.succ = cols a := by
      rw [hidx, ← Function.comp_apply (f := cols'), hcomp]
    rw [hval]
    exact hadm a

/-- A structural zero cut factors the minor into two positive minors of smaller order. -/
private lemma admissible_minor_pos_of_cut {N t : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hprev : ∀ ⦃u : ℕ⦄, u < t + 2 → ∀ ⦃rows cols : Fin u → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
        0 < (M.submatrix rows cols).det)
    {rows cols : Fin (t + 2) → Fin N} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hadm : IsAdmissibleMinor rows cols)
    (hcut : ∃ l : Fin (t + 1), rows l.castSucc < cols l.succ) :
    0 < (M.submatrix rows cols).det := by
  obtain ⟨l, hl⟩ := hcut
  let e : Fin ((l.1 + 1) + ((t - l.1) + 1)) ≃ Fin (t + 2) := finCongr (by lia)
  have hreidx : (M.submatrix rows cols).det =
      (M.submatrix (rows ∘ e) (cols ∘ e)).det := by
    rw [← Matrix.det_submatrix_equiv_self e (M.submatrix rows cols)]; rfl
  rw [hreidx]
  have hrows_e : StrictMono (rows ∘ e) := hrows.comp (fun a b hab ↦ hab)
  have hcols_e : StrictMono (cols ∘ e) := hcols.comp (fun a b hab ↦ hab)
  have hlt_e : (rows ∘ e) ⟨l.1, by lia⟩ < (cols ∘ e) ⟨l.1 + 1, by lia⟩ := hl
  rw [hM.det_submatrix_eq_mul_of_lt_succ hrows_e hcols_e hlt_e]
  refine mul_pos ?_ ?_
  · exact hprev (by lia) (hrows_e.comp (Fin.strictMono_castAdd _))
      (hcols_e.comp (Fin.strictMono_castAdd _)) (fun a ↦ hadm _)
  · exact hprev (by lia) (hrows_e.comp (Fin.strictMono_natAdd _))
      (hcols_e.comp (Fin.strictMono_natAdd _)) (fun a ↦ hadm _)

/-- The second small minor in the deletion identity remains admissible. -/
private lemma inserted_small_minor_pos {N t : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hprev : ∀ ⦃u : ℕ⦄, u < t + 2 → ∀ ⦃rows cols : Fin u → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
        0 < (M.submatrix rows cols).det)
    {rows cols : Fin (t + 2) → Fin N} {cols' : Fin (t + 3) → Fin N} {q : Fin (t + 1)}
    (hrows : StrictMono rows) (hcols' : StrictMono cols')
    (hadm : IsAdmissibleMinor rows cols)
    (hcomp : cols' ∘ q.castSucc.succ.succAbove = cols) :
    0 < (M.submatrix (rows ∘ (0 : Fin (t + 2)).succAbove)
      (cols' ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
  refine hprev (by lia)
    (hrows.comp (0 : Fin (t + 2)).strictMono_succAbove)
    (hcols'.comp (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove))
    (fun a ↦ ?_)
  have hsucc_eq : (q.castSucc.succAbove a).succ =
      q.castSucc.succ.succAbove a.succ := by
    by_cases hlt_a : a.castSucc < q.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt_a,
        Fin.succAbove_of_castSucc_lt _ _ (show a.succ.castSucc < q.castSucc.succ by
          change a.1 + 1 < q.1 + 1; exact Nat.succ_lt_succ hlt_a)]
      rfl
    · have hge_a : q.castSucc ≤ a.castSucc := not_lt.mp hlt_a
      rw [Fin.succAbove_of_le_castSucc _ _ hge_a,
        Fin.succAbove_of_le_castSucc _ _ (show q.castSucc.succ ≤ a.succ.castSucc by
          change q.1 + 1 ≤ a.1 + 1; exact Nat.succ_le_succ hge_a)]
  change cols' (q.castSucc.succAbove a).succ ≤ rows a.succ
  rw [hsucc_eq, ← Function.comp_apply (f := cols'), hcomp]
  exact hadm a.succ

/-- Induction on the column span, assuming positivity of smaller-order minors. -/
private lemma admissible_minor_pos_of_previous {N r t : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.1, by lia⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩)).det)
    (hsr : t + 2 ≤ r)
    (hprev : ∀ ⦃u : ℕ⦄, u < t + 2 → ∀ ⦃rows cols : Fin u → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
        0 < (M.submatrix rows cols).det) :
    ∀ (d : ℕ) ⦃rows cols : Fin (t + 2) → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      (cols (Fin.last (t + 1))).1 - (cols 0).1 = d →
        0 < (M.submatrix rows cols).det := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ihd =>
    intro rows cols hrows hcols hadm hspan
    by_cases hcut : ∃ l : Fin (t + 1), rows l.castSucc < cols l.succ
    · exact admissible_minor_pos_of_cut hM hprev hrows hcols hadm hcut
    · push Not at hcut
      by_cases hgt : t + 1 < (cols (Fin.last (t + 1))).1 - (cols 0).1
      · obtain ⟨cols', q, hcols', h0', hlast', hcomp⟩ :=
          exists_insert_strictMono hcols hgt
        have hcols'_succ_le := inserted_columns_le_rows hadm hcut hcols' hcomp
        have hcols'_cast_le : ∀ a : Fin (t + 2), cols' a.castSucc ≤ rows a := fun a ↦
          le_trans (hcols'.monotone (Fin.castSucc_le_succ a)) (hcols'_succ_le a)
        have hid := det_submatrix_delete_three_term M rows cols' 0 q
        rw [hcomp] at hid
        have hcore : 0 < (M.submatrix (rows ∘ (0 : Fin (t + 2)).succAbove)
            (cols' ∘ Fin.succ ∘ Fin.castSucc)).det := by
          refine hprev (by lia)
            (hrows.comp (0 : Fin (t + 2)).strictMono_succAbove)
            (hcols'.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc)) (fun a ↦ ?_)
          exact le_trans (hcols'_succ_le a.castSucc)
            (hrows.monotone (by change a.1 ≤ a.1 + 1; lia))
        have hsmall1 : 0 < (M.submatrix (rows ∘ (0 : Fin (t + 2)).succAbove)
            (cols' ∘ Fin.castSucc ∘ q.succ.succAbove)).det := by
          refine hprev (by lia)
            (hrows.comp (0 : Fin (t + 2)).strictMono_succAbove)
            (hcols'.comp (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove))
            (fun a ↦ ?_)
          have hle_idx : (q.succ.succAbove a).castSucc ≤ a.castSucc.succ := by
            change (q.succ.succAbove a).1 ≤ a.1 + 1
            by_cases hlt_a : a.castSucc < q.succ
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt_a]; simp
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt_a)]; simp
          exact le_trans (hcols'.monotone hle_idx)
            (le_trans (hcols'_succ_le a.castSucc)
              (hrows.monotone (by change a.1 ≤ a.1 + 1; lia)))
        have hsmall2 := inserted_small_minor_pos hprev hrows hcols' hadm hcomp
        have hbig1 : 0 < (M.submatrix rows (cols' ∘ Fin.succ)).det := by
          have hlt_span : ((cols' ∘ Fin.succ) (Fin.last (t + 1))).1 -
              ((cols' ∘ Fin.succ) 0).1 < d := by
            have hgt0 : (cols 0).1 < (cols' (0 : Fin (t + 2)).succ).1 := by
              rw [← h0']; exact hcols' (Fin.succ_pos 0)
            have hle_last : (cols' (0 : Fin (t + 2)).succ).1 ≤
                (cols (Fin.last (t + 1))).1 := by
              rw [← hlast']; exact hcols'.monotone (Fin.le_last _)
            change (cols' (Fin.last (t + 2))).1 - (cols' (0 : Fin (t + 2)).succ).1 < d
            rw [hlast']; lia
          exact ihd _ hlt_span hrows (hcols'.comp Fin.strictMono_succ) hcols'_succ_le rfl
        have hbig2 : 0 < (M.submatrix rows (cols' ∘ Fin.castSucc)).det := by
          have hlt_span : ((cols' ∘ Fin.castSucc) (Fin.last (t + 1))).1 -
              ((cols' ∘ Fin.castSucc) 0).1 < d := by
            have hlt_last :
                (cols' (Fin.last (t + 1)).castSucc).1 < (cols (Fin.last (t + 1))).1 := by
              rw [← hlast']
              exact hcols' (show (Fin.last (t + 1)).castSucc < Fin.last (t + 2) by
                change t + 1 < t + 2; lia)
            change (cols' (Fin.last (t + 1)).castSucc).1 - (cols' 0).1 < d
            rw [h0']; lia
          exact ihd _ hlt_span hrows (hcols'.comp Fin.strictMono_castSucc) hcols'_cast_le rfl
        exact pos_of_mul_pos_left
          (hid ▸ add_pos (mul_pos hbig1 hsmall1) (mul_pos hbig2 hsmall2)) hcore.le
      · have hcols_eq := strictMono_contiguous_of_span_le hcols hgt
        have hkN : (cols 0).1 + (t + 2) ≤ N := by
          have := hcols_eq (Fin.last (t + 1))
          have hlt := (cols (Fin.last (t + 1))).2
          simp only [Fin.val_last] at this
          lia
        have hmat : M.submatrix rows cols =
            M.submatrix rows (fun b : Fin (t + 2) ↦ ⟨(cols 0).1 + b.1, by lia⟩) := by
          ext a b
          simp only [submatrix_apply]
          congr 1; ext; exact hcols_eq b
        rw [hmat]
        exact admissible_minor_pos_contiguous_cols (by lia) hsr hprev hcontig hrows
          hkN (hadm 0)

/-- Lower-triangular Fekete criterion for strict positivity of admissible minors of a finite
`N × N` real matrix: if `M` is lower triangular and every contiguous `s × s` minor with
`1 ≤ s ≤ r` and starting column `k₀ ≤ n₀` is strictly positive, then every admissible minor of
order `s ≤ r` is strictly positive. -/
theorem IsLowerTriangular.admissible_minor_pos_of_contiguous_pos {N r : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.1, by lia⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩)).det) :
    ∀ ⦃s : ℕ⦄, s ≤ r → ∀ ⦃rows cols : Fin s → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsr
    match s with
    | 0 =>
      intro rows cols _ _ _
      rw [Matrix.det_isEmpty]
      exact zero_lt_one
    | 1 =>
      intro rows cols _ _ hadm
      have hn : (rows 0).1 + 1 ≤ N := (rows 0).2
      have hk : (cols 0).1 ≤ (rows 0).1 := hadm 0
      have hmat : M.submatrix rows cols =
          M.submatrix (fun a : Fin 1 ↦ ⟨(rows 0).1 + a.1, by lia⟩)
            (fun b : Fin 1 ↦ ⟨(cols 0).1 + b.1, by lia⟩) := by
        ext a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        simp
      rw [hmat]
      exact hcontig le_rfl hsr hn hk
    | t + 2 =>
      have hprev : ∀ ⦃u : ℕ⦄, u < t + 2 → ∀ ⦃rows cols : Fin u → Fin N⦄,
          StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
          0 < (M.submatrix rows cols).det :=
        fun u hu ↦ ih u hu (le_trans (le_of_lt hu) hsr)
      intro rows cols hrows hcols hadm
      exact admissible_minor_pos_of_previous hM hcontig hsr hprev _ hrows hcols hadm rfl

/-- Lower-triangular Fekete criterion for total nonnegativity of order `r` on a finite `N × N`
real matrix: positivity of all contiguous `s × s` minors with `1 ≤ s ≤ r` and `k₀ ≤ n₀` implies
`M.IsTotallyNonnegOfOrder r`. -/
theorem IsLowerTriangular.isTotallyNonnegOfOrder_of_contiguous_pos {N r : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.1, by lia⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩)).det) :
    M.IsTotallyNonnegOfOrder r := by
  intro s hsr rows cols hrows hcols
  by_cases hadm : IsAdmissibleMinor rows cols
  · exact (hM.admissible_minor_pos_of_contiguous_pos hcontig hsr hrows hcols hadm).le
  · rw [hM.det_submatrix_eq_zero_of_not_admissible hrows hcols hadm]

/-- Lower-triangular Fekete criterion for strict positivity of admissible minors of an infinite
matrix `M : Matrix ℕ ℕ ℝ`. -/
theorem IsLowerTriangular.admissible_minor_pos_nat_of_contiguous_pos {r : ℕ}
    {M : Matrix ℕ ℕ ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (M.submatrix (fun a : Fin s ↦ n₀ + a.1) (fun b : Fin s ↦ k₀ + b.1)).det) :
    ∀ ⦃s : ℕ⦄, s ≤ r → ∀ ⦃rows cols : Fin s → ℕ⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det := by
  intro s hsr rows cols hrows hcols hadm
  match s with
  | 0 =>
    rw [Matrix.det_isEmpty]
    exact zero_lt_one
  | t + 1 =>
    let N : ℕ := rows (Fin.last t) + 1
    let MN : Matrix (Fin N) (Fin N) ℝ := M.submatrix Fin.val Fin.val
    have hMN : MN.IsLowerTriangular := fun i j hij ↦ hM hij
    have hMN_contig : ∀ ⦃u : ℕ⦄, 1 ≤ u → u ≤ r →
        ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + u ≤ N) (hk : k₀ ≤ n₀),
        0 < (MN.submatrix (fun a : Fin u ↦ ⟨n₀ + a.1, by lia⟩)
          (fun b : Fin u ↦ ⟨k₀ + b.1, by lia⟩)).det := by
      intro u hu1 hur n₀ k₀ hn hk
      exact hcontig hu1 hur hk
    let rows' : Fin (t + 1) → Fin N := fun a ↦
      ⟨rows a, Nat.lt_succ_of_le (hrows.monotone (Fin.le_last a))⟩
    let cols' : Fin (t + 1) → Fin N := fun a ↦
      ⟨cols a, Nat.lt_succ_of_le (le_trans (hadm a) (hrows.monotone (Fin.le_last a)))⟩
    have hsub : M.submatrix rows cols = MN.submatrix rows' cols' := rfl
    rw [hsub]
    exact hMN.admissible_minor_pos_of_contiguous_pos hMN_contig hsr
      (fun a b hab ↦ hrows hab) (fun a b hab ↦ hcols hab) (fun a ↦ hadm a)

/-- Lower-triangular Fekete criterion for total nonnegativity of order `r` on an infinite matrix
`M : Matrix ℕ ℕ ℝ`. -/
theorem IsLowerTriangular.isTotallyNonnegOfOrder_nat_of_contiguous_pos {r : ℕ}
    {M : Matrix ℕ ℕ ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (M.submatrix (fun a : Fin s ↦ n₀ + a.1) (fun b : Fin s ↦ k₀ + b.1)).det) :
    M.IsTotallyNonnegOfOrder r := by
  intro s hsr rows cols hrows hcols
  by_cases hadm : IsAdmissibleMinor rows cols
  · exact (hM.admissible_minor_pos_nat_of_contiguous_pos hcontig hsr hrows hcols hadm).le
  · rw [hM.det_submatrix_eq_zero_of_not_admissible hrows hcols hadm]

/-- Positivity of every admissible contiguous minor implies total nonnegativity. -/
theorem IsLowerTriangular.isTotallyNonneg_of_contiguous_pos {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.1, by lia⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.1, by lia⟩)).det) : M.IsTotallyNonneg := by
  intro k rows cols hr hc
  exact hM.isTotallyNonnegOfOrder_of_contiguous_pos (r := k)
    (fun _ hs _ _ _ hn hk ↦ hcontig hs hn hk) le_rfl hr hc

/-- Infinite lower-triangular Fekete criterion in the existing total-nonnegativity API. -/
theorem IsLowerTriangular.isTotallyNonneg_nat_of_contiguous_pos
    {M : Matrix ℕ ℕ ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (M.submatrix (fun a : Fin s ↦ n₀ + a.1) (fun b : Fin s ↦ k₀ + b.1)).det) :
    M.IsTotallyNonneg := by
  intro k rows cols hr hc
  exact hM.isTotallyNonnegOfOrder_nat_of_contiguous_pos (r := k)
    (fun _ hs _ _ _ hk ↦ hcontig hs hk) le_rfl hr hc

end LowerTriangularFekete


end Matrix
