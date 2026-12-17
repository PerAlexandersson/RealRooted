/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Deletion
import Mathlib.Tactic.Linarith

/-!
# Rectangular Fekete lemma

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/TotalPositivity/LowerTriangularFekete.lean`.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
-/

public section

open scoped Matrix BigOperators

namespace Matrix

section FeketeRectangular

/-- A monotone finite tuple grows by at least the difference of indices. -/
lemma strictMono_fin_step_le {m k : ℕ} {f : Fin (k + 1) → Fin m} (hf : StrictMono f)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) :
    (f ⟨a, by lia⟩).1 + (b - a) ≤ (f ⟨b, by lia⟩).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by lia) (by lia)
    have hlt := hf (show (⟨a + d, by lia⟩ : Fin (k + 1)) < ⟨a + (d + 1), by lia⟩ by
      change a + d < a + (d + 1); lia)
    exact Nat.le_trans (Nat.succ_le_succ h1) hlt

/-- A noncontiguous increasing tuple admits an interior insertion. -/
lemma exists_insert_strictMono {m s : ℕ} {f : Fin (s + 2) → Fin m}
    (hf : StrictMono f) (hspan : s + 1 < (f (Fin.last (s + 1))).1 - (f 0).1) :
    ∃ (f' : Fin (s + 3) → Fin m) (q : Fin (s + 1)),
      StrictMono f' ∧ f' 0 = f 0 ∧ f' (Fin.last (s + 2)) = f (Fin.last (s + 1)) ∧
      f' ∘ q.castSucc.succ.succAbove = f := by
  have hgap : ∃ a : Fin (s + 1), (f a.castSucc).1 + 1 < (f a.succ).1 := by
    by_contra hall
    push Not at hall
    have hle : ∀ t : ℕ, (ht : t ≤ s + 1) → (f ⟨t, by lia⟩).1 ≤ (f 0).1 + t := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hall ⟨t, by lia⟩
        have hprev := ih (by lia)
        change (f ⟨t + 1, by lia⟩).1 ≤ (f ⟨t, by lia⟩).1 + 1 at hstep
        lia
    have hlast := hle (s + 1) le_rfl
    change (f (Fin.last (s + 1))).1 ≤ (f 0).1 + (s + 1) at hlast
    lia
  obtain ⟨q, hq⟩ := hgap
  let f' : Fin (s + 3) → Fin m := fun i ↦
    if hlt : i.1 < q.1 + 1 then f ⟨i.1, by lia⟩
    else if heq : i.1 = q.1 + 1 then ⟨(f q.castSucc).1 + 1, by lia⟩
    else f ⟨i.1 - 1, by lia⟩
  have hmono : StrictMono f' := fun i j hij ↦ by
    have hval : i.1 < j.1 := hij
    simp only [f']
    split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
    · exact hf (show (⟨i.1, _⟩ : Fin (s + 2)) < ⟨j.1, _⟩ from hval)
    · have : (f ⟨i.1, by lia⟩).1 ≤ (f q.castSucc).1 :=
        hf.monotone (Nat.le_of_lt_succ hi1)
      change (f ⟨i.1, by lia⟩).1 < (f q.castSucc).1 + 1; lia
    · exact hf (show (⟨i.1, _⟩ : Fin (s + 2)) < ⟨j.1 - 1, _⟩ by change i.1 < j.1 - 1; lia)
    · lia
    · lia
    · have := hf.monotone (show q.succ ≤ (⟨j.1 - 1, by lia⟩ : Fin (s + 2)) by
        change q.1 + 1 ≤ j.1 - 1; lia)
      change (f q.castSucc).1 + 1 < (f ⟨j.1 - 1, by lia⟩).1; lia
    · lia
    · lia
    · exact hf (show (⟨i.1 - 1, _⟩ : Fin (s + 2)) < ⟨j.1 - 1, _⟩ by
        change i.1 - 1 < j.1 - 1; lia)
  refine ⟨f', q, hmono, by simp [f'], ?_, ?_⟩
  · simp only [f', Fin.val_last]
    rw [dite_eq_right (by lia), dite_eq_right (by lia)]; rfl
  · ext i
    simp only [Function.comp_apply, f']
    by_cases hlt : i.castSucc < q.castSucc.succ
    · have hval : i.1 < q.1 + 1 := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [hval]
    · have hge : q.castSucc.succ ≤ i.castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hval : q.1 + 1 ≤ i.1 := hge
      rw [dite_eq_right (by simp; lia), dite_eq_right (by simp; lia)]; simp

/-- An increasing tuple with minimal span consists of consecutive indices. -/
lemma strictMono_contiguous_of_span_le {m s : ℕ} {f : Fin (s + 2) → Fin m}
    (hf : StrictMono f) (hnot : ¬ s + 1 < (f (Fin.last (s + 1))).1 - (f 0).1) :
    ∀ a : Fin (s + 2), (f a).1 = (f 0).1 + a.1 := fun a ↦ by
  have h1 := strictMono_fin_step_le hf (Nat.zero_le a.1) (by lia)
  have h2 := strictMono_fin_step_le hf (show a.1 ≤ s + 1 by lia) le_rfl
  change (f 0).1 + (a.1 - 0) ≤ (f a).1 at h1
  change (f a).1 + (s + 1 - a.1) ≤ (f (Fin.last (s + 1))).1 at h2
  lia

/-- A one-row minor is one of the hypothesized contiguous minors. -/
private lemma det_submatrix_one_pos {n : ℕ} {M : Matrix (Fin n) (Fin 1) ℝ}
    (hcontig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + 1 ≤ n),
      0 < (M.submatrix (fun a : Fin 1 ↦ ⟨i₀ + a.1, by lia⟩) id).det) :
    ∀ ⦃rows : Fin 1 → Fin n⦄, 0 < (M.submatrix rows id).det := by
  intro rows
  have hi : (rows 0).1 + 1 ≤ n := (rows 0).2
  have hmat : M.submatrix rows id =
      M.submatrix (fun a : Fin 1 ↦ ⟨(rows 0).1 + a.1, by lia⟩) id := by
    ext a b
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp
  rw [hmat]
  exact hcontig hi

/-- Fekete's lemma for rectangular `n × k` real matrices: if every `(k - 1) × (k - 1)` minor on
the first `k - 1` columns is strictly positive and every contiguous `k × k` minor is strictly
positive, then every `k × k` minor is strictly positive. -/
theorem det_submatrix_pos_of_fekete {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hprev : ∀ ⦃rows : Fin (k - 1) → Fin n⦄, StrictMono rows →
      0 < (M.submatrix rows (fun j : Fin (k - 1) ↦ ⟨j.1, by lia⟩)).det)
    (hcontig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
      0 < (M.submatrix (fun a : Fin k ↦ ⟨i₀ + a.1, by lia⟩) id).det) :
    ∀ ⦃rows : Fin k → Fin n⦄, StrictMono rows → 0 < (M.submatrix rows id).det := by
  match k with
  | 0 =>
    intro rows _
    rw [Matrix.det_isEmpty]
    exact zero_lt_one
  | 1 =>
    intro rows _
    exact det_submatrix_one_pos hcontig (rows := rows)
  | s + 2 =>
    have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin n⦄, StrictMono rows →
        (rows (Fin.last (s + 1))).1 - (rows 0).1 = d → 0 < (M.submatrix rows id).det := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro rows hrows hspan
        by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).1 - (rows 0).1
        · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono hrows hgt
          have hid := det_submatrix_delete_three_term Mᵀ id rows' (Fin.last (s + 1)) q
          have hT (r : Fin (s + 2) → Fin n) :
              (Mᵀ.submatrix id r).det = (M.submatrix r id).det := by
            rw [← Matrix.det_transpose]; rfl
          have hTprev (r : Fin (s + 1) → Fin n) :
              (Mᵀ.submatrix (id ∘ (Fin.last (s + 1)).succAbove) r).det =
                (M.submatrix r (fun j : Fin (s + 1) ↦ ⟨j.1, by lia⟩)).det := by
            rw [← Matrix.det_transpose]
            congr 1; ext i j; simp [Fin.succAbove_last]; rfl
          rw [hT, hT, hT, hTprev, hTprev, hTprev, hcomp] at hid
          have h1 : 0 < (M.submatrix (rows' ∘ Fin.succ ∘ Fin.castSucc)
              (fun j : Fin (s + 1) ↦ ⟨j.1, by lia⟩)).det :=
            hprev (hrows'.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc))
          have h2 : 0 < (M.submatrix (rows' ∘ Fin.castSucc ∘ q.succ.succAbove)
              (fun j : Fin (s + 1) ↦ ⟨j.1, by lia⟩)).det :=
            hprev (hrows'.comp (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove))
          have h3 : 0 < (M.submatrix (rows' ∘ Fin.succ ∘ q.castSucc.succAbove)
              (fun j : Fin (s + 1) ↦ ⟨j.1, by lia⟩)).det :=
            hprev (hrows'.comp (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove))
          have h4 : 0 < (M.submatrix (rows' ∘ Fin.succ) id).det := by
            have hlt_span : ((rows' ∘ Fin.succ) (Fin.last (s + 1))).1 -
                ((rows' ∘ Fin.succ) 0).1 < d := by
              have hgt0 : (rows 0).1 < (rows' (0 : Fin (s + 2)).succ).1 := by
                rw [← h0']; exact hrows' (Fin.succ_pos 0)
              have hle_last : (rows' (0 : Fin (s + 2)).succ).1 ≤
                  (rows (Fin.last (s + 1))).1 := by
                rw [← hlast']; exact hrows'.monotone (Fin.le_last _)
              change (rows' (Fin.last (s + 2))).1 - (rows' (0 : Fin (s + 2)).succ).1 < d
              rw [hlast']; lia
            exact ih _ hlt_span (hrows'.comp Fin.strictMono_succ) rfl
          have h5 : 0 < (M.submatrix (rows' ∘ Fin.castSucc) id).det := by
            have hlt_span : ((rows' ∘ Fin.castSucc) (Fin.last (s + 1))).1 -
                ((rows' ∘ Fin.castSucc) 0).1 < d := by
              have hlt_last :
                  (rows' (Fin.last (s + 1)).castSucc).1 < (rows (Fin.last (s + 1))).1 := by
                rw [← hlast']
                exact hrows' (show (Fin.last (s + 1)).castSucc < Fin.last (s + 2) by
                  change s + 1 < s + 2; lia)
              change (rows' (Fin.last (s + 1)).castSucc).1 - (rows' 0).1 < d
              rw [h0']; lia
            exact ih _ hlt_span (hrows'.comp Fin.strictMono_castSucc) rfl
          exact pos_of_mul_pos_left
            (hid ▸ add_pos (mul_pos h4 h2) (mul_pos h5 h3)) h1.le
        · have hrows_eq := strictMono_contiguous_of_span_le hrows hgt
          have hi : (rows 0).1 + (s + 2) ≤ n := by
            have := hrows_eq (Fin.last (s + 1))
            have hlt := (rows (Fin.last (s + 1))).2
            simp only [Fin.val_last] at this
            lia
          have hmat : M.submatrix rows id =
              M.submatrix (fun a : Fin (s + 2) ↦ ⟨(rows 0).1 + a.1, by lia⟩) id := by
            ext a b
            simp only [submatrix_apply, id_eq]
            congr 1; ext; exact hrows_eq a
          rw [hmat]
          exact hcontig hi
    intro rows hrows
    exact haux _ hrows rfl

end FeketeRectangular


end Matrix
