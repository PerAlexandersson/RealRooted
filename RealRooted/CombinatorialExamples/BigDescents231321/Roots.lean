/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

import RealRooted.Bezoutian.RootEvaluation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import RealRooted.CombinatorialExamples.BigDescents132.Enumeration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Roots for big-descents polynomials

Simple negative roots and strict consecutive interlacing for avoidance of 231 and 321.

We first derive the recurrence from the literal permutation enumerator. The depressed-cubic
parameterization and a Bernstein positivity witness give simple roots below -5/27 and strict
consecutive interlacing for indices at least three. `Properties` handles the constant seeds and
transfers these conclusions to the recurrence-defined family.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents231321

open RealRooted.BigDescents132.Lee

open Complex Filter Topology Set _root_.Polynomial

/-! ### 1. Direct `Equiv.Perm (Fin n)` Proof of `[ERZ26]` Theorem 3.10 -/

/-- Shorthand `enumerator n := bigDescentPoly n {pat231, pat321}`. -/
noncomputable abbrev enumerator (n : ℕ) : Polynomial ℝ := bigDescentPoly n {pat231, pat321}

/-- Shorthand `reverseComplementEnumerator n := bigDescentPoly n {pat312, pat321}`. -/
noncomputable abbrev reverseComplementEnumerator (n : ℕ) : Polynomial ℝ := bigDescentPoly n {pat312,
  pat321}

/-- Exact pattern characterization: `π` avoids `{312, 321}` iff no entry has two smaller entries to
its right. -/
theorem avoids_312_321_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsSet {pat312, pat321} π ↔
      ∀ i j k : Fin n, i < j → j < k → ¬(π j < π i ∧ π k < π i) := by
  have hpat312 : ∀ a b : Fin 3, pat312 a < pat312 b ↔
      (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) := by decide
  have hpat321 : ∀ a b : Fin 3, pat321 a < pat321 b ↔
      (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
  constructor
  · intro hav i j k hij hjk ⟨hji, hki⟩
    have hne : π j ≠ π k := fun h => (ne_of_lt hjk) (π.injective h)
    let f : Fin 3 → Fin n := ![i, j, k]
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
    rcases lt_or_gt_of_ne hne with hjk_v | hkj_v
    · apply hav pat312 (by simp)
      refine ⟨f, hf, fun a b => ?_⟩
      rw [hpat312]
      fin_cases a <;> fin_cases b <;> simp [f, hji, hki, hjk_v, lt_asymm hji, lt_asymm hki, lt_asymm
        hjk_v]
    · apply hav pat321 (by simp)
      refine ⟨f, hf, fun a b => ?_⟩
      rw [hpat321]
      fin_cases a <;> fin_cases b <;> simp [f, hji, hki, hkj_v, lt_asymm hji, lt_asymm hki, lt_asymm
        hkj_v]
  · intro h p hp ⟨f, hf, hord⟩
    have h01 : f 0 < f 1 := hf (by decide : (0 : Fin 3) < 1)
    have h12 : f 1 < f 2 := hf (by decide : (1 : Fin 3) < 2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h (f 0) (f 1) (f 2) h01 h12
        ⟨(hord 1 0).mp (by decide), (hord 2 0).mp (by decide)⟩
    · exact h (f 0) (f 1) (f 2) h01 h12
        ⟨(hord 1 0).mp (by decide), (hord 2 0).mp (by decide)⟩

/-- Append `Fin.last n` at the end of `σ : Equiv.Perm (Fin n)`. -/
def glueLast312 (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then ⟨(σ ⟨i.val, h⟩).val, by have := (σ ⟨i.val, h⟩).isLt; lia⟩ else
    Fin.last n
  invFun v := if h : v.val < n then
    ⟨(σ.symm ⟨v.val, h⟩).val, by
      have := (σ.symm ⟨v.val, h⟩).isLt
      lia⟩ else Fin.last n
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
      have hs := (σ ⟨i.val, h⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ ⟨i.val, h⟩).val, hs⟩ : Fin n) = σ ⟨i.val, h⟩ := by ext; rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_irrefl]; lia
  right_inv v := by
    ext; dsimp only
    by_cases h : v.val < n
    · simp only [h, ↓reduceDIte]
      have hs := (σ.symm ⟨v.val, h⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ.symm ⟨v.val, h⟩).val, hs⟩ : Fin n) = σ.symm ⟨v.val, h⟩ := by ext; rfl
      rw [this, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_irrefl]; lia

/-- Construct `σ · (v+1, …, n-1, n, v)` in `Equiv.Perm (Fin (n + 1))` for `v < n`. -/
def glueBlock312 (n : ℕ) (v : Fin n) (σ : Equiv.Perm (Fin v.val)) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if h1 : i.val < v.val then
      ⟨(σ ⟨i.val, h1⟩).val, by have := (σ ⟨i.val, h1⟩).isLt; lia⟩
    else if h2 : i.val < n then
      ⟨i.val + 1, by lia⟩
    else
      ⟨v.val, by lia⟩
  invFun y :=
    if h1 : y.val < v.val then
      ⟨(σ.symm ⟨y.val, h1⟩).val, by have := (σ.symm ⟨y.val, h1⟩).isLt; lia⟩
    else if h2 : y.val = v.val then
      Fin.last n
    else
      ⟨y.val - 1, by lia⟩
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < v.val
    · simp only [h1, ↓reduceDIte]
      have hs := (σ ⟨i.val, h1⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ ⟨i.val, h1⟩).val, hs⟩ : Fin v.val) = σ ⟨i.val, h1⟩ := by ext; rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val < n
      · simp only [h2, ↓reduceDIte]
        have hn1 : ¬i.val + 1 < v.val := by lia
        have hn2 : ¬i.val + 1 = v.val := by lia
        simp only [hn1, hn2, ↓reduceDIte]; lia
      · simp only [h2, ↓reduceDIte, lt_irrefl, Fin.val_last]; lia
  right_inv y := by
    ext; dsimp only
    by_cases h1 : y.val < v.val
    · simp only [h1, ↓reduceDIte]
      have hs := (σ.symm ⟨y.val, h1⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ.symm ⟨y.val, h1⟩).val, hs⟩ : Fin v.val) = σ.symm ⟨y.val, h1⟩ := by ext; rfl
      rw [this, Equiv.apply_symm_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : y.val = v.val
      · simp only [h2, ↓reduceDIte, Fin.val_last, lt_irrefl]
        have hn1 : ¬n < v.val := by lia
        simp only [hn1, ↓reduceDIte]
      · simp only [h2, ↓reduceDIte]
        have hn1 : ¬y.val - 1 < v.val := by lia
        have hn2 : y.val - 1 < n := by lia
        simp only [hn1, hn2, ↓reduceDIte]; lia

theorem glueLast312_avoids {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    AvoidsSet {pat312, pat321} (glueLast312 n σ) ↔ AvoidsSet {pat312, pat321} σ := by
  rw [avoids_312_321_iff, avoids_312_321_iff]
  constructor
  · intro h i j k hij hjk ⟨hji, hki⟩
    have hi : i.val < n := i.isLt; have hj : j.val < n := j.isLt; have hk : k.val < n := k.isLt
    apply h ⟨i.val, by lia⟩ ⟨j.val, by lia⟩ ⟨k.val, by lia⟩ hij hjk
    simp only [glueLast312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def]
    exact ⟨hji, hki⟩
  · intro h i j k hij hjk ⟨hji, hki⟩
    have hi : i.val < n := by lia
    have hj : j.val < n := by lia
    by_cases hk : k.val < n
    · simp only [glueLast312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def] at hji hki
      exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk ⟨hji, hki⟩
    · simp only [glueLast312, Equiv.coe_fn_mk, hi, hk, ↓reduceDIte, Fin.lt_def, Fin.val_last] at hki
      have := (σ ⟨i.val, hi⟩).isLt; lia

theorem glueLast312_bdes : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), bdes (glueLast312 n σ) = bdes σ
  | 0, σ => by
      simp only [bdes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; exact Fin.elim0 k
  | m + 1, σ => by
      unfold bdes
      refine Finset.card_bij (fun k hk => ⟨k.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hge; push Not at hge
        have hkm : k.val = m := by lia
        have h1 : k.castSucc.val < m + 1 := by simp [hkm]
        have h2 : ¬k.succ.val < m + 1 := by simp [hkm]
        simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.val_last] at hk
        have := (σ ⟨k.castSucc.val, h1⟩).isLt; lia⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hklt : k.val < m := by
          by_contra hge; push Not at hge
          have hkm : k.val = m := by lia
          have h1 : k.castSucc.val < m + 1 := by simp [hkm]
          have h2 : ¬k.succ.val < m + 1 := by simp [hkm]
          simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.val_last] at hk
          have := (σ ⟨k.castSucc.val, h1⟩).isLt; lia
        have h1 : k.castSucc.val < m + 1 := by simp; lia
        have h2 : k.succ.val < m + 1 := by simp; lia
        simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte] at hk
        exact hk
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : j.castSucc.castSucc.val < m + 1 := by simp
        have h2 : j.castSucc.succ.val < m + 1 := by simp
        simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        exact hj

theorem glueBlock312_avoids {n : ℕ} {v : Fin n} {σ : Equiv.Perm (Fin v.val)} :
    AvoidsSet {pat312, pat321} (glueBlock312 n v σ) ↔ AvoidsSet {pat312, pat321} σ := by
  rw [avoids_312_321_iff, avoids_312_321_iff]
  constructor
  · intro h i j k hij hjk ⟨hji, hki⟩
    have hi : i.val < v.val := i.isLt; have hj : j.val < v.val := j.isLt; have hk : k.val < v.val :=
      k.isLt
    apply h ⟨i.val, by lia⟩ ⟨j.val, by lia⟩ ⟨k.val, by lia⟩ hij hjk
    simp only [glueBlock312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def]
    exact ⟨hji, hki⟩
  · intro h i j k hij hjk ⟨hji, hki⟩
    by_cases hi : i.val < v.val
    · have hσi := (σ ⟨i.val, hi⟩).isLt
      have hj : j.val < v.val := by
        by_contra hge
        by_cases hjn : j.val < n
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hjn, ↓reduceDIte, Fin.lt_def] at hji;
          lia
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hjn, ↓reduceDIte, Fin.lt_def] at hji;
          lia
      have hk : k.val < v.val := by
        by_contra hge
        by_cases hkn : k.val < n
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hkn, ↓reduceDIte, Fin.lt_def] at hki;
          lia
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hkn, ↓reduceDIte, Fin.lt_def] at hki;
          lia
      simp only [glueBlock312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def] at hji hki
      exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk ⟨hji, hki⟩
    · have hin : i.val < n := by lia
      have hjn : j.val < n := by lia
      have hjv : ¬j.val < v.val := by lia
      simp only [glueBlock312, Equiv.coe_fn_mk, hi, hin, hjv, hjn, ↓reduceDIte, Fin.lt_def] at hji
      lia

theorem glueBlock312_bdes {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin v.val)) :
    bdes (glueBlock312 n v σ) = bdes σ + if v.val + 1 < n then 1 else 0 := by
  have hcard : ∀ k : Fin n, ((glueBlock312 n v σ k.succ).val + 1 < (glueBlock312 n v σ
    k.castSucc).val) ↔
      (∃ hk : k.val + 1 < v.val, (σ ⟨k.val + 1, hk⟩).val + 1 < (σ ⟨k.val, by lia⟩).val) ∨
      (k.val + 1 = n ∧ v.val + 1 < n) := by
    intro k
    by_cases h1 : k.val + 1 < v.val
    · have hc : k.castSucc.val < v.val := by simp; lia
      have hs : k.succ.val < v.val := by simp; lia
      simp only [glueBlock312, Equiv.coe_fn_mk, hc, hs, ↓reduceDIte, h1, exists_true_left,
        show ¬(k.val + 1 = n) by lia, false_and, or_false]
      rfl
    · by_cases h2 : k.val < v.val
      · have hc : k.castSucc.val < v.val := by simp; lia
        have hs1 : ¬k.succ.val < v.val := by simp; lia
        have hs2 : k.succ.val < n := by simp; lia
        simp only [glueBlock312, Equiv.coe_fn_mk, hc, hs1, hs2, ↓reduceDIte, h1,
          show ¬(k.val + 1 = n) by lia, false_and, or_false]
        have := (σ ⟨k.castSucc.val, hc⟩).isLt
        constructor
        · intro hlt; simp [Fin.val_castSucc, Fin.val_succ] at hlt; lia
        · rintro ⟨hk, _⟩; exact hk.elim
      · by_cases h3 : k.val + 1 < n
        · have hc1 : ¬k.castSucc.val < v.val := by simp; lia
          have hc2 : k.castSucc.val < n := by simp
          have hs1 : ¬k.succ.val < v.val := by simp; lia
          have hs2 : k.succ.val < n := by simp; lia
          simp only [glueBlock312, Equiv.coe_fn_mk, hc1, hc2, hs1, hs2, ↓reduceDIte, h1,
            show ¬(k.val + 1 = n) by lia, false_and, or_false]
          constructor
          · intro hlt; simp [Fin.val_castSucc, Fin.val_succ] at hlt; lia
          · rintro ⟨hk, _⟩; exact hk.elim
        · have hk_eq : k.val + 1 = n := by lia
          have hc1 : ¬k.castSucc.val < v.val := by simp; lia
          have hc2 : k.castSucc.val < n := by simp
          have hs1 : ¬k.succ.val < v.val := by simp; lia
          have hs2 : ¬k.succ.val < n := by simp; lia
          simp only [glueBlock312, Equiv.coe_fn_mk, hc1, hc2, hs1, hs2, ↓reduceDIte, hk_eq,
            true_and]
          constructor
          · intro hlt; right; simp [Fin.val_castSucc] at hlt; lia
          · rintro (⟨hk, _⟩ | hlt)
            · have := v.isLt; lia
            · simp [Fin.val_castSucc]; lia
  change (Finset.univ.filter fun k : Fin n =>
      (glueBlock312 n v σ k.succ).val + 1 < (glueBlock312 n v σ k.castSucc).val).card =
    bdes σ + if v.val + 1 < n then 1 else 0
  have hsplit : (Finset.univ.filter fun k : Fin n =>
        (glueBlock312 n v σ k.succ).val + 1 < (glueBlock312 n v σ k.castSucc).val) =
      (Finset.univ.filter fun k : Fin n => ∃ hk : k.val + 1 < v.val,
        (σ ⟨k.val + 1, hk⟩).val + 1 < (σ ⟨k.val, by lia⟩).val) ∪
      (Finset.univ.filter fun k : Fin n => k.val + 1 = n ∧ v.val + 1 < n) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hcard]
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    · rcases v with ⟨vv, hvv⟩
      cases vv with
      | zero =>
        simp only [bdes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hk, _⟩; lia
      | succ m =>
        unfold bdes
        refine Finset.card_bij (fun k hk => ⟨k.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨hlt, _⟩; lia⟩) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rcases hk with ⟨_, hlt⟩; exact hlt
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val, by lia⟩, ?_, by ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by lia, hj⟩
    · split_ifs with hlt
      · have hsing : (Finset.univ.filter fun k : Fin n => k.val + 1 = n ∧ v.val + 1 < n) =
            {⟨n - 1, by lia⟩} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          constructor <;> intro h <;> simp_all <;> lia
        rw [hsing, Finset.card_singleton]
      · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨_, h⟩; exact hlt h
  · rw [Finset.disjoint_filter]
    intro k _ ⟨hk, _⟩ ⟨heq, _⟩; lia

private theorem decomp_312_321_count {N : ℕ} (π : Equiv.Perm (Fin N)) (a b c d : ℕ)
    (h : ∀ j : Fin N, a ≤ j.val → j.val < b → c ≤ (π j).val ∧ (π j).val < d) (hb : b ≤ N) :
    b - a ≤ d - c := by
  have := Finset.card_le_card_of_injOn (s := Finset.Ico a b) (t := Finset.Ico c d)
    (fun i => if hi : i < N then (π ⟨i, hi⟩).val else 0)
    (fun i hi => by
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi ⊢
      simp only [show i < N by lia, ↓reduceDIte]; exact h ⟨i, by lia⟩ hi.1 hi.2)
    (fun i hi j hj hij => by
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      simp only [show i < N by lia, show j < N by lia, ↓reduceDIte] at hij
      simpa using π.injective (Fin.ext hij))
  simpa using this

private theorem decomp_312_321_restrict {n m : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hm : m ≤ n + 1) (h : ∀ i : Fin (n + 1), i.val < m → (π i).val < m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, (σ i).val = (π ⟨i, by lia⟩).val :=
  ⟨Equiv.ofBijective (fun i => ⟨_, h ⟨i, by lia⟩ i.isLt⟩) (Finite.injective_iff_bijective.mp
    fun a b hab => Fin.ext (by simpa using π.injective (Fin.ext (Fin.mk.inj_iff.mp hab)))),
    fun _ => rfl⟩

/-- Structural decomposition of any `π ∈ 𝔖_{n+1}(312, 321)` (`n ≥ 1`):
    either `π = glueLast312 n σ` or `π = glueBlock312 n v σ` uniquely! -/
theorem decomp_312_321 {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : AvoidsSet {pat312, pat321} π) :
    (∃ σ : Equiv.Perm (Fin n), AvoidsSet {pat312, pat321} σ ∧ π = glueLast312 n σ) ∨
    (∃ (v : Fin n) (σ : Equiv.Perm (Fin v.val)), AvoidsSet {pat312, pat321} σ ∧ π = glueBlock312 n v
      σ) := by
  have hav := (avoids_312_321_iff π).mp hπ
  have hne : ∀ i : Fin (n + 1), i.val < n → (π i).val ≠ (π (Fin.last n)).val := fun i hi h => by
    have := π.injective (Fin.ext h); simp [Fin.ext_iff] at this; lia
  by_cases hlast : π (Fin.last n) = Fin.last n
  · obtain ⟨σ, hσ⟩ := decomp_312_321_restrict π (m := n) (by lia) fun i hi => by
      have h1 := hne i hi; rw [hlast, Fin.val_last] at h1; have := (π i).isLt; lia
    have heq : π = glueLast312 n σ := by
      ext i; simp only [glueLast312, Equiv.coe_fn_mk]; split_ifs with hi
      · simp [hσ]
      · rw [show i = Fin.last n from Fin.ext (by simp; lia), hlast]
    exact Or.inl ⟨σ, glueLast312_avoids.mp (heq ▸ hπ), heq⟩
  right
  obtain ⟨v, hv⟩ : ∃ v, (π (Fin.last n)).val = v := ⟨_, rfl⟩
  have hvn : v < n := by
    have : v ≠ n := fun h => hlast (Fin.ext (by simp [hv, h]))
    have := (π (Fin.last n)).isLt; lia
  rw [hv] at hne
  have hM : ∀ i j : Fin (n + 1), i.val < j.val → j.val < n → v < (π i).val →
      (π i).val < (π j).val := by
    intro i j hij hj hvi
    have h1 := hav i j (Fin.last n) hij (Fin.lt_def.mpr hj)
    have h2 := π.injective.ne (ne_of_lt (show i < j from hij))
    rw [Fin.lt_def, Fin.lt_def, hv] at h1; rw [Ne, Fin.ext_iff] at h2; lia
  have hL : ∀ i : Fin (n + 1), i.val < v → (π i).val < v := by
    intro i hi; by_contra hge
    have h1 := hne i (by lia)
    have := decomp_312_321_count π i n (v + 1) (n + 1) (fun j hij hjn => ⟨by
      rcases (show i.val = j.val ∨ i.val < j.val by lia) with h | h
      · rw [show j = i from Fin.ext h.symm]; lia
      · have := hM i j h hjn (by lia); lia, (π j).isLt⟩) (by lia)
    lia
  obtain ⟨σ, hσ⟩ := decomp_312_321_restrict π (m := v) (by lia) hL
  have hR : ∀ i : Fin (n + 1), v ≤ i.val → i.val < n → v < (π i).val := by
    intro i hi hin; by_contra hle
    have hlt : (π i).val < v := by have := hne i hin; lia
    have h1 := hσ (σ.symm ⟨_, hlt⟩)
    rw [Equiv.apply_symm_apply] at h1
    have h2 := congrArg Fin.val (π.injective (Fin.ext h1))
    have := (σ.symm ⟨_, hlt⟩).isLt; simp at h2; lia
  have hB : ∀ i : Fin (n + 1), v ≤ i.val → i.val < n → (π i).val = i.val + 1 := by
    intro i hi hin
    have hRi := hR i hi hin
    have h1 := decomp_312_321_count π (i + 1) n ((π i).val + 1) (n + 1)
      (fun j h1 h2 => ⟨hM i j (by lia) h2 hRi, (π j).isLt⟩) (by lia)
    have h2 := decomp_312_321_count π v i (v + 1) (π i).val
      (fun j h1 h2 => ⟨hR j h1 (by lia), hM j i h2 hin (hR j h1 (by lia))⟩) (by lia)
    lia
  have heq : π = glueBlock312 n ⟨v, hvn⟩ σ := by
    ext i; simp only [glueBlock312, Equiv.coe_fn_mk]; split_ifs with h1 h2
    · simp [hσ]
    · exact hB i (by simpa using h1) h2
    · rw [show i = Fin.last n from Fin.ext (by simp; lia), hv]
  exact ⟨⟨v, hvn⟩, σ, glueBlock312_avoids.mp (heq ▸ hπ), heq⟩

/-- Exact combinatorial sum recurrence for `reverseComplementEnumerator` (`n ≥ 1`):
    `reverseComplementEnumerator (n + 1) = reverseComplementEnumerator n +
    reverseComplementEnumerator (n - 1) + X * ∑_{v < n - 1} reverseComplementEnumerator v`. -/
theorem reverseComplementEnumerator_rec_sum {n : ℕ} (hn : 1 ≤ n) :
    reverseComplementEnumerator (n + 1) = reverseComplementEnumerator n +
      reverseComplementEnumerator (n - 1) + Polynomial.X * ∑ v ∈ Finset.range (n - 1),
      reverseComplementEnumerator v := by
  unfold reverseComplementEnumerator bigDescentPoly
  let Slast := (avoidingPerms (n + 1) {pat312, pat321}).filter fun π => π (Fin.last n) = Fin.last n
  let Sblk := (avoidingPerms (n + 1) {pat312, pat321}).filter fun π => π (Fin.last n) ≠ Fin.last n
  have hpart : avoidingPerms (n + 1) {pat312, pat321} = Slast ∪ Sblk := by
    ext π; simp only [Slast, Sblk, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Slast Sblk := by rw [Finset.disjoint_filter]; intro π _ h1 h2; exact h2 h1
  rw [hpart, Finset.sum_union hdisj]
  have hsum_last : ∑ π ∈ Slast, (Polynomial.X : Polynomial ℝ) ^ bdes π =
      ∑ σ ∈ avoidingPerms n {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ := by
    symm
    refine Finset.sum_bij (fun σ _ => glueLast312 n σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Slast, avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨glueLast312_avoids.mpr hσ, by simp [glueLast312]⟩
    · intro a _ b _ hab
      ext i
      have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p ⟨i.val, by lia⟩).val) hab
      simp only [glueLast312, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at h
      exact h
    · intro π hπ
      simp only [Slast, avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rcases decomp_312_321 π hπ.1 with ⟨σ, hσ, rfl⟩ | ⟨v, σ, _, rfl⟩
      · exact ⟨σ, by simp [avoidingPerms, hσ], rfl⟩
      · exfalso
        have h := congrArg Fin.val hπ.2
        simp only [glueBlock312, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl,
          show ¬n < v.val by lia, ↓reduceDIte] at h
        lia
    · intro σ _; rw [glueLast312_bdes]
  have hsum_blk : ∑ π ∈ Sblk, (Polynomial.X : Polynomial ℝ) ^ bdes π =
      ∑ v ∈ Finset.univ (α := Fin n),
        (if v.val + 1 < n then (Polynomial.X : Polynomial ℝ) else 1) *
          ∑ σ ∈ avoidingPerms v.val {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ := by
    have hpart_v : Sblk = Finset.univ.biUnion fun v : Fin n =>
        (avoidingPerms v.val {pat312, pat321}).image (glueBlock312 n v) := by
      ext π; simp only [Sblk, avoidingPerms, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro ⟨hav, hne⟩
        rcases decomp_312_321 π hav with ⟨σ, _, rfl⟩ | ⟨v, σ, hσ, rfl⟩
        · exfalso; exact hne (by simp [glueLast312])
        · exact ⟨v, σ, hσ, rfl⟩
      · rintro ⟨v, σ, hσ, rfl⟩
        refine ⟨glueBlock312_avoids.mpr hσ, fun heq => ?_⟩
        have h := congrArg Fin.val heq
        simp only [glueBlock312, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl, show ¬n < v.val by lia,
          ↓reduceDIte] at h; lia
    have hdisj_v : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun v => (avoidingPerms v.val {pat312, pat321}).image (glueBlock312 n v)) := by
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      rcases Finset.mem_image.mp h1 with ⟨σ1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨σ2, _, heq⟩
      have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p (Fin.last n)).val) heq
      simp only [glueBlock312, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl,
        show ¬n < v1.val by lia, show ¬n < v2.val by lia, ↓reduceDIte] at h
      exact hne (Fin.ext h.symm)
    rw [hpart_v, Finset.sum_biUnion hdisj_v]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinj : Set.InjOn (glueBlock312 n v) (avoidingPerms v.val {pat312, pat321}) := by
      intro a _ b _ hab; ext i
      have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p ⟨i.val, by lia⟩).val) hab
      simp only [glueBlock312, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at h
      exact h
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [glueBlock312_bdes]
    split_ifs <;> simp [pow_succ']
  rw [hsum_last, hsum_blk]
  have hfin_split : (∑ v : Fin n, (if v.val + 1 < n then (Polynomial.X : Polynomial ℝ) else 1) *
        ∑ σ ∈ avoidingPerms v.val {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ) =
      (∑ σ ∈ avoidingPerms (n - 1) {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ) +
      (Polynomial.X : Polynomial ℝ) * ∑ k ∈ Finset.range (n - 1),
        ∑ σ ∈ avoidingPerms k {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + m = m + 1 by lia, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, lt_irrefl, ↓reduceIte, one_mul,
      show m + 1 - 1 = m by lia, add_comm]
    congr 1
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (f := fun k =>
      (if k + 1 < m + 1 then (Polynomial.X : Polynomial ℝ) else 1) *
        ∑ σ ∈ avoidingPerms k {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [show k + 1 < m + 1 by lia, ↓reduceIte]
  rw [hfin_split]; ring

/-- `[ERZ26]` Theorem 3.10 recurrence: `B_{k+3} = 2 B_{k+2} - (1 - X) B_k` for all `k : ℕ`. -/
theorem reverseComplementEnumerator_rec_3 (k : ℕ) :
    reverseComplementEnumerator (k + 3) = 2 * reverseComplementEnumerator (k + 2) - (1 -
      Polynomial.X) * reverseComplementEnumerator k := by
  have h1 := reverseComplementEnumerator_rec_sum (n := k + 2) (by lia)
  have h2 := reverseComplementEnumerator_rec_sum (n := k + 1) (by lia)
  simp only [show k + 2 + 1 = k + 3 by lia, show k + 2 - 1 = k + 1 by lia,
    show k + 1 + 1 = k + 2 by lia, show k + 1 - 1 = k by lia] at h1 h2
  rw [Finset.sum_range_succ, mul_add] at h1
  linear_combination h1 - h2

theorem enumerator_eq_B312 (n : ℕ) : enumerator n = reverseComplementEnumerator n :=
  (bigDescentPoly_pat312_321_eq n).symm

theorem enumerator_add_three (k : ℕ) :
    enumerator (k + 3) = 2 * enumerator (k + 2) - (1 - Polynomial.X) * enumerator k := by
  simp only [enumerator_eq_B312]; exact reverseComplementEnumerator_rec_3 k

theorem enumerator_zero : enumerator 0 = 1 := by
  rw [enumerator_eq_B312]; unfold reverseComplementEnumerator bigDescentPoly
  have h : avoidingPerms 0 {pat312, pat321} = {1} := by
    ext π; simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _; ext i; exact Fin.elim0 i
    · rintro rfl; rw [avoids_312_321_iff]; intro i; exact Fin.elim0 i
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem enumerator_one : enumerator 1 = 1 := by
  rw [enumerator_eq_B312]; unfold reverseComplementEnumerator bigDescentPoly
  have h : avoidingPerms 1 {pat312, pat321} = {1} := by
    ext π; simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _; ext i; fin_cases i; simp
    · rintro rfl; rw [avoids_312_321_iff]; intro i j k hij; lia
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem enumerator_two : enumerator 2 = 2 := by
  rw [enumerator_eq_B312]
  have h := reverseComplementEnumerator_rec_sum (n := 1) le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h
  rw [h, ← enumerator_eq_B312, ← enumerator_eq_B312, enumerator_one, enumerator_zero]; norm_num

theorem enumerator_three : enumerator 3 = 3 + Polynomial.X := by
  have h := enumerator_add_three 0
  rw [enumerator_two, enumerator_zero] at h; linear_combination h

/-- Exact degree `⌊n/3⌋`, positive leading coefficient, and positive value at `0` for `enumerator
n`. -/
theorem enumerator_deg_lc_eval0 (n : ℕ) :
    (enumerator n).natDegree = n / 3 ∧ 0 < (enumerator n).leadingCoeff ∧ 0 < (enumerator n).eval 0
      := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [enumerator_zero]; simp
    | 1 => rw [enumerator_one]; simp
    | 2 =>
      rw [enumerator_two, show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) by rw [map_ofNat]]
      simp
    | k + 3 =>
      have hrec := enumerator_add_three k
      have hk := ih k (by lia)
      have hk2 := ih (k + 2) (by lia)
      have hX_deg : ((1 - Polynomial.X : Polynomial ℝ) * enumerator k).natDegree = k / 3 + 1 := by
        have h1X : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := by
          intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
        have hBk : enumerator k ≠ 0 := by
          intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hk; exact lt_irrefl 0 hk.2.1
        rw [Polynomial.natDegree_mul h1X hBk, hk.1]
        have hdeg1X : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
          rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
            Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
        rw [hdeg1X, add_comm]
      have hX_lc : ((1 - Polynomial.X : Polynomial ℝ) * enumerator k).leadingCoeff = -(enumerator
        k).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul]
        have hlc1X : (1 - Polynomial.X : Polynomial ℝ).leadingCoeff = -1 := by
          rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
            Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
        rw [hlc1X]; ring
      have h2_deg : (2 * enumerator (k + 2)).natDegree = (k + 2) / 3 := by
        rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) by rw [map_ofNat],
          Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), hk2.1]
      have h2_lc : (2 * enumerator (k + 2)).leadingCoeff = 2 * (enumerator (k + 2)).leadingCoeff :=
        by
        rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) by rw [map_ofNat],
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hev0 : 0 < (enumerator (k + 3)).eval 0 := by
        rw [enumerator_eq_B312, reverseComplementEnumerator_rec_sum (n := k + 2) (by lia)]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero,
          show k + 2 - 1 = k + 1 by lia]
        rw [← enumerator_eq_B312, ← enumerator_eq_B312]
        linarith [(ih (k + 2) (by lia)).2.2, (ih (k + 1) (by lia)).2.2]
      have hdeg_eq : (k + 3) / 3 = k / 3 + 1 := by lia
      by_cases hlt : (k + 2) / 3 < k / 3 + 1
      · have hdeg : (enumerator (k + 3)).natDegree = k / 3 + 1 := by
          rw [hrec, sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
          · rw [Polynomial.natDegree_neg, hX_deg]
          · rw [Polynomial.natDegree_neg, h2_deg, hX_deg]; exact hlt
        have hlc : 0 < (enumerator (k + 3)).leadingCoeff := by
          rw [hrec, sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt]
          · rw [Polynomial.leadingCoeff_neg, hX_lc]; linarith [hk.2.1]
          · have hne : -((1 - Polynomial.X) * enumerator k) ≠ 0 := by
              intro h0; rw [neg_eq_zero] at h0; rw [h0, Polynomial.leadingCoeff_zero] at hX_lc;
                linarith [hk.2.1]
            exact Polynomial.degree_lt_degree (by
              rw [Polynomial.natDegree_neg, h2_deg, hX_deg]
              exact hlt)
        exact ⟨by lia, hlc, hev0⟩
      · have heq : (k + 2) / 3 = k / 3 + 1 := by lia
        have hlc_pos : 0 < (2 * enumerator (k + 2)).leadingCoeff + (-((1 - Polynomial.X) *
          enumerator
          k)).leadingCoeff := by
          rw [h2_lc, Polynomial.leadingCoeff_neg, hX_lc]; linarith [hk.2.1, hk2.2.1]
        have hcoeff_pos : 0 < (enumerator (k + 3)).coeff (k / 3 + 1) := by
          rw [hrec, sub_eq_add_neg, Polynomial.coeff_add]
          have hc1 : (2 * enumerator (k + 2)).coeff (k / 3 + 1) = (2 * enumerator (k +
            2)).leadingCoeff := by
            rw [← heq, ← h2_deg, Polynomial.coeff_natDegree]
          have hc2 : (-((1 - Polynomial.X) * enumerator k)).coeff (k / 3 + 1) =
              (-((1 - Polynomial.X) * enumerator k)).leadingCoeff := by
            rw [← hX_deg, ← Polynomial.natDegree_neg, Polynomial.coeff_natDegree]
          rw [hc1, hc2]; exact hlc_pos
        have hdeg_le : (enumerator (k + 3)).natDegree ≤ k / 3 + 1 := by
          rw [hrec, sub_eq_add_neg]
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          rw [Polynomial.natDegree_neg, h2_deg, hX_deg, heq, max_self]
        have hdeg_ge : k / 3 + 1 ≤ (enumerator (k + 3)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne'
        have hdeg : (enumerator (k + 3)).natDegree = k / 3 + 1 := le_antisymm hdeg_le hdeg_ge
        refine ⟨by lia, ?_, hev0⟩
        rw [Polynomial.leadingCoeff, hdeg]; exact hcoeff_pos

/-! ### 2. Depressed-Cubic Closed Form, Phase Range & Exact Bernstein Witness (`e_B² + e_D² < 1`) -/

/-- Positive real root scale `r_0(θ) = (4 cos²θ - 1) / 2 ∈ (0, 3/2)` on `θ ∈ (0, π/3)`. -/
noncomputable def realScale (θ : ℝ) : ℝ := (4 * Real.cos θ ^ 2 - 1) / 2

/-- Complex branch-point modulus `R(θ) = r_0(θ) / (2 cos θ) > 0` on `θ ∈ (0, π/3)`. -/
noncomputable def complexModulus (θ : ℝ) : ℝ := realScale θ / (2 * Real.cos θ)

/-- Upper-half-plane complex root `z_c(θ) = R(θ) e^{iθ}` of `1 - 2 z + s(θ) z³ = 0`. -/
noncomputable def complexPole (θ : ℝ) : ℂ := (complexModulus θ : ℂ) * Complex.exp ((θ : ℂ) *
  Complex.I)

/-- Parameter `s(θ) = (2 r_0(θ) + 1) / r_0(θ)³ = 1 / (2 R(θ)³ cos θ) > 32/27` on `θ ∈ (0, π/3)`. -/
noncomputable def complement (θ : ℝ) : ℝ := (2 * realScale θ + 1) / (realScale θ) ^ 3

/-- Negative evaluation coordinate `t(θ) = 1 - s(θ) ∈ (-∞, -5/27)` on `θ ∈ (0, π/3)`. -/
noncomputable def parameter (θ : ℝ) : ℝ := 1 - complement θ

/-- Complex partial-fraction coefficient `c_cpx(θ) = (1 - z_c(θ)) / (3 - 4 z_c(θ))`. -/
noncomputable def complexResidue (θ : ℝ) : ℂ := (1 - complexPole θ) / (3 - 4 * complexPole θ)

/-- Real partial-fraction coefficient `c_real(θ) = (1 + r_0(θ)) / (3 + 4 r_0(θ))`. -/
noncomputable def realResidue (θ : ℝ) : ℝ := (1 + realScale θ) / (3 + 4 * realScale θ)

/-- Oscillatory phase `Ψ_n(θ) = n θ - arg(c_cpx(θ))`. -/
noncomputable def phase (n : ℕ) (θ : ℝ) : ℝ := (n : ℝ) * θ - Complex.arg (complexResidue θ)

theorem cos_mem_Ioo_231 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    1 / 2 < Real.cos θ ∧ Real.cos θ < 1 := by
  have h1 : Real.cos (Real.pi / 3) < Real.cos θ :=
    Real.strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
  have h2 : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
  rw [Real.cos_pi_div_three] at h1; rw [Real.cos_zero] at h2
  exact ⟨h1, h2⟩

theorem sin_pos_231 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

theorem r0_231_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    0 < realScale θ ∧ realScale θ < 3 / 2 := by
  rcases cos_mem_Ioo_231 hθ with ⟨hc1, hc2⟩
  unfold realScale; constructor <;> nlinarith only [hc1, hc2]

theorem complexModulus_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : 0 < complexModulus θ
  :=
  div_pos (r0_231_mem_Ioo hθ).1 (by linarith [(cos_mem_Ioo_231 hθ).1])

theorem complexPole_ne_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : complexPole θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (complexModulus_pos hθ).ne') (Complex.exp_ne_zero _)

theorem complexPole_re_im (θ : ℝ) :
    (complexPole θ).re = complexModulus θ * Real.cos θ ∧ (complexPole θ).im = complexModulus θ *
      Real.sin θ := by
  unfold complexPole
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add]

theorem complexModulus_mul_cos (θ : ℝ) {hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)} :
    2 * complexModulus θ * Real.cos θ = realScale θ := by
  unfold complexModulus; have hc := (by linarith [(cos_mem_Ioo_231 hθ).1] : Real.cos θ ≠ 0);
    field_simp [hc]

theorem complexModulus_sq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (complexModulus θ) ^ 2 = (realScale θ) ^ 2 / (2 * realScale θ + 1) := by
  unfold complexModulus realScale
  have hc : Real.cos θ ≠ 0 := by linarith [(cos_mem_Ioo_231 hθ).1]
  have h4 : 2 * ((4 * Real.cos θ ^ 2 - 1) / 2) + 1 = 4 * Real.cos θ ^ 2 := by ring
  rw [h4, div_pow, mul_pow]; norm_num

theorem complement_gt_32_div_27 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    32 / 27 < complement θ := by
  rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
  unfold complement
  rw [div_lt_div_iff₀ (by norm_num) (pow_pos hr0 3)]
  have hfac : (2 * realScale θ + 1) * 27 - 32 * (realScale θ) ^ 3 =
      (3 - 2 * realScale θ) * (4 * realScale θ + 3) ^ 2 := by ring
  have hpos : 0 < (3 - 2 * realScale θ) * (4 * realScale θ + 3) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  linarith

theorem parameter_lt {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : parameter θ < -(5 / 27 : ℝ)
  := by
  unfold parameter; linarith [complement_gt_32_div_27 hθ]

theorem parameter_strictAntiOn : StrictAntiOn parameter (Set.Ioo (0 : ℝ) (Real.pi / 3)) := by
  intro a ha b hb hab
  unfold parameter complement
  have hcos : Real.cos b < Real.cos a :=
    Real.strictAntiOn_cos ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hab
  have hr : realScale b < realScale a := by
    unfold realScale; nlinarith only [hcos, (cos_mem_Ioo_231 ha).1, (cos_mem_Ioo_231 hb).1]
  have hra := (r0_231_mem_Ioo ha).1; have hrb := (r0_231_mem_Ioo hb).1
  have hs : (2 * realScale a + 1) / (realScale a) ^ 3 < (2 * realScale b + 1) / (realScale b) ^ 3 :=
    by
    rw [div_lt_div_iff₀ (pow_pos hra 3) (pow_pos hrb 3)]
    have hdiff : (2 * realScale b + 1) * (realScale a) ^ 3 - (2 * realScale a + 1) * (realScale b) ^
      3 =
        (realScale a - realScale b) * (2 * realScale a * realScale b * (realScale a + realScale b) +
          (realScale a) ^ 2 + realScale a * realScale b + (realScale b) ^ 2) := by ring
    have hpos : 0 < (realScale a - realScale b) * (2 * realScale a * realScale b * (realScale a +
      realScale b) +
        (realScale a) ^ 2 + realScale a * realScale b + (realScale b) ^ 2) :=
      mul_pos (by linarith) (by positivity)
    linarith
  linarith

/-- Characteristic cubic equation for `z_c(θ)⁻¹` and `(-r_0(θ))⁻¹`. -/
theorem complexPole_inv_cubic {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (complexPole θ)⁻¹ ^ 3 = 2 * (complexPole θ)⁻¹ ^ 2 - (complement θ : ℂ) ∧
    (-(realScale θ))⁻¹ ^ 3 = 2 * (-(realScale θ))⁻¹ ^ 2 - complement θ := by
  have hr0 := (r0_231_mem_Ioo hθ).1
  have hc := (cos_mem_Ioo_231 hθ).1
  have hreal : (-(realScale θ))⁻¹ ^ 3 = 2 * (-(realScale θ))⁻¹ ^ 2 - complement θ := by
    unfold complement; field_simp [hr0.ne']; ring
  refine ⟨?_, hreal⟩
  have hquad : (complexPole θ) ^ 2 - (realScale θ : ℂ) * complexPole θ + ((complexModulus θ) ^ 2 :
    ℝ) = 0 := by
    have hre := (complexPole_re_im θ).1; have him := (complexPole_re_im θ).2
    have hRcos : 2 * complexModulus θ * Real.cos θ = realScale θ := complexModulus_mul_cos θ (hθ :=
      hθ)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination -(complexModulus θ) ^ 2 * hsc + (complexModulus θ * Real.cos θ) * hRcos
    · simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero, hre, him]
      linear_combination (complexModulus θ * Real.sin θ) * hRcos
  have hs_eq : complement θ * (complexModulus θ) ^ 2 * realScale θ = 1 := by
    unfold complement; rw [complexModulus_sq hθ]
    have h2r : 2 * realScale θ + 1 ≠ 0 := by linarith
    field_simp [hr0.ne', h2r]
  have hcubic : 1 - 2 * complexPole θ + (complement θ : ℂ) * (complexPole θ) ^ 3 = 0 := by
    have hs_C : (complement θ : ℂ) * ((complexModulus θ) ^ 2 : ℝ) * (realScale θ : ℂ) = 1 := by
      exact_mod_cast hs_eq
    have h1 : (complement θ : ℂ) * (complexPole θ + (realScale θ : ℂ)) *
        ((complexPole θ) ^ 2 - (realScale θ : ℂ) * complexPole θ + ((complexModulus θ) ^ 2 : ℝ)) = 0
          := by
          rw [hquad, mul_zero]
    have h2 : (complement θ : ℂ) * (complexPole θ) ^ 3 + (complement θ : ℂ) * ((complexModulus θ) ^
      2 - (realScale θ) ^ 2 : ℝ) *
      complexPole θ +
        (complement θ : ℂ) * ((complexModulus θ) ^ 2 : ℝ) * (realScale θ : ℂ) = 0 := by
      have hcast : (((complexModulus θ) ^ 2 - (realScale θ) ^ 2 : ℝ) : ℂ) = ((complexModulus θ) ^ 2
        : ℝ) - (realScale θ : ℂ) ^ 2
        := by
        push_cast; rfl
      rw [hcast]; linear_combination h1
    have hcoef : complement θ * ((complexModulus θ) ^ 2 - (realScale θ) ^ 2) = -2 := by
      unfold complement; rw [complexModulus_sq hθ]
      have h2r : 2 * realScale θ + 1 ≠ 0 := by linarith
      field_simp [hr0.ne', h2r]; ring
    have hcoefC : (complement θ : ℂ) * ((complexModulus θ) ^ 2 - (realScale θ) ^ 2 : ℝ) = -2 := by
      exact_mod_cast hcoef
    rw [hcoefC, hs_C] at h2; linear_combination h2
  have hz := complexPole_ne_zero hθ
  have hmul := congrArg (· * (complexPole θ)⁻¹ ^ 3) hcubic
  simp only [zero_mul] at hmul
  have h1 : (1 - 2 * complexPole θ + (complement θ : ℂ) * (complexPole θ) ^ 3) * (complexPole θ)⁻¹ ^
    3 =
      (complexPole θ)⁻¹ ^ 3 - 2 * (complexPole θ)⁻¹ ^ 2 + (complement θ : ℂ) := by
    rw [inv_pow]; field_simp [hz]
  rw [h1] at hmul; linear_combination hmul

/-- Exact norm squared and 1st-quadrant sign of `complexResidue θ`. -/
theorem complexResidue_props {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    3 - 4 * complexPole θ ≠ 0 ∧
    0 < (complexResidue θ).re ∧ 0 < (complexResidue θ).im ∧
    0 < Complex.arg (complexResidue θ) ∧ Complex.arg (complexResidue θ) < Real.pi / 2 ∧
    ‖complexResidue θ‖ ^ 2 = (1 + realScale θ - (realScale θ) ^ 2) / ((3 - 2 * realScale θ) * (3 + 4
      * realScale θ)) := by
  rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
  have hre := (complexPole_re_im θ).1; have him := (complexPole_re_im θ).2
  have hRcos : 2 * complexModulus θ * Real.cos θ = realScale θ := complexModulus_mul_cos θ (hθ :=
    hθ)
  have hR2 : (complexModulus θ) ^ 2 = (realScale θ) ^ 2 / (2 * realScale θ + 1) := complexModulus_sq
    hθ
  have h2r : 0 < 2 * realScale θ + 1 := by linarith
  have hnsq_z : (complexPole θ).re ^ 2 + (complexPole θ).im ^ 2 = (complexModulus θ) ^ 2 := by
    rw [hre, him]; have := Real.sin_sq_add_cos_sq θ; nlinarith only [this]
  have hnsq_num : Complex.normSq (1 - complexPole θ) = (1 + realScale θ - (realScale θ) ^ 2) / (2 *
    realScale θ + 1)
    := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub]
    have h1 : (1 - (complexPole θ).re) ^ 2 + (-(complexPole θ).im) ^ 2 = 1 - 2 * (complexPole θ).re
      + ((complexPole θ).re ^
      2 + (complexPole θ).im ^ 2) := by ring
    rw [← sq, ← sq, h1, hnsq_z, hre, hR2]
    have : 2 * (complexModulus θ * Real.cos θ) = realScale θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have hnsq_den : Complex.normSq (3 - 4 * complexPole θ) =
      (3 - 2 * realScale θ) * (3 + 4 * realScale θ) / (2 * realScale θ + 1) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have h1 : (3 - 4 * (complexPole θ).re) ^ 2 + (-(4 * (complexPole θ).im)) ^ 2 =
        9 - 24 * (complexPole θ).re + 16 * ((complexPole θ).re ^ 2 + (complexPole θ).im ^ 2) := by
          ring
    rw [← sq, ← sq, h1, hnsq_z, hre, hR2]
    have : 24 * (complexModulus θ * Real.cos θ) = 12 * realScale θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have hden_pos : 0 < Complex.normSq (3 - 4 * complexPole θ) := by
    rw [hnsq_den]; exact div_pos (mul_pos (by linarith) (by linarith)) h2r
  have hden_ne : 3 - 4 * complexPole θ ≠ 0 := Complex.normSq_pos.mp hden_pos
  have hre_c : (complexResidue θ).re =
      ((3 - 2 * realScale θ) * (3 * realScale θ + 2) / (2 * (2 * realScale θ + 1))) / Complex.normSq
        (3 - 4 *
        complexPole θ) := by
    unfold complexResidue; rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have h1 : (1 - (complexPole θ).re) * (3 - 4 * (complexPole θ).re) + -(complexPole θ).im * -(4 *
      (complexPole θ).im) =
        3 - 7 * (complexPole θ).re + 4 * ((complexPole θ).re ^ 2 + (complexPole θ).im ^ 2) := by
          ring
    rw [h1, hnsq_z, hre, hR2]
    have : 7 * (complexModulus θ * Real.cos θ) = (7 / 2 : ℝ) * realScale θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have him_c : (complexResidue θ).im = (complexModulus θ * Real.sin θ) / Complex.normSq (3 - 4 *
    complexPole θ) := by
    unfold complexResidue; rw [Complex.div_im, ← sub_div]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    rw [him]; ring
  have hre_pos : 0 < (complexResidue θ).re := by
    rw [hre_c]; exact div_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hden_pos
  have him_pos : 0 < (complexResidue θ).im := by
    rw [him_c]; exact div_pos (mul_pos (complexModulus_pos hθ) (sin_pos_231 hθ)) hden_pos
  have harg1 : 0 < Complex.arg (complexResidue θ) := by
    have hnn : 0 ≤ Complex.arg (complexResidue θ) := Complex.arg_nonneg_iff.mpr him_pos.le
    refine lt_of_le_of_ne hnn fun heq => ?_
    have hs := Complex.sin_arg (complexResidue θ)
    rw [← heq, Real.sin_zero] at hs
    have hnorm_pos : 0 < ‖complexResidue θ‖ := norm_pos_iff.mpr (by
      intro h0; rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos)
    have hdiv_pos : 0 < (complexResidue θ).im / ‖complexResidue θ‖ := div_pos him_pos hnorm_pos
    linarith
  have harg2 : Complex.arg (complexResidue θ) < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))).2
  have hnorm_sq : ‖complexResidue θ‖ ^ 2 = (1 + realScale θ - (realScale θ) ^ 2) / ((3 - 2 *
    realScale θ) * (3 + 4 *
    realScale θ)) := by
    unfold complexResidue
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, hnsq_num, hnsq_den]
    field_simp [h2r.ne', (by linarith : 3 - 2 * realScale θ ≠ 0), (by linarith : 3 + 4 * realScale θ
      ≠ 0)]
  exact ⟨hden_ne, hre_pos, him_pos, harg1, harg2, hnorm_sq⟩

private theorem enumerator_eval_t231_base {u v r : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu3 : 3 - 4 * u ≠ 0) (hv3 : 3 - 4 * v ≠ 0) (hr : r ≠ 0) (hr3 : 3 + 4 * r ≠ 0)
    (h1 : u + v = r) (h2 : u * v * (2 * r + 1) = r ^ 2) :
    (1 - u) / (3 - 4 * u) + (1 - v) / (3 - 4 * v) + (1 + r) / (3 + 4 * r) = 1 ∧
    (1 - u) / (3 - 4 * u) * u⁻¹ + (1 - v) / (3 - 4 * v) * v⁻¹ + (1 + r) / (3 + 4 * r) * (-r)⁻¹
      = 1 ∧
    (1 - u) / (3 - 4 * u) * u⁻¹ ^ 2 + (1 - v) / (3 - 4 * v) * v⁻¹ ^ 2 +
      (1 + r) / (3 + 4 * r) * (-r)⁻¹ ^ 2 = 2 := by
  obtain rfl : v = r - u := by rw [← h1]; ring
  have hu3' : 3 - u * 4 ≠ 0 := by rwa [mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination -8 * h2
  · linear_combination (16 * u ^ 2 - 9 + 16 * r ^ 2 * (1 - 2 * u) + 16 * r * u * (2 * u - 1)) * h2
  · linear_combination (-64 * r ^ 4 * u ^ 2 + 16 * r ^ 4 * u + 16 * r ^ 4 + 128 * r ^ 3 * u ^ 3
      - 32 * r ^ 3 * u ^ 2 - 32 * r ^ 3 * u - 64 * r ^ 2 * u ^ 4 + 32 * r ^ 2 * u ^ 3
      + 48 * r ^ 2 * u ^ 2 - 21 * r ^ 2 * u - 9 * r ^ 2 - 16 * r * u ^ 4 - 32 * r * u ^ 3
      + 21 * r * u ^ 2 + 9 * r * u + 16 * u ^ 4 - 9 * u ^ 2) * h2

/-- Exact partial-fraction closed form for `enumerator n` at `parameter θ` (`∀ n : ℕ, θ ∈ (0,
π/3)`). -/
theorem enumerator_eval_t231 (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (enumerator n).eval (parameter θ) =
      2 * (complexResidue θ * (complexPole θ)⁻¹ ^ n).re + realResidue θ * (-(realScale θ))⁻¹ ^ n :=
        by
  obtain ⟨hr0, hr1⟩ := r0_231_mem_Ioo hθ
  obtain ⟨hre, him⟩ := complexPole_re_im θ
  obtain ⟨hcC, hcR⟩ := complexPole_inv_cubic hθ
  have hRcos := complexModulus_mul_cos θ (hθ := hθ)
  have hz := complexPole_ne_zero hθ
  have hsq : complexModulus θ * Real.cos θ * (complexModulus θ * Real.cos θ) +
      complexModulus θ * Real.sin θ * (complexModulus θ * Real.sin θ) = complexModulus θ ^ 2 := by
    linear_combination complexModulus θ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hR2 : complexModulus θ ^ 2 * (2 * realScale θ + 1) = realScale θ ^ 2 := by
    rw [complexModulus_sq hθ]; field_simp [(by linarith : 2 * realScale θ + 1 ≠ 0)]
  obtain ⟨b0, b1, b2⟩ := enumerator_eval_t231_base hz ((_root_.map_ne_zero _).mpr hz)
    (complexResidue_props hθ).1
    (by simpa [map_ofNat] using
      (_root_.map_ne_zero (starRingEnd ℂ)).mpr (complexResidue_props hθ).1)
    (ofReal_ne_zero.mpr hr0.ne') (by exact_mod_cast (by linarith : (0 : ℝ) < 3 + 4 *
      realScale θ).ne') (by rw [Complex.add_conj, hre, ← hRcos]; push_cast; ring)
    (by rw [Complex.mul_conj, Complex.normSq_apply, hre, him, hsq]; exact_mod_cast hR2)
  have hcC' : (starRingEnd ℂ (complexPole θ))⁻¹ ^ 3 =
      2 * (starRingEnd ℂ (complexPole θ))⁻¹ ^ 2 - (complement θ : ℂ) := by
    simpa [map_ofNat] using congrArg (starRingEnd ℂ) hcC
  have hcR' : (-(realScale θ : ℂ))⁻¹ ^ 3 = 2 * (-(realScale θ : ℂ))⁻¹ ^ 2 - (complement θ : ℂ) := by
    exact_mod_cast hcR
  have key : ∀ n, (((enumerator n).eval (parameter θ) : ℝ) : ℂ) =
      (1 - complexPole θ) / (3 - 4 * complexPole θ) * (complexPole θ)⁻¹ ^ n +
      (1 - starRingEnd ℂ (complexPole θ)) / (3 - 4 * starRingEnd ℂ (complexPole θ)) *
        (starRingEnd ℂ (complexPole θ))⁻¹ ^ n +
      (1 + (realScale θ : ℂ)) / (3 + 4 * (realScale θ : ℂ)) * (-(realScale θ : ℂ))⁻¹ ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simpa [enumerator_zero] using b0.symm
      | 1 => simpa [enumerator_one] using b1.symm
      | 2 => simpa [enumerator_two] using b2.symm
      | k + 3 =>
        simp only [enumerator_add_three, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
        push_cast
        rw [ih (k + 2) (by lia), ih k (by lia), parameter]
        push_cast
        linear_combination -
          (1 - complexPole θ) / (3 - 4 * complexPole θ) * (complexPole θ)⁻¹ ^ k * hcC -
          (1 - starRingEnd ℂ (complexPole θ)) / (3 - 4 * starRingEnd ℂ (complexPole θ)) *
            (starRingEnd ℂ (complexPole θ))⁻¹ ^ k * hcC' -
          (1 + (realScale θ : ℂ)) / (3 + 4 * (realScale θ : ℂ)) *
            (-(realScale θ : ℂ))⁻¹ ^ k * hcR'
  apply Complex.ofReal_injective
  rw [key n]
  simp only [complexResidue, realResidue]
  push_cast
  rw [Complex.re_eq_add_conj]
  simp only [map_mul, map_pow, map_inv₀, map_div₀, map_sub, map_one, map_ofNat]
  ring

/-- Trigonometric polar form of `enumerator n (parameter θ)` and its 90° interlacing operator. -/
theorem enumerator_polar_and_op (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (enumerator n).eval (parameter θ) =
      2 * ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ n * Real.cos (phase n θ) +
        realResidue θ * (-(realScale θ))⁻¹ ^ n ∧
    (complexModulus θ * (enumerator (n + 1)).eval (parameter θ) - Real.cos θ * (enumerator n).eval
      (parameter θ)) / Real.sin θ =
      -(2 * ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ n * Real.sin (phase n θ)) -
        realResidue θ * (-(realScale θ))⁻¹ ^ n * ((complexModulus θ / realScale θ + Real.cos θ) /
          Real.sin θ) := by
  have hpol : ∀ m : ℕ, (complexResidue θ * (complexPole θ)⁻¹ ^ m).re =
      ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ m * Real.cos (phase m θ) := by
    intro m
    have hzc_inv : (complexPole θ)⁻¹ ^ m = ((complexModulus θ)⁻¹ ^ m : ℝ) * Complex.exp (-((m : ℝ) *
      θ : ℝ) *
      Complex.I) := by
      unfold complexPole
      rw [mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      push_cast; congr 2; ring
    have hc_pol := (Complex.norm_mul_exp_arg_mul_I (complexResidue θ)).symm
    have hprod : complexResidue θ * (complexPole θ)⁻¹ ^ m =
        ((‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ m : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (complexResidue θ) - (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hc_pol, hzc_inv]
      push_cast
      have h1 : (‖complexResidue θ‖ : ℂ) * Complex.exp ((Complex.arg (complexResidue θ) : ℂ) *
        Complex.I) *
          (((complexModulus θ)⁻¹ : ℂ) ^ m * Complex.exp (-((m : ℂ) * (θ : ℂ)) * Complex.I)) =
          ((‖complexResidue θ‖ : ℂ) * ((complexModulus θ)⁻¹ : ℂ) ^ m) *
            (Complex.exp ((Complex.arg (complexResidue θ) : ℂ) * Complex.I) *
              Complex.exp (-((m : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
      rw [h1, ← Complex.exp_add]; congr 2; ring
    rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero]
    have hang : Complex.arg (complexResidue θ) - (m : ℝ) * θ = -phase m θ := by unfold phase; ring
    rw [hang, Real.cos_neg]; ring
  have h1 : (enumerator n).eval (parameter θ) =
      2 * ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ n * Real.cos (phase n θ) +
        realResidue θ * (-(realScale θ))⁻¹ ^ n := by
    rw [enumerator_eval_t231 n hθ, hpol n]; ring
  have h2 : (enumerator (n + 1)).eval (parameter θ) =
      2 * ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ (n + 1) * Real.cos (phase n θ + θ) +
        realResidue θ * (-(realScale θ))⁻¹ ^ (n + 1) := by
    rw [enumerator_eval_t231 (n + 1) hθ, hpol (n + 1)]
    have hpsi : phase (n + 1) θ = phase n θ + θ := by unfold phase; push_cast; ring
    rw [hpsi]; ring
  refine ⟨h1, ?_⟩
  rw [h1, h2, pow_succ, pow_succ, Real.cos_add]
  have hR := (complexModulus_pos hθ).ne'; have hsin := (sin_pos_231 hθ).ne'; have hr0 :=
    (r0_231_mem_Ioo
    hθ).1.ne'
  field_simp [hR, hsin, hr0]; ring

/-- **Exact 1-Line Bernstein Witness (`e_B² + e_D² < 1` for ALL `n ≥ 2` and ALL `θ ∈ (0, π/3)`):**
    Zero numerical margin loss as `θ → (π/3)⁻`! -/
theorem eB_sq_add_eD_sq_lt_one {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    let eB231 : ℝ := (realResidue θ / (2 * ‖complexResidue θ‖)) * (complexModulus θ / realScale θ) ^
      n
    let eD231 : ℝ := eB231 * ((complexModulus θ / realScale θ + Real.cos θ) / Real.sin θ)
    eB231 ^ 2 + eD231 ^ 2 < 1 := by
  intro eB231 eD231
  rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
  have h2r : 0 < 2 * realScale θ + 1 := by linarith
  have hc_props := complexResidue_props hθ
  have h1r : 0 < 1 + realScale θ - (realScale θ) ^ 2 := by nlinarith only [hr0, hr1]
  have hnc_pos : 0 < ‖complexResidue θ‖ ^ 2 := by
    rw [hc_props.2.2.2.2.2]; exact div_pos h1r (mul_pos (by linarith) (by linarith))
  have hcos2 : 4 * Real.cos θ ^ 2 = 2 * realScale θ + 1 := by unfold realScale; ring
  have hsin2 : 4 * Real.sin θ ^ 2 = 3 - 2 * realScale θ := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  have hRr2 : (complexModulus θ / realScale θ) ^ 2 = (2 * realScale θ + 1)⁻¹ := by
    rw [div_pow, complexModulus_sq hθ]; field_simp [hr0.ne', h2r.ne']
  have hRr_pow : ((complexModulus θ / realScale θ) ^ n) ^ 2 = ((2 * realScale θ + 1) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, hRr2, inv_pow]
  have hw_sq : 1 + ((complexModulus θ / realScale θ + Real.cos θ) / Real.sin θ) ^ 2 =
      4 * (3 + 4 * realScale θ) / ((2 * realScale θ + 1) * (3 - 2 * realScale θ)) := by
    have hRdiv : complexModulus θ / realScale θ = (2 * Real.cos θ)⁻¹ := by
      unfold complexModulus; field_simp [hr0.ne', (by linarith [(cos_mem_Ioo_231 hθ).1] : Real.cos θ
        ≠ 0)]
    rw [hRdiv, div_pow, one_add_div (sq_pos_of_pos (sin_pos_231 hθ)).ne']
    have hnum : Real.sin θ ^ 2 + ((2 * Real.cos θ)⁻¹ + Real.cos θ) ^ 2 =
        (3 + 4 * realScale θ) / (2 * realScale θ + 1) := by
      have hc_ne : Real.cos θ ≠ 0 := by linarith [(cos_mem_Ioo_231 hθ).1]
      have h2r_ne : 2 * realScale θ + 1 ≠ 0 := h2r.ne'
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp
      linear_combination (4 * Real.cos θ ^ 2 * (2 * realScale θ + 1)) * hsc - hcos2
    rw [hnum]
    have h32_pos : 0 < 3 - 2 * realScale θ := by linarith
    have hsin_pos : 0 < Real.sin θ := sin_pos_231 hθ
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -((3 + 4 * realScale θ) * (2 * realScale θ + 1)) * hsin2
  have hid : eB231 ^ 2 + eD231 ^ 2 =
      (1 + realScale θ) ^ 2 / ((2 * realScale θ + 1) ^ (n + 1) * (1 + realScale θ - (realScale θ) ^
        2)) := by
    have hfac : eB231 ^ 2 + eD231 ^ 2 = eB231 ^ 2 * (1 + ((complexModulus θ / realScale θ + Real.cos
      θ) / Real.sin
      θ) ^ 2) := by
      dsimp only [eD231]; ring
    rw [hfac, hw_sq]
    dsimp only [eB231]
    rw [mul_pow, div_pow, mul_pow, hRr_pow, hc_props.2.2.2.2.2]
    unfold realResidue
    rw [div_pow, pow_succ]
    set t32 : ℝ := 3 - 2 * realScale θ
    have ht32 : 0 < t32 := by dsimp only [t32]; linarith
    have h34_pos : 0 < 3 + 4 * realScale θ := by linarith
    have hpow_pos : 0 < (2 * realScale θ + 1) ^ n := pow_pos h2r n
    field_simp; ring
  rw [hid, div_lt_one (mul_pos (pow_pos h2r (n + 1)) h1r)]
  have hpow3 : (2 * realScale θ + 1) ^ 3 ≤ (2 * realScale θ + 1) ^ (n + 1) :=
    pow_le_pow_right₀ (by linarith) (by lia)
  have hmul := mul_le_mul_of_nonneg_right hpow3 h1r.le
  set x : ℝ := 2 * realScale θ
  set y : ℝ := 3 - 2 * realScale θ
  have hx : 0 < x := by dsimp only [x]; linarith
  have hy : 0 < y := by dsimp only [y]; linarith
  have hbern : (2 * realScale θ + 1) ^ 3 * (1 + realScale θ - (realScale θ) ^ 2) - (1 + realScale θ)
    ^ 2 =
      (realScale θ / 162) * (13 * x ^ 4 + 283 * x ^ 3 * y + 267 * x ^ 2 * y ^ 2 +
        88 * x * y ^ 3 + 10 * y ^ 4) := by dsimp only [x, y]; ring
  have hpos : 0 < (realScale θ / 162) * (13 * x ^ 4 + 283 * x ^ 3 * y + 267 * x ^ 2 * y ^ 2 +
      88 * x * y ^ 3 + 10 * y ^ 4) := by positivity
  linarith

/-! ### 3. Phase Trapping & Complete Proof of `MainTheorem2Statement` -/

theorem complexResidue_continuousOn : ContinuousOn complexResidue (Set.Ioo (0 : ℝ) (Real.pi / 3)) :=
  by
  have hr0 : Continuous realScale := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub
    continuous_const).div_const 2
  have hR : ContinuousOn complexModulus (Set.Ioo (0 : ℝ) (Real.pi / 3)) :=
    hr0.continuousOn.div (continuous_const.mul Real.continuous_cos).continuousOn
      (fun θ hθ => by linarith [(cos_mem_Ioo_231 hθ).1])
  have hzc : ContinuousOn complexPole (Set.Ioo (0 : ℝ) (Real.pi / 3)) :=
    (Complex.continuous_ofReal.continuousOn.comp hR (mapsTo_univ _ _)).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  exact (continuousOn_const.sub hzc).div (continuousOn_const.sub (continuousOn_const.mul hzc))
    (fun θ hθ => (complexResidue_props hθ).1)

theorem phase_continuousOn (n : ℕ) : ContinuousOn (phase n) (Set.Ioo (0 : ℝ) (Real.pi / 3)) := by
  refine (continuous_const.mul continuous_id).continuousOn.sub ?_
  intro θ hθ
  have hsp : complexResidue θ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (complexResidue_props hθ).2.1)
  exact (Complex.continuousAt_arg hsp).comp_continuousWithinAt (complexResidue_continuousOn θ hθ)

private theorem arg_cCpx231_limits_ratio {R c s r : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hr : 2 * r = 4 * c ^ 2 - 1) (hRc : 2 * R * c = r) (hs : 0 < s) :
    R * s / (3 - 7 * (R * c) + 4 * ((R * c) ^ 2 + (R * s) ^ 2)) =
      R * (2 * r + 1) / (2 * (3 * r + 2)) / s := by
  have hR2 : R ^ 2 * (2 * r + 1) = r ^ 2 := by
    linear_combination R ^ 2 * hr + (2 * R * c + r) * hRc
  have hD : (3 - 7 * (R * c) + 4 * ((R * c) ^ 2 + (R * s) ^ 2)) * (2 * r + 1) =
      2 * s ^ 2 * (3 * r + 2) := by
    linear_combination (4 * R ^ 2 * (2 * r + 1) - 2 * (3 * r + 2)) * hcs - (3 * r + 2) / 2 * hr -
      7 / 2 * (2 * r + 1) * hRc + 4 * hR2
  have h3 : 0 < 3 * r + 2 := by linarith [sq_nonneg c]
  rw [div_div, div_eq_div_iff (fun h => by rw [h, zero_mul] at hD; nlinarith [mul_pos hs hs])
    (mul_pos (by linarith) hs).ne']
  linear_combination (-R) * hD

private theorem arg_cCpx231_limits_right {P : ℝ → Prop} (h : ∀ᶠ θ in 𝓝[>] (0 : ℝ), P θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧ ∀ θ ∈ Set.Ioo (0 : ℝ) δ, P θ := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨min u (Real.pi / 6), lt_min hu (by positivity),
    by linarith [min_le_right u (Real.pi / 6), Real.pi_pos],
    fun θ hθ => hsub ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩⟩

private theorem arg_cCpx231_limits_left {P : ℝ → Prop}
    (h : ∀ᶠ θ in 𝓝[<] (Real.pi / 3), P θ) : ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 3 - δ) (Real.pi / 3), P θ := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have hl' : l < Real.pi / 3 := hl
  exact ⟨min (Real.pi / 3 - l) (Real.pi / 6), lt_min (by linarith) (by positivity),
    by linarith [min_le_right (Real.pi / 3 - l) (Real.pi / 6), Real.pi_pos],
    fun θ hθ => hsub ⟨by linarith [hθ.1, min_le_left (Real.pi / 3 - l) (Real.pi / 6)], hθ.2⟩⟩

theorem arg_cCpx231_limits :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) δ, Real.pi / 2 - ε < Complex.arg (complexResidue θ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 3 - δ) (Real.pi / 3), Complex.arg (complexResidue θ) < ε) := by
  have hrc : Continuous realScale := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub
    continuous_const).div_const 2
  set f : ℝ → ℝ := fun θ => complexModulus θ * (2 * realScale θ + 1) / (2 * (3 * realScale θ + 2))
    with hf
  have hfc : ∀ x, Real.cos x ≠ 0 → 3 * realScale x + 2 ≠ 0 → ContinuousAt f x := by
    intro x h1 h2; rw [hf]; unfold complexModulus; fun_prop (disch := simp [*])
  have hkey : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      Complex.arg (complexResidue θ) = Real.arctan (f θ / Real.sin θ) := by
    intro θ hθ
    have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (complexResidue_props hθ).2.1))
    rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg]
    congr 1
    obtain ⟨hre, him⟩ := complexPole_re_im θ
    rw [complexResidue, Complex.div_im, Complex.div_re, ← sub_div, ← add_div,
      div_div_div_cancel_right₀ (Complex.normSq_pos.mpr (complexResidue_props hθ).1).ne']
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, hre, him]
    convert arg_cCpx231_limits_ratio (Real.cos_sq_add_sin_sq θ) (by unfold realScale; ring)
      (complexModulus_mul_cos θ (hθ := hθ)) (sin_pos_231 hθ) using 2 <;> ring
  have hsin : Tendsto (fun θ => (Real.sin θ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact inv_anti₀ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (Real.sin_le hθ.1.le))
      tendsto_inv_nhdsGT_zero
  have htop : Tendsto (fun θ => f θ / Real.sin θ) (𝓝[>] 0) atTop :=
    (Tendsto.pos_mul_atTop (by norm_num [f, complexModulus, realScale])
      ((hfc 0 (by simp) (by norm_num [realScale])).tendsto.mono_left nhdsWithin_le_nhds)
      hsin).congr fun θ => by ring
  have hF3 : ContinuousAt (fun θ => f θ / Real.sin θ) (Real.pi / 3) :=
    (hfc _ (by norm_num) (by norm_num [realScale])).div Real.continuous_sin.continuousAt
      (by norm_num)
  refine ⟨fun ε hε => arg_cCpx231_limits_right ?_, fun ε hε => arg_cCpx231_limits_left ?_⟩
  · filter_upwards [((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      htop).eventually (lt_mem_nhds (by linarith : Real.pi / 2 - ε < Real.pi / 2)),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 3)] with θ h1 h2
    rw [hkey θ h2]; exact h1
  · filter_upwards [((Real.continuous_arctan.continuousAt.comp hF3).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (show Real.arctan (f (Real.pi / 3) /
        Real.sin (Real.pi / 3)) < ε by norm_num [f, complexModulus, realScale, hε])),
      Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 3)] with θ h1 h2
    rw [hkey θ h2]; exact h1

private theorem enumerator_fence_sign {n : ℕ} (hn : 2 ≤ n) (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) (hPsi : phase n θ = (j : ℝ) * Real.pi) :
    0 < (-1 : ℝ) ^ j * (enumerator n).eval (parameter θ) := by
  have hpol := (enumerator_polar_and_op n hθ).1
  have heb_lt : |(realResidue θ / (2 * ‖complexResidue θ‖)) * (complexModulus θ / realScale θ) ^ n|
    < 1 := by
    have hsq := eB_sq_add_eD_sq_lt_one hn hθ
    dsimp only at hsq
    have hsq1 : ((realResidue θ / (2 * ‖complexResidue θ‖)) * (complexModulus θ / realScale θ) ^ n)
      ^ 2 < 1 := by
      nlinarith only [hsq, sq_nonneg ((realResidue θ / (2 * ‖complexResidue θ‖)) * (complexModulus θ
        / realScale θ) ^ n *
        ((complexModulus θ / realScale θ + Real.cos θ) / Real.sin θ))]
    rw [← sq_abs] at hsq1; nlinarith only [hsq1, abs_nonneg ((realResidue θ / (2 * ‖complexResidue
      θ‖)) *
      (complexModulus θ / realScale θ) ^ n)]
  set Amp : ℝ := 2 * ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ n
  have hc_pos : 0 < ‖complexResidue θ‖ := norm_pos_iff.mpr (by
    intro h0; have := (complexResidue_props hθ).2.1; rw [h0, Complex.zero_re] at this; exact
      lt_irrefl 0
      this)
  have hAmp : 0 < Amp := mul_pos (mul_pos (by norm_num) hc_pos) (pow_pos (inv_pos.mpr
    (complexModulus_pos hθ))
    n)
  have herr : |realResidue θ * (-(realScale θ))⁻¹ ^ n| < Amp := by
    have hr0 := (r0_231_mem_Ioo hθ).1
    have hcr_pos : 0 < realResidue θ := by
      unfold realResidue; exact div_pos (by linarith) (by linarith)
    have heq : |realResidue θ * (-(realScale θ))⁻¹ ^ n| =
        Amp * |(realResidue θ / (2 * ‖complexResidue θ‖)) * (complexModulus θ / realScale θ) ^ n| :=
          by
      rw [abs_mul, abs_pow, abs_inv, abs_neg, abs_of_pos hr0, abs_of_pos hcr_pos,
        abs_of_pos (mul_pos (div_pos hcr_pos (by positivity)) (pow_pos (div_pos (complexModulus_pos
          hθ) hr0)
          n))]
      dsimp only [Amp]; rw [div_pow, inv_pow, inv_pow]
      field_simp [hc_pos.ne', (complexModulus_pos hθ).ne', hr0.ne']
    rw [heq]; nlinarith only [heb_lt, hAmp]
  rw [hpol, hPsi, Real.cos_nat_mul_pi]
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hrew : (-1 : ℝ) ^ j * (Amp * (-1 : ℝ) ^ j + realResidue θ * (-(realScale θ))⁻¹ ^ n) =
      Amp + (-1 : ℝ) ^ j * (realResidue θ * (-(realScale θ))⁻¹ ^ n) := by
    rw [mul_add, mul_left_comm, ← sq, hsq, mul_one]
  change 0 < (-1 : ℝ) ^ j * (Amp * (-1 : ℝ) ^ j + realResidue θ * (-(realScale θ))⁻¹ ^ n)
  rw [hrew]
  have habs : |(-1 : ℝ) ^ j * (realResidue θ * (-(realScale θ))⁻¹ ^ n)| < Amp := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herr
  linarith [(abs_lt.mp habs).1]

private noncomputable def upperPhaseInverse (n : ℕ) (y : ℝ) : ℝ :=
  sSup {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ phase n θ ≤ y}

private noncomputable def lowerPhaseInverse (n : ℕ) (y : ℝ) : ℝ :=
  sInf {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ y ≤ phase n θ}

private theorem upperPhaseInverse_fLo231_specs {n : ℕ} (hn : 3 ≤ n) :
    (∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      upperPhaseInverse n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ phase n (upperPhaseInverse n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → upperPhaseInverse n y < θ → y < phase n θ) ∧
    (∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      lowerPhaseInverse n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ phase n (lowerPhaseInverse n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → θ < lowerPhaseInverse n y → phase n θ < y) ∧
    (∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) → lowerPhaseInverse n y ≤ upperPhaseInverse n y)
      ∧
    (∀ {y1 y2 : ℝ}, 0 ≤ y1 → y1 < (n : ℝ) * (Real.pi / 3) →
      0 ≤ y2 → y2 < (n : ℝ) * (Real.pi / 3) → y1 + Real.pi / 2 ≤ y2 → upperPhaseInverse n y1 <
        lowerPhaseInverse n y2) :=
        by
  have hc := phase_continuousOn n
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨δ1, hδ1, hδ1', harg1⟩ := arg_cCpx231_limits.1 (Real.pi / 4) (by positivity)
  set δ0 := min δ1 (Real.pi / (8 * n))
  have hδ0 : 0 < δ0 := lt_min hδ1 (by positivity)
  have hneg : ∀ θ ∈ Set.Ioo 0 δ0, phase n θ < -(Real.pi / 8) := by
    intro θ hθ
    have h1 := harg1 θ ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
    have h2 := hθ.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    unfold phase; linarith
  have hpos : ∀ {y : ℝ}, y < (n : ℝ) * (Real.pi / 3) → ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 3 - δ) (Real.pi / 3), y < phase n θ := by
    intro y hy
    obtain ⟨δ2, hδ2, hδ2', h2⟩ := arg_cCpx231_limits.2 ((n * (Real.pi / 3) - y) / 2) (by linarith)
    refine ⟨min δ2 ((n * (Real.pi / 3) - y) / (2 * n)), lt_min hδ2 (div_pos (by linarith)
      (by positivity)), (min_le_left _ _).trans_lt hδ2', fun θ hθ => ?_⟩
    have h1 := h2 θ ⟨by linarith [hθ.1, min_le_left δ2 ((n * (Real.pi / 3) - y) / (2 * n))], hθ.2⟩
    have h3 : Real.pi / 3 - θ < (n * (Real.pi / 3) - y) / (2 * n) := by
      linarith [hθ.1, min_le_right δ2 ((n * (Real.pi / 3) - y) / (2 * n))]
    rw [lt_div_iff₀ (by positivity)] at h3
    unfold phase; linarith
  have hHi : ∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      upperPhaseInverse n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ phase n (upperPhaseInverse n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → upperPhaseInverse n y < θ → y < phase n θ := by
    intro y hy0 hy1
    obtain ⟨δ, hδ, hδ', hδy⟩ := hpos hy1
    unfold upperPhaseInverse
    set S := {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ phase n θ ≤ y}
    have hmem : δ0 / 2 ∈ S := ⟨⟨by positivity, by linarith [min_le_left δ1 (Real.pi / (8 * n))]⟩,
      by linarith [hneg (δ0 / 2) ⟨by positivity, by linarith⟩, Real.pi_pos]⟩
    have hub : ∀ θ ∈ S, θ ≤ Real.pi / 3 - δ :=
      fun θ hθ => not_lt.mp fun h => (hδy θ ⟨h, hθ.1.2⟩).not_ge hθ.2
    have hgt : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → sSup S < θ → y < phase n θ :=
      fun hθ hlt => not_le.mp fun hle => hlt.not_ge (le_csSup ⟨_, hub⟩ ⟨hθ, hle⟩)
    have hI : sSup S ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨(half_pos hδ0).trans_le
      (le_csSup ⟨_, hub⟩ hmem), (csSup_le ⟨_, hmem⟩ hub).trans_lt (by linarith)⟩
    have hcs := hc.continuousAt (isOpen_Ioo.mem_nhds hI)
    refine ⟨hI, le_antisymm (hcs.continuousWithinAt.closure_le
      (csSup_mem_closure ⟨_, hmem⟩ ⟨_, hub⟩) continuousWithinAt_const fun θ hθ => hθ.2) ?_, hgt⟩
    exact continuousWithinAt_const.closure_le (s := Set.Ioo (sSup S) (Real.pi / 3))
      (by rw [closure_Ioo hI.2.ne]; exact left_mem_Icc.2 hI.2.le) hcs.continuousWithinAt
      fun θ hθ => (hgt ⟨hI.1.trans hθ.1, hθ.2⟩ hθ.1).le
  have hLo : ∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      lowerPhaseInverse n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ phase n (lowerPhaseInverse n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → θ < lowerPhaseInverse n y → phase n θ < y := by
    intro y hy0 hy1
    obtain ⟨δ, hδ, hδ', hδy⟩ := hpos hy1
    unfold lowerPhaseInverse
    set S := {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ y ≤ phase n θ}
    have hmem : Real.pi / 3 - δ / 2 ∈ S :=
      ⟨⟨by linarith, by linarith⟩, (hδy _ ⟨by linarith, by linarith⟩).le⟩
    have hlb : ∀ θ ∈ S, δ0 ≤ θ := fun θ hθ => not_lt.mp fun h =>
      (hneg θ ⟨hθ.1.1, h⟩).not_ge (by linarith [hθ.2, Real.pi_pos])
    have hlt : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → θ < sInf S → phase n θ < y :=
      fun hθ hlt => not_le.mp fun hle => hlt.not_ge (csInf_le ⟨_, hlb⟩ ⟨hθ, hle⟩)
    have hI : sInf S ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨hδ0.trans_le (le_csInf ⟨_, hmem⟩ hlb),
      (csInf_le ⟨_, hlb⟩ hmem).trans_lt (by linarith)⟩
    have hcs := hc.continuousAt (isOpen_Ioo.mem_nhds hI)
    refine ⟨hI, le_antisymm ?_ (continuousWithinAt_const.closure_le
      (csInf_mem_closure ⟨_, hmem⟩ ⟨_, hlb⟩) hcs.continuousWithinAt fun θ hθ => hθ.2), hlt⟩
    exact hcs.continuousWithinAt.closure_le (s := Set.Ioo 0 (sInf S))
      (by rw [closure_Ioo hI.1.ne]; exact right_mem_Icc.2 hI.1.le) continuousWithinAt_const
      fun θ hθ => (hlt ⟨hθ.1, hθ.2.trans hI.2⟩ hθ.2).le
  refine ⟨hHi, hLo, fun hy0 hy1 => not_lt.mp fun h =>
    ((hHi hy0 hy1).2.2 (hLo hy0 hy1).1 h).ne' (hLo hy0 hy1).2.1, ?_⟩
  intro y1 y2 hy1a hy1b hy2a hy2b hgap
  by_contra hle; push Not at hle
  have h1 := hHi hy1a hy1b; have h2 := hLo hy2a hy2b
  have ha1 := complexResidue_props h1.1; have ha2 := complexResidue_props h2.1
  unfold phase at h1 h2
  nlinarith only [h1.2.1, h2.2.1, hle, ha1.2.2.2.2.1, ha2.2.2.2.1, hgap, hn0.le]

private theorem enumerator_exists_trapped_root_sign {a b : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (ha : 0 < (-1 : ℝ) ^ (j - 1) * a) (hb : 0 < (-1 : ℝ) ^ j * b) : b * a < 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by lia⟩
  rw [Nat.add_sub_cancel] at ha; rw [pow_succ] at hb
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] at ha hb <;> nlinarith

private theorem enumerator_exists_trapped_root {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤
  n /
  3) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      upperPhaseInverse n (((j - 1 : ℕ) : ℝ) * Real.pi) < θ ∧
      ((j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3) → θ < lowerPhaseInverse n ((j : ℝ) * Real.pi)) ∧
      ((j - 1 : ℕ) : ℝ) * Real.pi < phase n θ ∧ phase n θ < (j : ℝ) * Real.pi ∧
      (enumerator n).eval (parameter θ) = 0 := by
  obtain ⟨hHi, hLo, -, hHiLo⟩ := upperPhaseInverse_fLo231_specs hn
  have hj' : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hy1 : ((j - 1 : ℕ) : ℝ) * Real.pi < n * (Real.pi / 3) := by
    have : ((3 * j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by lia : 3 * j ≤ n)
    push_cast at this; rw [hj']; nlinarith [Real.pi_pos]
  set u := upperPhaseInverse n (((j - 1 : ℕ) : ℝ) * Real.pi)
  have hsp1 := hHi (by positivity) hy1
  have hs1 := enumerator_fence_sign (by lia) (j - 1) hsp1.1 hsp1.2.1
  have hrc : Continuous realScale := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub
    continuous_const).div_const 2
  have hpc : ContinuousOn parameter (Set.Ioo 0 (Real.pi / 3)) :=
    continuousOn_const.sub (((continuousOn_const.mul hrc.continuousOn).add continuousOn_const).div
      (hrc.continuousOn.pow 3) fun θ hθ => (pow_pos (r0_231_mem_Ioo hθ).1 3).ne')
  have hivt : ∀ b, u < b → b < Real.pi / 3 → ∀ t, parameter b < t → t < parameter u →
      (enumerator n).eval t = 0 → ∃ θ ∈ Set.Ioo u b, (enumerator n).eval (parameter θ) = 0 := by
    intro b hb1 hb2 t h1 h2 h3
    obtain ⟨θ, hθ, hθt⟩ := intermediate_value_Ioo' hb1.le
      (hpc.mono (Set.Icc_subset_Ioo hsp1.1.1 hb2)) ⟨h1, h2⟩
    exact ⟨θ, hθ, hθt ▸ h3⟩
  by_cases hlt : (j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3)
  · have hsp2 := hLo (by positivity) hlt
    have hab := hHiLo (by positivity) hy1 (by positivity) hlt (by rw [hj']; linarith [Real.pi_pos])
    obtain ⟨t, ht, ht0⟩ := exists_root_Ioo_of_sign_change (parameter_strictAntiOn hsp1.1 hsp2.1 hab)
      (enumerator_exists_trapped_root_sign hj1 hs1
        (enumerator_fence_sign (by lia) j hsp2.1 hsp2.2.1))
    obtain ⟨θ, hθ, h0⟩ := hivt _ hab hsp2.1.2 t ht.1 ht.2 ht0
    have hθI : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨hsp1.1.1.trans hθ.1, hθ.2.trans hsp2.1.2⟩
    exact ⟨θ, hθI, hθ.1, fun _ => hθ.2, hsp1.2.2 hθI hθ.1, hsp2.2.2 hθI hθ.2, h0⟩
  have hn3 : n = 3 * j := by
    have : (n : ℝ) ≤ 3 * j := by nlinarith [Real.pi_pos]
    have : n ≤ 3 * j := by exact_mod_cast this
    lia
  obtain ⟨hdeg, hlc, -⟩ := enumerator_deg_lc_eval0 n
  obtain ⟨M, hM, hMs⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (parameter u)
  rw [hdeg, show n / 3 = j by lia] at hMs
  obtain ⟨t, ht, ht0⟩ := exists_root_Ioo_of_sign_change hM
    (enumerator_exists_trapped_root_sign hj1 hs1 hMs)
  have hM0 : M < 0 := hM.trans (by linarith [parameter_lt hsp1.1])
  have hval : realScale (Real.pi / 3) = 0 := by norm_num [realScale, Real.cos_pi_div_three]
  have h0 : Tendsto realScale (𝓝[<] (Real.pi / 3)) (𝓝 0) := by
    simpa only [hval] using (hrc.tendsto (Real.pi / 3)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[<] (Real.pi / 3), parameter θ < M ∧ θ ∈ Set.Ioo u (Real.pi / 3) := by
    filter_upwards [h0.eventually (gt_mem_nhds (one_div_pos.2 (by linarith : (0 : ℝ) < 1 - M))),
      Ioo_mem_nhdsLT hsp1.1.2] with θ h1 h2
    obtain ⟨hr, hr1⟩ := r0_231_mem_Ioo ⟨hsp1.1.1.trans h2.1, h2.2⟩
    rw [lt_div_iff₀ (by linarith)] at h1
    refine ⟨?_, h2⟩
    unfold parameter complement
    rw [sub_lt_comm, lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h1 (pow_pos hr 2), mul_pos hr (sub_pos.2 hr1)]
  obtain ⟨θ2, hθ2M, hθ2⟩ := hev.exists
  obtain ⟨θ, hθ, h0⟩ := hivt θ2 hθ2.1 hθ2.2 t (hθ2M.trans ht.1) ht.2 ht0
  have hθI : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨hsp1.1.1.trans hθ.1, hθ.2.trans hθ2.2⟩
  refine ⟨θ, hθI, hθ.1, fun h => (hlt h).elim, hsp1.2.2 hθI hθ.1, ?_, h0⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  unfold phase
  rw [show (n : ℝ) = 3 * j by exact_mod_cast hn3]
  nlinarith [mul_pos hj0 (sub_pos.2 hθI.2), (complexResidue_props hθI).2.2.2.1]

private theorem enumerator_strictMono_roots_eq {P : Polynomial ℝ} (hP : P ≠ 0)
    {r1 r2 : Fin P.natDegree → ℝ} (hm1 : StrictMono r1) (hm2 : StrictMono r2)
    (he1 : ∀ i, P.eval (r1 i) = 0) (he2 : ∀ i, P.eval (r2 i) = 0) : r1 = r2 := by
  apply List.ofFn_injective
  rw [List.ofFn_eq_map, List.ofFn_eq_map,
    ← Polynomial.roots_sort_eq_of_isRoot hP rfl r1 he1 hm1,
    ← Polynomial.roots_sort_eq_of_isRoot hP rfl r2 he2 hm2]

/-- Choose one root angle in each certified phase interval. -/
private noncomputable def rootAngle {n : ℕ} (hn : 3 ≤ n) :
    (j : ℕ) → 1 ≤ j → j ≤ n / 3 → ℝ :=
    fun j hj1 hjd => Classical.choose (enumerator_exists_trapped_root hn j hj1 hjd)

/-- The selected angle satisfies the two phase fences and vanishes in the enumerator. -/
private theorem rootAngle_spec {n : ℕ} (hn : 3 ≤ n) : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ n / 3),
      rootAngle hn j hj1 hjd ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧
      upperPhaseInverse n (((j - 1 : ℕ) : ℝ) * Real.pi) < rootAngle hn j hj1 hjd ∧
      (∀ _ : (j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3),
        rootAngle hn j hj1 hjd < lowerPhaseInverse n ((j : ℝ) * Real.pi)) ∧
      ((j - 1 : ℕ) : ℝ) * Real.pi < phase n (rootAngle hn j hj1 hjd) ∧
      phase n (rootAngle hn j hj1 hjd) < (j : ℝ) * Real.pi ∧
      (enumerator n).eval (parameter (rootAngle hn j hj1 hjd)) = 0 :=
    fun j hj1 hjd => Classical.choose_spec (enumerator_exists_trapped_root hn j hj1 hjd)

/-- Disjoint phase fences order the selected angles strictly. -/
private theorem rootAngle_strictMono {n : ℕ} (hn : 3 ≤ n) :
    ∀ (j1 j2 : ℕ) (h1a : 1 ≤ j1) (h1b : j1 ≤ n / 3) (h2a : 1 ≤ j2) (h2b : j2 ≤ n / 3),
      j1 < j2 → rootAngle hn j1 h1a h1b < rootAngle hn j2 h2a h2b := by
  rcases upperPhaseInverse_fLo231_specs hn with ⟨_, _, hfLo_le_fHi, _⟩
  have hstep : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j + 1 ≤ n / 3),
      rootAngle hn j hj1 (by lia) < rootAngle hn (j + 1) (by lia) hjd := by
    intro j hj1 hjd
    have hlt_n : (j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3) := by
      have : 3 * j < n := by lia
      have hcast : ((3 * j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast this
      push_cast at hcast; nlinarith only [hcast, Real.pi_pos]
    have h1 := (rootAngle_spec hn j hj1 (by lia)).2.2.1 hlt_n
    have h2 := hfLo_le_fHi (by positivity) hlt_n
    have h3 := (rootAngle_spec hn (j + 1) (by lia) hjd).2.1
    simp only [Nat.add_sub_cancel] at h3; linarith
  intro j1 j2 h1a h1b h2a h2b hlt
  induction j2 with
  | zero => lia
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact hstep j1 h1a h2b
    · exact lt_trans (ih (by lia) (by lia) hlt') (hstep k (by lia) h2b)

/-- The polar formula and Bernstein bound determine the sign at a trapped root. -/
private theorem enumerator_root_sign {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (hj1 : 1 ≤ j)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3))
    (hlo : ((j - 1 : ℕ) : ℝ) * Real.pi < phase n θ)
    (hhi : phase n θ < (j : ℝ) * Real.pi)
    (hBr : (enumerator n).eval (parameter θ) = 0) :
    0 < (-1 : ℝ) ^ j * (enumerator (n + 1)).eval (parameter θ) := by
  have hpol := enumerator_polar_and_op n hθ
  set Amp : ℝ := 2 * ‖complexResidue θ‖ * (complexModulus θ)⁻¹ ^ n
  have hc_pos : 0 < ‖complexResidue θ‖ := norm_pos_iff.mpr (by
    intro h0; have := (complexResidue_props hθ).2.1; rw [h0, Complex.zero_re] at this; exact
      lt_irrefl
      0 this)
  have hAmp : 0 < Amp := mul_pos (mul_pos (by norm_num) hc_pos) (pow_pos (inv_pos.mpr
    (complexModulus_pos
    hθ)) n)
  set eB231 : ℝ := (realResidue θ / (2 * ‖complexResidue θ‖)) * (complexModulus θ / realScale θ)
    ^ n
  set eD231 : ℝ := eB231 * ((complexModulus θ / realScale θ + Real.cos θ) / Real.sin θ)
  have hr0 := (r0_231_mem_Ioo hθ).1
  have hcr_pos : 0 < realResidue θ := by
    unfold realResidue; exact div_pos (by linarith) (by linarith)
  have hrem_abs : |realResidue θ * (-(realScale θ))⁻¹ ^ n| = Amp * eB231 := by
    rw [abs_mul, abs_pow, abs_inv, abs_neg, abs_of_pos hr0, abs_of_pos hcr_pos]
    dsimp only [Amp, eB231]; rw [div_pow, inv_pow, inv_pow]
    field_simp [hc_pos.ne', (complexModulus_pos hθ).ne', hr0.ne']
  have hcos_eq : |Real.cos (phase n θ)| = eB231 := by
    have h0 : Amp * Real.cos (phase n θ) = -(realResidue θ * (-(realScale θ))⁻¹ ^ n) := by
      linarith [hpol.1, hBr]
    have h1 := congrArg abs h0
    rw [abs_mul, abs_of_pos hAmp, abs_neg, hrem_abs] at h1
    exact mul_left_cancel₀ hAmp.ne' h1
  have hsin_sign : 0 < (-1 : ℝ) ^ (j - 1) * Real.sin (phase n θ) := by
    have hshift : phase n θ - ((j - 1 : ℕ) : ℝ) * Real.pi ∈ Set.Ioo (0 : ℝ) Real.pi := by
      have hsub : (j : ℝ) * Real.pi - ((j - 1 : ℕ) : ℝ) * Real.pi = Real.pi := by
        rw [Nat.cast_sub hj1]; push_cast; ring
      exact ⟨by linarith [hlo], by linarith [hhi]⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi hshift.1 hshift.2
    have hsin_eq : Real.sin (phase n θ - ((j - 1 : ℕ) : ℝ) * Real.pi) =
        (-1 : ℝ) ^ (j - 1) * Real.sin (phase n θ) := by
      rw [Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero, mul_comm]
    rwa [hsin_eq] at hs
  have hsin_sq : ((-1 : ℝ) ^ (j - 1) * Real.sin (phase n θ)) ^ 2 = 1 - eB231 ^ 2 := by
    have hunit : ((-1 : ℝ) ^ (j - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [mul_pow, hunit, one_mul, ← hcos_eq, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (phase n θ)]
  have hbern : eB231 ^ 2 + eD231 ^ 2 < 1 := eB_sq_add_eD_sq_lt_one (by lia : 2 ≤ n) hθ
  have heD_nn : 0 ≤ eD231 := by
    dsimp only [eD231, eB231]
    have h1 : 0 ≤ realResidue θ / (2 * ‖complexResidue θ‖) * (complexModulus θ / realScale θ) ^
      n :=
      mul_nonneg (div_nonneg hcr_pos.le (by positivity)) (pow_nonneg (div_nonneg
        (complexModulus_pos
        hθ).le hr0.le) n)
    have h2 : 0 ≤ (complexModulus θ / realScale θ + Real.cos θ) / Real.sin θ :=
      div_nonneg (add_nonneg (div_nonneg (complexModulus_pos hθ).le hr0.le) (by linarith
        [(cos_mem_Ioo_231
        hθ).1]))
        (sin_pos_231 hθ).le
    exact mul_nonneg h1 h2
  have hsin_gt : eD231 < (-1 : ℝ) ^ (j - 1) * Real.sin (phase n θ) := by
    have hsq_lt : eD231 ^ 2 < ((-1 : ℝ) ^ (j - 1) * Real.sin (phase n θ)) ^ 2 := by linarith
    nlinarith only [hsq_lt, heD_nn, hsin_sign]
  have hop := hpol.2
  rw [hBr, mul_zero, sub_zero] at hop
  have hpow_j : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
    have : j = (j - 1) + 1 := by lia
    conv_lhs => rw [this, pow_succ]
    ring
  have hop_mul : (-1 : ℝ) ^ j * (complexModulus θ * (enumerator (n + 1)).eval (parameter θ) /
    Real.sin θ) =
      Amp * ((-1 : ℝ) ^ (j - 1) * Real.sin (phase n θ)) +
        (-1 : ℝ) ^ (j - 1) * (realResidue θ * (-(realScale θ))⁻¹ ^ n * ((complexModulus θ /
          realScale θ + Real.cos θ)
          / Real.sin θ)) := by
    rw [hop, hpow_j]; dsimp only [Amp]; ring
  have hremD : |(-1 : ℝ) ^ (j - 1) * (realResidue θ * (-(realScale θ))⁻¹ ^ n *
      ((complexModulus θ / realScale θ + Real.cos θ) / Real.sin θ))| = Amp * eD231 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, hrem_abs,
      abs_of_pos (div_pos (add_pos (div_pos (complexModulus_pos hθ) hr0) (by linarith
        [(cos_mem_Ioo_231
        hθ).1]))
        (sin_pos_231 hθ))]
    dsimp only [eD231]; ring
  have hop_pos : 0 < (-1 : ℝ) ^ j * (complexModulus θ * (enumerator (n + 1)).eval (parameter θ)
    / Real.sin θ) := by
    rw [hop_mul]
    have hlb : -(Amp * eD231) ≤ (-1 : ℝ) ^ (j - 1) *
        (realResidue θ * (-(realScale θ))⁻¹ ^ n * ((complexModulus θ / realScale θ + Real.cos θ)
          / Real.sin θ)) := by
      linarith [(abs_le.mp (le_of_eq hremD)).1]
    nlinarith only [hlb, hsin_gt, hAmp]
  have hfac_pos : 0 < complexModulus θ / Real.sin θ := div_pos (complexModulus_pos hθ)
    (sin_pos_231 hθ)
  have hrew : (-1 : ℝ) ^ j * (complexModulus θ * (enumerator (n + 1)).eval (parameter θ) /
    Real.sin θ) =
      (complexModulus θ / Real.sin θ) * ((-1 : ℝ) ^ j * (enumerator (n + 1)).eval (parameter θ))
        := by ring
  rw [hrew] at hop_pos
  exact pos_of_mul_pos_right hop_pos hfac_pos.le

/-- Complete root characterization & strict consecutive interlacing for `enumerator n` (`n ≥ 3`). -/
theorem enumerator_roots_and_interlacing {n : ℕ} (hn : 3 ≤ n) :
    HasSimpleNegativeRoots (enumerator n) ∧
    (∀ r : ℝ, (enumerator n).eval r = 0 → r < -(5 / 27 : ℝ)) ∧
    StrictInterlaces (enumerator n) (enumerator (n + 1)) := by
  have hdeg_n := enumerator_deg_lc_eval0 n
  have hdeg_n1 := enumerator_deg_lc_eval0 (n + 1)
  let thOf := rootAngle hn
  have hth_spec := rootAngle_spec hn
  have hth_mono := rootAngle_strictMono hn
  let r0 : Fin (enumerator n).natDegree → ℝ := fun i =>
    parameter (thOf (n / 3 - i.val) (by have := hdeg_n.1; have := i.isLt; lia) (by lia))
  have hr0_mono : StrictMono r0 := fun a b hab => by
    have ha := a.isLt; have hb := b.isLt; have hdn := hdeg_n.1
    exact parameter_strictAntiOn
      (hth_spec (n / 3 - b.val) (by lia) (by lia)).1
      (hth_spec (n / 3 - a.val) (by lia) (by lia)).1
      (hth_mono (n / 3 - b.val) (n / 3 - a.val) (by lia) (by lia) (by lia) (by lia) (by lia))
  have hr0_prop : ∀ i : Fin (enumerator n).natDegree, r0 i < -(5 / 27 : ℝ) ∧ (enumerator n).eval (r0
    i) = 0 :=
    by
    intro i; have hi := i.isLt; have hdn := hdeg_n.1
    exact ⟨parameter_lt (hth_spec (n / 3 - i.val) (by lia) (by lia)).1,
      (hth_spec (n / 3 - i.val) (by lia) (by lia)).2.2.2.2.2⟩
  have hsimple : HasSimpleNegativeRoots (enumerator n) :=
    ⟨hdeg_n.2.1, r0, hr0_mono, fun i => ⟨by linarith [(hr0_prop i).1], (hr0_prop i).2⟩⟩
  have hP0 : enumerator n ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hdeg_n; exact lt_irrefl 0 hdeg_n.2.1
  have hall_lt : ∀ r : ℝ, (enumerator n).eval r = 0 → r < -(5 / 27 : ℝ) := by
    intro r hr
    have hmem : r ∈ (enumerator n).roots.toFinset := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots
      hP0).mpr hr)
    have hEq : Finset.univ.image r0 = (enumerator n).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hr0_prop i).2)
      · rw [Finset.card_image_of_injective _ hr0_mono.injective, Finset.card_univ, Fintype.card_fin]
        exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    rw [← hEq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
    exact (hr0_prop i).1
  have hinter : StrictInterlaces (enumerator n) (enumerator (n + 1)) := by
    refine (strictInterlaces_and_simpleNeg_of_root_signs hsimple hdeg_n1.2.1 hdeg_n1.2.2 ?_ ?_).2
    · rw [hdeg_n.1, hdeg_n1.1]; lia
    · intro rf hrf_mono hrf_eval i
      rw [enumerator_strictMono_roots_eq hP0 hrf_mono hr0_mono hrf_eval (fun k => (hr0_prop k).2)]
      have hi := i.isLt; have hdn := hdeg_n.1
      set j : ℕ := n / 3 - i.val
      have hj1 : 1 ≤ j := by lia
      have hjd : j ≤ n / 3 := by lia
      set θ : ℝ := thOf j hj1 hjd
      have hsp := hth_spec j hj1 hjd
      have hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := hsp.1
      have hBr : (enumerator n).eval (parameter θ) = 0 := hsp.2.2.2.2.2
      have hj_eq : (enumerator n).natDegree - i.val = j := by dsimp only [j]; lia
      rw [hj_eq]
      exact enumerator_root_sign hn j hj1 hθ hsp.2.2.2.1 hsp.2.2.2.2.1 hBr
  exact ⟨hsimple, hall_lt, hinter⟩


end RealRooted.BigDescents231321
