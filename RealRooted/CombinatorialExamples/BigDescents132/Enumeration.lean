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

public import RealRooted.CombinatorialExamples.BigDescents132.Permutations
public import RealRooted.CombinatorialExamples.BigDescents132.RootProperties

/-!
# Permutation decomposition and positive recurrences

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Finset _root_.Polynomial

/-! ### 1. Reverse-Complement `bdes`-Invariance (`[ERZ26]` §1) -/

theorem revComp_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    revComp π i = (π i.rev).rev := rfl

theorem revComp_involutive {n : ℕ} : Function.Involutive (@revComp n) := by
  intro π
  ext i
  simp [revComp_apply, Fin.rev_rev]

theorem revComp_revComp {n : ℕ} (π : Equiv.Perm (Fin n)) : revComp (revComp π) = π :=
  revComp_involutive π

theorem revComp_injective {n : ℕ} : Function.Injective (@revComp n) :=
  revComp_involutive.injective

theorem revComp_pat123 : revComp pat123 = pat123 := by decide
theorem revComp_pat321 : revComp pat321 = pat321 := by decide
theorem revComp_pat132 : revComp pat132 = pat213 := by decide
theorem revComp_pat213 : revComp pat213 = pat132 := by decide
theorem revComp_pat231 : revComp pat231 = pat312 := by decide
theorem revComp_pat312 : revComp pat312 = pat231 := by decide

theorem bdes_revComp {n : ℕ} (π : Equiv.Perm (Fin n)) : bdes (revComp π) = bdes π := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold bdes
    refine Finset.card_bij (fun k _ => k.rev) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have h1 : (k.succ).rev = k.rev.castSucc := by ext; simp [Fin.val_rev]
      have h2 : (k.castSucc).rev = k.rev.succ := by ext; simp [Fin.val_rev]; lia
      rw [revComp_apply, revComp_apply, h1, h2] at hk
      simp only [Fin.val_rev] at hk
      lia
    · intro a _ b _ hab
      exact Fin.rev_injective hab
    · intro k hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have h1 : (k.rev.succ).rev = k.castSucc := by ext; simp [Fin.val_rev]; lia
      have h2 : (k.rev.castSucc).rev = k.succ := by ext; simp [Fin.val_rev]; lia
      rw [revComp_apply, revComp_apply, h1, h2]
      simp only [Fin.val_rev]
      lia

theorem containsPat_revComp_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    ContainsPat (revComp σ) (revComp π) ↔ ContainsPat σ π := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i => (f i.rev).rev, fun a b hab => Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab)),
      ?_⟩
    intro i j
    have h1 := hord j.rev i.rev
    simp only [revComp_apply, Fin.rev_rev, Fin.rev_lt_rev] at h1
    exact h1
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i => (f i.rev).rev, fun a b hab => Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab)),
      ?_⟩
    intro i j
    have h1 := hord j.rev i.rev
    simp only [revComp_apply, Fin.rev_rev, Fin.rev_lt_rev]
    exact h1

theorem avoidsPat_revComp_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    AvoidsPat (revComp σ) (revComp π) ↔ AvoidsPat σ π :=
  not_congr (containsPat_revComp_iff σ π)

theorem avoidsSet_revComp_iff {m n : ℕ} (pats : Finset (Equiv.Perm (Fin m)))
    (π : Equiv.Perm (Fin n)) :
    AvoidsSet pats π ↔ AvoidsSet (pats.image revComp) (revComp π) := by
  constructor
  · intro h τ hτ
    rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
    exact (avoidsPat_revComp_iff σ π).mpr (h σ hσ)
  · intro h σ hσ
    exact (avoidsPat_revComp_iff σ π).mp (h (revComp σ) (Finset.mem_image_of_mem revComp hσ))

theorem bigDescentPoly_image_revComp {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    bigDescentPoly n (pats.image revComp) = bigDescentPoly n pats := by
  unfold bigDescentPoly avoidingPerms
  refine Finset.sum_bij (fun π _ => revComp π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    have := (avoidsSet_revComp_iff pats (revComp π)).mpr
    rw [revComp_revComp] at this
    exact this hπ
  · intro a _ b _ hab
    exact revComp_injective hab
  · intro π hπ
    refine ⟨revComp π, ?_, revComp_revComp π⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact (avoidsSet_revComp_iff pats π).mp hπ
  · intro π _
    rw [bdes_revComp]

theorem bigDescentPoly_pat213_eq (n : ℕ) :
    bigDescentPoly n {pat213} = bigDescentPoly n {pat132} := by
  have h : ({pat132} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat213} := by
    simp [revComp_pat132]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat312_321_eq (n : ℕ) :
    bigDescentPoly n {pat312, pat321} = bigDescentPoly n {pat231, pat321} := by
  have h : ({pat231, pat321} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat312, pat321} := by
    simp [revComp_pat231, revComp_pat321]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat132_312_eq (n : ℕ) :
    bigDescentPoly n {pat132, pat312} = bigDescentPoly n {pat213, pat231} := by
  have h : ({pat213, pat231} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat132, pat312} := by
    simp [revComp_pat213, revComp_pat231]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat123_312_eq (n : ℕ) :
    bigDescentPoly n {pat123, pat312} = bigDescentPoly n {pat123, pat231} := by
  have h : ({pat123, pat231} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat123, pat312} := by
    simp [revComp_pat123, revComp_pat231]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat213_321_eq (n : ℕ) :
    bigDescentPoly n {pat213, pat321} = bigDescentPoly n {pat132, pat321} := by
  have h : ({pat132, pat321} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat213, pat321} := by
    simp [revComp_pat132, revComp_pat321]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat123_213_eq (n : ℕ) :
    bigDescentPoly n {pat123, pat213} = bigDescentPoly n {pat123, pat132} := by
  have h : ({pat123, pat132} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat123, pat213} := by
    simp [revComp_pat123, revComp_pat132]
  rw [← h, bigDescentPoly_image_revComp]

/-! ### 2. Structural Root, Splitting & Unified Interlacing Criteria -/

/-! ### 3. Direct `Equiv.Perm (Fin n)` Decomposition for `Π = {132}` (`[ERZ26]` Lemma 2.2) -/

/-- Convenience alias `B_n(t; 132)`. -/
noncomputable def b132 (n : ℕ) : Polynomial ℝ :=
  bigDescentPoly n {pat132}

/-- Permutations in `𝔖_n(132)` starting with the maximum element (`π 0 = n - 1`). -/
noncomputable def avoiding132StartMax : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | m + 1 => (avoidingPerms (m + 1) {pat132}).filter (fun π => π 0 = Fin.last m)

/-- Distribution polynomial `Bbar_n(t; 132)` over `𝔖_n(132)` starting with `n`. -/
noncomputable def bbar132 (n : ℕ) : Polynomial ℝ :=
  ∑ π ∈ avoiding132StartMax n, Polynomial.X ^ (bdes π)

/-- Complementary polynomial `C_n(t; 132) = B_n - Bbar_n` (permutations NOT starting with `n`). -/
noncomputable def bnot132 (n : ℕ) : Polynomial ℝ :=
  ∑ π ∈ (avoidingPerms n {pat132}) \ avoiding132StartMax n, Polynomial.X ^ (bdes π)

theorem b132_eq_Bbar_add_Bnot (n : ℕ) : b132 n = bbar132 n + bnot132 n := by
  unfold b132 bigDescentPoly bbar132 bnot132
  have hsub : avoiding132StartMax n ⊆ avoidingPerms n {pat132} := by
    cases n with
    | zero => exact Finset.empty_subset _
    | succ m => exact Finset.filter_subset _ _
  rw [add_comm, Finset.sum_sdiff hsub]

theorem avoidsPat132_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsPat pat132 π ↔
    ∀ i j k : Fin n, i < j → j < k → ¬ (π i < π k ∧ π k < π j) := by
  unfold AvoidsPat ContainsPat
  constructor
  · intro h i j k hij hjk ⟨hik, hkj⟩
    apply h
    let f : Fin 3 → Fin n := ![i, j, k]
    refine ⟨f, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp_all only [not_exists, not_and, not_forall, Fin.zero_eta, Fin.isValue,
        lt_self_iff_false,
      Fin.mk_one, zero_lt_one, Matrix.cons_val_zero, Matrix.cons_val_one, f, Fin.reduceFinMk,
      Fin.reduceLT, Matrix.cons_val, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd, Fin.reduceEq]
      exact lt_trans hij hjk
    · intro a b
      fin_cases a <;> fin_cases b <;>
        simp only [pat132, Fin.isValue, Fin.zero_eta, Equiv.swap_apply_def, zero_ne_one, ↓reduceIte,
      Fin.reduceEq, lt_self_iff_false, Matrix.cons_val_zero, f, Fin.mk_one,
      Fin.reduceLT, Matrix.cons_val_one, true_iff, Fin.reduceFinMk,
      zero_lt_one, Matrix.cons_val, not_lt_zero, false_iff, not_lt, Fin.lt_one_iff, Nat.reduceAdd]
      · exact lt_trans hik hkj
      · exact hik
      · exact le_of_lt (lt_trans hik hkj)
      · exact le_of_lt hkj
      · exact le_of_lt hik
      · exact hkj
  · rintro h ⟨f, hf, hord⟩
    exact h (f 0) (f 1) (f 2) (hf (by decide)) (hf (by decide))
      ⟨(hord 0 2).mp (by decide), (hord 2 1).mp (by decide)⟩

theorem bdes_eq_card_range {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    bdes σ = ((Finset.range (m - 1)).filter fun j =>
      if h : j + 1 < m then (σ ⟨j + 1, h⟩).val + 1 < (σ ⟨j, by lia⟩).val else False).card := by
  cases m with
  | zero => simp [bdes]
  | succ k =>
    unfold bdes
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Nat.add_sub_cancel] at hj ⊢
      refine ⟨j.isLt, ?_⟩
      split_ifs with h
      · exact hj
      · lia
    · intro a _ b _ hab; exact Fin.ext hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel] at hj
      refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 := hj.2
      split_ifs at h2
      exact h2

/-- Explicit gluing `π = σ · n · τ` placing the maximum element at position `k : Fin (n + 1)`,
    values `{n - k, …, n - 1}` via `σ` to the left, and `{0, …, n - k - 1}` via `τ` to the right. -/
def glue132 (n : ℕ) (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if h1 : i.val < k.val then
      ⟨(n - k.val) + (σ ⟨i.val, h1⟩).val, by have := (σ ⟨i.val, h1⟩).isLt; lia⟩
    else if h2 : i.val = k.val then
      Fin.last n
    else
      ⟨(τ ⟨i.val - (k.val + 1), by lia⟩).val, by
        have := (τ ⟨i.val - (k.val + 1), by lia⟩).isLt
        lia⟩
  invFun v :=
    if h1 : v.val < n - k.val then
      ⟨k.val + 1 + (τ.symm ⟨v.val, h1⟩).val, by
        have := (τ.symm ⟨v.val, h1⟩).isLt
        lia⟩
    else if h2 : v.val = n then
      k
    else
      ⟨(σ.symm ⟨v.val - (n - k.val), by lia⟩).val, by
        have := (σ.symm ⟨v.val - (n - k.val), by lia⟩).isLt
        lia⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < k.val
    · simp only [h1, ↓reduceDIte]
      have hσ := (σ ⟨i.val, h1⟩).isLt
      have hn1 : ¬ (n - k.val) + (σ ⟨i.val, h1⟩).val < n - k.val := by lia
      have hn2 : ¬ (n - k.val) + (σ ⟨i.val, h1⟩).val = n := by lia
      simp only [hn1, hn2, ↓reduceDIte]
      have hsub : (⟨(n - k.val) + (σ ⟨i.val, h1⟩).val - (n - k.val), by lia⟩ : Fin k.val) =
          σ ⟨i.val, h1⟩ := by ext; simp
      rw [hsub, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val = k.val
      · simp only [h2, ↓reduceDIte, Fin.val_last]
        have hn1 : ¬ n < n - k.val := by lia
        simp only [hn1, ↓reduceDIte]
      · simp only [h2, ↓reduceDIte]
        have hτ := (τ ⟨i.val - (k.val + 1), by lia⟩).isLt
        simp only [hτ, ↓reduceDIte]
        have hsub : (⟨(τ ⟨i.val - (k.val + 1), by lia⟩).val, hτ⟩ : Fin (n - k.val)) =
            τ ⟨i.val - (k.val + 1), by lia⟩ := by ext; rfl
        rw [hsub, Equiv.symm_apply_apply]; dsimp; lia
  right_inv v := by
    ext
    dsimp only
    by_cases h1 : v.val < n - k.val
    · simp only [h1, ↓reduceDIte]
      have hτ := (τ.symm ⟨v.val, h1⟩).isLt
      have hn1 : ¬ k.val + 1 + (τ.symm ⟨v.val, h1⟩).val < k.val := by lia
      have hn2 : ¬ k.val + 1 + (τ.symm ⟨v.val, h1⟩).val = k.val := by lia
      simp only [hn1, hn2, ↓reduceDIte]
      have hsub : (⟨k.val + 1 + (τ.symm ⟨v.val, h1⟩).val - (k.val + 1), by lia⟩ : Fin (n - k.val)) =
          τ.symm ⟨v.val, h1⟩ := by ext; simp
      rw [hsub, Equiv.apply_symm_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : v.val = n
      · simp only [h2, ↓reduceDIte]
        simp only [lt_irrefl, ↓reduceDIte, Fin.val_last]
      · simp only [h2, ↓reduceDIte]
        have hσ := (σ.symm ⟨v.val - (n - k.val), by lia⟩).isLt
        simp only [hσ, ↓reduceDIte]
        have hsub : (⟨(σ.symm ⟨v.val - (n - k.val), by lia⟩).val, hσ⟩ : Fin k.val) =
            σ.symm ⟨v.val - (n - k.val), by lia⟩ := by ext; rfl
        rw [hsub, Equiv.apply_symm_apply]; dsimp; lia

theorem glue132_apply_lt {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) (i : Fin (n + 1)) (hi : i.val < k.val) :
    (glue132 n k σ τ i).val = (n - k.val) + (σ ⟨i.val, hi⟩).val := by
  dsimp only [glue132, Equiv.coe_fn_mk]
  split_ifs
  rfl

theorem glue132_apply_eq {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    glue132 n k σ τ k = Fin.last n := by
  ext; dsimp only [glue132, Equiv.coe_fn_mk]; split_ifs <;> [lia; rfl; lia]

theorem glue132_apply_gt {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) (i : Fin (n + 1)) (hi : k.val < i.val) :
    (glue132 n k σ τ i).val = (τ ⟨i.val - (k.val + 1), by lia⟩).val := by
  dsimp only [glue132, Equiv.coe_fn_mk]
  split_ifs <;> [lia; lia; rfl]

theorem avoidsPat132_glue132_iff {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    AvoidsPat pat132 (glue132 n k σ τ) ↔ AvoidsPat pat132 σ ∧ AvoidsPat pat132 τ := by
  rw [avoidsPat132_iff, avoidsPat132_iff, avoidsPat132_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b c hab hbc ⟨hac, hcb⟩
      refine h ⟨a.val, by lia⟩ ⟨b.val, by lia⟩ ⟨c.val, by lia⟩ hab hbc ?_
      have ea := glue132_apply_lt k σ τ ⟨a.val, by lia⟩ a.isLt
      have eb := glue132_apply_lt k σ τ ⟨b.val, by lia⟩ b.isLt
      have ec := glue132_apply_lt k σ τ ⟨c.val, by lia⟩ c.isLt
      change (glue132 n k σ τ ⟨a.val, _⟩).val < (glue132 n k σ τ ⟨c.val, _⟩).val ∧
        (glue132 n k σ τ ⟨c.val, _⟩).val < (glue132 n k σ τ ⟨b.val, _⟩).val
      rw [ea, eb, ec]; dsimp only
      have eqA : (⟨a.val, a.isLt⟩ : Fin k.val) = a := Fin.eta a a.isLt
      have eqB : (⟨b.val, b.isLt⟩ : Fin k.val) = b := Fin.eta b b.isLt
      have eqC : (⟨c.val, c.isLt⟩ : Fin k.val) = c := Fin.eta c c.isLt
      rw [eqA, eqB, eqC]
      exact ⟨by have : (σ a).val < (σ c).val := hac; lia,
             by have : (σ c).val < (σ b).val := hcb; lia⟩
    · intro a b c hab hbc ⟨hac, hcb⟩
      refine h ⟨k.val + 1 + a.val, by lia⟩ ⟨k.val + 1 + b.val, by lia⟩
        ⟨k.val + 1 + c.val, by lia⟩ (Fin.mk_lt_mk.mpr (by lia))
        (Fin.mk_lt_mk.mpr (by lia)) ?_
      have ea := glue132_apply_gt k σ τ ⟨k.val + 1 + a.val, by lia⟩ (by dsimp; lia)
      have eb := glue132_apply_gt k σ τ ⟨k.val + 1 + b.val, by lia⟩ (by dsimp; lia)
      have ec := glue132_apply_gt k σ τ ⟨k.val + 1 + c.val, by lia⟩ (by dsimp; lia)
      change (glue132 n k σ τ ⟨k.val + 1 + a.val, _⟩).val < (glue132 n k σ τ ⟨k.val + 1 + c.val,
        _⟩).val ∧
        (glue132 n k σ τ ⟨k.val + 1 + c.val, _⟩).val < (glue132 n k σ τ ⟨k.val + 1 + b.val, _⟩).val
      rw [ea, eb, ec]
      have eqA : (⟨k.val + 1 + a.val - (k.val + 1), by lia⟩ : Fin (n - k.val)) = a := by ext; simp
      have eqB : (⟨k.val + 1 + b.val - (k.val + 1), by lia⟩ : Fin (n - k.val)) = b := by ext; simp
      have eqC : (⟨k.val + 1 + c.val - (k.val + 1), by lia⟩ : Fin (n - k.val)) = c := by ext; simp
      rw [eqA, eqB, eqC]
      exact ⟨hac, hcb⟩
  · rintro ⟨hσ, hτ⟩ a b c hab hbc ⟨hac, hcb⟩
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hac' : (glue132 n k σ τ a).val < (glue132 n k σ τ c).val := hac
    have hcb' : (glue132 n k σ τ c).val < (glue132 n k σ τ b).val := hcb
    by_cases hc : c.val < k.val
    · have ha : a.val < k.val := by lia
      have hb : b.val < k.val := by lia
      rw [glue132_apply_lt k σ τ a ha, glue132_apply_lt k σ τ c hc] at hac'
      rw [glue132_apply_lt k σ τ c hc, glue132_apply_lt k σ τ b hb] at hcb'
      exact hσ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ (Fin.mk_lt_mk.mpr hab') (Fin.mk_lt_mk.mpr hbc')
        ⟨show (σ ⟨a.val, ha⟩).val < (σ ⟨c.val, hc⟩).val by lia,
         show (σ ⟨c.val, hc⟩).val < (σ ⟨b.val, hb⟩).val by lia⟩
    · by_cases ha : k.val < a.val
      · have hb : k.val < b.val := by lia
        have hc' : k.val < c.val := by lia
        rw [glue132_apply_gt k σ τ a ha, glue132_apply_gt k σ τ c hc'] at hac'
        rw [glue132_apply_gt k σ τ c hc', glue132_apply_gt k σ τ b hb] at hcb'
        exact hτ ⟨a.val - (k.val + 1), by lia⟩ ⟨b.val - (k.val + 1), by lia⟩
          ⟨c.val - (k.val + 1), by lia⟩ (Fin.mk_lt_mk.mpr (by lia))
          (Fin.mk_lt_mk.mpr (by lia)) ⟨Fin.mk_lt_mk.mpr hac', Fin.mk_lt_mk.mpr hcb'⟩
      · by_cases hak : a.val = k.val
        · have : a = k := Fin.ext hak
          rw [this, glue132_apply_eq] at hac'
          have := (glue132 n k σ τ c).isLt; simp at hac'; lia
        · have ha' : a.val < k.val := by lia
          rw [glue132_apply_lt _ _ _ _ ha'] at hac'
          by_cases hck : c.val = k.val
          · have : c = k := Fin.ext hck
            rw [this, glue132_apply_eq] at hcb'
            have := (glue132 n k σ τ b).isLt; simp at hcb'; lia
          · have hc' : k.val < c.val := by lia
            rw [glue132_apply_gt _ _ _ _ hc'] at hac'
            have hτc := (τ ⟨c.val - (k.val + 1), by lia⟩).isLt
            lia

theorem bdes_glue132 {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    bdes (glue132 n k σ τ) = bdes σ + bdes τ +
      if hk : k.val < n then
        if (τ ⟨0, by lia⟩).val + 1 < n then 1 else 0
      else 0 := by
  let π := glue132 n k σ τ
  rw [bdes_eq_card_range π, bdes_eq_card_range σ, bdes_eq_card_range τ]
  simp only [Nat.add_sub_cancel]
  let S := (Finset.range n).filter fun j =>
    if h : j + 1 < n + 1 then (π ⟨j + 1, h⟩).val + 1 < (π ⟨j, by lia⟩).val else False
  let SL := S.filter (fun j => j + 1 < k.val)
  let SM := S.filter (fun j => j = k.val)
  let SR := S.filter (fun j => k.val < j)
  have hpart : S = SL ∪ (SM ∪ SR) := by
    ext j
    simp only [SL, SM, SR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      by_cases h1 : j + 1 < k.val
      · exact Or.inl ⟨hj, h1⟩
      · by_cases h2 : j = k.val
        · exact Or.inr (Or.inl ⟨hj, h2⟩)
        · by_cases h3 : k.val < j
          · exact Or.inr (Or.inr ⟨hj, h3⟩)
          · exfalso
            have hj1 : j + 1 = k.val := by lia
            simp only [S, Finset.mem_filter, Finset.mem_range] at hj
            rcases hj with ⟨hjn, hbd⟩
            have hlt1 : j + 1 < n + 1 := by lia
            simp only [hlt1, ↓reduceDIte] at hbd
            have heq : (⟨j + 1, hlt1⟩ : Fin (n + 1)) = k := Fin.ext hj1
            have hltj : j < k.val := by lia
            rw [heq, glue132_apply_eq, glue132_apply_lt _ _ _ ⟨j, by lia⟩ hltj] at hbd
            have := (σ ⟨j, hltj⟩).isLt
            simp at hbd; lia
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hd1 : Disjoint SL (SM ∪ SR) := by
    rw [Finset.disjoint_left]; intro j hjL hjMR
    simp only [SL, SM, SR, Finset.mem_union, Finset.mem_filter] at hjL hjMR
    rcases hjMR with ⟨_, h⟩ | ⟨_, h⟩ <;> lia
  have hd2 : Disjoint SM SR := by
    rw [Finset.disjoint_left]; intro j hjM hjR
    simp only [SM, SR, Finset.mem_filter] at hjM hjR; lia
  change S.card = _
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hSL : SL.card = ((Finset.range (k.val - 1)).filter fun j =>
      if h : j + 1 < k.val then (σ ⟨j + 1, h⟩).val + 1 < (σ ⟨j, by lia⟩).val else False).card := by
    refine Finset.card_bij (fun j _ => j) ?_ (fun _ _ _ _ h => h) ?_
    · intro j hj
      simp only [SL, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨⟨hjn, hbd⟩, hjk⟩
      refine ⟨by lia, ?_⟩
      have h1 : j + 1 < n + 1 := by lia
      simp only [h1, ↓reduceDIte] at hbd
      simp only [hjk, ↓reduceDIte]
      rw [glue132_apply_lt k σ τ ⟨j + 1, h1⟩ hjk,
          glue132_apply_lt k σ τ ⟨j, by lia⟩ (by dsimp; lia)] at hbd
      dsimp only at hbd; lia
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjk : j + 1 < k.val := by lia
      refine ⟨j, ?_, rfl⟩
      simp only [SL, S, Finset.mem_filter, Finset.mem_range]
      have h1 : j + 1 < n + 1 := by lia
      have hbd := hj.2
      simp only [hjk, ↓reduceDIte] at hbd
      simp only [h1, ↓reduceDIte]
      refine ⟨⟨by lia, ?_⟩, hjk⟩
      rw [glue132_apply_lt k σ τ ⟨j + 1, h1⟩ hjk,
          glue132_apply_lt k σ τ ⟨j, by lia⟩ (by dsimp; lia)]
      dsimp only; lia
  have hSR : SR.card = ((Finset.range (n - k.val - 1)).filter fun j =>
      if h : j + 1 < n - k.val then (τ ⟨j + 1, h⟩).val + 1 < (τ ⟨j, by lia⟩).val else False).card :=
        by
    refine Finset.card_bij (fun j _ => j - (k.val + 1)) ?_ ?_ ?_
    · intro j hj
      simp only [SR, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨⟨hjn, hbd⟩, hkj⟩
      have h1 : j + 1 < n + 1 := by lia
      have h2 : j - (k.val + 1) + 1 < n - k.val := by lia
      simp only [h1, ↓reduceDIte] at hbd
      simp only [h2, ↓reduceDIte]
      refine ⟨by lia, ?_⟩
      rw [glue132_apply_gt k σ τ ⟨j + 1, h1⟩ (by dsimp; lia),
          glue132_apply_gt k σ τ ⟨j, by lia⟩ hkj] at hbd
      have e1 : (⟨j + 1 - (k.val + 1), by lia⟩ : Fin (n - k.val)) =
          ⟨j - (k.val + 1) + 1, h2⟩ := by ext; dsimp; lia
      rwa [e1] at hbd
    · intro a ha b hb hab
      simp only [SR, Finset.mem_filter] at ha hb; lia
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨k.val + 1 + j, ?_, by lia⟩
      simp only [SR, S, Finset.mem_filter, Finset.mem_range]
      have h1 : k.val + 1 + j + 1 < n + 1 := by lia
      have h2 : j + 1 < n - k.val := by lia
      have hbd := hj.2
      simp only [h2, ↓reduceDIte] at hbd
      simp only [h1, ↓reduceDIte]
      refine ⟨⟨by lia, ?_⟩, by lia⟩
      rw [glue132_apply_gt k σ τ ⟨k.val + 1 + j + 1, h1⟩ (by dsimp; lia),
          glue132_apply_gt k σ τ ⟨k.val + 1 + j, by lia⟩ (by dsimp; lia)]
      have e1 : (⟨k.val + 1 + j + 1 - (k.val + 1), by lia⟩ : Fin (n - k.val)) =
          ⟨j + 1, h2⟩ := by ext; dsimp; lia
      have e2 : (⟨k.val + 1 + j - (k.val + 1), by lia⟩ : Fin (n - k.val)) =
          ⟨j, by lia⟩ := by ext; dsimp; lia
      rwa [e1, e2]
  have hSM : SM.card = if hk : k.val < n then
      if (τ ⟨0, by lia⟩).val + 1 < n then 1 else 0 else 0 := by
    split_ifs with hk hbd
    · have hSM_eq : SM = {k.val} := by
        ext j
        simp only [SM, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl
          refine ⟨⟨hk, ?_⟩, rfl⟩
          have h1 : k.val + 1 < n + 1 := by lia
          simp only [h1, ↓reduceDIte]
          have heq : (⟨k.val, by lia⟩ : Fin (n + 1)) = k := Fin.ext rfl
          rw [heq, glue132_apply_eq, glue132_apply_gt k σ τ ⟨k.val + 1, h1⟩ (by dsimp; lia),
            Fin.val_last]
          have e0 : (⟨k.val + 1 - (k.val + 1), by lia⟩ : Fin (n - k.val)) =
              ⟨0, by lia⟩ := by ext; simp
          rwa [e0]
      rw [hSM_eq, Finset.card_singleton]
    · have hSM_eq : SM = ∅ := by
        ext j
        simp only [SM, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hjbd⟩, rfl⟩
        have h1 : k.val + 1 < n + 1 := by lia
        simp only [h1, ↓reduceDIte] at hjbd
        have heq : (⟨k.val, by lia⟩ : Fin (n + 1)) = k := Fin.ext rfl
        rw [heq, glue132_apply_eq, glue132_apply_gt k σ τ ⟨k.val + 1, h1⟩ (by dsimp; lia),
          Fin.val_last] at hjbd
        have e0 : (⟨k.val + 1 - (k.val + 1), by lia⟩ : Fin (n - k.val)) =
            ⟨0, by lia⟩ := by ext; simp
        rw [e0] at hjbd
        exact hbd hjbd
      rw [hSM_eq, Finset.card_empty]
    · have hSM_eq : SM = ∅ := by
        ext j; simp only [SM, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨hjn, _⟩, rfl⟩; exact hk hjn
      rw [hSM_eq, Finset.card_empty]
  rw [hSL, hSR, hSM]; ring

theorem glue132_pos_max {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    (glue132 n k σ τ).symm (Fin.last n) = k := by
  rw [Equiv.symm_apply_eq]; exact (glue132_apply_eq k σ τ).symm

theorem glue132_injective {n : ℕ} (k : Fin (n + 1)) :
    Function.Injective (fun p : Equiv.Perm (Fin k.val) × Equiv.Perm (Fin (n - k.val)) =>
      glue132 n k p.1 p.2) := by
  rintro ⟨σ1, τ1⟩ ⟨σ2, τ2⟩ heq
  dsimp only at heq
  ext i
  · have hi := congrArg (fun f => (f ⟨i.val, by lia⟩).val) heq
    rw [glue132_apply_lt k σ1 τ1 ⟨i.val, by lia⟩ i.isLt,
        glue132_apply_lt k σ2 τ2 ⟨i.val, by lia⟩ i.isLt] at hi
    dsimp only at hi ⊢
    have hη : (⟨i.val, i.isLt⟩ : Fin k.val) = i := Fin.eta i i.isLt
    rw [hη] at hi; lia
  · have hi := congrArg (fun f => (f ⟨k.val + 1 + i.val, by lia⟩).val) heq
    rw [glue132_apply_gt k σ1 τ1 ⟨k.val + 1 + i.val, by lia⟩ (by dsimp; lia),
        glue132_apply_gt k σ2 τ2 ⟨k.val + 1 + i.val, by lia⟩ (by dsimp; lia)] at hi
    have hη : (⟨k.val + 1 + i.val - (k.val + 1), by lia⟩ : Fin (n - k.val)) = i := by ext; simp
    rw [hη] at hi; exact hi

theorem avoids132_left_gt_right {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ : AvoidsPat pat132 π)
    (i j : Fin (n + 1)) (hi : i.val < (π.symm (Fin.last n)).val)
    (hj : (π.symm (Fin.last n)).val < j.val) :
    (π j).val < (π i).val := by
  set k := π.symm (Fin.last n)
  have hπk : π k = Fin.last n := Equiv.apply_symm_apply π (Fin.last n)
  have hij_ne : π i ≠ π j := fun h => by have := π.injective h; lia
  have hjk_ne : π j ≠ Fin.last n := fun h => by
    have : j = k := by rw [← Equiv.apply_symm_apply π (Fin.last n)] at h; exact π.injective h
    lia
  have hlt_n : (π j).val < n := by
    have := (π j).isLt
    have : (π j).val ≠ n := fun h => hjk_ne (Fin.ext h)
    lia
  by_contra hge
  have hlt : (π i).val < (π j).val := by
    have : (π i).val ≠ (π j).val := fun h => hij_ne (Fin.ext h)
    lia
  exact (avoidsPat132_iff π).mp hπ i k j (Fin.mk_lt_mk.mpr hi) (Fin.mk_lt_mk.mpr hj)
    ⟨Fin.mk_lt_mk.mpr hlt, by rw [hπk]; exact Fin.mk_lt_mk.mpr hlt_n⟩

theorem avoids132_split_bounds {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ : AvoidsPat pat132 π) :
    (∀ i : Fin (n + 1), i.val < (π.symm (Fin.last n)).val →
      n - (π.symm (Fin.last n)).val ≤ (π i).val ∧ (π i).val < n) ∧
    (∀ j : Fin (n + 1), (π.symm (Fin.last n)).val < j.val →
      (π j).val < n - (π.symm (Fin.last n)).val) := by
  set k := π.symm (Fin.last n)
  have hπk : π k = Fin.last n := Equiv.apply_symm_apply π (Fin.last n)
  have hlt_n : ∀ x : Fin (n + 1), x ≠ k → (π x).val < n := by
    intro x hx
    have hne : π x ≠ Fin.last n := fun h => hx (π.injective (h.trans hπk.symm))
    have := (π x).isLt
    have : (π x).val ≠ n := fun h => hne (Fin.ext h)
    lia
  constructor
  · intro i hi
    refine ⟨?_, hlt_n i (fun h => by rw [h] at hi; exact lt_irrefl _ hi)⟩
    by_contra hlt
    push Not at hlt
    let R : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => k.val < j.val)
    have hRcard : R.card = n - k.val := by
      refine (Finset.card_bij (fun j _ => j.val - (k.val + 1)) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro j hj; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]; lia
      · intro a ha b hb hab; simp only [R, Finset.mem_filter] at ha hb; ext; lia
      · intro r hr; simp only [Finset.mem_range] at hr
        refine ⟨⟨k.val + 1 + r, by lia⟩, ?_, by simp⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; lia
    have hsub : R.image (fun j => (π j).val) ⊆ Finset.range (π i).val := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (avoids132_left_gt_right hπ i j hi hj)
    have hinj : Set.InjOn (fun j : Fin (n + 1) => (π j).val) (R : Set (Fin (n + 1))) :=
      fun a _ b _ hab => π.injective (Fin.ext hab)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hRcard, Finset.card_range] at hle
    lia
  · intro j hj
    by_contra hge
    push Not at hge
    let L : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => i.val < k.val)
    have hLcard : L.card = k.val := by
      refine (Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro i hi; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ hab; exact Fin.ext hab
      · intro r hr; simp only [Finset.mem_range] at hr
        refine ⟨⟨r, by lia⟩, ?_, rfl⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr
    have hsub : L.image (fun i => (π i).val) ⊆ Finset.Ico ((π j).val + 1) n := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨avoids132_left_gt_right hπ i j hi hj,
        hlt_n i (fun h => by rw [h] at hi; exact lt_irrefl _ hi)⟩
    have hinj : Set.InjOn (fun i : Fin (n + 1) => (π i).val) (L : Set (Fin (n + 1))) :=
      fun a _ b _ hab => π.injective (Fin.ext hab)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hLcard, Nat.card_Ico] at hle
    have hltj := hlt_n j (fun h => by rw [h] at hj; exact lt_irrefl _ hj)
    have hklt := k.isLt; lia

theorem exists_glue132_of_avoids132 {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : AvoidsPat pat132 π) (k : Fin (n + 1)) (hk : π.symm (Fin.last n) = k) :
    ∃ (σ : Equiv.Perm (Fin k.val)) (τ : Equiv.Perm (Fin (n - k.val))),
      AvoidsPat pat132 σ ∧ AvoidsPat pat132 τ ∧ glue132 n k σ τ = π := by
  subst hk
  set k := π.symm (Fin.last n)
  rcases avoids132_split_bounds hπ with ⟨hL, hR⟩
  let fL : Fin k.val → Fin k.val := fun i =>
    ⟨(π ⟨i.val, by lia⟩).val - (n - k.val), by
      have := hL ⟨i.val, by lia⟩ i.isLt; lia⟩
  have hfL : Function.Injective fL := by
    intro a b hab
    have h1 := hL ⟨a.val, by lia⟩ a.isLt
    have h2 := hL ⟨b.val, by lia⟩ b.isLt
    have hval := congrArg Fin.val hab
    dsimp only [fL] at hval
    have hπeq : π ⟨a.val, by lia⟩ = π ⟨b.val, by lia⟩ := Fin.ext (by lia)
    have hidx := congrArg Fin.val (π.injective hπeq)
    exact Fin.ext hidx
  let fR : Fin (n - k.val) → Fin (n - k.val) := fun j =>
    ⟨(π ⟨k.val + 1 + j.val, by lia⟩).val, hR ⟨k.val + 1 + j.val, by lia⟩ (by dsimp; lia)⟩
  have hfR : Function.Injective fR := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [fR] at hval
    have hπeq : π ⟨k.val + 1 + a.val, by lia⟩ = π ⟨k.val + 1 + b.val, by lia⟩ := Fin.ext hval
    have := congrArg Fin.val (π.injective hπeq); dsimp at this; exact Fin.ext (by lia)
  let σ : Equiv.Perm (Fin k.val) := Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL)
  let τ : Equiv.Perm (Fin (n - k.val)) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp
    hfR)
  have hglue : glue132 n k σ τ = π := by
    ext i
    by_cases h1 : i.val < k.val
    · rw [glue132_apply_lt k σ τ i h1]
      have hb := hL i h1
      change (n - k.val) + (fL ⟨i.val, h1⟩).val = (π i).val
      dsimp only [fL]
      have hη : (⟨i.val, by lia⟩ : Fin (n + 1)) = i := Fin.eta i _
      rw [hη]; lia
    · by_cases h2 : i.val = k.val
      · have hik : i = k := Fin.ext h2
        rw [hik, glue132_apply_eq]
        exact (Equiv.apply_symm_apply π (Fin.last n)).symm ▸ rfl
      · have h3 : k.val < i.val := by lia
        rw [glue132_apply_gt k σ τ i h3]
        change (fR ⟨i.val - (k.val + 1), by lia⟩).val = (π i).val
        dsimp only [fR]
        have heq : (⟨k.val + 1 + (i.val - (k.val + 1)), by lia⟩ : Fin (n + 1)) = i := by
          ext; dsimp; lia
        rw [heq]
  have hσ_τ := (avoidsPat132_glue132_iff k σ τ).mp (hglue.symm ▸ hπ)
  exact ⟨σ, τ, hσ_τ.1, hσ_τ.2, hglue⟩

theorem avoidingPerms_singleton_mem {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    π ∈ avoidingPerms n {σ} ↔ AvoidsPat σ π := by
  simp [avoidingPerms, AvoidsSet]

theorem b132_zero : b132 0 = 1 := by
  unfold b132 bigDescentPoly
  have h : avoidingPerms 0 {pat132} = {1} := by
    ext π; simp only [avoidingPerms_singleton_mem, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    rw [avoidsPat132_iff]; intro i; exact i.elim0
  rw [h, Finset.sum_singleton]; rfl

theorem b132_one : b132 1 = 1 := by
  unfold b132 bigDescentPoly
  have h : avoidingPerms 1 {pat132} = {1} := by
    ext π; simp only [avoidingPerms_singleton_mem, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    rw [avoidsPat132_iff]; intro i j _ hij; lia
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem bbar132_zero : bbar132 0 = 0 := by simp [bbar132, avoiding132StartMax]

theorem bbar132_one : bbar132 1 = 1 := by
  unfold bbar132
  dsimp only [avoiding132StartMax]
  have h : (avoidingPerms 1 {pat132}).filter (fun π => π 0 = Fin.last 0) = {1} := by
    ext π; simp only [Finset.mem_filter, avoidingPerms_singleton_mem, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun hπ => ⟨?_, by simp [hπ]⟩⟩
    rw [avoidsPat132_iff]; intro i j _ hij; lia
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem bnot132_zero : bnot132 0 = 1 := by
  have := b132_eq_Bbar_add_Bnot 0
  rw [b132_zero, bbar132_zero, zero_add] at this; exact this.symm

theorem bnot132_one : bnot132 1 = 0 := by
  have h := b132_eq_Bbar_add_Bnot 1
  rw [b132_one, bbar132_one] at h
  calc bnot132 1 = (1 + bnot132 1) - 1 := by ring
    _ = 1 - 1 := by rw [← h]
    _ = 0 := by ring

/-- `[ERZ26]` Lemma 2.2 (first recurrence, subtraction-free):
    `Bbar_{n+2}(t; 132) = Bbar_{n+1}(t; 132) + t · C_{n+1}(t; 132)`. -/
theorem bbar132_succ_succ (n : ℕ) :
    bbar132 (n + 2) = bbar132 (n + 1) + Polynomial.X * bnot132 (n + 1) := by
  unfold bbar132 bnot132
  rw [Finset.mul_sum]
  have hbij : ∑ τ ∈ avoidingPerms (n + 1) {pat132},
      (Polynomial.X : Polynomial ℝ) ^ (bdes τ + if τ 0 = Fin.last n then 0 else 1) =
      ∑ π ∈ avoiding132StartMax (n + 2), (Polynomial.X : Polynomial ℝ) ^ bdes π := by
    refine Finset.sum_bij (fun τ _ => glue132 (n + 1) 0 1 τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [avoidingPerms_singleton_mem] at hτ
      simp only [avoiding132StartMax, Finset.mem_filter, avoidingPerms_singleton_mem]
      refine ⟨(avoidsPat132_glue132_iff (0 : Fin (n + 2)) 1 τ).mpr ⟨?_, hτ⟩,
              glue132_apply_eq (0 : Fin (n + 2)) 1 τ⟩
      rw [avoidsPat132_iff]; intro i; exact i.elim0
    · intro τ1 _ τ2 _ heq
      have h := glue132_injective (n := n + 1) (0 : Fin (n + 2)) (a₁ := (1, τ1)) (a₂ := (1, τ2)) heq
      exact congrArg Prod.snd h
    · intro π hπ
      simp only [avoiding132StartMax, Finset.mem_filter, avoidingPerms_singleton_mem] at hπ
      have hk0 : π.symm (Fin.last (n + 1)) = (0 : Fin (n + 2)) := by
        rw [Equiv.symm_apply_eq]; exact hπ.2.symm
      rcases exists_glue132_of_avoids132 hπ.1 0 hk0 with ⟨σ, τ, _, hτ, hglue⟩
      have hσ1 : σ = 1 := by ext i; have := i.isLt; simp at this
      rw [hσ1] at hglue
      exact ⟨τ, (avoidingPerms_singleton_mem pat132 τ).mpr hτ, hglue⟩
    · intro τ _
      rw [bdes_glue132 (0 : Fin (n + 2)) 1 τ]
      have hb1 : bdes (1 : Equiv.Perm (Fin (0 : Fin (n + 2)).val)) = 0 := by
        rw [bdes_eq_card_range]; simp
      have h0lt : (0 : Fin (n + 2)).val < n + 1 := by simp
      simp only [h0lt, ↓reduceDIte]
      rw [hb1, zero_add]
      have hcond : ((τ ⟨0, by simp⟩).val + 1 < n + 1) ↔ (τ 0 ≠ Fin.last n) := by
        have hlt := (τ 0).isLt
        change (τ 0).val + 1 < n + 1 ↔ τ 0 ≠ Fin.last n
        constructor
        · intro h heq; rw [heq, Fin.val_last] at h; lia
        · intro hne
          have hval : (τ 0).val ≠ n := fun h => hne (Fin.ext h)
          lia
      by_cases hlast : τ 0 = Fin.last n
      · have hnot : ¬ ((τ ⟨0, by simp⟩).val + 1 < n + 1) := by
          rw [hcond]; exact not_not.mpr hlast
        congr 2; split_ifs with h1
        · exact (hnot h1).elim
        · rfl
      · have hyes : (τ ⟨0, by simp⟩).val + 1 < n + 1 := hcond.mpr hlast
        congr 2; split_ifs with h1
        · rfl
        · exact (h1 hyes).elim
  rw [← hbij]
  have hsub : avoiding132StartMax (n + 1) ⊆ avoidingPerms (n + 1) {pat132} :=
    Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [avoiding132StartMax, Finset.mem_filter] at hτ
    simp [hτ.2]
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [Finset.mem_sdiff, avoiding132StartMax, Finset.mem_filter] at hτ
    have hne : τ 0 ≠ Fin.last n := fun heq => hτ.2 ⟨hτ.1, heq⟩
    simp [hne, pow_succ']

/-- `[ERZ26]` Lemma 2.2 (second recurrence, subtraction-free):
    `C_{n+2}(t; 132) = B_{n+1}(t; 132) + t · ∑_{k=1}^{n} B_k(t; 132) B_{n+1-k}(t; 132)`. -/
theorem bnot132_succ_succ (n : ℕ) :
    bnot132 (n + 2) = b132 (n + 1) +
      Polynomial.X * ∑ k ∈ Finset.Ico 1 (n + 1), b132 k * b132 (n + 1 - k) := by
  unfold bnot132
  let S := (avoidingPerms (n + 2) {pat132}) \ avoiding132StartMax (n + 2)
  have hpart : S = (Finset.Ico 1 (n + 2)).biUnion (fun k =>
      S.filter (fun π => (π.symm (Fin.last (n + 1))).val = k)) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    constructor
    · intro hπ
      refine ⟨(π.symm (Fin.last (n + 1))).val, ⟨?_, (π.symm (Fin.last (n + 1))).isLt⟩, hπ, rfl⟩
      by_contra h0
      have hk0 : π.symm (Fin.last (n + 1)) = 0 := Fin.ext (by change (π.symm _).val = 0; lia)
      have hπ0 : π 0 = Fin.last (n + 1) := by
        rw [← hk0, Equiv.apply_symm_apply]
      simp only [S, Finset.mem_sdiff, avoiding132StartMax, Finset.mem_filter] at hπ
      exact hπ.2 ⟨hπ.1, hπ0⟩
    · rintro ⟨_, _, hπ, _⟩; exact hπ
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 (n + 2) : Set ℕ)
      (fun k => S.filter (fun π => (π.symm (Fin.last (n + 1))).val = k)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro π ha hb
    simp only [Finset.mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  change ∑ π ∈ S, Polynomial.X ^ bdes π = _
  rw [hpart, Finset.sum_biUnion hdisj]
  have hsplit : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
  rw [hsplit, Finset.sum_insert (by simp), Finset.mul_sum]
  congr 1
  · -- k = n + 1 term equals b132 (n + 1)
    unfold b132 bigDescentPoly
    let kl : Fin (n + 2) := Fin.last (n + 1)
    symm
    refine Finset.sum_bij (fun σ _ => glue132 (n + 1) kl σ 1) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [avoidingPerms_singleton_mem] at hσ
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoiding132StartMax,
        avoidingPerms_singleton_mem]
      refine ⟨⟨(avoidsPat132_glue132_iff kl σ 1).mpr ⟨hσ, ?_⟩, ?_⟩, ?_⟩
      · rw [avoidsPat132_iff]; intro i; have := i.isLt; simp [kl] at this
      · rintro ⟨_, h0⟩
        have hpos := glue132_pos_max kl σ 1
        have h0' : (glue132 (n + 1) kl σ 1).symm (Fin.last (n + 1)) = 0 := by
          rw [Equiv.symm_apply_eq]; exact h0.symm
        rw [hpos] at h0'
        have := congrArg Fin.val h0'; simp [kl] at this
      · rw [glue132_pos_max]; simp [kl]
    · intro σ1 _ σ2 _ heq
      have h := glue132_injective (n := n + 1) kl (a₁ := (σ1, 1)) (a₂ := (σ2, 1)) heq
      exact congrArg Prod.fst h
    · intro π hπ
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoidingPerms_singleton_mem] at hπ
      have hkl : π.symm (Fin.last (n + 1)) = kl := Fin.ext (by simp [kl, hπ.2])
      rcases exists_glue132_of_avoids132 hπ.1.1 kl hkl with ⟨σ, τ, hσ, _, hglue⟩
      have hτ1 : τ = 1 := by
        ext i; have := i.isLt; simp [kl] at this
      rw [hτ1] at hglue
      exact ⟨σ, (avoidingPerms_singleton_mem pat132 σ).mpr hσ, hglue⟩
    · intro σ _
      rw [bdes_glue132 kl σ 1]
      have hb1 : bdes (1 : Equiv.Perm (Fin (n + 1 - kl.val))) = 0 := by
        have h0 : n + 1 - kl.val = 0 := by simp [kl]
        rw [bdes_eq_card_range]; simp [h0]
      have hnot : ¬ (kl.val < n + 1) := by simp [kl]
      simp [hb1, hnot]
  · -- 1 ≤ k ≤ n terms equal X * b132 k * b132 (n + 1 - k)
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    let kf : Fin (n + 2) := ⟨k, by lia⟩
    unfold b132 bigDescentPoly
    rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => glue132 (n + 1) kf p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, avoidingPerms_singleton_mem] at hp
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoiding132StartMax,
        avoidingPerms_singleton_mem]
      refine ⟨⟨(avoidsPat132_glue132_iff kf p.1 p.2).mpr hp, ?_⟩, ?_⟩
      · rintro ⟨_, h0⟩
        have hpos := glue132_pos_max kf p.1 p.2
        have h0' : (glue132 (n + 1) kf p.1 p.2).symm (Fin.last (n + 1)) = 0 := by
          rw [Equiv.symm_apply_eq]; exact h0.symm
        rw [hpos] at h0'
        have := congrArg Fin.val h0'; simp [kf] at this; lia
      · rw [glue132_pos_max]
    · intro p1 _ p2 _ heq
      exact glue132_injective (n := n + 1) kf heq
    · intro π hπ
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoidingPerms_singleton_mem] at hπ
      have hkf : π.symm (Fin.last (n + 1)) = kf := Fin.ext hπ.2
      rcases exists_glue132_of_avoids132 hπ.1.1 kf hkf with ⟨σ, τ, hσ, hτ, hglue⟩
      exact ⟨(σ, τ), Finset.mem_product.mpr ⟨(avoidingPerms_singleton_mem pat132 σ).mpr hσ,
        (avoidingPerms_singleton_mem pat132 τ).mpr hτ⟩, hglue⟩
    · intro p _
      rw [bdes_glue132 kf p.1 p.2]
      have hlt : kf.val < n + 1 := hk.2
      have hτ0 : (p.2 ⟨0, by lia⟩).val + 1 < n + 1 := by
        have := (p.2 ⟨0, by lia⟩).isLt
        lia
      simp only [hlt, hτ0, ↓reduceDIte, ↓reduceIte]
      ring

/-- Combined `[ERZ26]` Lemma 2.2 recurrence for `B_n(t; 132)`:
    `B_{n+2} = Bbar_{n+2} + B_{n+1} + X · ∑_{k=1}^{n} B_k · B_{n+1-k}`. -/
theorem b132_succ_succ (n : ℕ) :
    b132 (n + 2) = bbar132 (n + 2) + b132 (n + 1) +
      Polynomial.X * ∑ k ∈ Finset.Ico 1 (n + 1), b132 k * b132 (n + 1 - k) := by
  rw [b132_eq_Bbar_add_Bnot, bnot132_succ_succ]; ring

theorem b132_two : b132 2 = 2 := by
  have hb2 := bbar132_succ_succ 0
  rw [bbar132_one, bnot132_one, mul_zero, add_zero] at hb2
  have h2 := b132_succ_succ 0
  rw [hb2, b132_one] at h2
  norm_num at h2
  exact h2

theorem b132_three : b132 3 = 3 + 2 * Polynomial.X := by
  have hb2 : bbar132 2 = 1 := by
    have := bbar132_succ_succ 0; rw [bbar132_one, bnot132_one, mul_zero, add_zero] at this; exact
      this
  have hc2 : bnot132 2 = 1 := by
    have := bnot132_succ_succ 0; rw [b132_one] at this; simpa using this
  have hb3 := bbar132_succ_succ 1
  rw [hb2, hc2, mul_one] at hb3
  have h3 := b132_succ_succ 1
  rw [hb3, b132_two] at h3
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, b132_one] at h3
  rw [h3]; ring

end RealRooted.BigDescents132.Lee
