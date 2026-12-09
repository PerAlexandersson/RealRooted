/-
MIT License

Copyright (c) 2026 Khaled Abdelli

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

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
public import RealRooted.CombinatorialExamples.BigDescents132.RootProperties
public import RealRooted.CombinatorialExamples.OrderedBigBlocks.Recurrence
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import RealRooted.Wronskian.Forward
import RealRooted.Bezoutian.WronskianConverse
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.Bezoutian.RootEvaluation
import RealRooted.Wronskian.CauchyBinet
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Simple negative roots and strict interlacing for ordered big-block rows

The root induction from Section 4 of Khaled Abdelli's MIT-licensed port
uses the recurrence and universal Wronskian identity in `Recurrence`.
Root tuples remain private bookkeeping. The exported conclusions use
`HasSimpleNegativeRoots` and `StrictInterlaces`.
-/

@[expose] public section

open scoped BigOperators
open Finset Polynomial Filter

namespace RealRooted.OrderedBigBlocks

/-- A polynomial `f` is real-rooted with simple roots `α : Fin d → ℝ` and positive leading coeff. -/
private structure RootList (f : Polynomial ℝ) (d : ℕ) (α : Fin d → ℝ) : Prop where
  lc_pos : 0 < f.leadingCoeff
  strictMono : StrictMono α
  factor : f = C f.leadingCoeff * ∏ i : Fin d, (X - C (α i))

private lemma RootList.ne_zero {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) : f ≠ 0 :=
  leadingCoeff_ne_zero.mp hf.lc_pos.ne'

private lemma RootList.natDegree_eq {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) : f.natDegree = d := by
  conv_lhs => rw [hf.factor]
  rw [natDegree_C_mul (ne_of_gt hf.lc_pos)]
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (α i))]
  simp

private lemma RootList.eval_eq {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (t : ℝ) :
    f.eval t = f.leadingCoeff * ∏ i : Fin d, (t - α i) := by
  conv_lhs => rw [hf.factor]
  simp [eval_prod]

private lemma RootList.eval_root {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (k : Fin d) : f.eval (α k) = 0 := by
  rw [hf.eval_eq, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (α k)), mul_zero]

private lemma RootList.unique_roots {f : Polynomial ℝ} {d : ℕ} {α β : Fin d → ℝ}
    (hf1 : RootList f d α) (hf2 : RootList f d β) : α = β := by
  have ha := Polynomial.roots_sort_eq_of_isRoot hf1.ne_zero hf1.natDegree_eq
    α hf1.eval_root hf1.strictMono
  have hb := Polynomial.roots_sort_eq_of_isRoot hf2.ne_zero hf2.natDegree_eq
    β hf2.eval_root hf2.strictMono
  apply List.ofFn_injective
  simpa only [List.ofFn_eq_map] using ha.symm.trans hb

/-- Strict interlacing of root tuples `α : Fin d → ℝ` and `β : Fin e → ℝ`. -/
private def TupleStrictInterlace {d e : ℕ} (α : Fin d → ℝ) (β : Fin e → ℝ) : Prop :=
  (∃ h : e = d, 0 < d ∧
    (∀ k : Fin d, α k < β (k.cast h.symm)) ∧
    (∀ (k : Fin d) (hk : k.val + 1 < d), β (k.cast h.symm) < α ⟨k.val + 1, hk⟩)) ∨
  (∃ h : e = d + 1,
    (∀ k : Fin d, β ⟨k.val, by lia⟩ < α k) ∧
    (∀ k : Fin d, α k < β ⟨k.val + 1, by lia⟩))

/-- The private factorization witness gives the library's simple-negative-root predicate. -/
private theorem RootList.hasSimpleNegativeRoots {p : ℝ[X]} {d : ℕ} {r : Fin d → ℝ}
    (h : RootList p d r) (hneg : ∀ i, r i < 0) : HasSimpleNegativeRoots p := by
  have hd := h.natDegree_eq
  subst d
  exact ⟨h.lc_pos, r, h.strictMono, fun i => ⟨hneg i, h.eval_root i⟩⟩

/-- Root-tuple inequalities give the existing strict interlacing predicate. -/
private theorem RootList.strictInterlaces {p q : ℝ[X]} {d e : ℕ}
    {r : Fin d → ℝ} {s : Fin e → ℝ} (hp : RootList p d r) (hq : RootList q e s)
    (h : TupleStrictInterlace r s) : StrictInterlaces p q := by
  have hd := hp.natDegree_eq
  have he := hq.natDegree_eq
  subst d
  subst e
  refine ⟨hp.lc_pos, hq.lc_pos, r, s, hp.strictMono, hq.strictMono,
    hp.eval_root, hq.eval_root, ?_⟩
  rcases h with ⟨heq, _, hlo, hhi⟩ | ⟨heq, hlo, hhi⟩
  · refine Or.inr ⟨heq, hlo, fun i j hij => ?_⟩
    have heqij : (⟨i.val + 1, by lia⟩ : Fin p.natDegree) = j := Fin.ext hij
    simpa only [heqij] using hhi i (by lia)
  · exact Or.inl ⟨heq, fun i => hlo i, fun i => hhi i⟩

/-- Every real root occurs in the tuple. -/
private theorem RootList.root_index {p : ℝ[X]} {d : ℕ} {r : Fin d → ℝ}
    (h : RootList p d r) {x : ℝ} (hx : p.IsRoot x) : ∃ i, x = r i := by
  change p.eval x = 0 at hx
  rw [h.eval_eq] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left h.lc_pos.ne'
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- The strict tuple inequalities exclude a shared root in either degree case. -/
private theorem RootList.no_common_root {f g : ℝ[X]} {d e : ℕ}
    {α : Fin d → ℝ} {β : Fin e → ℝ} (hf : RootList f d α) (hg : RootList g e β)
    (hint : TupleStrictInterlace α β) {t : ℝ} (ht : f.IsRoot t) : ¬ g.IsRoot t := by
  obtain ⟨i, rfl⟩ := hf.root_index ht
  intro hgt
  obtain ⟨j, heq⟩ := hg.root_index hgt
  rcases hint with ⟨rfl, _, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · by_cases hij : i ≤ j
    · exact (heq ▸ (hlo i).trans_le (hg.strictMono.monotone hij)).false
    · have hji : j.val + 1 ≤ i.val := by simpa using not_le.mp hij
      have hlt := (hhi j (by lia)).trans_le (hf.strictMono.monotone hji)
      exact (heq ▸ hlt).false
  · by_cases hij : j.val ≤ i.val
    · have hlt := (hg.strictMono.monotone hij).trans_lt (hlo i)
      exact (heq ▸ hlt).false
    · have hji : i.val + 1 ≤ j.val := by lia
      have hlt := (hhi i).trans_le (hg.strictMono.monotone hji)
      exact (heq ▸ hlt).false

/-- The library's global forward theorem handles both strict degree shapes. -/
private theorem lemma_1_1_necessity {f g : Polynomial ℝ} {d e : ℕ}
    {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hf : RootList f d α) (hg : RootList g e β) (hint : TupleStrictInterlace α β) :
    ∀ t : ℝ, 0 < (wronskian f g).eval t := by
  have hgdeg : g.natDegree ≠ 0 := by
    rw [hg.natDegree_eq]
    rcases hint with ⟨h, hd, _, _⟩ | ⟨h, _, _⟩ <;> lia
  exact wronskian_eval_pos_of_strictInterl hf.lc_pos hg.lc_pos
    (hf.strictInterlaces hg hint).toStrictInterl
    (fun _ ht => hf.no_common_root hg hint ht) hgdeg

/-- Constructing `RootList g e β` from `e` strictly increasing roots of a degree-`e` polynomial. -/
private lemma realRooted_of_roots {g : Polynomial ℝ} {e : ℕ} {β : Fin e → ℝ}
    (hlc : 0 < g.leadingCoeff) (hdeg : g.natDegree = e)
    (hmono : StrictMono β) (hroot : ∀ i : Fin e, g.eval (β i) = 0) :
    RootList g e β := by
  exact ⟨hlc, hmono, Polynomial.splits_eq_C_mul_prod
    (Polynomial.leadingCoeff_ne_zero.mp hlc.ne') hdeg β hroot hmono.injective⟩

/-- Transport a root tuple along an equality of its index bounds. -/
private theorem RootList.reindex {p : ℝ[X]} {d e : ℕ} {r : Fin d → ℝ}
    (h : RootList p d r) (he : e = d) :
    RootList p e (fun i => r (i.cast he)) := by
  exact realRooted_of_roots h.lc_pos (h.natDegree_eq.trans he.symm)
    (fun _ _ hij => h.strictMono hij) (fun i => h.eval_root (i.cast he))

/-- Beyond all roots, the evaluation has its positive leading-coefficient sign. -/
private lemma exists_pos_gt {g : ℝ[X]} (hlc : 0 < g.leadingCoeff) (M : ℝ) :
    ∃ x, M < x ∧ 0 < g.eval x := by
  obtain ⟨B, hB⟩ := g.roots.toFinset.bddAbove
  refine ⟨max M B + 1, by linarith [le_max_left M B], ?_⟩
  refine Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy => ?_) hlc.le
  have hyB := hB (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mp hlc.ne')).mpr hy))
  linarith [le_max_right M B]

/-- Arbitrarily far left, the polynomial has its leading-coefficient sign. -/
private lemma exists_sign_lt {g : ℝ[X]} (hlc : 0 < g.leadingCoeff) (M : ℝ) :
    ∃ x, x < M ∧ 0 < (-1 : ℝ) ^ g.natDegree * g.eval x :=
  exists_neg_eval_sign_of_leadingCoeff hlc M

/-- The derivative-sign API converts the Wronskian signs at the left roots. -/
private lemma eval_sign_of_wronskian_at_root {f g : ℝ[X]} {d : ℕ}
    {α : Fin d → ℝ} (hf : RootList f d α)
    (hW : ∀ k : Fin d, 0 < (wronskian f g).eval (α k)) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by have := k.isLt; lia)
  have hsign := sign_p_at_root_of_derivative_mul_pos (p := -g) hf.lc_pos
    hf.natDegree_eq (fun t ht => by
      obtain ⟨i, rfl⟩ := hf.root_index ht
      have h := hW i
      simpa only [wronskian, eval_sub, eval_mul, hf.eval_root,
        zero_mul, zero_sub, eval_neg, mul_neg, neg_mul, mul_comm] using h)
    α hf.strictMono hf.eval_root k
  rw [show m + 1 - k.val = (m - k.val) + 1 by lia, pow_succ]
  simpa only [eval_neg, mul_neg, mul_neg_one, neg_mul, mul_comm, one_mul] using hsign

/-- Alternating signs select an ordered root in every gap using the shared grid API. -/
private theorem rootList_of_signed_grid {p : ℝ[X]} {d : ℕ}
    (hlc : 0 < p.leadingCoeff) (hdeg : p.natDegree = d)
    (x : Fin (d + 1) → ℝ) (hx : StrictMono x)
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * p.eval (x i)) :
    ∃ r : Fin d → ℝ, RootList p d r ∧
      ∀ i, x i.castSucc < r i ∧ r i < x i.succ := by
  obtain ⟨r, hr, hroot⟩ := Polynomial.exists_ordered_roots_of_strict_sign_changes x hx
    (fun i => by
      have ha := hs i.castSucc
      have hb := hs i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
      rw [show d - i.val = (d - (i.val + 1)) + 1 by lia] at ha
      exact mul_neg_of_pos_mul_neg_one_pow_succ
        (by simpa only [mul_comm] using hb) (by simpa only [mul_comm] using ha))
  exact ⟨r, realRooted_of_roots hlc hdeg hr (fun i => (hroot i).2.2),
    fun i => ⟨(hroot i).1, (hroot i).2.1⟩⟩

/-- Appending an endpoint of positive sign gives the right-hand interlacer;
a successor degree additionally needs a left endpoint. -/
private theorem lemma_1_1_sufficiency {f g : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (hg_lc : 0 < g.leadingCoeff)
    (hdeg : (g.natDegree = d ∧ 0 < d) ∨ g.natDegree = d + 1)
    (hW : ∀ k : Fin d, 0 < (wronskian f g).eval (α k)) :
    ∃ β : Fin g.natDegree → ℝ, RootList g g.natDegree β ∧ TupleStrictInterlace α β := by
  have hgsign := eval_sign_of_wronskian_at_root hf hW
  obtain ⟨B, hB⟩ := Finite.bddAbove_range α
  obtain ⟨M, hM, hMpos⟩ := exists_pos_gt hg_lc B
  let x : Fin (d + 1) → ℝ := Fin.snoc α M
  have hx : StrictMono x := by
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [x, Fin.snoc_castSucc, Fin.snoc_last] using
          (hB (Set.mem_range_self i)).trans_lt hM
      | cast j => simpa only [x, Fin.snoc_castSucc] using hf.strictMono hij
  have hxsign : ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * g.eval (x i) := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [x, Fin.snoc_last, Fin.val_last, Nat.sub_self, pow_zero,
        one_mul] using hMpos
    | cast i => simpa only [x, Fin.snoc_castSucc, Fin.val_castSucc] using hgsign i
  rcases hdeg with ⟨hd, hdpos⟩ | hd
  · obtain ⟨β, hβ, hb⟩ := rootList_of_signed_grid hg_lc hd x hx hxsign
    rw [hd]
    refine ⟨β, hβ, Or.inl ⟨rfl, hdpos, ?_, ?_⟩⟩
    · intro i
      simpa only [x, Fin.snoc_castSucc, Fin.cast_refl, id_eq] using (hb i).1
    · intro i hi
      have heq : i.succ = (⟨i.val + 1, hi⟩ : Fin d).castSucc := rfl
      simpa only [x, heq, Fin.snoc_castSucc, Fin.cast_refl, id_eq] using (hb i).2
  · obtain ⟨L, hL⟩ := Finite.bddBelow_range x
    obtain ⟨A, hA, hAsign⟩ := exists_sign_lt hg_lc L
    let y : Fin (d + 1 + 1) → ℝ := Fin.cons A x
    have hy : StrictMono y := Fin.strictMono_cons.mpr
      ⟨fun i => hA.trans_le (hL (Set.mem_range_self i)), hx⟩
    have hysign : ∀ i, 0 < (-1 : ℝ) ^ (d + 1 - i.val) * g.eval (y i) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa only [y, Fin.cons_zero, Fin.val_zero, Nat.sub_zero, ← hd] using hAsign
      | succ i => simpa only [y, Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right]
          using hxsign i
    obtain ⟨β, hβ, hb⟩ := rootList_of_signed_grid hg_lc hd y hy hysign
    rw [hd]
    refine ⟨β, hβ, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · intro i
      change β i.castSucc < α i
      simpa [y, x] using (hb i.castSucc).2
    · intro i
      change α i < β i.succ
      simpa [y, x, ← Fin.succ_castSucc] using (hb i.succ).1

/-- The same derivative-sign API applies directly at the right roots. -/
private lemma eval_sign_of_wronskian_at_right_root {f g : ℝ[X]} {e : ℕ}
    {β : Fin e → ℝ} (hg : RootList g e β)
    (hW : ∀ k : Fin e, 0 < (wronskian f g).eval (β k)) (k : Fin e) :
    0 < (-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by have := k.isLt; lia)
  have hsign := sign_p_at_root_of_derivative_mul_pos (p := f) hg.lc_pos hg.natDegree_eq
    (fun t ht => by
      obtain ⟨i, rfl⟩ := hg.root_index ht
      simpa only [wronskian, eval_sub, eval_mul, hg.eval_root,
        mul_zero, zero_mul, sub_zero, mul_comm] using hW i)
    β hg.strictMono hg.eval_root k
  simpa only [Nat.succ_sub_one, mul_comm] using hsign

/-- The left-hand criterion uses the same signed grid, prepending a left
endpoint exactly in the equal-degree case. -/
private theorem lemma_1_2_left_sufficiency {f g : Polynomial ℝ} {e : ℕ} {β : Fin e → ℝ}
    (hg : RootList g e β) (hf_lc : 0 < f.leadingCoeff)
    (hdeg : (e = f.natDegree ∧ 0 < f.natDegree) ∨ e = f.natDegree + 1)
    (hW : ∀ k : Fin e, 0 < (wronskian f g).eval (β k)) :
    ∃ α : Fin f.natDegree → ℝ, RootList f f.natDegree α ∧ TupleStrictInterlace α β := by
  have hfsign := eval_sign_of_wronskian_at_right_root hg hW
  rcases hdeg with ⟨rfl, hdpos⟩ | rfl
  · obtain ⟨L, hL⟩ := Finite.bddBelow_range β
    obtain ⟨A, hA, hAsign⟩ := exists_sign_lt hf_lc L
    let x : Fin (f.natDegree + 1) → ℝ := Fin.cons A β
    have hx : StrictMono x := Fin.strictMono_cons.mpr
      ⟨fun i => hA.trans_le (hL (Set.mem_range_self i)), hg.strictMono⟩
    have hxsign : ∀ i, 0 < (-1 : ℝ) ^ (f.natDegree - i.val) * f.eval (x i) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa only [x, Fin.cons_zero, Fin.val_zero, Nat.sub_zero] using hAsign
      | succ i => simpa only [x, Fin.cons_succ, Fin.val_succ, Nat.sub_sub, Nat.add_comm]
          using hfsign i
    obtain ⟨α, hα, ha⟩ := rootList_of_signed_grid hf_lc rfl x hx hxsign
    refine ⟨α, hα, Or.inl ⟨rfl, hdpos, ?_, ?_⟩⟩
    · intro i
      simpa only [x, Fin.cons_succ, Fin.cast_refl, id_eq] using (ha i).2
    · intro i hi
      have heq : (⟨i.val + 1, hi⟩ : Fin f.natDegree).castSucc = i.succ := rfl
      simpa only [x, heq, Fin.cons_succ, Fin.cast_refl, id_eq] using
        (ha ⟨i.val + 1, hi⟩).1
  · obtain ⟨α, hα, ha⟩ := rootList_of_signed_grid hf_lc rfl β hg.strictMono
      (fun i => by simpa only [Nat.add_sub_cancel] using hfsign i)
    exact ⟨α, hα, Or.inr ⟨rfl, fun i => (ha i).1, fun i => (ha i).2⟩⟩

/-- **Lemma 1.3 (Shift / Multiplication by `X`):**
    For real-rooted `f, g` with all roots strictly negative and `deg g ∈ {deg f, deg f + 1}`,
    `f ≺_str g ↔ g ≺_str X * f`. -/
private lemma realRooted_X_mul {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (hneg : ∀ k : Fin d, α k < 0) :
    RootList (X * f) (d + 1) (fun i => if hi : i.val < d then α ⟨i.val, hi⟩ else 0) := by
  set α' : Fin (d + 1) → ℝ := fun i => if hi : i.val < d then α ⟨i.val, hi⟩ else 0
  have hlc : (X * f).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
  have hmono : StrictMono α' := by
    intro a b hab
    dsimp only [α']
    split_ifs with ha hb
    · exact hf.strictMono hab
    · exact hneg ⟨a.val, ha⟩
    · lia
    · lia
  refine ⟨hlc.symm ▸ hf.lc_pos, hmono, ?_⟩
  rw [hlc]
  conv_lhs => rw [hf.factor]
  have hprod : ∏ i : Fin (d + 1), (X - C (α' i)) = X * ∏ i : Fin d, (X - C (α i)) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : X - C (α' (Fin.last d)) = X := by
      dsimp only [α']; simp
    rw [hlast, mul_comm]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    dsimp only [α']; simp [i.isLt]
  rw [hprod]; ring

private lemma lemma_1_3_shift_iff {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hneg_α : ∀ k : Fin d, α k < 0) (hneg_β : ∀ k : Fin e, β k < 0)
    (hdeg : (e = d ∧ 0 < d) ∨ e = d + 1) :
    TupleStrictInterlace α β ↔
      TupleStrictInterlace β (fun i : Fin (d + 1) => if hi : i.val < d then α ⟨i.val, hi⟩ else
          0) := by
  set α' : Fin (d + 1) → ℝ := fun i => if hi : i.val < d then α ⟨i.val, hi⟩ else 0
  have hα'_lt : ∀ (k : Fin d), α' ⟨k.val, by lia⟩ = α k := by
    intro k; dsimp only [α']; simp [k.isLt]
  have hα'_last : α' ⟨d, by lia⟩ = 0 := by dsimp only [α']; simp
  rcases hdeg with ⟨rfl, hdpos⟩ | rfl
  · -- `e = d`, `0 < d`: `d + 1 = e + 1`
    constructor
    · intro h
      rcases h with ⟨_, _, h1, h2⟩ | ⟨heq, _, _⟩
      · refine Or.inr ⟨rfl, ?_, ?_⟩
        · intro k; rw [hα'_lt k]; exact h1 k
        · intro k
          by_cases hk : k.val + 1 < e
          · have : α' ⟨k.val + 1, by lia⟩ = α ⟨k.val + 1, hk⟩ := hα'_lt ⟨k.val + 1, hk⟩
            rw [this]; exact h2 k hk
          · have hkeq : k.val + 1 = e := by have := k.isLt; lia
            have : (⟨k.val + 1, by lia⟩ : Fin (e + 1)) = ⟨e, by lia⟩ := Fin.ext hkeq
            rw [this, hα'_last]; exact hneg_β k
      · lia
    · intro h
      rcases h with ⟨heq, _, _, _⟩ | ⟨_, h1, h2⟩
      · lia
      · refine Or.inl ⟨rfl, hdpos, ?_, ?_⟩
        · intro k; have := h1 k; rwa [hα'_lt k] at this
        · intro k hk; have := h2 k; rwa [hα'_lt ⟨k.val + 1, hk⟩] at this
  · -- `e = d + 1`: `d + 1 = e`
    constructor
    · intro h
      rcases h with ⟨heq, _, _, _⟩ | ⟨_, h1, h2⟩
      · lia
      · refine Or.inl ⟨rfl, by lia, ?_, ?_⟩
        · intro k
          simp only [Fin.cast_refl, id_eq]
          by_cases hk : k.val < d
          · have : α' k = α ⟨k.val, hk⟩ := hα'_lt ⟨k.val, hk⟩
            rw [this]; exact h1 ⟨k.val, hk⟩
          · have hkeq : k = ⟨d, by lia⟩ := Fin.ext (by dsimp; have := k.isLt; lia)
            rw [hkeq, hα'_last]; exact hneg_β ⟨d, by lia⟩
        · intro k hk
          simp only [Fin.cast_refl, id_eq]
          have hk' : k.val < d := by lia
          have : α' k = α ⟨k.val, hk'⟩ := hα'_lt ⟨k.val, hk'⟩
          rw [this]; exact h2 ⟨k.val, hk'⟩
    · intro h
      rcases h with ⟨_, _, h1, h2⟩ | ⟨heq, _, _⟩
      · refine Or.inr ⟨rfl, ?_, ?_⟩
        · intro k
          have := h1 ⟨k.val, by lia⟩
          simp only [Fin.cast_refl, id_eq] at this
          rwa [hα'_lt k] at this
        · intro k
          have := h2 ⟨k.val, by lia⟩ (by dsimp; lia)
          simp only [Fin.cast_refl, id_eq] at this
          rwa [hα'_lt k] at this
      · lia

/-- **Lemma 1.4 (Sandwich Lemma):**
    If `f₁, f₂, f₃` have the same degree `d`, `f₁ ≺ f₂ ≺ f₃`, `f₁ ≺_str g`, and `f₃ ≺_str g`,
    then `f₂ ≺_str g`. -/
private lemma lemma_1_4_sandwich {d e : ℕ} {α₁ α₂ α₃ : Fin d → ℝ} {β : Fin e → ℝ}
    (h12 : ∀ k : Fin d, α₁ k ≤ α₂ k) (h23 : ∀ k : Fin d, α₂ k ≤ α₃ k)
    (h1g : TupleStrictInterlace α₁ β) (h3g : TupleStrictInterlace α₃ β) :
    TupleStrictInterlace α₂ β := by
  rcases h1g with ⟨heq, hdpos, h1a, h1b⟩ | ⟨heq, h1a, h1b⟩
  · rcases h3g with ⟨_, _, h3a, _⟩ | ⟨heq', _, _⟩
    · refine Or.inl ⟨heq, hdpos, ?_, ?_⟩
      · intro k; exact lt_of_le_of_lt (h23 k) (h3a k)
      · intro k hk; exact lt_of_lt_of_le (h1b k hk) (h12 ⟨k.val + 1, hk⟩)
    · lia
  · rcases h3g with ⟨heq', _, _, _⟩ | ⟨_, _, h3b⟩
    · lia
    · refine Or.inr ⟨heq, ?_, ?_⟩
      · intro k; exact lt_of_lt_of_le (h1a k) (h12 k)
      · intro k; exact lt_of_le_of_lt (h23 k) (h3b k)

/-- Positive-coefficient polynomial of exact degree `d`. -/
private structure PosCoeffs (f : Polynomial ℝ) (d : ℕ) : Prop where
  deg : f.natDegree = d
  pos : ∀ i ≤ d, 0 < f.coeff i

private lemma PosCoeffs.lc_pos {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d) : 0 <
    f.leadingCoeff := by
  rw [leadingCoeff, hf.deg]; exact hf.pos d le_rfl

/-- Use the library's nonnegative-coefficient API above the exact degree. -/
private lemma PosCoeffs.hasNonnegCoeffs {f : ℝ[X]} {d : ℕ} (hf : PosCoeffs f d) :
    HasNonnegCoeffs f :=
  hasNonnegCoeffs_of_forall_coeff_pos (by simpa only [hf.deg] using hf.pos)

private lemma PosCoeffs.root_neg {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d)
    {x : ℝ} (hroot : f.eval x = 0) : x < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hf.hasNonnegCoeffs
    (hf.pos 0 (Nat.zero_le d)).ne' x ((mem_roots (leadingCoeff_ne_zero.mp hf.lc_pos.ne')).mpr
      hroot)

private lemma PosCoeffs.add {f g : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hf : PosCoeffs f d₁) (hg : PosCoeffs g d₂) : PosCoeffs (f + g) (max d₁ d₂) := by
  have hpos : ∀ i ≤ max d₁ d₂, 0 < (f + g).coeff i := by
    intro i hi
    rw [coeff_add]
    by_cases h1 : i ≤ d₁
    · exact add_pos_of_pos_of_nonneg (hf.pos i h1) (hg.hasNonnegCoeffs i)
    · exact add_pos_of_nonneg_of_pos (hf.hasNonnegCoeffs i) (hg.pos i (by lia))
  exact ⟨le_antisymm ((natDegree_add_le f g).trans (by rw [hf.deg, hg.deg]))
    (le_natDegree_of_ne_zero (hpos _ le_rfl).ne'), hpos⟩

private lemma PosCoeffs.C_mul {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d) {c : ℝ} (hc : 0 < c) :
    PosCoeffs (C c * f) d := by
  refine ⟨by rw [natDegree_C_mul (ne_of_gt hc), hf.deg], fun i hi => ?_⟩
  rw [coeff_C_mul]; exact mul_pos hc (hf.pos i hi)

private lemma PosCoeffs.sum_Ico {a b d : ℕ} (hab : a < b) {f : ℕ → Polynomial ℝ}
    (hf : ∀ i ∈ Ico a b, PosCoeffs (f i) d) : PosCoeffs (∑ i ∈ Ico a b, f i) d := by
  have hpos : ∀ k ≤ d, 0 < (∑ i ∈ Ico a b, f i).coeff k := by
    intro k hk
    rw [finsetSum_coeff]
    exact Finset.sum_pos (fun i hi => (hf i hi).pos k hk) ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  exact ⟨le_antisymm (natDegree_sum_le_of_forall_le _ _ (fun i hi => (hf i hi).deg.le))
    (le_natDegree_of_ne_zero (hpos d le_rfl).ne'), hpos⟩

/-- Step 1 (Degrees and positive coefficients for all `n ≥ 1` and `1 ≤ k ≤ n`). -/
private theorem posCoeffs_O2_and_qtilde2 : ∀ n ≥ 1,
    PosCoeffs (polynomial n) (n / 2) ∧ ∀ k, 1 ≤ k → k ≤ n → PosCoeffs (refined n k) ((n - 1) /
        2) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · lia
    · refine ⟨⟨by simp [polynomial_one], fun i hi => by
        simp [show i = 0 by lia, polynomial_one]⟩, fun k hk1 hk2 => ?_⟩
      have hk : k = 1 := by lia
      subst hk
      exact ⟨by simp [refined_one_one], fun i hi => by simp [show i = 0 by lia, refined_one_one]⟩
    · have hprev := ih (m + 1) (by lia) (by lia)
      have hq : ∀ k, 1 ≤ k → k ≤ m + 2 → PosCoeffs (refined (m + 2) k) ((m + 1) / 2) := by
        intro k hk1 hkm
        rw [refined_succ (m + 1) k (by lia) hk1 hkm]
        by_cases hk : 1 < k
        · have hsum := PosCoeffs.sum_Ico hk (fun j hj =>
            hprev.2 j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; lia))
          have hadd := hprev.1.add hsum
          have hmax : max ((m + 1) / 2) (m / 2) = (m + 1) / 2 := by lia
          simpa [hmax] using hadd
        · have hk1' : k = 1 := by lia
          subst hk1'; simpa using hprev.1
      have hO : PosCoeffs (polynomial (m + 2)) ((m + 2) / 2) := by
        rw [polynomial_succ (m + 1) (by lia)]
        set S : Polynomial ℝ := ∑ j ∈ Ico 1 (m + 2), C ((m + 2 - j : ℕ) : ℝ) * refined (m + 1) j
        have hS : PosCoeffs S (m / 2) := by
          apply PosCoeffs.sum_Ico (by lia)
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjm : j ≤ m + 1 := by have := (Finset.mem_Ico.mp hj).2; lia
          exact (hprev.2 j hj1 hjm).C_mul (by exact_mod_cast (by lia : 0 < m + 2 - j))
        have h1 : PosCoeffs (C ((m + 2 : ℕ) : ℝ) * polynomial (m + 1)) ((m + 1) / 2) :=
          hprev.1.C_mul (by positivity)
        have hsum_eq : ∑ j ∈ Ico 1 (m + 2), C ((m + 2 - j : ℕ) : ℝ) * markedRefined (m + 1) j
            = X * S := by
          dsimp only [S]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; unfold markedRefined; ring
        rw [hsum_eq]
        have hdeg_eq : (m + 2) / 2 = m / 2 + 1 := by lia
        have hpos : ∀ i ≤ (m + 2) / 2, 0 < (C ((m + 2 : ℕ) : ℝ) * polynomial (m + 1) + X *
            S).coeff i := by
          intro i hi
          cases i with
          | zero =>
            have hX0 : (X * S).coeff 0 = 0 := by simp
            rw [coeff_add, hX0, add_zero]
            exact h1.pos 0 (Nat.zero_le _)
          | succ r =>
            rw [coeff_add, coeff_X_mul]
            have hS_pos : 0 < S.coeff r := hS.pos r (by lia)
            by_cases hr : r + 1 ≤ (m + 1) / 2
            · linarith [h1.pos (r + 1) hr]
            · have : (C ((m + 2 : ℕ) : ℝ) * polynomial (m + 1)).coeff (r + 1) = 0 :=
                coeff_eq_zero_of_natDegree_lt (by rw [h1.deg]; lia)
              linarith
        have hle : (C ((m + 2 : ℕ) : ℝ) * polynomial (m + 1) + X * S).natDegree ≤ (m + 2) / 2 := by
          refine le_trans (natDegree_add_le _ _) (max_le (by rw [h1.deg]; lia) ?_)
          have hSne : S ≠ 0 := by intro h; have := hS.lc_pos; rw [h] at this; simp at this
          rw [natDegree_X_mul hSne, hS.deg]; lia
        have hge : (m + 2) / 2 ≤ (C ((m + 2 : ℕ) : ℝ) * polynomial (m + 1) + X * S).natDegree :=
          le_natDegree_of_ne_zero (ne_of_gt (hpos _ le_rfl))
        exact ⟨le_antisymm hle hge, hpos⟩
      exact ⟨hO, hq⟩

/-! ## Root induction and final theorems -/

/-- The full inductive invariant `P(n)` from Section 4 of `proof_j2_full.md`. -/
private structure P_ind (n : ℕ) : Prop where
  O_rr : ∃ rO : Fin (n / 2) → ℝ, RootList (polynomial n) (n / 2) rO ∧ ∀ i, rO i < 0
  q_rr : ∀ k, 1 ≤ k → k ≤ n →
    ∃ rq : Fin ((n - 1) / 2) → ℝ, RootList (refined n k) ((n - 1) / 2) rq ∧ ∀ i, rq i < 0
  q_interlace : 3 ≤ n → ∀ i j, 1 ≤ i → i < j → j ≤ n →
    ∀ ri rj, RootList (refined n i) ((n - 1) / 2) ri →
      RootList (refined n j) ((n - 1) / 2) rj → TupleStrictInterlace rj ri
  qO_interlace : 2 ≤ n → ∀ k, 1 ≤ k → k ≤ n →
    ∀ rk rO, RootList (refined n k) ((n - 1) / 2) rk →
      RootList (polynomial n) (n / 2) rO → TupleStrictInterlace rk rO

/-- Helper: `polynomial 2 = C 2 + X`. -/
private lemma O2_two : polynomial 2 = C 2 + X := by
  rw [polynomial_succ 1 le_rfl, Nat.Ico_succ_singleton, Finset.sum_singleton, polynomial_one]
  unfold markedRefined; rw [refined_one_one]; norm_num

/-- Helper: `refined 2 1 = 1` and `refined 2 2 = C 2`. -/
private lemma qtilde2_two_one : refined 2 1 = 1 := by rw [refined_succ_one 1 le_rfl, polynomial_one]
private lemma qtilde2_two_two : refined 2 2 = C 2 := by
  rw [refined_succ_succ 1 1 le_rfl le_rfl le_rfl, qtilde2_two_one, refined_one_one]
  rw [← map_one C, ← map_add]; norm_num

/-- Helper: explicit formulas for `n = 3`. -/
private lemma qtilde2_three_one : refined 3 1 = C 2 + X :=
    by rw [refined_succ_one 2 (by lia), O2_two]
private lemma qtilde2_three_two : refined 3 2 = C 3 + X := by
  rw [refined_succ_succ 2 1 (by lia) le_rfl (by lia), qtilde2_three_one, qtilde2_two_one]
  have : C (2 : ℝ) + X + 1 = (C 2 + C 1) + X := by simp; ring
  rw [this, ← map_add]; norm_num
private lemma qtilde2_three_three : refined 3 3 = C 5 + X := by
  rw [refined_succ_succ 2 2 (by lia) (by lia) le_rfl, qtilde2_three_two, qtilde2_two_two]
  have : C (3 : ℝ) + X + C 2 = (C 3 + C 2) + X := by ring
  rw [this, ← map_add]; norm_num
private lemma O2_three : polynomial 3 = C 6 + C 7 * X := by
  rw [polynomial_succ 2 (by lia), Finset.sum_Ico_succ_top (by lia : 1 ≤ 2),
    Nat.Ico_succ_singleton, Finset.sum_singleton, O2_two]
  unfold markedRefined; rw [qtilde2_two_one, qtilde2_two_two]
  norm_num
  have h1 : C (3 : ℝ) * (C 2 + X) + (C 2 * X + C 2 * X) =
      (C 3 * C 2) + (C 3 + C 2 + C 2) * X := by ring
  rw [h1, ← map_mul, ← map_add, ← map_add]; norm_num

/-- Helper: any linear polynomial `C a + C b * X` with `b > 0` is `RootList` with root `-a / b`. -/
private lemma realRooted_linear (a b : ℝ) (hb : 0 < b) :
    RootList (C a + C b * X) 1 (fun _ => -a / b) := by
  have hdeg : (C a + C b * X).natDegree = 1 := by
    have h1 : (C b * X).natDegree = 1 := by rw [natDegree_C_mul (ne_of_gt hb), natDegree_X]
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, h1]; lia), h1]
  have hlc : (C a + C b * X).leadingCoeff = b := by
    rw [leadingCoeff, hdeg, coeff_add, coeff_C, coeff_C_mul, coeff_X]; simp
  refine realRooted_of_roots (hlc.symm ▸ hb) hdeg (fun i j hij => absurd hij (by lia)) (fun _ => ?_)
  simp only [eval_add, eval_C, eval_mul, eval_X]
  field_simp [ne_of_gt hb]; ring

private lemma realRooted_const_pos (c : ℝ) (hc : 0 < c) :
    RootList (C c) 0 (fun i => Fin.elim0 i) := by
  refine ⟨by simp [hc], fun i => Fin.elim0 i, by simp⟩

/-- Base case `n = 1`. -/
private lemma P_ind_one : P_ind 1 := by
  refine ⟨⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩, fun k hk1 hk2 => ?_,
    fun h => by lia, fun h => by lia⟩
  · simpa [polynomial_one] using realRooted_const_pos 1 zero_lt_one
  · rw [show k = 1 by lia]
    exact ⟨fun i => Fin.elim0 i,
      by simpa [refined_one_one] using realRooted_const_pos 1 zero_lt_one,
      fun i => Fin.elim0 i⟩

/-- Base case `n = 2`. -/
private lemma P_ind_two : P_ind 2 := by
  have hO2_rr : RootList (polynomial 2) 1 (fun _ => -2) := by
    have h := realRooted_linear 2 1 zero_lt_one
    simpa [O2_two] using h
  refine ⟨⟨fun _ => -2, hO2_rr, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_,
    fun h => by lia, fun _ k hk1 hk2 rk rO hrk hrO => ?_⟩
  · have hcases : k = 1 ∨ k = 2 := by lia
    rcases hcases with rfl | rfl
    · exact ⟨fun i => Fin.elim0 i,
        by simpa [qtilde2_two_one] using realRooted_const_pos 1 zero_lt_one,
        fun i => Fin.elim0 i⟩
    · exact ⟨fun i => Fin.elim0 i,
        by simpa [qtilde2_two_two] using realRooted_const_pos 2 (by norm_num),
        fun i => Fin.elim0 i⟩
  · exact Or.inr ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Base case `n = 3`. -/
private lemma P_ind_three : P_ind 3 := by
  have hO3_rr : RootList (polynomial 3) 1 (fun _ => -(6 : ℝ) / 7) := by
    simpa [O2_three] using realRooted_linear 6 7 (by norm_num)
  have hq1_rr : RootList (refined 3 1) 1 (fun _ => -2) := by
    simpa [qtilde2_three_one] using realRooted_linear 2 1 zero_lt_one
  have hq2_rr : RootList (refined 3 2) 1 (fun _ => -3) := by
    simpa [qtilde2_three_two] using realRooted_linear 3 1 zero_lt_one
  have hq3_rr : RootList (refined 3 3) 1 (fun _ => -5) := by
    simpa [qtilde2_three_three] using realRooted_linear 5 1 zero_lt_one
  have hlin_int : ∀ (a b : ℝ), a < b →
      TupleStrictInterlace (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := fun a b hab =>
    Or.inl ⟨rfl, zero_lt_one, fun _ => hab, fun k hk => by lia⟩
  refine ⟨⟨fun _ => -(6 : ℝ) / 7, hO3_rr, fun _ => by norm_num⟩, fun k hk1 hk2 => ?_,
    fun _ i j hi1 hij hj3 ri rj hri hrj => ?_, fun _ k hk1 hk2 rk rO hrk hrO => ?_⟩
  · have : k = 1 ∨ k = 2 ∨ k = 3 := by lia
    rcases this with rfl | rfl | rfl
    · exact ⟨_, hq1_rr, fun _ => by norm_num⟩
    · exact ⟨_, hq2_rr, fun _ => by norm_num⟩
    · exact ⟨_, hq3_rr, fun _ => by norm_num⟩
  · have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by lia
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hri.unique_roots hq1_rr, hrj.unique_roots hq2_rr]; exact hlin_int (-3) (-2) (by norm_num)
    · rw [hri.unique_roots hq1_rr, hrj.unique_roots hq3_rr]; exact hlin_int (-5) (-2) (by norm_num)
    · rw [hri.unique_roots hq2_rr, hrj.unique_roots hq3_rr]; exact hlin_int (-5) (-3) (by norm_num)
  · rw [hrO.unique_roots hO3_rr]
    have : k = 1 ∨ k = 2 ∨ k = 3 := by lia
    rcases this with rfl | rfl | rfl
    · rw [hrk.unique_roots hq1_rr]; exact hlin_int (-2) (-(6 : ℝ) / 7) (by norm_num)
    · rw [hrk.unique_roots hq2_rr]; exact hlin_int (-3) (-(6 : ℝ) / 7) (by norm_num)
    · rw [hrk.unique_roots hq3_rr]; exact hlin_int (-5) (-(6 : ℝ) / 7) (by norm_num)

/-- refined next roots. -/
private lemma refined_next_roots (n : ℕ) (hn : 3 ≤ n) (hcur : P_ind n) : ∀ k, 1 ≤ k → k ≤ n + 1 →
    ∃ rq : Fin (n / 2) → ℝ, RootList (refined (n + 1) k) (n / 2) rq ∧ (∀ i, rq i < 0) ∧
      (∀ m, k ≤ m → m ≤ n → ∀ rm, RootList (refined n m) ((n - 1) / 2) rm →
        TupleStrictInterlace rm rq) := by
  have hpos_n1 := posCoeffs_O2_and_qtilde2 (n + 1) (by lia)
  obtain ⟨rO_n, hO_n_rr, hO_n_neg⟩ := hcur.O_rr
  intro k hk1 hkn1
  induction k with
  | zero => lia
  | succ k' ih =>
    by_cases hk'0 : k' = 0
    · subst hk'0
      refine ⟨rO_n, by rwa [refined_succ_one n (by lia)], hO_n_neg, fun m hm1 hmn rm hrm => ?_⟩
      exact hcur.qO_interlace (by lia) m hm1 hmn rm rO_n hrm hO_n_rr
    · rcases ih (by lia) (by lia) with ⟨rq_prev, hq_prev_rr, _, hprev_int⟩
      rcases hcur.q_rr k' (by lia) (by lia) with ⟨rm_k', hm_k'_rr, _⟩
      have hint_k' : TupleStrictInterlace rm_k' rq_prev :=
        hprev_int k' le_rfl (by lia) rm_k' hm_k'_rr
      have hpos_next := hpos_n1.2 (k' + 1) (by lia) hkn1
      simp only [Nat.add_sub_cancel] at hpos_next
      have hW_pos : ∀ t : ℝ, 0 < (wronskian (refined n k') (refined (n + 1) (k' + 1))).eval t := by
        intro t
        rw [refined_succ_succ n k' (by lia) (by lia) (by lia), Polynomial.wronskian_add_right,
          Polynomial.wronskian_self_eq_zero, add_zero]
        exact lemma_1_1_necessity hm_k'_rr hq_prev_rr hint_k' t
      have hdeg_rel : ((refined (n + 1) (k' + 1)).natDegree = (n - 1) / 2 ∧ 0 < (n - 1) / 2) ∨
          (refined (n + 1) (k' + 1)).natDegree = (n - 1) / 2 + 1 := by
        rw [hpos_next.deg]; lia
      rcases lemma_1_1_sufficiency hm_k'_rr hpos_next.lc_pos hdeg_rel
          (fun i => hW_pos (rm_k' i)) with ⟨rq_raw, hrq_raw_rr, _⟩
      let rq : Fin (n / 2) → ℝ := fun i => rq_raw (i.cast hpos_next.deg.symm)
      have hrq_rr : RootList (refined (n + 1) (k' + 1)) (n / 2) rq := by
        exact hrq_raw_rr.reindex hpos_next.deg.symm
      have hrq_neg : ∀ i, rq i < 0 := fun i => hpos_next.root_neg (hrq_rr.eval_root i)
      refine ⟨rq, hrq_rr, hrq_neg, fun m hm_ge hmn rm hrm => ?_⟩
      -- Right cone: `refined n m ≺_str refined (n + 1) k'` AND `refined n m ≺_str refined n k'`!
      have h1 := hprev_int m (by lia) hmn rm hrm
      have h2 := hcur.q_interlace hn k' m (by lia) (by lia) hmn rm_k' rm hm_k'_rr hrm
      have hW_m : ∀ t : ℝ, 0 < (wronskian (refined n m) (refined (n + 1) (k' + 1))).eval t := by
        intro t
        rw [refined_succ_succ n k' (by lia) (by lia) (by lia), Polynomial.wronskian_add_right,
          eval_add]
        exact add_pos (lemma_1_1_necessity hrm hq_prev_rr h1 t)
          (lemma_1_1_necessity hrm hm_k'_rr h2 t)
      rcases lemma_1_1_sufficiency hrm hpos_next.lc_pos hdeg_rel
          (fun i => hW_m (rm i)) with ⟨rq_m, hrq_m_rr, hint_m⟩
      -- Transfer `hint_m` from `rq_m` to `rq` via uniqueness of roots!
      have heq_roots : (fun i : Fin (n / 2) => rq_m (i.cast hpos_next.deg.symm)) = rq := by
        have hrq_m_rr' : RootList (refined (n + 1) (k' + 1)) (n / 2)
            (fun i => rq_m (i.cast hpos_next.deg.symm)) := by
          exact hrq_m_rr.reindex hpos_next.deg.symm
        exact hrq_m_rr'.unique_roots hrq_rr
      rcases hint_m with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, h1', h2'⟩
      · refine Or.inl ⟨by rw [hpos_next.deg] at heq; lia, hpos, fun i => ?_, fun i hi => ?_⟩
        · have := h1' i; rw [← heq_roots]; simpa using this
        · have := h2' i hi; rw [← heq_roots]; simpa using this
      · refine Or.inr ⟨by rw [hpos_next.deg] at heq; lia, fun i => ?_, fun i => ?_⟩
        · have := h1' i; rw [← heq_roots]; simpa using this
        · have := h2' i; rw [← heq_roots]; simpa using this

/-- refined next pairwise. -/
private lemma refined_next_pairwise (n : ℕ) (hn : 3 ≤ n) (hcur : P_ind n) : ∀ a b, 1 ≤ a → a < b
    → b ≤ n + 1 →
    ∀ ra rb, RootList (refined (n + 1) a) (n / 2) ra →
      RootList (refined (n + 1) b) (n / 2) rb → TupleStrictInterlace rb ra := by
  have hpos_n1 := posCoeffs_O2_and_qtilde2 (n + 1) (by lia)
  have hStep2a := refined_next_roots n hn hcur
  intro a b ha1 hab hbn1 ra rb hra hrb
  -- `refined (n + 1) b = refined (n + 1) a + S_{a, b}` where `S_{a, b} = ∑_{j=a}^{b-1} refined
  -- n j`
  set S : Polynomial ℝ := ∑ j ∈ Ico a b, refined n j
  have hqb_eq : refined (n + 1) b = refined (n + 1) a + S := by
    rw [refined_succ n b (by lia) (by lia) hbn1,
      refined_succ n a (by lia) ha1 (by lia), add_assoc]
    congr 1
    exact (Finset.sum_Ico_consecutive (refined n) ha1 hab.le).symm
  have hW_Sa : ∀ t : ℝ, 0 < (wronskian S (refined (n + 1) a)).eval t := by
    intro t
    dsimp only [S]
    rw [Polynomial.wronskian_sum_left, eval_finsetSum]
    apply Finset.sum_pos
    · intro j hj
      have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
      have hjb : j < b := (Finset.mem_Ico.mp hj).2
      rcases hStep2a a ha1 (by lia) with ⟨ra', hra', _, hint_a⟩
      rcases hcur.q_rr j (by lia) (by lia) with ⟨rj, hrj, _⟩
      have hint_ja := hint_a j hja (by lia) rj hrj
      rw [hra'.unique_roots hra] at hint_ja
      exact lemma_1_1_necessity hrj hra hint_ja t
    · exact ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  have hW_ba : ∀ t : ℝ, 0 < (wronskian (refined (n + 1) b) (refined (n + 1) a)).eval t := by
    intro t
    rw [hqb_eq, Polynomial.wronskian_add_left, Polynomial.wronskian_self_eq_zero, zero_add]
    exact hW_Sa t
  have hpos_b := hpos_n1.2 b (by lia) hbn1
  simp only [Nat.add_sub_cancel] at hpos_b
  rcases lemma_1_2_left_sufficiency hra hpos_b.lc_pos
      (Or.inl ⟨hpos_b.deg.symm,
          by rw [hpos_b.deg]; lia⟩) (fun i => hW_ba (ra i)) with ⟨rb_raw, hrb_raw, hint_ba⟩
  have heq_rb : (fun i : Fin (n / 2) => rb_raw (i.cast hpos_b.deg.symm)) = rb := by
    have hrb_raw' : RootList (refined (n + 1) b) (n / 2) (fun i => rb_raw (i.cast
        hpos_b.deg.symm)) := by
      exact hrb_raw.reindex hpos_b.deg.symm
    exact hrb_raw'.unique_roots hrb
  rcases hint_ba with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, _, _⟩
  · refine Or.inl ⟨rfl, by lia, fun i => ?_, fun i hi => ?_⟩
    · have := h1' (i.cast hpos_b.deg.symm); rw [← heq_rb]; simpa using this
    · have := h2' (i.cast hpos_b.deg.symm) (by simp; lia); rw [← heq_rb]; simpa using this
  · rw [hpos_b.deg] at heq; lia

/-- consecutive wronskian pos. -/
private lemma consecutive_wronskian_pos (n : ℕ) (hn : 3 ≤ n) (hcur : P_ind n) : ∀ t : ℝ, 0 <
  (wronskian (polynomial n) (polynomial (n + 1))).eval t := by
  obtain ⟨rO_n, hO_n_rr, hO_n_neg⟩ := hcur.O_rr
  intro t
  rw [polynomial_succ n (by lia), Polynomial.wronskian_add_right, Polynomial.wronskian_C_mul_right,
    Polynomial.wronskian_self_eq_zero, mul_zero, zero_add,
    Polynomial.wronskian_sum_right, eval_finsetSum]
  apply Finset.sum_pos
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; lia
    rw [Polynomial.wronskian_C_mul_right, eval_mul, eval_C]
    apply mul_pos (by exact_mod_cast (by lia : 0 < n + 1 - j))
    rcases hcur.q_rr j hj1 hjn with ⟨rj, hrj, hrj_neg⟩
    have hint_j := hcur.qO_interlace (by lia) j hj1 hjn rj rO_n hrj hO_n_rr
    have hshift := (lemma_1_3_shift_iff hrj_neg hO_n_neg (by lia)).mp hint_j
    have hqj_rr := realRooted_X_mul hrj hrj_neg
    exact lemma_1_1_necessity hO_n_rr hqj_rr hshift t
  · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩⟩

/-- Strict interlacing excludes simultaneous zeros of the two consecutive rows. -/
private lemma consecutive_row_squares_pos (n : ℕ) (hn : 3 ≤ n)
    (hprev : P_ind (n - 1)) (hcur : P_ind n) (t : ℝ) :
    0 < ((n + 1 : ℕ) : ℝ) * (polynomial n).eval t ^ 2 +
      ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (polynomial (n - 1)).eval t ^ 2 := by
  obtain ⟨rO_n, hO_n_rr, _⟩ := hcur.O_rr
  have hc1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc2 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2 := by positivity
  by_cases h0 : (polynomial n).eval t = 0
  · -- Since `O_{n-1} = refined n 1 ≺_str O_n`, `O_{n-1}(t) ≠ 0` when `O_n(t) = 0`!
    rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, _⟩
    have hq1_eq : refined n 1 = polynomial (n - 1) := by
      have := refined_succ_one (n - 1) (by lia)
      rwa [show n - 1 + 1 = n by lia] at this
    have hint_prev := hcur.qO_interlace (by lia) 1 le_rfl (by lia) rO_prev rO_n
      (by rwa [hq1_eq]) hO_n_rr
    have hne : (polynomial (n - 1)).eval t ≠ 0 := fun hprevroot =>
      hO_prev_rr.no_common_root hO_n_rr hint_prev hprevroot h0
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc1.le (sq_nonneg _))
      (mul_pos hc2 (sq_pos_of_ne_zero hne))
  · exact add_pos_of_pos_of_nonneg (mul_pos hc1 (sq_pos_of_ne_zero h0))
      (mul_nonneg hc2.le (sq_nonneg _))

/-- marked last wronskian pos. -/
private lemma marked_last_wronskian_pos (n : ℕ) (hn : 3 ≤ n)
    (hprev : P_ind (n - 1)) (hcur : P_ind n) (t : ℝ) :
    0 < (wronskian (polynomial (n + 1)) (markedRefined (n + 1) (n + 1))).eval t := by
  obtain ⟨rO_n, hO_n_rr, hO_n_neg⟩ := hcur.O_rr
  rw [wronskian_polynomial_markedRefined_last n (by lia)]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_finsetSum]
  -- Term 1 + Term 4: `(n+1) O_n(t)^2 + (n^2(n+3)/2) O_{n-1}(t)^2 > 0` because `O_{n-1} ≺_str
  -- O_n`!
  have hsq_pos := consecutive_row_squares_pos n hn hprev hcur t
  -- Term 2: `∑ j, (n + 1 - j) W(X * O_n, q_{n, j}) ≥ 0`
  have hT2 : 0 ≤ ∑ j ∈ Ico 1 (n + 1),
      (C ((n + 1 - j : ℕ) : ℝ) * wronskian (markedRefined n j) (X * polynomial n)).eval t := by
    apply Finset.sum_nonneg; intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; lia
    rw [eval_mul, eval_C]
    apply mul_nonneg (by positivity)
    unfold markedRefined; rw [Polynomial.wronskian_mul_both, eval_mul, eval_pow, eval_X]
    rcases hcur.q_rr j hj1 hjn with ⟨rj, hrj, _⟩
    have hint_j := hcur.qO_interlace (by lia) j hj1 hjn rj rO_n hrj hO_n_rr
    exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hrj hO_n_rr hint_j t).le
  -- Term 3: `∑ k, (k - 1) W(q_{n, k}, O_n) ≥ 0`
  have hT3 : 0 ≤ ∑ k ∈ Ico 1 (n + 1),
      (C ((k - 1 : ℕ) : ℝ) * wronskian (polynomial n) (markedRefined n k)).eval t := by
    apply Finset.sum_nonneg; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; lia
    rw [eval_mul, eval_C]
    apply mul_nonneg (by positivity)
    rcases hcur.q_rr k hk1 hkn with ⟨rk, hrk, hrk_neg⟩
    have hint_k := hcur.qO_interlace (by lia) k hk1 hkn rk rO_n hrk hO_n_rr
    have hshift := (lemma_1_3_shift_iff hrk_neg hO_n_neg (by lia)).mp hint_k
    exact (lemma_1_1_necessity hO_n_rr (realRooted_X_mul hrk hrk_neg) hshift t).le
  -- Term 5: `∑ a, n(n-a)(n-a+3)/2 * (W(q_{n-1, a}, O_{n-1}) + W(X * O_{n-1}, q_{n-1, a})) ≥ 0`
  have hT5 : 0 ≤ ∑ a ∈ Ico 1 n,
      (C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
        (wronskian (polynomial (n - 1)) (markedRefined (n - 1) a) +
          wronskian (markedRefined (n - 1) a) (X * polynomial (n - 1)))).eval t := by
    apply Finset.sum_nonneg; intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; lia
    rw [eval_mul, eval_C, eval_add]
    have hcoeff_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : a ≤ n)
      have hna : 0 ≤ (n : ℝ) - a := sub_nonneg.mpr h1
      positivity
    apply mul_nonneg hcoeff_nn
    rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, hO_prev_neg⟩
    rcases hprev.q_rr a ha1 han with ⟨ra, hra, hra_neg⟩
    have hint_a := hprev.qO_interlace (by lia) a ha1 han ra rO_prev hra hO_prev_rr
    have hshift := (lemma_1_3_shift_iff hra_neg hO_prev_neg (by lia)).mp hint_a
    have h1 := (lemma_1_1_necessity hO_prev_rr (realRooted_X_mul hra hra_neg) hshift t).le
    have h2 : 0 ≤ (wronskian (markedRefined (n - 1) a) (X * polynomial (n - 1))).eval t := by
      unfold markedRefined; rw [Polynomial.wronskian_mul_both, eval_mul, eval_pow, eval_X]
      exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hra hO_prev_rr hint_a t).le
    change 0 ≤ (wronskian (polynomial (n - 1)) (X * refined (n - 1) a)).eval t +
      (wronskian (markedRefined (n - 1) a) (X * polynomial (n - 1))).eval t
    linarith
  simp only [eval_mul, eval_C, eval_add] at hT2 hT3 hT5
  linarith

/-- refined last interlaces next. -/
private lemma refined_last_interlaces_next (n : ℕ) (hn : 3 ≤ n)
    (rO_n1 : Fin ((n + 1) / 2) → ℝ)
    (hO_n1_rr : RootList (polynomial (n + 1)) ((n + 1) / 2) rO_n1)
    (rq_top : Fin (n / 2) → ℝ)
    (hq_top_rr : RootList (refined (n + 1) (n + 1)) (n / 2) rq_top)
    (hq_top_neg : ∀ i, rq_top i < 0)
    (hO_n1_neg : ∀ i, rO_n1 i < 0)
    (hW_top : ∀ t : ℝ,
      0 < (wronskian (polynomial (n + 1)) (markedRefined (n + 1) (n + 1))).eval t) :
          TupleStrictInterlace rq_top rO_n1 := by
  have hq2_top_rr := realRooted_X_mul hq_top_rr hq_top_neg
  have hdeg_q2 : (X * refined (n + 1) (n + 1)).natDegree = n / 2 + 1 := hq2_top_rr.natDegree_eq
  have hdeg_rel : ((X * refined (n + 1) (n + 1)).natDegree = (n + 1) / 2 ∧ 0 < (n + 1) / 2) ∨
      (X * refined (n + 1) (n + 1)).natDegree = (n + 1) / 2 + 1 := by
    rw [hdeg_q2]; lia
  rcases lemma_1_1_sufficiency hO_n1_rr hq2_top_rr.lc_pos hdeg_rel
      (fun i => hW_top (rO_n1 i)) with ⟨rq2_raw, hrq2_raw, hint_O_q2⟩
  have heq_q2 : (fun i : Fin (n / 2 + 1) => rq2_raw (i.cast hdeg_q2.symm)) =
      (fun i : Fin (n / 2 + 1) => if hi : i.val < n / 2 then rq_top ⟨i.val, hi⟩ else 0) := by
    have hrq2_raw' : RootList (X * refined (n + 1) (n + 1)) (n / 2 + 1)
        (fun i => rq2_raw (i.cast hdeg_q2.symm)) := by
      exact hrq2_raw.reindex hdeg_q2.symm
    exact hrq2_raw'.unique_roots hq2_top_rr
  have hint_O_q2' : TupleStrictInterlace rO_n1
      (fun i : Fin (n / 2 + 1) => if hi : i.val < n / 2 then rq_top ⟨i.val, hi⟩ else 0) := by
    rcases hint_O_q2 with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, h1', h2'⟩
    · refine Or.inl ⟨by rw [hdeg_q2] at heq; lia, hpos, fun i => ?_, fun i hi => ?_⟩
      · have := h1' i; rw [← heq_q2]; simpa using this
      · have := h2' i hi; rw [← heq_q2]; simpa using this
    · refine Or.inr ⟨by rw [hdeg_q2] at heq; lia, fun i => ?_, fun i => ?_⟩
      · have := h1' i; rw [← heq_q2]; simpa using this
      · have := h2' i; rw [← heq_q2]; simpa using this
  exact (lemma_1_3_shift_iff hq_top_neg hO_n1_neg (by lia)).mpr hint_O_q2'

private lemma P_ind_step (n : ℕ) (hn : 3 ≤ n) (hprev : P_ind (n - 1)) (hcur : P_ind n) :
    P_ind (n + 1) := by
  have hpos_n1 := posCoeffs_O2_and_qtilde2 (n + 1) (by lia)
  rcases hcur.O_rr with ⟨rO_n, hO_n_rr, hO_n_neg⟩
  -- Step 2a (Inner induction on `k ∈ [1, n + 1]`):
  -- `refined (n + 1) k` is real-rooted with negative roots and `refined n m ≺_str refined (n + 1)
  -- k` for `m ≥ k`.
  have hStep2a := refined_next_roots n hn hcur
  -- Step 2b: Pairwise strict interlacing `refined (n + 1) b ≺_str refined (n + 1) a` for `1 ≤ a <
  -- b ≤ n + 1`
  have hStep2b := refined_next_pairwise n hn hcur
  -- Step 3: Real-rootedness of `polynomial (n + 1)` and `polynomial n ≺_str polynomial (n + 1)`
  have hW_O := consecutive_wronskian_pos n hn hcur
  have hpos_On1 := hpos_n1.1
  have hdeg_On1 : ((polynomial (n + 1)).natDegree = n / 2 ∧ 0 < n / 2) ∨
      (polynomial (n + 1)).natDegree = n / 2 + 1 := by
    rw [hpos_On1.deg]; lia
  rcases lemma_1_1_sufficiency hO_n_rr hpos_On1.lc_pos hdeg_On1
      (fun i => hW_O (rO_n i)) with ⟨rO_raw, hrO_raw, hint_On1_raw⟩
  let rO_n1 : Fin ((n + 1) / 2) → ℝ := fun i => rO_raw (i.cast hpos_On1.deg.symm)
  have hO_n1_rr : RootList (polynomial (n + 1)) ((n + 1) / 2) rO_n1 := by
    exact hrO_raw.reindex hpos_On1.deg.symm
  have hO_n1_neg : ∀ i, rO_n1 i < 0 := fun i => hpos_On1.root_neg (hO_n1_rr.eval_root i)
  have hint_q1_O : TupleStrictInterlace rO_n rO_n1 := by
    rcases hint_On1_raw with ⟨heq, hpos, h1', h2'⟩ | ⟨heq, h1', h2'⟩
    · refine Or.inl ⟨by rw [hpos_On1.deg] at heq; lia, hpos, fun i => ?_, fun i hi => ?_⟩
      · simpa [rO_n1] using h1' i
      · simpa [rO_n1] using h2' i hi
    · refine Or.inr ⟨by rw [hpos_On1.deg] at heq; lia, fun i => ?_, fun i => ?_⟩
      · simpa [rO_n1] using h1' i
      · simpa [rO_n1] using h2' i
  -- Step 4: Strict interlacing `refined (n + 1) (n + 1) ≺_str polynomial (n + 1)` via Lemma 3.1!
  have hW_top := marked_last_wronskian_pos n hn hprev hcur
  -- Deduce `refined (n + 1) (n + 1) ≺_str polynomial (n + 1)` from `hW_top`!
  rcases hStep2a (n + 1) (by lia) le_rfl with ⟨rq_top, hq_top_rr, hq_top_neg, _⟩
  have hint_top_O := refined_last_interlaces_next n hn rO_n1 hO_n1_rr rq_top hq_top_rr
      hq_top_neg hO_n1_neg hW_top
  -- Step 5: Assemble `P_ind (n + 1)` using the Sandwich Lemma!
  refine ⟨⟨rO_n1, hO_n1_rr, hO_n1_neg⟩, fun k hk1 hkn1 => ?_,
    fun _ i j hi1 hij hjn1 ri rj hri hrj => by
      exact hStep2b i j hi1 hij hjn1 ri rj hri hrj,
    fun _ k hk1 hkn1 rk rO hrk hrO => ?_⟩
  · rcases hStep2a k hk1 hkn1 with ⟨rq, hrq, hrq_neg, _⟩
    exact ⟨rq, by simpa using hrq, hrq_neg⟩
  · rw [hrO.unique_roots hO_n1_rr]
    have h1 : ∀ i : Fin (n / 2), rq_top i ≤ rk i := by
      by_cases hkn : k = n + 1
      · subst hkn; rw [hrk.unique_roots hq_top_rr]; intro i; exact le_rfl
      · have hint := hStep2b k (n + 1) hk1 (by lia) le_rfl rk rq_top hrk hq_top_rr
        rcases hint with ⟨_, _, hle, _⟩ | ⟨heq, _, _⟩
        · intro i; exact le_of_lt (hle i)
        · lia
    have h2 : ∀ i : Fin (n / 2), rk i ≤ rO_n i := by
      by_cases hk1' : k = 1
      · subst hk1'
        have hq1_rr : RootList (refined (n + 1) 1) (n / 2) rO_n := by
          rwa [refined_succ_one n (by lia)]
        rw [hrk.unique_roots hq1_rr]; intro i; exact le_rfl
      · have hq1_rr : RootList (refined (n + 1) 1) (n / 2) rO_n := by
          rwa [refined_succ_one n (by lia)]
        have hint := hStep2b 1 k le_rfl (by lia) hkn1 rO_n rk hq1_rr hrk
        rcases hint with ⟨_, _, hle, _⟩ | ⟨heq, _, _⟩
        · intro i; exact le_of_lt (hle i)
        · lia
    exact lemma_1_4_sandwich h1 h2 hint_top_O hint_q1_O

/-- Full induction: `P_ind n` holds for all `n ≥ 1`. -/
private theorem P_ind_all : ∀ n ≥ 1, P_ind n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · lia
    · exact P_ind_one
    · exact P_ind_two
    · exact P_ind_three
    · exact P_ind_step (m + 3) (by lia) (ih (m + 2) (by lia) (by lia))
        (ih (m + 3) (by lia) (by lia))

/-- **Main Theorem (Full `j = 2` Case of Alexandersson's Ordered Big-Block Conjecture):**
    1. For every `n ≥ 1`, `O_n(t)` has degree `⌊n / 2⌋`, positive coefficients, and all roots
       real, simple, and strictly negative.
    2. For every `n ≥ 2`, `O_n(t) ≺_str O_{n+1}(t)` (strict Obreschkoff interlacing). -/
private theorem alexandersson_j2_full :
    (∀ n ≥ 1, PosCoeffs (polynomial n) (n / 2) ∧
      ∃ rO : Fin (n / 2) → ℝ, RootList (polynomial n) (n / 2) rO ∧ ∀ i, rO i < 0) ∧
    (∀ n ≥ 2, ∀ r1 r2, RootList (polynomial n) (n / 2) r1 →
      RootList (polynomial (n + 1)) ((n + 1) / 2) r2 → TupleStrictInterlace r1 r2) := by
  refine ⟨fun n hn => ⟨(posCoeffs_O2_and_qtilde2 n hn).1, (P_ind_all n hn).O_rr⟩,
    fun n hn r1 r2 hr1 hr2 => ?_⟩
  have hP := P_ind_all (n + 1) (by lia)
  have hq1 : refined (n + 1) 1 = polynomial n := refined_succ_one n (by lia)
  have hr1' : RootList (refined (n + 1) 1) ((n + 1 - 1) / 2) r1 := by
    simpa [hq1] using hr1
  exact hP.qO_interlace (by lia) 1 le_rfl (by lia) r1 r2 hr1' hr2

/-- Exact degree and simple strictly negative roots in every rank, including rank zero. -/
theorem polynomial_roots (n : ℕ) :
    (polynomial n).natDegree = n / 2 ∧ HasSimpleNegativeRoots (polynomial n) := by
  cases n with
  | zero =>
    have hp : polynomial 0 = 1 := rfl
    rw [hp]
    exact ⟨by simp, HasSimpleNegativeRoots.of_natDegree_eq_zero (by simp) (by simp)⟩
  | succ n =>
    obtain ⟨hpos, r, hr, hneg⟩ := alexandersson_j2_full.1 (n + 1) (by lia)
    exact ⟨hpos.deg, hr.hasSimpleNegativeRoots hneg⟩

/-- Consecutive rows strictly interlace in both parity cases, with strict root inequalities. -/
theorem polynomial_strictInterlaces_succ (n : ℕ) (hn : 2 ≤ n) :
    StrictInterlaces (polynomial n) (polynomial (n + 1)) := by
  obtain ⟨_, r, hr, _⟩ := alexandersson_j2_full.1 n (by lia)
  obtain ⟨_, s, hs, _⟩ := alexandersson_j2_full.1 (n + 1) (by lia)
  exact hr.strictInterlaces hs (alexandersson_j2_full.2 n hn r s hr hs)

end RealRooted.OrderedBigBlocks
