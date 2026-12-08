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
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import RealRooted.Wronskian.Forward
import RealRooted.Bezoutian.RootEvaluation
import RealRooted.Wronskian.CauchyBinet
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Data.Nat.Choose.Sum

/-!
# Fully ordered set partitions counted by nonsingleton blocks

Adapted from Khaled Abdelli's MIT-licensed `OrderedBigBlockJ2.lean`, commit
`e0d06ccdb45de4c48173829b2ef56ec60764741e`, modified for RealRooted:
https://github.com/1khvled/ordered-big-blocks.
The last-letter recurrence and Wronskian cancellation are from Sections 2--4
of `docs/proof_j2_full.md`, version 1.1.0, DOI 10.5281/zenodo.24835198.
Root tuples used in the proof are private bookkeeping; the exported conclusions
use `HasSimpleNegativeRoots` and `StrictInterlaces`.
-/

@[expose] public section

open scoped BigOperators
open Finset Polynomial Filter

namespace RealRooted.OrderedBigBlocks

/-! ## Section 1: Wronskian Algebra and Interlacing Preliminaries -/

/-- Polynomial Wronskian `W(g, f) = g' * f - g * f'`. -/
private noncomputable def W (g f : Polynomial ℝ) : Polynomial ℝ := wronskian f g

@[simp] private lemma W_self (f : Polynomial ℝ) : W f f = 0 := by unfold W wronskian; ring
private lemma W_skew (f g : ℝ[X]) : W f g = -W g f :=
  (Polynomial.wronskian_neg_eq f g).symm
@[simp] private lemma W_zero_left (g : ℝ[X]) : W 0 g = 0 :=
  Polynomial.wronskian_zero_right g
@[simp] private lemma W_zero_right (f : ℝ[X]) : W f 0 = 0 :=
  Polynomial.wronskian_zero_left f
private lemma W_add_left (f₁ f₂ g : ℝ[X]) : W (f₁ + f₂) g = W f₁ g + W f₂ g :=
  Polynomial.wronskian_add_right g f₁ f₂
private lemma W_add_right (f g₁ g₂ : ℝ[X]) : W f (g₁ + g₂) = W f g₁ + W f g₂ :=
  Polynomial.wronskian_add_left g₁ g₂ f
private lemma W_C_mul_left (c : ℝ) (f g : ℝ[X]) : W (C c * f) g = C c * W f g :=
  Polynomial.wronskian_C_mul_right c g f
private lemma W_C_mul_right (c : ℝ) (f g : ℝ[X]) : W f (C c * g) = C c * W f g :=
  Polynomial.wronskian_C_mul_left c g f
private lemma W_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (g : ℝ[X]) :
    W (∑ i ∈ s, f i) g = ∑ i ∈ s, W (f i) g :=
  Polynomial.wronskian_sum_right s g f
private lemma W_sum_right {ι : Type*} (s : Finset ι) (f : ℝ[X]) (g : ι → ℝ[X]) :
    W f (∑ i ∈ s, g i) = ∑ i ∈ s, W f (g i) :=
  Polynomial.wronskian_sum_left s g f
private lemma W_X_mul_self (f : ℝ[X]) : W (X * f) f = f ^ 2 :=
  Polynomial.wronskian_X_mul_right f
private lemma W_X_mul_X_mul (g f : ℝ[X]) : W (X * g) (X * f) = X ^ 2 * W g f :=
  Polynomial.wronskian_mul_both X f g

private lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

/-- A polynomial `f` is real-rooted with simple roots `α : Fin d → ℝ` and positive leading coeff. -/
private structure RootList (f : Polynomial ℝ) (d : ℕ) (α : Fin d → ℝ) : Prop where
  lc_pos : 0 < f.leadingCoeff
  strictMono : StrictMono α
  factor : f = C f.leadingCoeff * ∏ i : Fin d, (X - C (α i))

private lemma RootList.ne_zero {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) : f ≠ 0 := by
  intro h; have := hf.lc_pos; rw [h] at this; simp at this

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

private lemma RootList.eval_deriv_root {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (k : Fin d) :
    f.derivative.eval (α k) = f.leadingCoeff * ∏ j ∈ univ.erase k, (α k - α j) := by
  conv_lhs => rw [hf.factor]
  rw [derivative_C_mul, eval_mul, eval_C,
    Polynomial.eval_derivative_prod_X_sub_C_univ_at_root]

private lemma sign_prod_sub_of_strictMono {d : ℕ} {α : Fin d → ℝ} (hα : StrictMono α) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - 1 - k.val) * ∏ j ∈ univ.erase k, (α k - α j) := by
  have hsplit : univ.erase k =
      (univ.filter (fun j : Fin d => j < k)) ∪ (univ.filter (fun j : Fin d => k < j)) := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (univ.filter (fun j : Fin d => j < k))
      (univ.filter (fun j : Fin d => k < j)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  rw [hsplit, Finset.prod_union hdisj]
  have hcard : (univ.filter (fun j : Fin d => k < j)).card = d - 1 - k.val := by
    have hbij : (univ.filter (fun j : Fin d => k < j)).card = (Ico (k.val + 1) d).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; exact ⟨hj.2, j.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; lia
  have hpos1 : 0 < ∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - α j) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hα (Finset.mem_filter.mp hj).2)
  have hpos2 : 0 < (-1 : ℝ) ^ (d - 1 - k.val) *
      ∏ j ∈ univ.filter (fun j : Fin d => k < j), (α k - α j) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    have hlt : α k < α j := hα (Finset.mem_filter.mp hj).2
    linarith
  have hrearr :
      (-1 : ℝ) ^ (d - 1 - k.val) *
        ((∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - α j)) *
          ∏ j ∈ univ.filter (fun j : Fin d => k < j), (α k - α j)) =
      (∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - α j)) *
        ((-1 : ℝ) ^ (d - 1 - k.val) *
          ∏ j ∈ univ.filter (fun j : Fin d => k < j), (α k - α j)) := by ring
  rw [hrearr]
  exact mul_pos hpos1 hpos2

private lemma RootList.sign_deriv_root {f : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k) := by
  rw [hf.eval_deriv_root]
  have h := sign_prod_sub_of_strictMono hf.strictMono k
  have hre : (-1 : ℝ) ^ (d - 1 - k.val) * (f.leadingCoeff * ∏ j ∈ univ.erase k, (α k - α j)) =
      f.leadingCoeff * ((-1 : ℝ) ^ (d - 1 - k.val) * ∏ j ∈ univ.erase k, (α k - α j)) := by ring
  rw [hre]
  exact mul_pos hf.lc_pos h

/-- Strict interlacing of root tuples `α : Fin d → ℝ` and `β : Fin e → ℝ`. -/
private def TupleStrictInterlace {d e : ℕ} (α : Fin d → ℝ) (β : Fin e → ℝ) : Prop :=
  (∃ h : e = d, 0 < d ∧
    (∀ k : Fin d, α k < β (k.cast h.symm)) ∧
    (∀ (k : Fin d) (hk : k.val + 1 < d), β (k.cast h.symm) < α ⟨k.val + 1, hk⟩)) ∨
  (∃ h : e = d + 1,
    (∀ k : Fin d, β ⟨k.val, by lia⟩ < α k) ∧
    (∀ k : Fin d, α k < β ⟨k.val + 1, by lia⟩))

/-- Alternating signs for equal-degree strictly interlacing root tuples. -/
private lemma sign_eval_same_degree {g : ℝ[X]} {d : ℕ} {α β : Fin d → ℝ}
    (hg : RootList g d β) (hlt1 : ∀ k, α k < β k)
    (hlt2 : ∀ (k : Fin d) (hk : k.val + 1 < d), β k < α ⟨k.val + 1, hk⟩)
    (k : Fin d) : 0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k) := by
  rw [hg.eval_eq]
  have hre : (-1 : ℝ) ^ (d - k.val) * (g.leadingCoeff * ∏ j : Fin d, (α k - β j)) =
      g.leadingCoeff * ((-1 : ℝ) ^ (d - k.val) * ∏ j : Fin d, (α k - β j)) := by ring
  rw [hre]
  refine mul_pos hg.lc_pos ?_
  have hsplit : (univ : Finset (Fin d)) =
      (univ.filter (fun j : Fin d => j < k)) ∪ (univ.filter (fun j : Fin d => k ≤ j)) := by
    ext j
    simp only [mem_univ, mem_union, mem_filter, true_and]
    exact (iff_true_intro (lt_or_ge j k)).symm
  have hdisj : Disjoint (univ.filter (fun j : Fin d => j < k))
      (univ.filter (fun j : Fin d => k ≤ j)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [mem_filter] at h1 h2; exact not_lt_of_ge h2.2 h1.2
  rw [hsplit, Finset.prod_union hdisj]
  have hcard : (univ.filter (fun j : Fin d => k ≤ j)).card = d - k.val := by
    have hbij : (univ.filter (fun j : Fin d => k ≤ j)).card = (Ico k.val d).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; exact ⟨hj.2, j.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hpos1 : 0 < ∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - β j) := by
    apply Finset.prod_pos; intro j hj
    have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
    have h1 : β ⟨k.val - 1, by lia⟩ < α k := by
      have := hlt2 ⟨k.val - 1, by lia⟩ (by dsimp; lia)
      simpa [show k.val - 1 + 1 = k.val by lia] using this
    have h2 : β j ≤ β ⟨k.val - 1,
        by lia⟩ := hg.strictMono.monotone (show j.val ≤ k.val - 1 by lia)
    linarith
  have hpos2 : 0 < (-1 : ℝ) ^ (d - k.val) *
      ∏ j ∈ univ.filter (fun j : Fin d => k ≤ j), (α k - β j) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_pos; intro j hj
    have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
    have h1 : α k < β k := hlt1 k
    have h2 : β k ≤ β j := hg.strictMono.monotone hkj
    linarith
  have hre2 : (-1 : ℝ) ^ (d - k.val) *
      ((∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - β j)) *
        ∏ j ∈ univ.filter (fun j : Fin d => k ≤ j), (α k - β j)) =
    (∏ j ∈ univ.filter (fun j : Fin d => j < k), (α k - β j)) *
      ((-1 : ℝ) ^ (d - k.val) *
        ∏ j ∈ univ.filter (fun j : Fin d => k ≤ j), (α k - β j)) := by ring
  rw [hre2]; exact mul_pos hpos1 hpos2

/-- Alternating signs for successor-degree strictly interlacing root tuples. -/
private lemma sign_eval_succ_degree {g : ℝ[X]} {d : ℕ}
    {α : Fin d → ℝ} {β : Fin (d + 1) → ℝ} (hg : RootList g (d + 1) β)
    (hlt1 : ∀ k : Fin d, β ⟨k.val, by lia⟩ < α k)
    (hlt2 : ∀ k : Fin d, α k < β ⟨k.val + 1, by lia⟩)
    (k : Fin d) : 0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k) := by
  rw [hg.eval_eq]
  have hre : (-1 : ℝ) ^ (d - k.val) * (g.leadingCoeff * ∏ j : Fin (d + 1), (α k - β j)) =
      g.leadingCoeff * ((-1 : ℝ) ^ (d - k.val) * ∏ j : Fin (d + 1), (α k - β j)) := by ring
  rw [hre]
  refine mul_pos hg.lc_pos ?_
  have hsplit : (univ : Finset (Fin (d + 1))) =
      (univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val)) ∪
      (univ.filter (fun j : Fin (d + 1) => k.val < j.val)) := by
    ext j; simp only [mem_univ, mem_union, mem_filter, true_and]
    exact (iff_true_intro (le_or_gt j.val k.val)).symm
  have hdisj : Disjoint (univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val))
      (univ.filter (fun j : Fin (d + 1) => k.val < j.val)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [mem_filter] at h1 h2; lia
  rw [hsplit, Finset.prod_union hdisj]
  have hcard : (univ.filter (fun j : Fin (d + 1) => k.val < j.val)).card = d - k.val := by
    have hbij : (univ.filter (fun j : Fin (d + 1) => k.val < j.val)).card = (Ico (k.val + 1)
        (d + 1)).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; exact ⟨hj.2, j.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; simp only [mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; lia
  have hpos1 : 0 < ∏ j ∈ univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val), (α k - β j) := by
    apply Finset.prod_pos; intro j hj
    have hjk : j.val ≤ k.val := (Finset.mem_filter.mp hj).2
    have h1 : β ⟨k.val, by lia⟩ < α k := hlt1 k
    have h2 : β j ≤ β ⟨k.val, by lia⟩ := hg.strictMono.monotone hjk
    linarith
  have hpos2 : 0 < (-1 : ℝ) ^ (d - k.val) *
      ∏ j ∈ univ.filter (fun j : Fin (d + 1) => k.val < j.val), (α k - β j) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_pos; intro j hj
    have hkj : k.val < j.val := (Finset.mem_filter.mp hj).2
    have h1 : α k < β ⟨k.val + 1, by lia⟩ := hlt2 k
    have h2 : β ⟨k.val + 1, by lia⟩ ≤ β j :=
      hg.strictMono.monotone (show k.val + 1 ≤ j.val by lia)
    linarith
  have hre2 : (-1 : ℝ) ^ (d - k.val) *
      ((∏ j ∈ univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val), (α k - β j)) *
        ∏ j ∈ univ.filter (fun j : Fin (d + 1) => k.val < j.val), (α k - β j)) =
    (∏ j ∈ univ.filter (fun j : Fin (d + 1) => j.val ≤ k.val), (α k - β j)) *
      ((-1 : ℝ) ^ (d - k.val) *
        ∏ j ∈ univ.filter (fun j : Fin (d + 1) => k.val < j.val), (α k - β j)) := by ring
  rw [hre2]; exact mul_pos hpos1 hpos2


private lemma sign_eval_of_interlace {g : Polynomial ℝ} {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hg : RootList g e β) (hint : TupleStrictInterlace α β) (k : Fin d) :
    0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k) := by
  rcases hint with ⟨heq, _, hlt1, hlt2⟩ | ⟨heq, hlt1, hlt2⟩
  · subst e
    exact sign_eval_same_degree hg hlt1 hlt2 k
  · subst e
    exact sign_eval_succ_degree hg hlt1 hlt2 k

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

/-- A root tuple supplies real splitting by its factorization. -/
private theorem RootList.splits {p : ℝ[X]} {d : ℕ} {r : Fin d → ℝ}
    (h : RootList p d r) : p.Splits := by
  rw [h.factor]
  exact Polynomial.Splits.mul (Polynomial.Splits.C _)
    (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (r i))

/-- The factorization has no repeated roots because its root tuple is injective. -/
private theorem RootList.separable {p : ℝ[X]} {d : ℕ} {r : Fin d → ℝ}
    (h : RootList p d r) : p.Separable := by
  rw [h.factor]
  exact Polynomial.Separable.unit_mul
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h.lc_pos.ne'))
    (Polynomial.separable_prod_X_sub_C_iff.mpr h.strictMono.injective)

/-- Every real root occurs in the tuple. -/
private theorem RootList.root_index {p : ℝ[X]} {d : ℕ} {r : Fin d → ℝ}
    (h : RootList p d r) {x : ℝ} (hx : p.IsRoot x) : ∃ i, x = r i := by
  change p.eval x = 0 at hx
  rw [h.eval_eq] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left h.lc_pos.ne'
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- Strict root inequalities force a positive Wronskian at every root of the left row. -/
private theorem wronskian_pos_at_root {f g : ℝ[X]} {d e : ℕ}
    {α : Fin d → ℝ} {β : Fin e → ℝ} (hf : RootList f d α) (hg : RootList g e β)
    (hint : TupleStrictInterlace α β) {t : ℝ} (ht : f.IsRoot t) :
    0 < g.derivative.eval t * f.eval t - g.eval t * f.derivative.eval t := by
  obtain ⟨k, rfl⟩ := hf.root_index ht
  have h1 := hf.sign_deriv_root k
  have h2 := sign_eval_of_interlace hg hint k
  have hpar : (-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val) = -1 := by
    rw [← pow_add, show d - 1 - k.val + (d - k.val) =
      2 * (d - 1 - k.val) + 1 by lia, pow_add, pow_mul]
    norm_num
  have hprod : 0 < ((-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val)) *
      (f.derivative.eval (α k) * g.eval (α k)) := by
    nlinarith only [mul_pos h1 h2]
  rw [hpar] at hprod
  rw [hf.eval_root, mul_zero, zero_sub]
  nlinarith only [hprod]

private theorem lemma_1_1_necessity {f g : Polynomial ℝ} {d e : ℕ} {α : Fin d → ℝ} {β : Fin e → ℝ}
    (hf : RootList f d α) (hg : RootList g e β) (hint : TupleStrictInterlace α β) :
    ∀ t : ℝ, 0 < (W g f).eval t := by
  have hW := fun t ht => wronskian_pos_at_root hf hg hint (t := t) ht
  have htuple := hf.strictInterlaces hg hint
  rcases hint with ⟨heq, hd, _, _⟩ | ⟨heq, _, _⟩
  · have hglob := wronskian_pos_of_pos_at_roots hf.splits
      (show f.natDegree = (d - 1) + 1 by rw [hf.natDegree_eq]; lia)
      (show g.natDegree ≤ (d - 1) + 1 by rw [hg.natDegree_eq]; lia) hW
    intro t
    simpa only [W, wronskian, eval_sub, eval_mul, mul_comm] using hglob t
  · have hdisj : ∀ t, g.IsRoot t → ¬ f.IsRoot t := by
      intro t hgt hft
      have h := hW t hft
      change f.eval t = 0 at hft
      change g.eval t = 0 at hgt
      rw [hft, hgt, mul_zero, zero_mul, sub_self] at h
      exact lt_irrefl 0 h
    have hglob := wronskian_pos_of_strictInterl_succ hg.lc_pos hf.lc_pos
      (show g.natDegree = f.natDegree + 1 by rw [hf.natDegree_eq, hg.natDegree_eq, heq])
      htuple.toStrictInterl (Polynomial.nodup_roots hg.separable)
      (Polynomial.nodup_roots hf.separable) hdisj
    intro t
    simpa only [W, wronskian, eval_sub, eval_mul, mul_comm] using hglob t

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

/-- Intermediate Value Theorem helper: opposite signs on `a < b` yield a root in `(a, b)`. -/
private lemma exists_root_Ioo_of_mul_neg {g : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : g.eval a * g.eval b < 0) : ∃ x, a < x ∧ x < b ∧ g.eval x = 0 := by
  obtain ⟨x, ⟨hax, hxb⟩, hx⟩ := exists_root_Ioo_of_sign_change hab hsign
  exact ⟨x, hax, hxb, hx⟩

/-- A polynomial with positive leading coefficient and degree `≥ 1` is eventually positive at
    `+∞`. -/
private lemma exists_pos_gt {g : Polynomial ℝ} (hlc : 0 < g.leadingCoeff) (hdeg : 1 ≤
    g.natDegree) (M : ℝ) :
    ∃ x, M < x ∧ 0 < g.eval x := by
  have hne : g ≠ 0 := by intro h; rw [h] at hlc; simp at hlc
  have hdeg_pos : 0 < g.degree := by
    rw [degree_eq_natDegree hne]; exact WithBot.coe_pos.mpr (show (0 : ℕ) < g.natDegree by lia)
  have htend : Tendsto (fun x => g.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc.le
  rw [Filter.tendsto_atTop_atTop] at htend
  rcases htend 1 with ⟨B, hB⟩
  refine ⟨max M B + 1, by linarith [le_max_left M B], ?_⟩
  linarith [hB (max M B + 1) (by linarith [le_max_right M B])]

/-- Arbitrarily far left, the polynomial has its leading-coefficient sign. -/
private lemma exists_sign_lt {g : ℝ[X]} (hlc : 0 < g.leadingCoeff) (M : ℝ) :
    ∃ x, x < M ∧ 0 < (-1 : ℝ) ^ g.natDegree * g.eval x :=
  exists_neg_eval_sign_of_leadingCoeff hlc M

/-- eval sign of wronskian at root. -/
private lemma eval_sign_of_wronskian_at_root {f g : ℝ[X]} {d : ℕ} {α : Fin d → ℝ} (hf : RootList
    f d α)
    (hW : ∀ k : Fin d, 0 < (W g f).eval (α k)) : ∀ k : Fin d, 0 < (-1 : ℝ) ^ (d - k.val) *
        g.eval (α k) := by
  intro k
  have h1 := hf.sign_deriv_root k
  have hWk : 0 < -g.eval (α k) * f.derivative.eval (α k) := by
    have := hW k
    unfold W wronskian at this
    simp only [eval_sub, eval_mul, hf.eval_root k, zero_mul, zero_sub] at this
    linarith
  have hsign : (-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val) = -1 := by
    rw [← pow_add, show d - 1 - k.val + (d - k.val) = 2 * (d - 1 - k.val) + 1 by lia,
      pow_add, pow_mul]; norm_num
  have hprod : 0 < ((-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k)) *
      ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) := by
    have : ((-1 : ℝ) ^ (d - 1 - k.val) * f.derivative.eval (α k)) *
        ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) =
        ((-1 : ℝ) ^ (d - 1 - k.val) * (-1 : ℝ) ^ (d - k.val)) *
        (g.eval (α k) * f.derivative.eval (α k)) := by ring
    rw [this, hsign]; linarith
  exact pos_of_mul_pos_right hprod h1.le

/-- roots between left tuple. -/
private lemma roots_between_left_tuple {f g : ℝ[X]} {d : ℕ} {α : Fin d → ℝ} (hf : RootList f d α)
    (hgsign : ∀ k : Fin d, 0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k)) : ∀ (k : Fin d) (hk :
        k.val + 1 < d),
    ∃ x, α k < x ∧ x < α ⟨k.val + 1, hk⟩ ∧ g.eval x = 0 := by
  intro k hk
  apply exists_root_Ioo_of_mul_neg (hf.strictMono (show k < ⟨k.val + 1, hk⟩ by simp [Fin.lt_def]))
  have h1 := hgsign k
  have h2 := hgsign ⟨k.val + 1, hk⟩
  have hprod := mul_pos h1 h2
  have hsign : (-1 : ℝ) ^ (d - k.val) * (-1 : ℝ) ^ (d - (k.val + 1)) = -1 := by
    rw [← pow_add, show d - k.val + (d - (k.val + 1)) = 2 * (d - (k.val + 1)) + 1 by lia,
      pow_add, pow_mul]; norm_num
  have hre : ((-1 : ℝ) ^ (d - k.val) * g.eval (α k)) *
      ((-1 : ℝ) ^ (d - (k.val + 1)) * g.eval (α ⟨k.val + 1, hk⟩)) =
      ((-1 : ℝ) ^ (d - k.val) * (-1 : ℝ) ^ (d - (k.val + 1))) *
      (g.eval (α k) * g.eval (α ⟨k.val + 1, hk⟩)) := by ring
  rw [hre, hsign] at hprod; linarith

/-- roots to right same degree. -/
private lemma roots_to_right_same_degree {f g : ℝ[X]} {d : ℕ} {α : Fin d → ℝ} (hf : RootList f d
    α) (hg_lc : 0 < g.leadingCoeff)
    (hdpos : 0 < d) (hdeg_d : g.natDegree = d)
    (hinterior : ∀ (k : Fin d) (hk : k.val + 1 < d),
      ∃ x, α k < x ∧ x < α ⟨k.val + 1, hk⟩ ∧ g.eval x = 0)
    (hright : ∃ x, α ⟨d - 1, by lia⟩ < x ∧ g.eval x = 0) :
    ∃ β : Fin g.natDegree → ℝ, RootList g g.natDegree β ∧ TupleStrictInterlace α β := by
  choose f_int hf_int_lt1 hf_int_lt2 hf_int_root using hinterior
  rcases hright with ⟨xR, hxR_gt, hxR_root⟩
  let β0 : Fin d → ℝ := fun k =>
    if hk : k.val + 1 < d then f_int k hk else xR
  let β : Fin g.natDegree → ℝ := fun i => β0 (i.cast hdeg_d)
  have hβ0_gt : ∀ k : Fin d, α k < β0 k := by
    intro k; dsimp only [β0]
    split_ifs with hk
    · exact hf_int_lt1 k hk
    · have hkeq : k = ⟨d - 1, by lia⟩ := Fin.ext (by dsimp; have := k.isLt; lia)
      rw [hkeq]; exact hxR_gt
  have hβ0_lt : ∀ (k : Fin d) (hk : k.val + 1 < d), β0 k < α ⟨k.val + 1, hk⟩ := by
    intro k hk; dsimp only [β0]; simp only [hk, ↓reduceDIte]; exact hf_int_lt2 k hk
  have hβ0_root : ∀ k : Fin d, g.eval (β0 k) = 0 := by
    intro k; dsimp only [β0]
    split_ifs with hk
    · exact hf_int_root k hk
    · exact hxR_root
  have hβ0_mono : StrictMono β0 := by
    intro a b hab
    have h1 : β0 a < α ⟨a.val + 1, by lia⟩ := hβ0_lt a (by lia)
    have h2 : α ⟨a.val + 1, by lia⟩ ≤ α b := hf.strictMono.monotone (by
      change a.val + 1 ≤ b.val
      lia)
    have h3 : α b < β0 b := hβ0_gt b
    linarith
  have hβ_mono : StrictMono β := fun a b hab => hβ0_mono hab
  have hβ_root : ∀ i : Fin g.natDegree, g.eval (β i) = 0 := fun i => hβ0_root _
  refine ⟨β, realRooted_of_roots hg_lc rfl hβ_mono hβ_root, Or.inl ⟨hdeg_d, hdpos, ?_, ?_⟩⟩
  · intro k; simpa [β] using hβ0_gt k
  · intro k hk; simpa [β] using hβ0_lt k hk

/-- roots to right succ degree. -/
private lemma roots_to_right_succ_degree {f g : ℝ[X]} {d : ℕ} {α : Fin d → ℝ} (hf : RootList f d
    α) (hg_lc : 0 < g.leadingCoeff)
    (hdpos : 0 < d) (hdeg_d1 : g.natDegree = d + 1)
    (hgsign : ∀ k : Fin d, 0 < (-1 : ℝ) ^ (d - k.val) * g.eval (α k))
    (hinterior : ∀ (k : Fin d) (hk : k.val + 1 < d),
      ∃ x, α k < x ∧ x < α ⟨k.val + 1, hk⟩ ∧ g.eval x = 0)
    (hright : ∃ x, α ⟨d - 1, by lia⟩ < x ∧ g.eval x = 0) :
    ∃ β : Fin g.natDegree → ℝ, RootList g g.natDegree β ∧ TupleStrictInterlace α β := by
  have hleft : ∃ x, x < α ⟨0, hdpos⟩ ∧ g.eval x = 0 := by
    have hfirst := hgsign ⟨0, hdpos⟩
    simp only [Nat.sub_zero] at hfirst
    rcases exists_sign_lt hg_lc (α ⟨0, hdpos⟩) with ⟨L, hL, hLsign⟩
    rw [hdeg_d1] at hLsign
    have hprod := mul_pos hLsign hfirst
    have hsign : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d = -1 := by
      rw [← pow_add, show d + 1 + d = 2 * d + 1 by lia, pow_add, pow_mul]; norm_num
    have hre : ((-1 : ℝ) ^ (d + 1) * g.eval L) * ((-1 : ℝ) ^ d * g.eval (α ⟨0, hdpos⟩)) =
        ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d) * (g.eval L * g.eval (α ⟨0, hdpos⟩)) := by ring
    rw [hre, hsign] at hprod
    rcases exists_root_Ioo_of_mul_neg hL (by linarith) with ⟨x, _, hx2, hx0⟩
    exact ⟨x, hx2, hx0⟩
  choose f_int hf_int_lt1 hf_int_lt2 hf_int_root using hinterior
  rcases hleft with ⟨xL, hxL_lt, hxL_root⟩
  rcases hright with ⟨xR, hxR_gt, hxR_root⟩
  let β0 : Fin (d + 1) → ℝ := fun i =>
    if hi0 : i.val = 0 then xL
    else if hi : i.val < d then f_int ⟨i.val - 1, by lia⟩ (by dsimp; lia)
    else xR
  let β : Fin g.natDegree → ℝ := fun i => β0 (i.cast hdeg_d1)
  have hβ0_lt : ∀ k : Fin d, β0 ⟨k.val, by lia⟩ < α k := by
    intro k; dsimp only [β0]
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
      have hkeq : k = ⟨0, hdpos⟩ := Fin.ext h0; rw [hkeq]; exact hxL_lt
    · have hklt : k.val < d := k.isLt
      simp only [h0, ↓reduceDIte, hklt]
      have := hf_int_lt2 ⟨k.val - 1, by lia⟩ (by dsimp; lia)
      simpa [show k.val - 1 + 1 = k.val by lia] using this
  have hβ0_gt : ∀ k : Fin d, α k < β0 ⟨k.val + 1, by lia⟩ := by
    intro k; dsimp only [β0]
    have hne0 : k.val + 1 ≠ 0 := by lia
    simp only [hne0, ↓reduceDIte]
    by_cases hklt : k.val + 1 < d
    · simp only [hklt, ↓reduceDIte]
      have := hf_int_lt1 k hklt
      simpa [Nat.add_sub_cancel] using this
    · simp only [hklt, ↓reduceDIte]
      have hkeq : k = ⟨d - 1, by lia⟩ := Fin.ext (by dsimp; have := k.isLt; lia)
      rw [hkeq]; exact hxR_gt
  have hβ0_root : ∀ i : Fin (d + 1), g.eval (β0 i) = 0 := by
    intro i; dsimp only [β0]
    split_ifs with h0 hi
    · exact hxL_root
    · exact hf_int_root _ _
    · exact hxR_root
  have hβ0_mono : StrictMono β0 := by
    intro a b hab
    have ha : a.val < d := by have := b.isLt; lia
    have hb : 1 ≤ b.val := by lia
    have h1 : β0 a < α ⟨a.val, ha⟩ := hβ0_lt ⟨a.val, ha⟩
    have h2 : α ⟨a.val, ha⟩ ≤ α ⟨b.val - 1, by lia⟩ :=
      hf.strictMono.monotone (show a.val ≤ b.val - 1 by lia)
    have h3 : α ⟨b.val - 1, by lia⟩ < β0 b := by
      have := hβ0_gt ⟨b.val - 1, by lia⟩
      simpa [show b.val - 1 + 1 = b.val by lia] using this
    linarith
  have hβ_mono : StrictMono β := fun a b hab => hβ0_mono hab
  have hβ_root : ∀ i : Fin g.natDegree, g.eval (β i) = 0 := fun i => hβ0_root _
  refine ⟨β, realRooted_of_roots hg_lc rfl hβ_mono hβ_root, Or.inr ⟨hdeg_d1, ?_, ?_⟩⟩
  · intro k; simpa [β] using hβ0_lt k
  · intro k; simpa [β] using hβ0_gt k


private theorem lemma_1_1_sufficiency {f g : Polynomial ℝ} {d : ℕ} {α : Fin d → ℝ}
    (hf : RootList f d α) (hg_lc : 0 < g.leadingCoeff)
    (hdeg : (g.natDegree = d ∧ 0 < d) ∨ g.natDegree = d + 1)
    (hW : ∀ k : Fin d, 0 < (W g f).eval (α k)) :
    ∃ β : Fin g.natDegree → ℝ, RootList g g.natDegree β ∧ TupleStrictInterlace α β := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdeg with ⟨_, h0⟩ | hdeg1
    · lia
    · set r0 : ℝ := -(g.coeff 0) / g.leadingCoeff
      set β : Fin g.natDegree → ℝ := fun _ => r0
      have hroot : ∀ i : Fin g.natDegree, g.eval (β i) = 0 := by
        intro i
        have hg_form : g = C g.leadingCoeff * X + C (g.coeff 0) := by
          ext m; rcases m with _ | _ | m
          · simp
          · simp [leadingCoeff, hdeg1]
          · simp [coeff_eq_zero_of_natDegree_lt (by lia : g.natDegree < m + 2)]
        conv_lhs => rw [hg_form]
        simp only [eval_add, eval_mul, eval_C, eval_X, β, r0]
        field_simp [ne_of_gt hg_lc]; ring
      have hmono : StrictMono β := fun a b hab => absurd hab (by lia)
      refine ⟨β, realRooted_of_roots hg_lc rfl hmono hroot, Or.inr ⟨hdeg1, ?_, ?_⟩⟩
      · intro k; exact Fin.elim0 k
      · intro k; exact Fin.elim0 k
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hgsign := eval_sign_of_wronskian_at_root hf hW
  have hinterior := roots_between_left_tuple hf hgsign
  have hright : ∃ x, α ⟨d - 1, by lia⟩ < x ∧ g.eval x = 0 := by
    have hlast : g.eval (α ⟨d - 1, by lia⟩) < 0 := by
      have := hgsign ⟨d - 1, by lia⟩
      rw [show d - (d - 1) = 1 by lia] at this
      norm_num at this; linarith
    have hg1 : 1 ≤ g.natDegree := by rcases hdeg with ⟨h, _⟩ | h <;> lia
    rcases exists_pos_gt hg_lc hg1 (α ⟨d - 1, by lia⟩) with ⟨M, hM, hMpos⟩
    rcases exists_root_Ioo_of_mul_neg hM (mul_neg_of_neg_of_pos hlast hMpos) with ⟨x, hx1, _, hx0⟩
    exact ⟨x, hx1, hx0⟩
  rcases hdeg with ⟨hdeg_d, _⟩ | hdeg_d1
  · exact roots_to_right_same_degree hf hg_lc hdpos hdeg_d hinterior hright
  · exact roots_to_right_succ_degree hf hg_lc hdpos hdeg_d1 hgsign hinterior hright

/-- eval sign of wronskian at right root. -/
private lemma eval_sign_of_wronskian_at_right_root {f g : ℝ[X]} {e : ℕ} {β : Fin e → ℝ} (hg :
    RootList g e β)
    (hW : ∀ k : Fin e, 0 < (W g f).eval (β k)) : ∀ k : Fin e, 0 < (-1 : ℝ) ^ (e - 1 - k.val) *
        f.eval (β k) := by
  intro k
  have h1 := hg.sign_deriv_root k
  have hWk : 0 < g.derivative.eval (β k) * f.eval (β k) := by
    have := hW k
    unfold W wronskian at this
    simp only [eval_sub, eval_mul, hg.eval_root k, mul_zero, sub_zero] at this
    simpa only [mul_comm] using this
  have hprod : 0 < ((-1 : ℝ) ^ (e - 1 - k.val) * g.derivative.eval (β k)) *
      ((-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) := by
    have hsq : (-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - k.val) = 1 := by
      rw [← mul_pow]; norm_num
    have : ((-1 : ℝ) ^ (e - 1 - k.val) * g.derivative.eval (β k)) *
        ((-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) =
        ((-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - k.val)) *
        (g.derivative.eval (β k) * f.eval (β k)) := by ring
    rw [this, hsq, one_mul]; exact hWk
  exact pos_of_mul_pos_right hprod h1.le

/-- roots between right tuple. -/
private lemma roots_between_right_tuple {f g : ℝ[X]} {e : ℕ} {β : Fin e → ℝ} (hg : RootList g e β)
    (hfsign : ∀ k : Fin e, 0 < (-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) : ∀ (k : Fin e) (hk :
        k.val + 1 < e),
    ∃ x, β k < x ∧ x < β ⟨k.val + 1, hk⟩ ∧ f.eval x = 0 := by
  intro k hk
  apply exists_root_Ioo_of_mul_neg (hg.strictMono (show k < ⟨k.val + 1, hk⟩ by simp [Fin.lt_def]))
  have h1 := hfsign k
  have h2 := hfsign ⟨k.val + 1, hk⟩
  have hprod := mul_pos h1 h2
  have hsign : (-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - (k.val + 1)) = -1 := by
    rw [← pow_add, show e - 1 - k.val + (e - 1 - (k.val + 1)) = 2 * (e - 1 - (k.val + 1)) +
        1 by lia,
      pow_add, pow_mul]; norm_num
  have hre : ((-1 : ℝ) ^ (e - 1 - k.val) * f.eval (β k)) *
      ((-1 : ℝ) ^ (e - 1 - (k.val + 1)) * f.eval (β ⟨k.val + 1, hk⟩)) =
      ((-1 : ℝ) ^ (e - 1 - k.val) * (-1 : ℝ) ^ (e - 1 - (k.val + 1))) *
      (f.eval (β k) * f.eval (β ⟨k.val + 1, hk⟩)) := by ring
  rw [hre, hsign] at hprod; linarith

private theorem lemma_1_2_left_sufficiency {f g : Polynomial ℝ} {e : ℕ} {β : Fin e → ℝ}
    (hg : RootList g e β) (hf_lc : 0 < f.leadingCoeff)
    (hdeg : (e = f.natDegree ∧ 0 < f.natDegree) ∨ e = f.natDegree + 1)
    (hW : ∀ k : Fin e, 0 < (W g f).eval (β k)) :
    ∃ α : Fin f.natDegree → ℝ, RootList f f.natDegree α ∧ TupleStrictInterlace α β := by
  by_cases hf0 : f.natDegree = 0
  · rcases hdeg with ⟨_, h0⟩ | he1
    · lia
    · set α : Fin f.natDegree → ℝ := fun i => Fin.elim0 (hf0 ▸ i)
      have hf_eq : f = C f.leadingCoeff := by
        rw [leadingCoeff, hf0]; exact eq_C_of_natDegree_eq_zero hf0
      have hf_rr : RootList f f.natDegree α := by
        refine ⟨hf_lc, fun a => Fin.elim0 (hf0 ▸ a), ?_⟩
        have hprod : ∏ i : Fin f.natDegree, (X - C (α i)) = 1 :=
          Finset.prod_eq_one (fun i _ => Fin.elim0 (hf0 ▸ i))
        rw [hprod, mul_one]
        exact hf_eq
      refine ⟨α, hf_rr, Or.inr ⟨he1, ?_, ?_⟩⟩
      · intro k; exact Fin.elim0 (hf0 ▸ k)
      · intro k; exact Fin.elim0 (hf0 ▸ k)
  have hfpos : 0 < f.natDegree := Nat.pos_of_ne_zero hf0
  have hepos : 0 < e := by rcases hdeg with ⟨h, _⟩ | h <;> lia
  -- `W(g, f)(β k) = g'(β k) * f(β k) > 0`, so `(-1)^(e - 1 - k) * f(β k) > 0`!
  have hfsign := eval_sign_of_wronskian_at_right_root hg hW
  -- Interior roots in `(β k, β (k + 1))` for `k + 1 < e`
  have hinterior := roots_between_right_tuple hg hfsign
  choose f_int hf_int_lt1 hf_int_lt2 hf_int_root using hinterior
  rcases hdeg with ⟨he_eq, _⟩ | he_eq
  · -- Case `e = f.natDegree`: need an additional root in `(-∞, β 0)`
    have hleft : ∃ x, x < β ⟨0, hepos⟩ ∧ f.eval x = 0 := by
      have hfirst := hfsign ⟨0, hepos⟩
      simp only [Nat.sub_zero] at hfirst
      rcases exists_sign_lt hf_lc (β ⟨0, hepos⟩) with ⟨L, hL, hLsign⟩
      rw [← he_eq] at hLsign
      have hprod := mul_pos hLsign hfirst
      have hsign : (-1 : ℝ) ^ e * (-1 : ℝ) ^ (e - 1) = -1 := by
        rw [← pow_add, show e + (e - 1) = 2 * (e - 1) + 1 by lia, pow_add, pow_mul]; norm_num
      have hre : ((-1 : ℝ) ^ e * f.eval L) * ((-1 : ℝ) ^ (e - 1) * f.eval (β ⟨0, hepos⟩)) =
          ((-1 : ℝ) ^ e * (-1 : ℝ) ^ (e - 1)) * (f.eval L * f.eval (β ⟨0, hepos⟩)) := by ring
      rw [hre, hsign] at hprod
      rcases exists_root_Ioo_of_mul_neg hL (by linarith) with ⟨x, _, hx2, hx0⟩
      exact ⟨x, hx2, hx0⟩
    rcases hleft with ⟨xL, hxL_lt, hxL_root⟩
    let α0 : Fin e → ℝ := fun i =>
      if hi0 : i.val = 0 then xL else f_int ⟨i.val - 1, by lia⟩ (by dsimp; lia)
    let α : Fin f.natDegree → ℝ := fun i => α0 (i.cast he_eq.symm)
    have hα0_lt : ∀ k : Fin e, α0 k < β k := by
      intro k; dsimp only [α0]
      by_cases h0 : k.val = 0
      · simp only [h0, ↓reduceDIte]
        have : k = ⟨0, hepos⟩ := Fin.ext h0; rw [this]; exact hxL_lt
      · simp only [h0, ↓reduceDIte]
        have := hf_int_lt2 ⟨k.val - 1, by lia⟩ (by dsimp; lia)
        simpa [show k.val - 1 + 1 = k.val by lia] using this
    have hα0_gt : ∀ (k : Fin e) (hk : k.val + 1 < e), β k < α0 ⟨k.val + 1, hk⟩ := by
      intro k hk; dsimp only [α0]
      have hne0 : k.val + 1 ≠ 0 := by lia
      simp only [hne0, ↓reduceDIte]
      simpa [Nat.add_sub_cancel] using hf_int_lt1 k hk
    have hα0_root : ∀ k : Fin e, f.eval (α0 k) = 0 := by
      intro k; dsimp only [α0]; split_ifs with h0
      · exact hxL_root
      · exact hf_int_root _ _
    have hα0_mono : StrictMono α0 := by
      intro a b hab
      have h1 : α0 a < β a := hα0_lt a
      have h2 : β a ≤ β ⟨b.val - 1, by lia⟩ := hg.strictMono.monotone (by
        change a.val ≤ b.val - 1
        lia)
      have h3 : β ⟨b.val - 1, by lia⟩ < α0 b := by
        have := hα0_gt ⟨b.val - 1, by lia⟩ (by dsimp; lia)
        simpa [show b.val - 1 + 1 = b.val by lia] using this
      linarith
    have hα_mono : StrictMono α := fun a b hab => hα0_mono hab
    have hα_root : ∀ i : Fin f.natDegree, f.eval (α i) = 0 := fun i => hα0_root _
    refine ⟨α, realRooted_of_roots hf_lc rfl hα_mono hα_root, Or.inl ⟨he_eq, hfpos, ?_, ?_⟩⟩
    · intro k; simpa [α] using hα0_lt (k.cast he_eq.symm)
    · intro k hk; simpa [α] using hα0_gt (k.cast he_eq.symm) (by simp; lia)
  · -- Case `e = f.natDegree + 1`: all `f.natDegree` roots are interior!
    let α : Fin f.natDegree → ℝ := fun k => f_int ⟨k.val, by lia⟩ (by dsimp; lia)
    have hα_gt : ∀ k : Fin f.natDegree, β ⟨k.val, by lia⟩ < α k := fun k => hf_int_lt1 _ _
    have hα_lt : ∀ k : Fin f.natDegree, α k < β ⟨k.val + 1, by lia⟩ := fun k => hf_int_lt2 _ _
    have hα_root : ∀ k : Fin f.natDegree, f.eval (α k) = 0 := fun k => hf_int_root _ _
    have hα_mono : StrictMono α := by
      intro a b hab
      have h1 : α a < β ⟨a.val + 1, by lia⟩ := hα_lt a
      have h2 : β ⟨a.val + 1, by lia⟩ ≤ β ⟨b.val, by lia⟩ :=
        hg.strictMono.monotone (show a.val + 1 ≤ b.val by lia)
      have h3 : β ⟨b.val, by lia⟩ < α b := hα_gt b
      linarith
    exact ⟨α, realRooted_of_roots hf_lc rfl hα_mono hα_root, Or.inr ⟨he_eq, hα_gt, hα_lt⟩⟩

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

/-! ## Section 2: Combinatorial Recurrence (`polynomial`, `refined`, `markedRefined`) and
    Positive Coefficients -/

/-- Antisymmetrization of a bilinear Wronskian double sum over `s × s`. -/
private lemma double_sum_W_antisym (s : Finset ℕ) (c : ℕ → ℕ → ℝ) (f : ℕ → Polynomial ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, C (c a b) * W (f a) (f b) =
      ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2),
        C (c p.1 p.2 - c p.2 p.1) * W (f p.1) (f p.2) := by
  rw [← Finset.sum_product']
  set S : Finset (ℕ × ℕ) := s ×ˢ s
  set g : ℕ × ℕ → Polynomial ℝ := fun p => C (c p.1 p.2) * W (f p.1) (f p.2)
  have hsplit1 : ∑ p ∈ S, g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), g p +
        ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2), g p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2) g).symm
  rw [hsplit1]
  have hsplit2 : ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2), g p =
      ∑ p ∈ S.filter (fun p => p.2 < p.1), g p +
        ∑ p ∈ S.filter (fun p => p.1 = p.2), g p := by
    rw [← Finset.sum_union]
    · congr 1; ext p; simp only [mem_filter, mem_union]; constructor
      · intro ⟨hp, hnot⟩
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact absurd hlt hnot
        · exact Or.inr ⟨hp, heq⟩
        · exact Or.inl ⟨hp, hgt⟩
      · rintro (⟨hp, hgt⟩ | ⟨hp, heq⟩) <;> exact ⟨hp, by lia⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_filter] at h1 h2; lia
  have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), g p = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [mem_filter] at hp; simp [g, hp.2]
  have hswap : ∑ p ∈ S.filter (fun p => p.2 < p.1), g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), -(C (c p.2 p.1) * W (f p.1) (f p.2)) := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [S, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro p _; dsimp only [g]; rw [W_skew (f p.1) (f p.2), mul_neg]
  rw [hsplit2, hdiag, add_zero, hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  dsimp only [g]; rw [map_sub, sub_mul]; ring

/-- Mutually defined `(O_n, fun k => qTilde_{n, k})` for `j = 2` (Proposition 2.1). -/
noncomputable def refinementState : ℕ → Polynomial ℝ × (ℕ → Polynomial ℝ)
  | 0 => (1, fun _ => 0)
  | 1 => (1, fun k => if k = 1 then 1 else 0)
  | n + 2 =>
      let prev := refinementState (n + 1)
      let qt : ℕ → Polynomial ℝ := fun k =>
        if 1 ≤ k ∧ k ≤ n + 2 then prev.1 + ∑ j ∈ Ico 1 k, prev.2 j else 0
      let O_next : Polynomial ℝ :=
        C ((n + 2 : ℕ) : ℝ) * prev.1 + X * ∑ j ∈ Ico 1 (n + 2), C ((n + 2 - j : ℕ) : ℝ) * prev.2 j
      (O_next, qt)

/-- The `j = 2` ordered big-block polynomial `O_n(t) = O_{n,2}(1, t)`. -/
noncomputable def polynomial (n : ℕ) : Polynomial ℝ := (refinementState n).1

/-- The refined polynomial `qTilde_{n, k}(t)` for `1 ≤ k ≤ n`. -/
noncomputable def refined (n k : ℕ) : Polynomial ℝ := (refinementState n).2 k

/-- `q_{n, k}(t) = t * qTilde_{n, k}(t)`. -/
noncomputable def markedRefined (n k : ℕ) : Polynomial ℝ := X * refined n k

private lemma O2_one : polynomial 1 = 1 := rfl
private lemma qtilde2_one_one : refined 1 1 = 1 := by simp [refined, refinementState]

private lemma qtilde2_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    refined (n + 1) k = polynomial n + ∑ j ∈ Ico 1 k, refined n j := by
  cases n with
  | zero => lia
  | succ m =>
    simp only [refined, polynomial, refinementState]
    simp only [hk1, hkn, and_self, ↓reduceIte]

private lemma q2_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    markedRefined (n + 1) k = X * polynomial n + ∑ j ∈ Ico 1 k, markedRefined n j := by
  unfold markedRefined; rw [qtilde2_succ n k hn hk1 hkn, mul_add, Finset.mul_sum]

private lemma O2_succ (n : ℕ) (hn : 1 ≤ n) :
    polynomial (n + 1) = C ((n + 1 : ℕ) : ℝ) * polynomial n +
      ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * markedRefined n j := by
  cases n with
  | zero => lia
  | succ m =>
    simp only [polynomial, markedRefined, refined, refinementState]
    rw [Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro j _; ring

private lemma qtilde2_succ_one (n : ℕ) (hn : 1 ≤ n) : refined (n + 1) 1 = polynomial n := by
  rw [qtilde2_succ n 1 hn le_rfl (by lia)]; simp

private lemma qtilde2_step_k (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    refined (n + 1) (k + 1) = refined (n + 1) k + refined n k := by
  rw [qtilde2_succ n (k + 1) hn (by lia) (by lia), qtilde2_succ n k hn hk1 (by lia),
    Finset.sum_Ico_succ_top hk1, add_assoc]

/-- Positive-coefficient polynomial of exact degree `d`. -/
private structure PosCoeffs (f : Polynomial ℝ) (d : ℕ) : Prop where
  deg : f.natDegree = d
  pos : ∀ i ≤ d, 0 < f.coeff i

private lemma PosCoeffs.lc_pos {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d) : 0 <
    f.leadingCoeff := by
  rw [leadingCoeff, hf.deg]; exact hf.pos d le_rfl

private lemma PosCoeffs.eval_pos_of_nonneg {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d)
    {x : ℝ} (hx : 0 ≤ x) : 0 < f.eval x := by
  rw [Polynomial.eval_eq_sum_range, hf.deg]
  apply Finset.sum_pos'
  · intro i hi
    have hid : i ≤ d := by have := Finset.mem_range.mp hi; lia
    exact mul_nonneg (hf.pos i hid).le (pow_nonneg hx i)
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d), by simp [hf.pos 0 (Nat.zero_le d)]⟩

private lemma PosCoeffs.root_neg {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d)
    {x : ℝ} (hroot : f.eval x = 0) : x < 0 := by
  by_contra hge
  have hpos := hf.eval_pos_of_nonneg (not_lt.mp hge)
  linarith

private lemma PosCoeffs.add {f g : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hf : PosCoeffs f d₁) (hg : PosCoeffs g d₂) : PosCoeffs (f + g) (max d₁ d₂) := by
  have hpos : ∀ i ≤ max d₁ d₂, 0 < (f + g).coeff i := by
    intro i hi
    rw [coeff_add]
    by_cases h1 : i ≤ d₁
    · by_cases h2 : i ≤ d₂
      · linarith [hf.pos i h1, hg.pos i h2]
      · have : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hg.deg]; lia)
        linarith [hf.pos i h1]
    · have h2 : i ≤ d₂ := by lia
      have : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hf.deg]; lia)
      linarith [hg.pos i h2]
  have hle : (f + g).natDegree ≤ max d₁ d₂ :=
    le_trans (natDegree_add_le f g) (by rw [hf.deg, hg.deg])
  have hge : max d₁ d₂ ≤ (f + g).natDegree :=
    le_natDegree_of_ne_zero (ne_of_gt (hpos _ le_rfl))
  exact ⟨le_antisymm hle hge, hpos⟩

private lemma PosCoeffs.C_mul {f : Polynomial ℝ} {d : ℕ} (hf : PosCoeffs f d) {c : ℝ} (hc : 0 < c) :
    PosCoeffs (C c * f) d := by
  refine ⟨by rw [natDegree_C_mul (ne_of_gt hc), hf.deg], fun i hi => ?_⟩
  rw [coeff_C_mul]; exact mul_pos hc (hf.pos i hi)

private lemma PosCoeffs.sum_Ico {a b d : ℕ} (hab : a < b) {f : ℕ → Polynomial ℝ}
    (hf : ∀ i ∈ Ico a b, PosCoeffs (f i) d) : PosCoeffs (∑ i ∈ Ico a b, f i) d := by
  induction b with
  | zero => lia
  | succ m ih =>
    by_cases hm : a < m
    · rw [Finset.sum_Ico_succ_top hm.le]
      have h1 := ih hm (fun i hi => hf i (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; lia⟩))
      have h2 := hf m (Finset.mem_Ico.mpr ⟨hm.le, Nat.lt_succ_self m⟩)
      simpa [max_self] using h1.add h2
    · have ha : m = a := by lia
      subst ha
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact hf m (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self m⟩)

/-- Step 1 (Degrees and positive coefficients for all `n ≥ 1` and `1 ≤ k ≤ n`). -/
private theorem posCoeffs_O2_and_qtilde2 : ∀ n ≥ 1,
    PosCoeffs (polynomial n) (n / 2) ∧ ∀ k, 1 ≤ k → k ≤ n → PosCoeffs (refined n k) ((n - 1) /
        2) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · lia
    · refine ⟨⟨by simp [O2_one], fun i hi => by
        simp [show i = 0 by lia, O2_one]⟩, fun k hk1 hk2 => ?_⟩
      have hk : k = 1 := by lia
      subst hk
      exact ⟨by simp [qtilde2_one_one], fun i hi => by simp [show i = 0 by lia, qtilde2_one_one]⟩
    · have hprev := ih (m + 1) (by lia) (by lia)
      have hq : ∀ k, 1 ≤ k → k ≤ m + 2 → PosCoeffs (refined (m + 2) k) ((m + 1) / 2) := by
        intro k hk1 hkm
        rw [qtilde2_succ (m + 1) k (by lia) hk1 hkm]
        by_cases hk : 1 < k
        · have hsum := PosCoeffs.sum_Ico hk (fun j hj =>
            hprev.2 j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; lia))
          have hadd := hprev.1.add hsum
          have hmax : max ((m + 1) / 2) (m / 2) = (m + 1) / 2 := by lia
          simpa [hmax] using hadd
        · have hk1' : k = 1 := by lia
          subst hk1'; simpa using hprev.1
      have hO : PosCoeffs (polynomial (m + 2)) ((m + 2) / 2) := by
        rw [O2_succ (m + 1) (by lia)]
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

/-! ## Section 3: Lemma 3.1 — The Universal Wronskian Identity -/

private lemma sum_Ico_one_rev (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 (n + 1), ((n + 2 - k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 3) / 2 := by
  induction n with
  | zero => lia
  | succ m ih =>
    by_cases hm : 1 ≤ m
    · rw [Finset.sum_Ico_succ_top (by lia : 1 ≤ m + 1)]
      have hterm : ∀ k ∈ Ico 1 (m + 1),
          ((m + 1 + 2 - k : ℕ) : ℝ) = ((m + 2 - k : ℕ) : ℝ) + 1 := by
        intro k hk; have hkm : k ≤ m + 1 := (Finset.mem_Ico.mp hk).2.le
        rw [show m + 1 + 2 - k = (m + 2 - k) + 1 by lia]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih hm]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [show m + 1 + 2 - (m + 1) = 2 by lia, show m + 1 - 1 = m by lia]
      push_cast; ring
    · have hm0 : m = 0 := by lia
      subst hm0; norm_num

private lemma sum_Ico_one_rev_tail (n a : ℕ) (ha : a ≤ n) :
    ∑ k ∈ Ico (a + 1) (n + 1), ((n + 2 - k : ℕ) : ℝ) =
      ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
  induction n with
  | zero => rw [show a = 0 by lia]; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by lia : a + 1 ≤ m + 1)]
      have hterm : ∀ k ∈ Ico (a + 1) (m + 1),
          ((m + 1 + 2 - k : ℕ) : ℝ) = ((m + 2 - k : ℕ) : ℝ) + 1 := by
        intro k hk; have hkm : k ≤ m + 1 := (Finset.mem_Ico.mp hk).2.le
        rw [show m + 1 + 2 - k = (m + 2 - k) + 1 by lia]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih ham]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [show m + 1 + 2 - (m + 1) = 2 by lia, show m + 1 - (a + 1) = m - a by lia,
        Nat.cast_sub ham]
      push_cast; ring
    · rw [show a = m + 1 by lia]; simp

/-- Weighted double-sum exchange over `Ico 1 k`:
    `∑_{i=1}^{k-1} c(i) • ∑_{a=1}^{i-1} f(a) = ∑_{a=1}^{k-2} (∑_{i=a+1}^{k-1} c(i)) • f(a)`. -/
private lemma sum_Ico_one_weighted {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (c : ℕ → ℝ) (f : ℕ → M) :
    ∑ i ∈ Ico 1 k, c i • ∑ a ∈ Ico 1 i, f a =
      ∑ a ∈ Ico 1 (k - 1), (∑ i ∈ Ico (a + 1) k, c i) • f a := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm : 1 ≤ m
    · rw [Finset.sum_Ico_succ_top hm, ih]
      simp only [Nat.add_sub_cancel]
      by_cases hm2 : 2 ≤ m
      · have hm1 : m = (m - 1) + 1 := by lia
        conv_rhs => rw [hm1, Finset.sum_Ico_succ_top (by lia : 1 ≤ m - 1)]
        conv_lhs => rhs; rw [Finset.smul_sum, hm1, Finset.sum_Ico_succ_top (by lia : 1 ≤ m - 1)]
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro a ha
          have ham : a + 1 ≤ m := by have := (Finset.mem_Ico.mp ha).2; lia
          rw [show m - 1 + 1 = m by lia, Finset.sum_Ico_succ_top ham, add_smul]
        · rw [show m - 1 + 1 = m by lia, Nat.Ico_succ_singleton, Finset.sum_singleton]
      · rw [show m = 1 by lia]; simp
    · rw [show m = 0 by lia]; simp

private lemma sum_Ico_one_id (n : ℕ) :
    ∑ j ∈ Ico 1 (n + 1), (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by lia : 1 ≤ m + 1), ih]
    push_cast; ring

private lemma sum_Ico_one_id_tail (n a : ℕ) (ha : a ≤ n) :
    ∑ j ∈ Ico (a + 1) (n + 1), (j : ℝ) = ((n : ℝ) - a) * ((n : ℝ) + a + 1) / 2 := by
  induction n with
  | zero => rw [show a = 0 by lia]; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by lia : a + 1 ≤ m + 1), ih ham]; push_cast; ring
    · rw [show a = m + 1 by lia]; simp

/-- wronskian expand next. -/
private lemma wronskian_expand_next (n : ℕ) (hn : 2 ≤ n) :
    W (markedRefined (n + 1) (n + 1)) (polynomial (n + 1)) =
          C ((n + 1 : ℕ) : ℝ) * (polynomial n) ^ 2
          + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j)
          + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)
          + (∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)
            - ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
                C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2)) := by
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  rw [q2_succ n (n + 1) (by lia) (by lia) le_rfl, O2_succ n (by lia)]
  simp only [W_add_left, W_add_right, W_C_mul_right, W_sum_left, W_sum_right, W_X_mul_self]
  have hsplit_n1 :
      C ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Ico 1 (n + 1), W (markedRefined n k) (polynomial n) =
      (∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n))
        + ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k) (polynomial
            n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; lia
    rw [← add_mul, ← map_add]
    congr 2
    rw [Nat.cast_sub hk1, Nat.cast_sub (by lia : k ≤ n + 2)]
    push_cast; ring
  have hqq :
      ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) *
          (W (X * polynomial n) (markedRefined n j) + ∑ i ∈ Ico 1 (n + 1), W (markedRefined
              n i) (markedRefined n j)) =
      (∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j))
        - ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
            C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2) := by
    simp only [mul_add, Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    have h1 :
        ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * ∑ i ∈ Ico 1 (n + 1), W (markedRefined
            n i) (markedRefined n j) =
        ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
          C (((n + 1 - p.2 : ℕ) : ℝ) - ((n + 1 - p.1 : ℕ) : ℝ)) * W (markedRefined n p.1)
              (markedRefined n p.2) := by
      rw [← double_sum_W_antisym (Ico 1 (n + 1)) (fun _ j => ((n + 1 - j : ℕ) : ℝ))
          (markedRefined n),
        Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    rw [h1]
    apply Finset.sum_congr rfl; intro p hp
    simp only [mem_filter, mem_product, mem_Ico] at hp
    rw [Nat.cast_sub (by lia : p.2 ≤ n + 1), Nat.cast_sub (by lia : p.1 ≤ n + 1)]
    rw [← neg_mul, ← map_neg]; congr 2; push_cast; ring
  linear_combination hsplit_n1 + hqq

/-- marked weighted sum. -/
private lemma marked_weighted_sum (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let α := fun a : ℕ => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
    ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * markedRefined n k =
          C ((n : ℝ) * ((n : ℝ) + 3) / 2) * tO1 + ∑ a ∈ Ico 1 n, C (α a) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hterm : ∀ k ∈ Ico 1 (n + 1),
      C ((n + 2 - k : ℕ) : ℝ) * markedRefined n k =
        C ((n + 2 - k : ℕ) : ℝ) * tO1 + ((n + 2 - k : ℕ) : ℝ) • ∑ a ∈ Ico 1 k, q a := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; lia
    have hqk := q2_succ (n - 1) k (by lia) hk1 (by lia)
    rw [show n - 1 + 1 = n by lia] at hqk
    rw [hqk, mul_add, Polynomial.smul_eq_C_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
    sum_Ico_one_rev n (by lia),
    sum_Ico_one_weighted (n + 1) (fun k => ((n + 2 - k : ℕ) : ℝ)) q]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [sum_Ico_one_rev_tail n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]

/-- row expand previous. -/
private lemma row_expand_previous (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let q := markedRefined (n - 1)
    let β := fun a : ℕ => (n : ℝ) - a
    polynomial n = C (n : ℝ) * O1 + ∑ a ∈ Ico 1 n, C (β a) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have h := O2_succ (n - 1) (by lia)
  rw [show n - 1 + 1 = n by lia] at h
  rw [h]; congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]

/-- marked sum. -/
private lemma marked_sum (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let β := fun a : ℕ => (n : ℝ) - a
    ∑ i ∈ Ico 1 (n + 1), markedRefined n i =
        C (n : ℝ) * tO1 + ∑ a ∈ Ico 1 n, C (β a) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hterm : ∀ i ∈ Ico 1 (n + 1), markedRefined n i = tO1 + (1 : ℝ) • ∑ a ∈ Ico 1 i, q a := by
    intro i hi
    have hqi := q2_succ (n - 1) i (by lia) (Finset.mem_Ico.mp hi).1
      (by have := (Finset.mem_Ico.mp hi).2; lia)
    rw [show n - 1 + 1 = n by lia] at hqi; rw [hqi, one_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    show n + 1 - 1 = n by lia, nsmul_eq_mul,
    sum_Ico_one_weighted (n + 1) (fun _ => (1 : ℝ)) q]
  simp only [Nat.add_sub_cancel, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Polynomial.C_eq_natCast]
  congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [show n + 1 - (a + 1) = n - a by lia, Polynomial.smul_eq_C_mul,
    Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]

/-- marked indexed sum. -/
private lemma marked_indexed_sum (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    ∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * markedRefined n j =
        C ((n : ℝ) * ((n : ℝ) + 1) / 2) * tO1
          + ∑ a ∈ Ico 1 n, C (((n : ℝ) - a) * ((n : ℝ) + a + 1) / 2) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hterm : ∀ j ∈ Ico 1 (n + 1),
      C (j : ℝ) * markedRefined n j = C (j : ℝ) * tO1 + (j : ℝ) • ∑ a ∈ Ico 1 j, q a := by
    intro j hj
    have hqj := q2_succ (n - 1) j (by lia) (Finset.mem_Ico.mp hj).1
      (by have := (Finset.mem_Ico.mp hj).2; lia)
    rw [show n - 1 + 1 = n by lia] at hqj; rw [hqj, mul_add, Polynomial.smul_eq_C_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
    sum_Ico_one_id n, sum_Ico_one_weighted (n + 1) (fun j => (j : ℝ)) q]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [sum_Ico_one_id_tail n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]

/-- wronskian expand weighted. -/
private lemma wronskian_expand_weighted (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let α := fun a : ℕ => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
    let β := fun a : ℕ => (n : ℝ) - a
    ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k) (polynomial n) =
          C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * O1 ^ 2
          + ∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1
          + ∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a)
          + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
              C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hQ1 := marked_weighted_sum n hn
  have hOn := row_expand_previous n hn
  have hcomb : ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k)
      (polynomial n) =
      W (∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * markedRefined n k) (polynomial n) := by
    rw [W_sum_left]; apply Finset.sum_congr rfl; intro k _; rw [W_C_mul_left]
  rw [hcomb, hQ1, hOn]
  simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right]
  have htO1_self : W tO1 O1 = O1 ^ 2 := W_X_mul_self O1
  rw [htO1_self]
  have h1 : C (n : ℝ) * (C ((n : ℝ) * ((n : ℝ) + 3) / 2) * O1 ^ 2) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * O1 ^ 2 := by
    rw [← mul_assoc, ← map_mul]; congr 2; ring
  have h2 : C (n : ℝ) * ∑ a ∈ Ico 1 n, C (α a) * W (q a) O1 =
      ∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [← mul_assoc, ← map_mul]
  have h3 : ∑ b ∈ Ico 1 n, C (β b) * (C ((n : ℝ) * ((n : ℝ) + 3) / 2) * W tO1 (q b) +
        ∑ a ∈ Ico 1 n, C (α a) * W (q a) (q b)) =
      (∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a))
        + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
            C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro a _; rw [← mul_assoc, ← map_mul]; congr 2; ring
    · rw [← double_sum_W_antisym (Ico 1 n) (fun a b => α a * β b) q, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
  linear_combination h1 + h2 + h3

/-- wronskian expand pairs. -/
private lemma wronskian_expand_pairs (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let α := fun a : ℕ => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
    let β := fun a : ℕ => (n : ℝ) - a
    ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
          C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2) =
        ∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a)
        + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
            C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  -- Rewrite using `W(q_{n, i}, q_{n, j}) = W(tO1 + ∑_{a<i} q a, tO1 + ∑_{b<j} q b)`
  have htrick :
      ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
        C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2) =
      W (∑ i ∈ Ico 1 (n + 1), markedRefined n i) (∑ j ∈ Ico 1 (n + 1), C (j : ℝ) *
          markedRefined n j) := by
    rw [W_sum_left]
    have h1 : ∑ i ∈ Ico 1 (n + 1), W (markedRefined n i) (∑ j ∈ Ico 1 (n + 1), C (j : ℝ) *
        markedRefined n j) =
        ∑ i ∈ Ico 1 (n + 1), ∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * W (markedRefined n i)
            (markedRefined n j) := by
      apply Finset.sum_congr rfl; intro i _
      rw [W_sum_right]; apply Finset.sum_congr rfl; intro j _; rw [W_C_mul_right]
    rw [h1, double_sum_W_antisym (Ico 1 (n + 1)) (fun _ j => (j : ℝ)) (markedRefined n)]
  rw [htrick]
  -- Expand `∑_{i=1}^n q_{n, i}` and `∑_{j=1}^n j * q_{n, j}` to level `n - 1`!
  have hS0 := marked_sum n hn
  have hS1 := marked_indexed_sum n hn
  rw [hS0, hS1]
  simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right,
    W_self, mul_zero, zero_add]
  have htO1_q :
      (∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) * (C (n : ℝ) * W tO1 (q b)))
        + C ((n : ℝ) * ((n : ℝ) + 1) / 2) * (∑ a ∈ Ico 1 n, C (β a) * W (q a) tO1) =
      ∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [W_skew (q a) tO1]
    simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    dsimp only [β]; congr 2; ring
  have hqq2 :
      ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
        (∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b)) =
      ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
        C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
    have hcomm :
        ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
          ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b) =
        ∑ b ∈ Ico 1 n, ∑ a ∈ Ico 1 n,
          C (β a * (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2)) * W (q a) (q b) := by
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    rw [hcomm, Finset.sum_comm, double_sum_W_antisym]
    apply Finset.sum_congr rfl; intro p _
    dsimp only [α, β]; congr 2; ring
  have hdist :
      ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
        (C (n : ℝ) * W tO1 (q b) + ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b)) =
      (∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) * (C (n : ℝ) * W tO1 (q b)))
        + ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
            ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hdist]
  linear_combination htO1_q + hqq2

private theorem lemma_3_1_universal_wronskian (n : ℕ) (hn : 2 ≤ n) :
    W (markedRefined (n + 1) (n + 1)) (polynomial (n + 1)) =
      C ((n + 1 : ℕ) : ℝ) * (polynomial n) ^ 2
      + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j)
      + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)
      + C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (polynomial (n - 1)) ^ 2
      + ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
          (W (markedRefined (n - 1) a) (polynomial (n - 1)) + W (X * polynomial (n - 1))
              (markedRefined (n - 1) a)) := by
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  -- Step A: Expand `W(q_{n+1, n+1}, O_{n+1})` to level `n`
  have hstepA := wronskian_expand_next n hn
  -- Step B: Expand the two sums in `Δ_n` to level `n - 1`
  have hFirst := wronskian_expand_weighted n hn
  -- Expand the second sum `∑_{1 ≤ i < j ≤ n} (j - i) W(q_{n, i}, q_{n, j})` to level `n - 1`
  have hSecond := wronskian_expand_pairs n hn
  rw [hstepA, hFirst, hSecond]
  have hcombine :
      (∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1)
        + (∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a))
        - (∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a)) =
      ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
        (W (q a) O1 + W tO1 (q a)) := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← sub_mul, ← map_sub]
    have hc1 : (n : ℝ) * α a = (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      dsimp only [α]; ring
    have hc2 : ((n : ℝ) * ((n : ℝ) + 3) / 2) * β a - (a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2 =
        (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      dsimp only [β]; ring
    rw [hc1, hc2, ← mul_add]
  linear_combination hcombine

/-! ## Section 4: Main Inductive Proof (`P_ind n`) and Final Theorem -/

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
  rw [O2_succ 1 le_rfl, Nat.Ico_succ_singleton, Finset.sum_singleton, O2_one]
  unfold markedRefined; rw [qtilde2_one_one]; norm_num

/-- Helper: `refined 2 1 = 1` and `refined 2 2 = C 2`. -/
private lemma qtilde2_two_one : refined 2 1 = 1 := by rw [qtilde2_succ_one 1 le_rfl, O2_one]
private lemma qtilde2_two_two : refined 2 2 = C 2 := by
  rw [qtilde2_step_k 1 1 le_rfl le_rfl le_rfl, qtilde2_two_one, qtilde2_one_one]
  rw [← map_one C, ← map_add]; norm_num

/-- Helper: explicit formulas for `n = 3`. -/
private lemma qtilde2_three_one : refined 3 1 = C 2 + X :=
    by rw [qtilde2_succ_one 2 (by lia), O2_two]
private lemma qtilde2_three_two : refined 3 2 = C 3 + X := by
  rw [qtilde2_step_k 2 1 (by lia) le_rfl (by lia), qtilde2_three_one, qtilde2_two_one]
  have : C (2 : ℝ) + X + 1 = (C 2 + C 1) + X := by simp; ring
  rw [this, ← map_add]; norm_num
private lemma qtilde2_three_three : refined 3 3 = C 5 + X := by
  rw [qtilde2_step_k 2 2 (by lia) (by lia) le_rfl, qtilde2_three_two, qtilde2_two_two]
  have : C (3 : ℝ) + X + C 2 = (C 3 + C 2) + X := by ring
  rw [this, ← map_add]; norm_num
private lemma O2_three : polynomial 3 = C 6 + C 7 * X := by
  rw [O2_succ 2 (by lia), Finset.sum_Ico_succ_top (by lia : 1 ≤ 2),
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
  · simpa [O2_one] using realRooted_const_pos 1 zero_lt_one
  · rw [show k = 1 by lia]
    exact ⟨fun i => Fin.elim0 i,
      by simpa [qtilde2_one_one] using realRooted_const_pos 1 zero_lt_one,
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
      refine ⟨rO_n, by rwa [qtilde2_succ_one n (by lia)], hO_n_neg, fun m hm1 hmn rm hrm => ?_⟩
      exact hcur.qO_interlace (by lia) m hm1 hmn rm rO_n hrm hO_n_rr
    · rcases ih (by lia) (by lia) with ⟨rq_prev, hq_prev_rr, _, hprev_int⟩
      rcases hcur.q_rr k' (by lia) (by lia) with ⟨rm_k', hm_k'_rr, _⟩
      have hint_k' : TupleStrictInterlace rm_k' rq_prev :=
        hprev_int k' le_rfl (by lia) rm_k' hm_k'_rr
      have hpos_next := hpos_n1.2 (k' + 1) (by lia) hkn1
      simp only [Nat.add_sub_cancel] at hpos_next
      have hW_pos : ∀ t : ℝ, 0 < (W (refined (n + 1) (k' + 1)) (refined n k')).eval t := by
        intro t
        rw [qtilde2_step_k n k' (by lia) (by lia) (by lia), W_add_left, W_self, add_zero]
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
      have hW_m : ∀ t : ℝ, 0 < (W (refined (n + 1) (k' + 1)) (refined n m)).eval t := by
        intro t
        rw [qtilde2_step_k n k' (by lia) (by lia) (by lia), W_add_left, eval_add]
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
    rw [qtilde2_succ n b (by lia) (by lia) hbn1,
      qtilde2_succ n a (by lia) ha1 (by lia), add_assoc]
    congr 1
    exact (Finset.sum_Ico_consecutive (refined n) ha1 hab.le).symm
  have hW_Sa : ∀ t : ℝ, 0 < (W (refined (n + 1) a) S).eval t := by
    intro t
    dsimp only [S]
    rw [W_sum_right, eval_sum_eq]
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
  have hW_ba : ∀ t : ℝ, 0 < (W (refined (n + 1) a) (refined (n + 1) b)).eval t := by
    intro t
    rw [hqb_eq, W_add_right, W_self, zero_add]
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
private lemma consecutive_wronskian_pos (n : ℕ) (hn : 3 ≤ n) (hcur : P_ind n) : ∀ t : ℝ, 0 < (W
    (polynomial (n + 1)) (polynomial n)).eval t := by
  obtain ⟨rO_n, hO_n_rr, hO_n_neg⟩ := hcur.O_rr
  intro t
  rw [O2_succ n (by lia), W_add_left, W_C_mul_left, W_self, mul_zero, zero_add,
    W_sum_left, eval_sum_eq]
  apply Finset.sum_pos
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; lia
    rw [W_C_mul_left, eval_mul, eval_C]
    apply mul_pos (by exact_mod_cast (by lia : 0 < n + 1 - j))
    rcases hcur.q_rr j hj1 hjn with ⟨rj, hrj, hrj_neg⟩
    have hint_j := hcur.qO_interlace (by lia) j hj1 hjn rj rO_n hrj hO_n_rr
    have hshift := (lemma_1_3_shift_iff hrj_neg hO_n_neg (by lia)).mp hint_j
    have hqj_rr := realRooted_X_mul hrj hrj_neg
    exact lemma_1_1_necessity hO_n_rr hqj_rr hshift t
  · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩⟩

/-- marked last wronskian pos. -/
private lemma marked_last_wronskian_pos (n : ℕ) (hn : 3 ≤ n) (hprev : P_ind (n - 1)) (hcur :
    P_ind n) : ∀ t : ℝ, 0 < (W (markedRefined (n + 1) (n + 1)) (polynomial (n + 1))).eval t :=
    by
  obtain ⟨rO_n, hO_n_rr, hO_n_neg⟩ := hcur.O_rr
  intro t
  rw [lemma_3_1_universal_wronskian n (by lia)]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sum_eq]
  -- Term 1 + Term 4: `(n+1) O_n(t)^2 + (n^2(n+3)/2) O_{n-1}(t)^2 > 0` because `O_{n-1} ≺_str
  -- O_n`!
  have hsq_pos : 0 < ((n + 1 : ℕ) : ℝ) * (polynomial n).eval t ^ 2 +
      ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (polynomial (n - 1)).eval t ^ 2 := by
    have hc1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hc2 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2 := by positivity
    by_cases h0 : (polynomial n).eval t = 0
    · -- Since `O_{n-1} = refined n 1 ≺_str O_n`, `O_{n-1}(t) ≠ 0` when `O_n(t) = 0`!
      rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, _⟩
      have hq1_eq : refined n 1 = polynomial (n - 1) := by
        have := qtilde2_succ_one (n - 1) (by lia)
        rwa [show n - 1 + 1 = n by lia] at this
      have hint_prev := hcur.qO_interlace (by lia) 1 le_rfl (by lia) rO_prev rO_n
        (by rwa [hq1_eq]) hO_n_rr
      have hW_prev := lemma_1_1_necessity hO_prev_rr hO_n_rr hint_prev t
      have hne : (polynomial (n - 1)).eval t ≠ 0 := by
        intro h0'
        unfold W wronskian at hW_prev
        rw [eval_sub, eval_mul, eval_mul, h0, h0', mul_zero, zero_mul, sub_self] at hW_prev
        exact lt_irrefl 0 hW_prev
      nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((polynomial n).eval t)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg ((polynomial (n - 1)).eval t)]
  -- Term 2: `∑ j, (n + 1 - j) W(X * O_n, q_{n, j}) ≥ 0`
  have hT2 : 0 ≤ ∑ j ∈ Ico 1 (n + 1),
      (C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j)).eval t := by
    apply Finset.sum_nonneg; intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; lia
    rw [eval_mul, eval_C]
    apply mul_nonneg (by positivity)
    unfold markedRefined; rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
    rcases hcur.q_rr j hj1 hjn with ⟨rj, hrj, _⟩
    have hint_j := hcur.qO_interlace (by lia) j hj1 hjn rj rO_n hrj hO_n_rr
    exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hrj hO_n_rr hint_j t).le
  -- Term 3: `∑ k, (k - 1) W(q_{n, k}, O_n) ≥ 0`
  have hT3 : 0 ≤ ∑ k ∈ Ico 1 (n + 1),
      (C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)).eval t := by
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
        (W (markedRefined (n - 1) a) (polynomial (n - 1)) + W (X * polynomial (n - 1))
            (markedRefined (n - 1) a))).eval t := by
    apply Finset.sum_nonneg; intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have han : a ≤ n - 1 := by have := (Finset.mem_Ico.mp ha).2; lia
    rw [eval_mul, eval_C, eval_add]
    have hcoeff_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : a ≤ n)
      have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : 0 ≤ ((n : ℝ) - a) * ((n : ℝ) - a + 3) := by nlinarith
      nlinarith
    apply mul_nonneg hcoeff_nn
    rcases hprev.O_rr with ⟨rO_prev, hO_prev_rr, hO_prev_neg⟩
    rcases hprev.q_rr a ha1 han with ⟨ra, hra, hra_neg⟩
    have hint_a := hprev.qO_interlace (by lia) a ha1 han ra rO_prev hra hO_prev_rr
    have hshift := (lemma_1_3_shift_iff hra_neg hO_prev_neg (by lia)).mp hint_a
    have h1 := (lemma_1_1_necessity hO_prev_rr (realRooted_X_mul hra hra_neg) hshift t).le
    have h2 : 0 ≤ (W (X * polynomial (n - 1)) (markedRefined (n - 1) a)).eval t := by
      unfold markedRefined; rw [W_X_mul_X_mul, eval_mul, eval_pow, eval_X]
      exact mul_nonneg (sq_nonneg t) (lemma_1_1_necessity hra hO_prev_rr hint_a t).le
    change 0 ≤ (W (X * refined (n - 1) a) (polynomial (n - 1))).eval t +
      (W (X * polynomial (n - 1)) (markedRefined (n - 1) a)).eval t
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
      0 < (W (markedRefined (n + 1) (n + 1)) (polynomial (n + 1))).eval t) :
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
          rwa [qtilde2_succ_one n (by lia)]
        rw [hrk.unique_roots hq1_rr]; intro i; exact le_rfl
      · have hq1_rr : RootList (refined (n + 1) 1) (n / 2) rO_n := by
          rwa [qtilde2_succ_one n (by lia)]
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
  have hq1 : refined (n + 1) 1 = polynomial n := qtilde2_succ_one n (by lia)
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

/-- The initial row is the empty ordered partition. -/
@[simp] theorem polynomial_zero : polynomial 0 = 1 := rfl

/-- The first normalized last-letter entry is the preceding row. -/
private theorem refined_first (n : ℕ) : refined (n + 1) 1 = polynomial n := by
  cases n with
  | zero => rfl
  | succ n => exact qtilde2_succ_one (n + 1) (by lia)

/-- Iterating the last-letter recurrence gives its binomial expansion. -/
private theorem refined_eq_choose (k n : ℕ) (hkn : k ≤ n) :
    refined (n + 1) (k + 1) =
      ∑ r ∈ range (k + 1), (k.choose r : ℝ[X]) * polynomial (n - r) := by
  induction k generalizing n with
  | zero => simp [refined_first]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    rw [qtilde2_step_k (m + 1) (k + 1) (by lia) (by lia) (by lia),
      ih (m + 1) (by lia), ih m (by lia)]
    have h := Finset.sum_choose_succ_mul
      (fun r _ => polynomial (m + 1 - r)) k
    simpa only [Nat.add_sub_add_right] using h.symm

/-- A column sum of Pascal's triangle, including the zero range. -/
private theorem choose_column_sum (n r : ℕ) :
    ∑ j ∈ range n, j.choose r = n.choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    exact Nat.add_comm _ _

/-- Summing a binomial column twice supplies the first-block coefficient. -/
private theorem choose_weighted_sum (n r : ℕ) :
    ∑ j ∈ range n, (n - j) * j.choose r = (n + 1).choose (r + 2) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by lia : 1 < r + 2)]
  | succ n ih =>
    rw [sum_range_succ]
    have hsplit : ∑ j ∈ range n, (n + 1 - j) * j.choose r =
        (∑ j ∈ range n, (n - j) * j.choose r) + ∑ j ∈ range n, j.choose r := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [show n + 1 - j = (n - j) + 1 by have := mem_range.mp hj; lia]
      ring
    rw [hsplit, ih, choose_column_sum]
    simp only [Nat.add_sub_cancel_left, one_mul]
    rw [add_assoc, Nat.add_comm (n.choose (r + 1)) (n.choose r),
      ← Nat.choose_succ_succ, Nat.add_comm, ← Nat.choose_succ_succ]

/-- Extending the finite binomial expansion adds only zero terms. -/
private theorem refined_eq_choose_range (n j : ℕ) (hj : j < n) :
    refined n (j + 1) =
      ∑ r ∈ range n, (j.choose r : ℝ[X]) * polynomial (n - 1 - r) := by
  have hn : n - 1 + 1 = n := by lia
  rw [← hn, refined_eq_choose j (n - 1) (by lia), hn]
  apply Finset.sum_subset (Finset.range_mono (by lia : j + 1 ≤ n))
  intro r _ hr
  have hzero : j.choose r = 0 := Nat.choose_eq_zero_of_lt (by
    simp only [mem_range] at hr
    lia)
  simp only [hzero, Nat.cast_zero, zero_mul]

/-- Collapse the last-letter weights to one binomial first-block sum. -/
private theorem weighted_refined_eq_choose (n : ℕ) :
    (∑ j ∈ range n, ((n - j : ℕ) : ℝ[X]) * refined n (j + 1)) =
      ∑ r ∈ range n, ((n + 1).choose (r + 2) : ℝ[X]) * polynomial (n - 1 - r) := by
  calc
    _ = ∑ j ∈ range n, ∑ r ∈ range n,
        (((n - j) * j.choose r : ℕ) : ℝ[X]) * polynomial (n - 1 - r) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [refined_eq_choose_range n j (mem_range.mp hj), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.cast_mul, mul_assoc]
    _ = ∑ r ∈ range n, ∑ j ∈ range n,
        (((n - j) * j.choose r : ℕ) : ℝ[X]) * polynomial (n - 1 - r) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_mul, ← Nat.cast_sum, choose_weighted_sum]

/-- The collapsed recurrence separates a singleton first block from a larger first block. -/
private theorem polynomial_succ_eq_choose (n : ℕ) :
    polynomial (n + 1) = ((n + 1 : ℕ) : ℝ[X]) * polynomial n +
      X * ∑ r ∈ range n, ((n + 1).choose (r + 2) : ℝ[X]) *
        polynomial (n - 1 - r) := by
  cases n with
  | zero => simp [O2_one, polynomial_zero]
  | succ n =>
    rw [O2_succ (n + 1) (by lia)]
    simp only [map_natCast]
    congr 1
    rw [← weighted_refined_eq_choose, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [markedRefined, Nat.add_comm 1 j, Nat.add_sub_add_right]
    ring

/-- Choosing the first block gives the coefficient-level specification from issue #2737.
The summation variable `s` is one less than the first block size. -/
theorem polynomial_firstBlock (n : ℕ) :
    polynomial (n + 1) = ∑ s ∈ range (n + 1),
      ((n + 1).choose (s + 1) : ℝ[X]) * (if s = 0 then 1 else X) *
        polynomial (n - s) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, ↓reduceIte, Nat.choose_one_right, mul_one, Nat.sub_zero,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
  rw [polynomial_succ_eq_choose, add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [show n - (r + 1) = n - 1 - r by lia]
  ring

/-- Coefficients of the first-block recurrence, with a separate singleton contribution. -/
theorem coeff_polynomial_succ (n k : ℕ) :
    (polynomial (n + 1)).coeff (k + 1) =
      (n + 1 : ℝ) * (polynomial n).coeff (k + 1) +
        ∑ r ∈ range n, ((n + 1).choose (r + 2) : ℝ) *
          (polynomial (n - 1 - r)).coeff k := by
  rw [polynomial_succ_eq_choose, coeff_add, coeff_natCast_mul, coeff_X_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  simpa only [Polynomial.lcoeff_apply, coeff_natCast_mul] using
    (map_sum (Polynomial.lcoeff ℝ k)
      (fun r => ((n + 1).choose (r + 2) : ℝ[X]) * polynomial (n - 1 - r)) (range n))

end RealRooted.OrderedBigBlocks
