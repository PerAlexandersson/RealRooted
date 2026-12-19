module

import RealRooted.Wronskian.Successor.Signs
import RealRooted.Bezoutian.WronskianConverse
import RealRooted.Bezoutian.RootEvaluation
public import RealRooted.Basic.Coefficients

/-!
# Successor-degree Wronskian splitness transfer

A strict Wronskian sign transfers splitness from a positive-leading polynomial
to its one-degree-higher companion.
-/

public section

open Polynomial

namespace RealRooted

/-- Alternating signs on an ordered tuple force a root in every consecutive gap. -/
private lemma exists_root_between_of_alternating_signs {n : ℕ} {g : ℝ[X]}
    (s : Fin (n + 1) → ℝ) (hs_mono : StrictMono s)
    (hsgn : ∀ k : Fin (n + 1), g.eval (s k) * (-1) ^ (n - k.val) < 0) :
    ∀ k : Fin n, ∃ x, s k.castSucc < x ∧ x < s k.succ ∧ g.IsRoot x := by
  intro k
  have hlt : s k.castSucc < s k.succ := hs_mono (by simp)
  have hsc := hsgn k.castSucc
  have hss := hsgn k.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hsc hss
  rcases Nat.even_or_odd (n - k.val) with hpar | hpar
  · have hkk : n - k.val = n - (k.val + 1) + 1 := by grind
    rw [hpar.neg_one_pow] at hsc
    have hpar' : Odd (n - (k.val + 1)) := by grind
    rw [hpar'.neg_one_pow] at hss
    obtain ⟨x, hx1, hx2, hx3⟩ :=
      exists_root_between_of_eval_neg_pos _ _ hlt (by linarith) (by nlinarith)
    grind
  · have hkk : n - k.val = n - (k.val + 1) + 1 := by grind
    rw [hpar.neg_one_pow] at hsc
    have hpar' : Even (n - (k.val + 1)) := by grind
    rw [hpar'.neg_one_pow] at hss
    obtain ⟨x, hx1, hx2, hx3⟩ :=
      exists_root_between_of_eval_pos_neg _ _ hlt (by nlinarith) (by linarith)
    grind

/-- Roots before, between, and after an ordered tuple account for the full degree. -/
private theorem splits_of_roots_around_strictMono {n : ℕ} {g : ℝ[X]}
    (hg_deg : g.natDegree = n + 2) (s : Fin (n + 1) → ℝ) (hs_mono : StrictMono s)
    (hbelow : ∃ x, x < s 0 ∧ g.IsRoot x)
    (habove : ∃ x, s (Fin.last n) < x ∧ g.IsRoot x)
    (hinternal : ∀ k : Fin n, ∃ x, s k.castSucc < x ∧ x < s k.succ ∧ g.IsRoot x) :
    g.Splits := by
  obtain ⟨xb, hxb_lt, hxb_root⟩ := hbelow
  obtain ⟨xa, hxa_gt, hxa_root⟩ := habove
  choose xi hxi_lo hxi_hi hxi_root using hinternal
  have hxi_mono : StrictMono xi := fun a b hab => by
    linarith [hxi_hi a, hxi_lo b, hs_mono.monotone (Fin.succ_le_castSucc_iff.mpr hab)]
  have hb : ∀ k, xb < xi k := fun k =>
    (hxb_lt.trans_le (hs_mono.monotone (Fin.zero_le _))).trans (hxi_lo k)
  have ha : ∀ k, xi k < xa := fun k =>
    ((hxi_hi k).trans_le (hs_mono.monotone (Fin.le_last _))).trans hxa_gt
  refine Polynomial.splits_of_finset_roots_of_natDegree_le_card
    (s := insert xb (insert xa (Finset.univ.image xi))) ?_ ?_
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro x (rfl | rfl | ⟨k, rfl⟩)
    exacts [hxb_root, hxa_root, hxi_root k]
  · have hab : xb ≠ xa := (hxb_lt.trans_le (hs_mono.monotone (Fin.zero_le _))).trans hxa_gt |>.ne
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ hxi_mono.injective]
    · simp [hg_deg]
    · simpa using fun k => (ha k).ne
    · simpa [hab] using fun k => (hb k).ne'

/-- Splitness transfers from `f` to its positive-leading one-degree-higher companion `g` when
`f' g < 0` at every root of `f` (the Wronskian of `f` and `g` is negative there). -/
theorem splits_of_wronskian_neg_succ_of_isRoot {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hf_deg : f.natDegree = n + 1) (hg_deg : g.natDegree = n + 2)
    (hf_splits : f.Splits)
    (hW : ∀ t : ℝ, f.IsRoot t → f.derivative.eval t * g.eval t < 0) :
    g.Splits := by
  have hf_nodup : f.roots.Nodup := by
    apply Polynomial.roots_nodup_of_splits_and_simple
    intro r hr hd
    simpa [hd.eq_zero] using hW r hr
  obtain ⟨s, hs_mono, hs_roots⟩ :
      ∃ s : Fin (n + 1) → ℝ, StrictMono s ∧ ∀ k, f.IsRoot (s k) :=
    Polynomial.exists_strictMono_roots hf_splits hf_deg hf_nodup
  have hgsign := eval_mul_neg_one_pow_neg_of_derivative_mul_neg
    (f := f) (g := g) hf_pos hf_deg hW s hs_mono hs_roots
  have hbelow : ∃ x, x < s 0 ∧ g.IsRoot x :=
    exists_root_lt_of_posLeadingCoeff_eval_mul_negOnePow_neg hg_pos hg_deg (s 0)
      (by simpa using hgsign 0)
  have hlast_sign : g.eval (s (Fin.last n)) < 0 := by
    have hsign := hgsign (Fin.last n)
    simp_all
  have habove : ∃ x, s (Fin.last n) < x ∧ g.IsRoot x :=
    exists_root_gt_of_posLeadingCoeff_eval_neg hg_pos hg_deg (s (Fin.last n)) hlast_sign
  have hinternal : ∀ k : Fin n,
      ∃ x, s k.castSucc < x ∧ x < s k.succ ∧ g.IsRoot x :=
    exists_root_between_of_alternating_signs s hs_mono hgsign
  exact splits_of_roots_around_strictMono hg_deg s hs_mono hbelow habove hinternal

/-- A strict negative Wronskian transfers splitness from `f` to its
positive-leading one-degree-higher companion `g`. -/
theorem splits_of_wronskian_neg_succ {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hf_deg : f.natDegree = n + 1) (hg_deg : g.natDegree = n + 2)
    (hf_splits : f.Splits)
    (hW : ∀ t : ℝ, f.derivative.eval t * g.eval t - f.eval t * g.derivative.eval t < 0) :
    g.Splits :=
  splits_of_wronskian_neg_succ_of_isRoot hf_pos hg_pos hf_deg hg_deg hf_splits
    fun t ht ↦ by simpa [ht.eq_zero] using hW t

end RealRooted
