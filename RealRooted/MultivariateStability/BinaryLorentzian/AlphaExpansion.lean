module

public import RealRooted.MultivariateStability.BinaryLorentzian.Basic
public import RealRooted.MultivariateStability.BinaryLorentzian.SchurMinors
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

import Mathlib.Tactic

/-!
# Higher Lorentzian binary forms: AlphaExpansion

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/AlphaExpansion.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace RealRooted.BinaryLorentzian

open Finset MvPolynomial Matrix

/-- revRowIdx; adapted from `Papers.arxiv_2602_09976.AlphaExpansion`. -/
def revRowIdx (i r : ℕ) (K : Fin (r + 1) → ℕ) (p : Fin (r + 1)) : ℕ :=
  ((i + p.rev.1) - (r + K p.rev)) + p.1

theorem revRowIdx_def (i r : ℕ) (K : Fin (r + 1) → ℕ) (p : Fin (r + 1)) :
    revRowIdx i r K p = ((i + p.rev.1) - (r + K p.rev)) + p.1 := by rfl

/-- revColIdx; adapted from `Papers.arxiv_2602_09976.AlphaExpansion`. -/
def revColIdx (i r : ℕ) (K : Fin (r + 1) → ℕ) (q : Fin (r + 1)) : ℕ :=
  ((r + K q) - (i + q.1)) + q.1

theorem revColIdx_def (i r : ℕ) (K : Fin (r + 1) → ℕ) (q : Fin (r + 1)) :
    revColIdx i r K q = ((r + K q) - (i + q.1)) + q.1 := by rfl

/-- revRowIdxFin; adapted from `Papers.arxiv_2602_09976.AlphaExpansion`. -/
def revRowIdxFin (i r : ℕ) (K : Fin (r + 1) → ℕ) (p : Fin (r + 1)) : Fin (i + 1) :=
  ⟨min (revRowIdx i r K p) i, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem revRowIdxFin_def (i r : ℕ) (K : Fin (r + 1) → ℕ) (p : Fin (r + 1)) :
    revRowIdxFin i r K p =
      ⟨min (revRowIdx i r K p) i, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by rfl

/-- revColIdxFin; adapted from `Papers.arxiv_2602_09976.AlphaExpansion`. -/
def revColIdxFin (d i r : ℕ) (K : Fin (r + 1) → ℕ) (q : Fin (r + 1)) : Fin (d - i + 1) :=
  ⟨min (revColIdx i r K q) (d - i), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem revColIdxFin_def (d i r : ℕ) (K : Fin (r + 1) → ℕ) (q : Fin (r + 1)) :
    revColIdxFin d i r K q =
      ⟨min (revColIdx i r K q) (d - i), Nat.lt_succ_of_le (min_le_right _ _)⟩ := by rfl

theorem strictMono_revRowIdx {i r : ℕ} {K : Fin (r + 1) → ℕ} (hK : StrictMono K) :
    StrictMono (revRowIdx i r K) := by
  intro p₁ p₂ hlt
  simp only [revRowIdx_def]
  have hsub := strictMono_sub_mono hK (Fin.rev_le_rev.mpr hlt.le)
  dsimp only at hsub
  have hge₁ := strictMono_le_apply hK p₁.rev
  have hge₂ := strictMono_le_apply hK p₂.rev
  have hlt' : p₁.1 < p₂.1 := hlt
  lia

theorem revRowIdx_le {i r : ℕ} {K : Fin (r + 1) → ℕ} (hr : r ≤ i) (p : Fin (r + 1)) :
    revRowIdx i r K p ≤ i := by
  simp only [revRowIdx_def, Fin.val_rev]; have hp := p.2; lia

theorem strictMono_revColIdx {i r : ℕ} {K : Fin (r + 1) → ℕ} (hK : StrictMono K) :
    StrictMono (revColIdx i r K) := by
  intro q₁ q₂ hlt
  simp only [revColIdx_def]
  have hsub := strictMono_sub_mono hK hlt.le
  dsimp only at hsub
  have hge₁ := strictMono_le_apply hK q₁
  have hge₂ := strictMono_le_apply hK q₂
  have hlt' : q₁.1 < q₂.1 := hlt
  lia

theorem revColIdx_le {d i r : ℕ} {K : Fin (r + 1) → ℕ} (hr : r ≤ i) (hi : i ≤ d / 2)
    (hK_le : ∀ q, K q ≤ d - r) (q : Fin (r + 1)) :
    revColIdx i r K q ≤ d - i := by
  simp only [revColIdx_def]; have hq := q.2; have hKq := hK_le q; lia

theorem revRowIdxFin_val {i r : ℕ} {K : Fin (r + 1) → ℕ} (hr : r ≤ i) (p : Fin (r + 1)) :
    (revRowIdxFin i r K p).1 = revRowIdx i r K p :=
  min_eq_left (revRowIdx_le hr p)

theorem revColIdxFin_val {d i r : ℕ} {K : Fin (r + 1) → ℕ} (hr : r ≤ i) (hi : i ≤ d / 2)
    (hK_le : ∀ q, K q ≤ d - r) (q : Fin (r + 1)) :
    (revColIdxFin d i r K q).1 = revColIdx i r K q :=
  min_eq_left (revColIdx_le hr hi hK_le q)

theorem strictMono_revRowIdxFin {i r : ℕ} {K : Fin (r + 1) → ℕ} (hr : r ≤ i)
    (hK : StrictMono K) : StrictMono (revRowIdxFin i r K) := by
  intro p₁ p₂ hlt
  change (revRowIdxFin i r K p₁).1 < (revRowIdxFin i r K p₂).1
  rw [revRowIdxFin_val hr, revRowIdxFin_val hr]
  exact strictMono_revRowIdx hK hlt

theorem strictMono_revColIdxFin {d i r : ℕ} {K : Fin (r + 1) → ℕ} (hr : r ≤ i) (hi : i ≤ d / 2)
    (hK : StrictMono K) (hK_le : ∀ q, K q ≤ d - r) : StrictMono (revColIdxFin d i r K) := by
  intro q₁ q₂ hlt
  change (revColIdxFin d i r K q₁).1 < (revColIdxFin d i r K q₂).1
  rw [revColIdxFin_val hr hi hK_le, revColIdxFin_val hr hi hK_le]
  exact strictMono_revColIdx hK hlt

theorem rowLen_outerDiagram_rev {a r i : ℕ} {K : Fin (r + 1) → ℕ} (ha : a ≤ r) (hr : r ≤ i)
    (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) (p : Fin (r + 1)) :
    let ν := partOfCols a r K
    let L := (ν.rowLen 0 + a) - (i - a)
    (outerDiagram i r (revRowIdx i r K) (revColIdx i r K)).rowLen p =
      (ν.rowLen 0 + a) - ((i - a) - ν.rowLen p) ∧
    (outerDiagram i r (revRowIdx i r K) (revColIdx i r K)).rowLen p =
      L + min (ν.rowLen p) (i - a) := by
  dsimp only
  have hν0 := rowLen_partOfCols (a := a) hK 0
  simp only [Fin.val_zero, Fin.rev_zero, Fin.val_last] at hν0
  rw [rowLen_outerDiagram (strictMono_revRowIdx hK) p, hν0, rowLen_partOfCols hK p]
  simp only [revRowIdx_def, revColIdx_def, Fin.val_last, Nat.add_sub_cancel]
  have hKlast := strictMono_le_apply hK (Fin.last r)
  have hKprev := strictMono_le_apply hK p.rev
  simp only [Fin.val_last] at hKlast
  lia

theorem rowLen_innerDiagram_rev {a r i : ℕ} {K : Fin (r + 1) → ℕ} (ha : a ≤ r) (hr : r ≤ i)
    (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) (q : Fin (r + 1)) :
    let ν := partOfCols a r K
    let L := (ν.rowLen 0 + a) - (i - a)
    (innerDiagram a r (revColIdx i r K)).rowLen q = L - (ν.rowLen q.rev - (i - a)) := by
  dsimp only
  have hν0 := rowLen_partOfCols (a := a) hK 0
  simp only [Fin.val_zero, Fin.rev_zero, Fin.val_last] at hν0
  rw [rowLen_innerDiagram (strictMono_revColIdx hK) q, hν0, rowLen_partOfCols hK q.rev]
  simp only [revColIdx_def, Fin.rev_rev, Fin.val_last, Nat.add_sub_cancel]
  have hKlast := strictMono_le_apply hK (Fin.last r)
  have hKq := strictMono_le_apply hK q
  have hKsub := strictMono_sub_le_last hK q
  simp only [Fin.val_last] at hKlast
  lia

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ u.1 < m).card = m := by
  have h : (Finset.univ.filter fun u : Fin n ↦ u.1 < m) =
      (Finset.range m).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩,
          fun _ _ h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun hw ↦ ⟨w.1, Finset.mem_range.mpr hw, rfl⟩,
      fun ⟨k, hk, hkw⟩ ↦ by rw [← hkw]; exact Finset.mem_range.mp hk⟩
  rw [h, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma mem_iff_lt_card_of_lowerSet {n : ℕ} {A : Finset (Fin n)}
    (hA : ∀ {u v : Fin n}, u ≤ v → v ∈ A → u ∈ A) (q : Fin n) :
    q ∈ A ↔ q.1 < A.card := by
  have hsub : A ⊆ Finset.univ.filter fun u : Fin n ↦ u.1 < A.card := by
    intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ u, ?_⟩
    by_contra hge
    have hle : (Finset.univ.filter fun w : Fin n ↦ w.1 < u.1 + 1) ⊆ A := fun w hw ↦
      hA (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hw).2) hu
    have hcard_le := (card_fin_filter_lt u.2).symm.trans_le (Finset.card_le_card hle)
    lia
  have hcard_rhs : (Finset.univ.filter fun u : Fin n ↦ u.1 < A.card).card = A.card :=
    card_fin_filter_lt ((Finset.card_le_univ A).trans (by simp))
  have heq : A = Finset.univ.filter fun u : Fin n ↦ u.1 < A.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs])
  conv_lhs => rw [heq]
  simp

private lemma sum_Ico_eq_sum_mul_card {a b t : ℕ} (f : ℕ → ℕ)
    (hf : ∀ c ∈ Finset.Ico a b, f c ≤ t) :
    ∑ c ∈ Finset.Ico a b, f c =
      ∑ m ∈ Finset.Icc 1 t, m * #{c ∈ Finset.Ico a b | f c = m} := by
  rw [← Finset.sum_fiberwise_of_maps_to fun c hc ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hf c hc))]
  have hval : ∀ m ∈ Finset.range (t + 1),
      (∑ c ∈ {c ∈ Finset.Ico a b | f c = m}, f c) =
        m * #{c ∈ Finset.Ico a b | f c = m} := fun m _ ↦ by
    rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hval, Finset.sum_range_succ', zero_mul, add_zero]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩
  · intro _ _ _ _ h; lia
  · intro m hm; rw [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by lia), by lia⟩

private def leftColHeight (L i a r : ℕ) (ν : YoungDiagram) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun q : Fin (r + 1) ↦ L - c ≤ ν.rowLen q.1 - (i - a)).card

private lemma leftColHeight_le (L i a r : ℕ) (ν : YoungDiagram) (c : ℕ) :
    leftColHeight L i a r ν c ≤ r + 1 :=
  (Finset.card_le_univ _).trans (by simp)

private lemma lt_leftColHeight_iff (L i a r : ℕ) (ν : YoungDiagram) (c : ℕ) (q : Fin (r + 1)) :
    q.1 < leftColHeight L i a r ν c ↔ L - c ≤ ν.rowLen q.1 - (i - a) := by
  have hlow : ∀ {u v : Fin (r + 1)}, u ≤ v →
      v ∈ (Finset.univ.filter fun w : Fin (r + 1) ↦ L - c ≤ ν.rowLen w.1 - (i - a)) →
      u ∈ (Finset.univ.filter fun w : Fin (r + 1) ↦ L - c ≤ ν.rowLen w.1 - (i - a)) := by
    intro u v huv hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ u, hv.2.trans (Nat.sub_le_sub_right (ν.rowLen_anti _ _ huv) _)⟩
  simpa [leftColHeight] using (mem_iff_lt_card_of_lowerSet hlow q).symm

private lemma leftColHeight_mono {L i a r : ℕ} {ν : YoungDiagram} {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    leftColHeight L i a r ν c₁ ≤ leftColHeight L i a r ν c₂ := by
  refine Finset.card_le_card fun q hq ↦ ?_
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨Finset.mem_univ q, (Nat.sub_le_sub_left h L).trans hq.2⟩

private def revInner (a r i : ℕ) (K : Fin (r + 1) → ℕ) : YoungDiagram :=
  innerDiagram a r (revColIdx i r K)

private def revOuter (r i : ℕ) (K : Fin (r + 1) → ℕ) : YoungDiagram :=
  outerDiagram i r (revRowIdx i r K) (revColIdx i r K)

private def revCritLine (a r i : ℕ) (K : Fin (r + 1) → ℕ) : ℕ :=
  ((partOfCols a r K).rowLen 0 + a) - (i - a)

private lemma revOuter_rowLen {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) (p : Fin (r + 1)) :
    (revOuter r i K).rowLen p.1 =
      revCritLine a r i K + min ((partOfCols a r K).rowLen p.1) (i - a) :=
  (rowLen_outerDiagram_rev ha hr hK hiK p).2

private lemma revInner_rowLen {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) (q : Fin (r + 1)) :
    (revInner a r i K).rowLen q.1 =
      revCritLine a r i K - ((partOfCols a r K).rowLen q.rev.1 - (i - a)) :=
  rowLen_innerDiagram_rev ha hr hK hiK q

private lemma rev_partOfCols_rowLen_zero_ge {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    i - a ≤ (partOfCols a r K).rowLen 0 := by
  have hν0 := rowLen_partOfCols (a := a) hK 0
  simp only [Fin.val_zero, Fin.rev_zero, Fin.val_last] at hν0
  have hKlast := strictMono_le_apply hK (Fin.last r)
  simp only [Fin.val_last] at hKlast
  lia

private lemma revInner_le_critLine {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) (p : Fin (r + 1)) :
    (revInner a r i K).rowLen p.1 ≤ revCritLine a r i K := by
  rw [revInner_rowLen ha hr hK hiK p]; exact Nat.sub_le _ _

private lemma revCritLine_le_outer {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) (p : Fin (r + 1)) :
    revCritLine a r i K ≤ (revOuter r i K).rowLen p.1 := by
  rw [revOuter_rowLen ha hr hK hiK p]; exact Nat.le_add_right _ _

private lemma revInner_le_iff_leftColHeight {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (p : Fin (r + 1)) {c : ℕ} (hc : c < revCritLine a r i K) :
    (revInner a r i K).rowLen p.1 ≤ c ↔
      r + 1 ≤ p.1 + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c := by
  rw [revInner_rowLen ha hr hK hiK p]
  have hdiff : revCritLine a r i K - ((partOfCols a r K).rowLen p.rev.1 - (i - a)) ≤ c ↔
      revCritLine a r i K - c ≤ (partOfCols a r K).rowLen p.rev.1 - (i - a) := by
    lia
  rw [hdiff, ← lt_leftColHeight_iff (revCritLine a r i K) i a r (partOfCols a r K) c p.rev]
  have hp := p.2; simp only [Fin.val_rev]; lia

private def revCanonSSYT {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    TauCeti.SkewSemistandardYoungTableau (revInner a r i K) (revOuter r i K) where
  entry p c :=
    if (p, c) ∈ revOuter r i K ∧ (p, c) ∉ revInner a r i K then
      if c < revCritLine a r i K then
        p + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1)
      else p
    else 0
  le := innerDiagram_le_outerDiagram ha hr (strictMono_revRowIdx hK)
    (revRowIdx_le hr (Fin.last r)) (strictMono_revColIdx hK)
  row_weak' := fun {p c₁ c₂} hc hnot₁ hin₂ ↦ by
    have hin₁ := (revOuter r i K).up_left_mem le_rfl hc.le hin₂
    have hnot₂ : (p, c₂) ∉ revInner a r i K := fun h ↦
      hnot₁ ((revInner a r i K).up_left_mem le_rfl hc.le h)
    simp only [hin₁, hnot₁, hin₂, hnot₂, and_self, not_false_eq_true, ↓reduceIte]
    have hle_h := leftColHeight_le (revCritLine a r i K) i a r (partOfCols a r K) c₁
    have hmono := leftColHeight_mono (L := revCritLine a r i K) (i := i) (a := a) (r := r)
      (ν := partOfCols a r K) hc.le
    split_ifs <;> lia
  col_strict' := fun {p₁ p₂ c} hp hnot₁ hin₂ ↦ by
    have hp₂_lt : p₂ < r + 1 := (YoungDiagram.lt_colLen_zero_of_mem hin₂).trans_le
      (colLen_zero_outerDiagram_le i r (revRowIdx i r K) (revColIdx i r K))
    have hp₁_lt : p₁ < r + 1 := hp.trans hp₂_lt
    have hin₁ := (revOuter r i K).up_left_mem hp.le le_rfl hin₂
    have hnot₂ : (p₂, c) ∉ revInner a r i K := fun h ↦
      hnot₁ ((revInner a r i K).up_left_mem hp.le le_rfl h)
    simp only [hin₁, hnot₁, hin₂, hnot₂, and_self, not_false_eq_true, ↓reduceIte]
    split_ifs with hcL
    · have hge : r + 1 ≤ p₁ + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c :=
        (revInner_le_iff_leftColHeight ha hr hK hiK ⟨p₁, hp₁_lt⟩ hcL).mp
          (Nat.not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp hnot₁))
      lia
    · exact hp
  zeros_inner' := fun h ↦ by simp [h]
  zeros' := fun h ↦ by simp [h]

private lemma revCanonSSYT_apply_lt {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (p : Fin (r + 1)) {c : ℕ} (hcin : (revInner a r i K).rowLen p.1 ≤ c)
    (hcL : c < revCritLine a r i K) :
    revCanonSSYT ha hr hK hiK p.1 c =
      p.1 + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1) := by
  have hin : (p.1, c) ∈ revOuter r i K :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (hcL.trans_le (revCritLine_le_outer ha hr hK hiK p))
  have hnot : (p.1, c) ∉ revInner a r i K :=
    YoungDiagram.mem_iff_lt_rowLen.not.mpr (not_lt.mpr hcin)
  change (if (p.1, c) ∈ revOuter r i K ∧ (p.1, c) ∉ revInner a r i K then
    if c < revCritLine a r i K then
      p.1 + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1)
    else p.1 else 0) = _
  simp only [hin, hnot, hcL, and_self, not_false_eq_true, ↓reduceIte]

private lemma revCanonSSYT_apply_ge {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (p : Fin (r + 1)) {c : ℕ} (hcL : revCritLine a r i K ≤ c)
    (hcout : c < (revOuter r i K).rowLen p.1) :
    revCanonSSYT ha hr hK hiK p.1 c = p.1 := by
  have hin : (p.1, c) ∈ revOuter r i K := YoungDiagram.mem_iff_lt_rowLen.mpr hcout
  have hnot : (p.1, c) ∉ revInner a r i K :=
    YoungDiagram.mem_iff_lt_rowLen.not.mpr
      (not_lt.mpr ((revInner_le_critLine ha hr hK hiK p).trans hcL))
  change (if (p.1, c) ∈ revOuter r i K ∧ (p.1, c) ∉ revInner a r i K then
    if c < revCritLine a r i K then
      p.1 + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1)
    else p.1 else 0) = _
  simp only [hin, hnot, not_lt.mpr hcL, and_self, not_false_eq_true, ↓reduceIte]

private def revLeftCount (a r i : ℕ) (K : Fin (r + 1) → ℕ) (u k : ℕ) : ℕ :=
  #{c ∈ Finset.Ico ((revInner a r i K).rowLen u) (revCritLine a r i K) |
      u + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1) = k}

private lemma revCanonSSYT_rowCount_split {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (p : Fin (r + 1)) (k : ℕ) :
    (revCanonSSYT ha hr hK hiK).rowCount p.1 k =
      revLeftCount a r i K p.1 k +
      (if p.1 = k then min ((partOfCols a r K).rowLen p.1) (i - a) else 0) := by
  rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
    ← Finset.Ico_union_Ico_eq_Ico (revInner_le_critLine ha hr hK hiK p)
      (revCritLine_le_outer ha hr hK hiK p),
    Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  congr 1
  · refine congrArg Finset.card (Finset.filter_congr fun c hc ↦ ?_)
    rw [Finset.mem_Ico] at hc
    rw [revCanonSSYT_apply_lt ha hr hK hiK p hc.1 hc.2]
  · have hflt : {c ∈ Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen p.1) |
          (revCanonSSYT ha hr hK hiK) p.1 c = k} =
        if p.1 = k then Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen p.1) else ∅ := by
      split_ifs with hpk
      · exact Finset.filter_true_of_mem fun c hc ↦
          (revCanonSSYT_apply_ge ha hr hK hiK p (Finset.mem_Ico.mp hc).1
            (Finset.mem_Ico.mp hc).2).trans hpk
      · exact Finset.filter_eq_empty_iff.mpr fun c hc ↦
          (revCanonSSYT_apply_ge ha hr hK hiK p (Finset.mem_Ico.mp hc).1
            (Finset.mem_Ico.mp hc).2).symm ▸ hpk
    rw [hflt]
    split_ifs
    · rw [Nat.card_Ico, revOuter_rowLen ha hr hK hiK p, Nat.add_sub_cancel_left]
    · simp

private lemma revCanonSSYT_sum_rowCount {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    {m : ℕ} (hm : m ≤ r + 1) (l : ℕ) :
    ∑ u ∈ Finset.range m, (revCanonSSYT ha hr hK hiK).rowCount u l =
      ∑ u ∈ Finset.range m, revLeftCount a r i K u l +
        if l < m then min ((partOfCols a r K).rowLen l) (i - a) else 0 := by
  have hcongr : ∑ u ∈ Finset.range m, (revCanonSSYT ha hr hK hiK).rowCount u l =
      ∑ u ∈ Finset.range m,
        (revLeftCount a r i K u l +
          if u = l then min ((partOfCols a r K).rowLen u) (i - a) else 0) :=
    Finset.sum_congr rfl fun u hu ↦
      revCanonSSYT_rowCount_split ha hr hK hiK ⟨u, by rw [Finset.mem_range] at hu; lia⟩ l
  rw [hcongr, Finset.sum_add_distrib]
  congr 1
  by_cases hlm : l < m
  · simp only [hlm, ↓reduceIte]
    rw [Finset.sum_eq_single l]
    · simp
    · intro u _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro h; exact absurd (Finset.mem_range.mpr hlm) h
  · simp only [hlm, ↓reduceIte]
    exact Finset.sum_eq_zero fun u hu ↦
      ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hu; lia

private lemma revLeftCount_sum_shift {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    {p : ℕ} (hp : p ≤ r) (k : ℕ) :
    ∑ u ∈ Finset.range (p + 1), revLeftCount a r i K u (k + 1) =
      ∑ u ∈ Finset.range p, revLeftCount a r i K u k := by
  have hzero : revLeftCount a r i K 0 (k + 1) = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c hc ↦ ?_)
    rw [Finset.mem_Ico] at hc
    have hle_h := leftColHeight_le (revCritLine a r i K) i a r (partOfCols a r K) c
    lia
  rw [Finset.sum_range_succ', hzero, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_Ico]
  by_cases hcL : c < revCritLine a r i K
  · rw [revInner_le_iff_leftColHeight ha hr hK hiK ⟨u + 1, by lia⟩ hcL,
      revInner_le_iff_leftColHeight ha hr hK hiK ⟨u, by lia⟩ hcL]
    dsimp only; lia
  · simp [hcL]

private lemma revCanonSSYT_content {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    ⇑(revCanonSSYT ha hr hK hiK).content = (partOfCols a r K).rowLen := by
  funext k
  rw [← (revCanonSSYT ha hr hK hiK).sum_range_rowCount_eq_content k
    (colLen_zero_outerDiagram_le i r (revRowIdx i r K) (revColIdx i r K))]
  by_cases hk : k < r + 1
  · rw [← Fin.sum_univ_eq_sum_range _ (r + 1)]
    simp_rw [revCanonSSYT_rowCount_split ha hr hK hiK]
    rw [Finset.sum_add_distrib]
    have hright :
        (∑ p : Fin (r + 1), if p.1 = k then min ((partOfCols a r K).rowLen p.1) (i - a) else 0) =
          min ((partOfCols a r K).rowLen k) (i - a) := by
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (r + 1))]
      · simp
      · intro p _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hleft : (∑ p : Fin (r + 1), revLeftCount a r i K p.1 k) =
        (partOfCols a r K).rowLen k - (i - a) := by
      have hsum_eq :
          (∑ p : Fin (r + 1), revLeftCount a r i K p.1 k) =
            #{c ∈ Finset.range (revCritLine a r i K) |
                k < leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c} := by
        trans (∑ p : Fin (r + 1), ∑ c ∈ Finset.range (revCritLine a r i K),
            if (revInner a r i K).rowLen p.1 ≤ c ∧
              p.1 + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1) = k
            then 1 else 0)
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [revLeftCount, Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun c ↦ ?_) fun _ _ ↦ rfl
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; tauto
        · rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_range] at hc
          by_cases hkc : k < leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c
          · have hle_h := leftColHeight_le (revCritLine a r i K) i a r (partOfCols a r K) c
            let p₀ : Fin (r + 1) :=
              ⟨r + 1 + k - leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c, by lia⟩
            simp only [hkc, ↓reduceIte]
            rw [Finset.sum_eq_single p₀]
            · have hcond : (revInner a r i K).rowLen p₀.1 ≤ c :=
                (revInner_le_iff_leftColHeight ha hr hK hiK p₀ hc).mpr (by simp only [p₀]; lia)
              have heq : p₀.1 + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c -
                  (r + 1) = k := by simp only [p₀]; lia
              simp [hcond, heq]
            · intro p _ hne
              refine ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ?_) hne
              have hge := (revInner_le_iff_leftColHeight ha hr hK hiK p hc).mp h.1
              simp only [p₀]; lia
            · intro h; exact absurd (Finset.mem_univ p₀) h
          · simp only [hkc, ↓reduceIte]
            refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hkc
            have hge := (revInner_le_iff_leftColHeight ha hr hK hiK p hc).mp h.1
            have hp := p.2; lia
      rw [hsum_eq]
      have hν0_ge := rev_partOfCols_rowLen_zero_ge ha hr hK hiK
      have hle_L : (partOfCols a r K).rowLen k - (i - a) ≤ revCritLine a r i K := by
        have := (partOfCols a r K).rowLen_anti 0 k (Nat.zero_le k)
        dsimp only [revCritLine]; lia
      have hflt : {c ∈ Finset.range (revCritLine a r i K) |
            k < leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c} =
          Finset.Ico (revCritLine a r i K - ((partOfCols a r K).rowLen k - (i - a)))
            (revCritLine a r i K) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hcL, hlt⟩
          have h1 := (lt_leftColHeight_iff (revCritLine a r i K) i a r (partOfCols a r K)
            c ⟨k, hk⟩).mp hlt
          dsimp only at h1; lia
        · rintro ⟨h1, hcL⟩
          refine ⟨hcL, (lt_leftColHeight_iff (revCritLine a r i K) i a r (partOfCols a r K)
            c ⟨k, hk⟩).mpr ?_⟩
          dsimp only; lia
      rw [hflt, Nat.card_Ico]; lia
    rw [hleft, hright]; lia
  · rw [rowLen_partOfCols_eq_zero a r K (Nat.not_lt.mp hk)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rw [revCanonSSYT_rowCount_split ha hr hK hiK ⟨p, hp⟩ k,
      ite_eq_right_iff.mpr (fun h ↦ by dsimp only at h; lia), add_zero]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ ?_)
    have hle_h := leftColHeight_le (revCritLine a r i K) i a r (partOfCols a r K) c
    dsimp only; lia

private lemma revCanonSSYT_isLatticeWord {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    (revCanonSSYT ha hr hK hiK).readingWord.IsLatticeWord := by
  rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
  intro k x
  by_cases hx : x ≤ r
  · rw [revCanonSSYT_sum_rowCount ha hr hK hiK (by lia) (k + 1),
      revCanonSSYT_sum_rowCount ha hr hK hiK (by lia) k,
      revLeftCount_sum_shift ha hr hK hiK hx k]
    have hiff : k + 1 < x + 1 ↔ k < x := Nat.add_lt_add_iff_right
    by_cases hkx : k < x
    · simp only [hiff.mpr hkx, hkx, ↓reduceIte]
      exact Nat.add_le_add_left
        (min_le_min_right _ ((partOfCols a r K).rowLen_anti k (k + 1) (Nat.le_succ k))) _
    · simp only [mt hiff.mp hkx, hkx, ↓reduceIte, le_rfl]
  · have hx' : r + 1 ≤ x := by lia
    rw [(revCanonSSYT ha hr hK hiK).sum_range_rowCount_eq_content (k + 1)
          ((colLen_zero_outerDiagram_le i r (revRowIdx i r K) (revColIdx i r K)).trans (by lia)),
        (revCanonSSYT ha hr hK hiK).sum_range_rowCount_eq_content k
          ((colLen_zero_outerDiagram_le i r (revRowIdx i r K) (revColIdx i r K)).trans hx'),
        revCanonSSYT_content ha hr hK hiK]
    exact (partOfCols a r K).rowLen_anti k (k + 1) (Nat.le_succ k)

private def revCanonLRT {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    TauCeti.LRTableau (revInner a r i K) (revOuter r i K) (partOfCols a r K) :=
  ⟨revCanonSSYT ha hr hK hiK,
    revCanonSSYT_content ha hr hK hiK,
    revCanonSSYT_isLatticeWord ha hr hK hiK⟩

private lemma rev_lrTableau_right_forced {a r i : ℕ} {K : Fin (r + 1) → ℕ} {ν' : YoungDiagram}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (T' : TauCeti.LRTableau (revInner a r i K) (revOuter r i K) ν')
    {p c : ℕ} (hp : p ≤ r) (hcL : revCritLine a r i K ≤ c) (hcout : c < (revOuter r i K).rowLen p) :
    T'.1 p c = p := by
  refine le_antisymm (T'.entry_le p c) ?_
  have hge : ∀ u ≤ p, u ≤ T'.1 u c := by
    intro u
    induction u with
    | zero => intro _; exact Nat.zero_le _
    | succ u ih =>
      intro hu
      have hprev := ih (by lia)
      have hnot_in : (u, c) ∉ revInner a r i K := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        have := revInner_le_critLine ha hr hK hiK ⟨u, by lia⟩; dsimp only at this; lia
      have hin_out : (u + 1, c) ∈ revOuter r i K :=
        YoungDiagram.mem_iff_lt_rowLen.mpr
          (hcout.trans_le ((revOuter r i K).rowLen_anti _ _ (by lia)))
      have hlt : T'.1 u c < T'.1 (u + 1) c := T'.1.col_strict (Nat.lt_succ_self u) hnot_in hin_out
      lia
  exact hge p le_rfl

private lemma rev_lrTableau_alpha_lt_of_gt {a r i t : ℕ} {K : Fin (r + 1) → ℕ} {ν' : YoungDiagram}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (ht_ge : i - a ≤ (partOfCols a r K).rowLen t)
    (ht_lt : ∀ q : Fin (r + 1), t < q.1 → (partOfCols a r K).rowLen q.1 < i - a)
    (T' : TauCeti.LRTableau (revInner a r i K) (revOuter r i K) ν')
    {p₀ c₀ : ℕ} (hp₀ : p₀ ≤ r) (hc₀L : c₀ < revCritLine a r i K)
    (hc₀_in : (revInner a r i K).rowLen p₀ ≤ c₀) (hm₀_gt : t < T'.1 p₀ c₀) :
    alphaStatPart i a r (fun p ↦ ν'.rowLen p.1) <
      alphaStatPart i a r (fun p ↦ (partOfCols a r K).rowLen p.1) := by
  set m₀ := T'.1 p₀ c₀
  have hm₀_le : m₀ ≤ r := (T'.entry_le p₀ c₀).trans hp₀
  have hcount_right : ∀ q : Fin (r + 1),
      min ((partOfCols a r K).rowLen q.1) (i - a) ≤ ν'.rowLen q.1 := by
    intro q
    rw [← T'.2.1, TauCeti.SkewSemistandardYoungTableau.content_apply]
    have hcard_ico : (Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen q.1)).card =
        min ((partOfCols a r K).rowLen q.1) (i - a) := by
      rw [Nat.card_Ico, revOuter_rowLen ha hr hK hiK q, Nat.add_sub_cancel_left]
    rw [← hcard_ico]
    refine Finset.card_le_card_of_injOn (fun c ↦ (q.1, c)) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Prod.snd h)
    rw [Finset.mem_coe, Finset.mem_Ico] at hc
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    dsimp only
    exact ⟨⟨hc.2, not_lt.mpr ((revInner_le_critLine ha hr hK hiK q).trans hc.1)⟩,
      rev_lrTableau_right_forced ha hr hK hiK T' (by lia) hc.1 hc.2⟩
  have hcount_m₀ : (partOfCols a r K).rowLen m₀ + 1 ≤ ν'.rowLen m₀ := by
    have hm₀_lt : (partOfCols a r K).rowLen m₀ < i - a := ht_lt ⟨m₀, by lia⟩ hm₀_gt
    rw [← T'.2.1, TauCeti.SkewSemistandardYoungTableau.content_apply]
    let Rset : Finset (ℕ × ℕ) :=
      (Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen m₀)).image (fun c ↦ (m₀, c))
    have hR_sub : insert (p₀, c₀) Rset ⊆
        ((revOuter r i K).cells \ (revInner a r i K).cells).filter fun x ↦ T'.1 x.1 x.2 = m₀ := by
      intro x hx; rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
        have hL_out := revCritLine_le_outer ha hr hK hiK ⟨p₀, by lia⟩; dsimp only at hL_out
        exact ⟨⟨hc₀L.trans_le hL_out, not_lt.mpr hc₀_in⟩, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Ico] at hc
        rw [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
        have hin_L := revInner_le_critLine ha hr hK hiK ⟨m₀, by lia⟩; dsimp only at hin_L
        exact ⟨⟨hc.2, not_lt.mpr (hin_L.trans hc.1)⟩,
          rev_lrTableau_right_forced ha hr hK hiK T' hm₀_le hc.1 hc.2⟩
    have hnot_mem : (p₀, c₀) ∉ Rset := by
      intro hmem; obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Ico] at hc; have hceq : c = c₀ := congrArg Prod.snd heq; lia
    have hcard_R : Rset.card = (partOfCols a r K).rowLen m₀ := by
      have hout_m₀ := revOuter_rowLen ha hr hK hiK ⟨m₀, by lia⟩; dsimp only at hout_m₀
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Nat.card_Ico,
        hout_m₀, Nat.add_sub_cancel_left, min_eq_left hm₀_lt.le]
    have hle_card := Finset.card_le_card hR_sub
    rw [Finset.card_insert_of_notMem hnot_mem, hcard_R] at hle_card; exact hle_card
  rw [alphaStatPart_def, alphaStatPart_def]
  refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨⟨m₀, by lia⟩, Finset.mem_univ _, ?_⟩
  · have hq := hcount_right q
    by_cases hqt : q.1 ≤ t
    · rw [min_eq_right (ht_ge.trans ((partOfCols a r K).rowLen_anti _ _ hqt))] at hq; lia
    · rw [min_eq_left (ht_lt q (Nat.lt_of_not_le hqt)).le] at hq; lia
  · have hlt := ht_lt ⟨m₀, by lia⟩ hm₀_gt; dsimp only at hlt ⊢; lia

private lemma rev_lrTableau_eq_canon_of_le {a r i t : ℕ} {K : Fin (r + 1) → ℕ} {ν' : YoungDiagram}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r))
    (ht_lt_r : t < r + 1) (ht_ge : i - a ≤ (partOfCols a r K).rowLen t)
    (ht_lt : ∀ q : Fin (r + 1), t < q.1 → (partOfCols a r K).rowLen q.1 < i - a)
    (T' : TauCeti.LRTableau (revInner a r i K) (revOuter r i K) ν')
    (hle_t : ∀ p ≤ r, ∀ c < revCritLine a r i K, (revInner a r i K).rowLen p ≤ c → T'.1 p c ≤ t) :
    T'.1 = (revCanonLRT ha hr hK hiK).1 := by
  let T₀ := revCanonLRT ha hr hK hiK
  have hT₀_tight : ∀ p ≤ r, ∀ k < t,
      ∑ u ∈ Finset.range (p + 1), T₀.1.rowCount u (k + 1) =
        ∑ u ∈ Finset.range p, T₀.1.rowCount u k := by
    intro p hp k hk
    change ∑ u ∈ Finset.range (p + 1), (revCanonSSYT ha hr hK hiK).rowCount u (k + 1) =
      ∑ u ∈ Finset.range p, (revCanonSSYT ha hr hK hiK).rowCount u k
    rw [revCanonSSYT_sum_rowCount ha hr hK hiK (by lia) (k + 1),
      revCanonSSYT_sum_rowCount ha hr hK hiK (by lia) k,
      revLeftCount_sum_shift ha hr hK hiK hp k]
    have hiff : k + 1 < p + 1 ↔ k < p := Nat.add_lt_add_iff_right
    by_cases hkp : k < p
    · simp only [hiff.mpr hkp, hkp, ↓reduceIte]
      rw [min_eq_right (ht_ge.trans ((partOfCols a r K).rowLen_anti _ _ (by lia))),
        min_eq_right (ht_ge.trans ((partOfCols a r K).rowLen_anti _ _ (by lia)))]
    · simp only [mt hiff.mp hkp, hkp, ↓reduceIte]
  have hT₀_left_le : ∀ p ≤ r, ∀ c < revCritLine a r i K, T₀.1 p c ≤ t := by
    intro p hp c hc
    have hh_le : leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c ≤ t + 1 := by
      have hsub : (Finset.univ.filter fun q : Fin (r + 1) ↦
            revCritLine a r i K - c ≤ (partOfCols a r K).rowLen q.1 - (i - a)) ⊆
          Finset.univ.filter fun q : Fin (r + 1) ↦ q.1 < t + 1 := by
        intro q hq; rw [Finset.mem_filter] at hq ⊢
        refine ⟨Finset.mem_univ q, ?_⟩
        by_contra hgt; have := ht_lt q (by lia); lia
      exact (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt ht_lt_r)
    change (if (p, c) ∈ revOuter r i K ∧ (p, c) ∉ revInner a r i K then
      if c < revCritLine a r i K then
        p + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1)
      else p else 0) ≤ t
    split_ifs <;> lia
  have hrow_eq : ∀ p, ∀ c, T'.1 p c = T₀.1 p c := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      by_cases hp : p < r + 1
      · let pf : Fin (r + 1) := ⟨p, hp⟩
        have hinner_L := revInner_le_critLine ha hr hK hiK pf
        have hL_outer := revCritLine_le_outer ha hr hK hiK pf
        dsimp only [pf] at hinner_L hL_outer
        have hright_eq : ∀ c, revCritLine a r i K ≤ c → T'.1 p c = T₀.1 p c := by
          intro c hcL
          by_cases hcout : c < (revOuter r i K).rowLen p
          · rw [rev_lrTableau_right_forced ha hr hK hiK T' (by lia) hcL hcout]
            exact (revCanonSSYT_apply_ge ha hr hK hiK pf hcL hcout).symm
          · rw [T'.1.zeros (YoungDiagram.mem_iff_lt_rowLen.not.mpr hcout),
              T₀.1.zeros (YoungDiagram.mem_iff_lt_rowLen.not.mpr hcout)]
        have hpt_le : ∀ c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K),
            T₀.1 p c ≤ T'.1 p c := by
          intro c hc; rw [Finset.mem_Ico] at hc
          have hin : (p, c) ∈ revOuter r i K :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (hc.2.trans_le hL_outer)
          have hge := (revInner_le_iff_leftColHeight ha hr hK hiK pf hc.2).mp hc.1
          dsimp only [pf] at hge
          have hT₀_val : T₀.1 p c =
              p + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c - (r + 1) :=
            revCanonSSYT_apply_lt ha hr hK hiK pf hc.1 hc.2
          rw [hT₀_val]
          by_cases htop :
              p + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c = r + 1
          · lia
          · have hp_pos : 1 ≤ p := by
              have := leftColHeight_le (revCritLine a r i K) i a r (partOfCols a r K) c; lia
            have hprev_in : (revInner a r i K).rowLen (p - 1) ≤ c :=
              (revInner_le_iff_leftColHeight ha hr hK hiK ⟨p - 1, by lia⟩ hc.2).mpr
                (by dsimp only; lia)
            have hprev_eq := ih (p - 1) (by lia) c
            have hprev_T₀ : T₀.1 (p - 1) c =
                (p - 1) + leftColHeight (revCritLine a r i K) i a r (partOfCols a r K) c -
                  (r + 1) :=
              revCanonSSYT_apply_lt ha hr hK hiK ⟨p - 1, by lia⟩ hprev_in hc.2
            have hsc := T'.1.col_strict (i₁ := p - 1) (i₂ := p) (by lia)
              (YoungDiagram.mem_iff_lt_rowLen.not.mpr (not_lt.mpr hprev_in)) hin
            rw [hprev_eq, hprev_T₀] at hsc; lia
        have hrc_prev : ∀ u < p, ∀ m, T'.1.rowCount u m = T₀.1.rowCount u m := fun u hu m ↦ by
          rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
            TauCeti.SkewSemistandardYoungTableau.rowCount_def]
          exact congrArg Finset.card (Finset.filter_congr fun c _ ↦ by rw [ih u hu c])
        have hrc_le : ∀ k < t, T'.1.rowCount p (k + 1) ≤ T₀.1.rowCount p (k + 1) := by
          intro k hk
          have hlat := (TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff
            T'.1).mp T'.2.2 k p
          have htight := hT₀_tight p (by lia) k hk
          rw [Finset.sum_range_succ] at hlat htight
          have hsum1 : ∑ u ∈ Finset.range p, T'.1.rowCount u (k + 1) =
              ∑ u ∈ Finset.range p, T₀.1.rowCount u (k + 1) :=
            Finset.sum_congr rfl fun u hu ↦ hrc_prev u (Finset.mem_range.mp hu) (k + 1)
          have hsum2 : ∑ u ∈ Finset.range p, T'.1.rowCount u k =
              ∑ u ∈ Finset.range p, T₀.1.rowCount u k :=
            Finset.sum_congr rfl fun u hu ↦ hrc_prev u (Finset.mem_range.mp hu) k
          lia
        have hleft_rc_le : ∀ m ∈ Finset.Icc 1 t,
            #{c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K) | T'.1 p c = m} ≤
              #{c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K) |
                  T₀.1 p c = m} := by
          intro m hm; rw [Finset.mem_Icc] at hm
          have hsplit : ∀ U : TauCeti.SkewSemistandardYoungTableau (revInner a r i K)
              (revOuter r i K), U.rowCount p m =
                #{c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K) | U p c = m} +
                #{c ∈ Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen p) | U p c = m} :=
            fun U ↦ by
              rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def,
                ← Finset.Ico_union_Ico_eq_Ico hinner_L hL_outer, Finset.filter_union,
                Finset.card_union_of_disjoint
                  (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
          have hR_eq : #{c ∈ Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen p) |
                T'.1 p c = m} =
              #{c ∈ Finset.Ico (revCritLine a r i K) ((revOuter r i K).rowLen p) |
                T₀.1 p c = m} :=
            congrArg Finset.card (Finset.filter_congr fun c hc ↦ by
              rw [hright_eq c (Finset.mem_Ico.mp hc).1])
          have hrc := hrc_le (m - 1) (by lia)
          rw [Nat.sub_add_cancel hm.1, hsplit T'.1, hsplit T₀.1, hR_eq] at hrc; lia
        have hsum_le : ∑ c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K),
              T'.1 p c ≤
            ∑ c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K), T₀.1 p c := by
          rw [sum_Ico_eq_sum_mul_card (T'.1 p) (fun c hc ↦ hle_t p (by lia) c
                (Finset.mem_Ico.mp hc).2 (Finset.mem_Ico.mp hc).1),
            sum_Ico_eq_sum_mul_card (T₀.1 p) (fun c hc ↦ hT₀_left_le p (by lia) c
                (Finset.mem_Ico.mp hc).2)]
          exact Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_left m (hleft_rc_le m hm)
        have hleft_eq : ∀ c ∈ Finset.Ico ((revInner a r i K).rowLen p) (revCritLine a r i K),
            T'.1 p c = T₀.1 p c := fun c hc ↦
          ((Finset.sum_eq_sum_iff_of_le hpt_le).mp
            (le_antisymm (Finset.sum_le_sum hpt_le) hsum_le) c hc).symm
        intro c
        by_cases hcL : c < revCritLine a r i K
        · by_cases hcin : (revInner a r i K).rowLen p ≤ c
          · exact hleft_eq c (Finset.mem_Ico.mpr ⟨hcin, hcL⟩)
          · have hin : (p, c) ∈ revInner a r i K :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hcin)
            rw [T'.1.zeros_of_mem_inner hin, T₀.1.zeros_of_mem_inner hin]
        · exact hright_eq c (Nat.not_lt.mp hcL)
      · intro c
        have hnot : (p, c) ∉ revOuter r i K := fun h ↦ hp
          ((YoungDiagram.lt_colLen_zero_of_mem h).trans_le
            (colLen_zero_outerDiagram_le i r (revRowIdx i r K) (revColIdx i r K)))
        rw [T'.1.zeros hnot, T₀.1.zeros hnot]
  exact TauCeti.SkewSemistandardYoungTableau.ext hrow_eq

private lemma rev_lrTableau_dichotomy {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    let I := revRowIdx i r K
    let J := revColIdx i r K
    let inner := innerDiagram a r J
    let outer := outerDiagram i r I J
    let ν := partOfCols a r K
    ∃ T₀ : TauCeti.LRTableau inner outer ν,
      ∀ (ν' : YoungDiagram) (T' : TauCeti.LRTableau inner outer ν'),
        T'.1 = T₀.1 ∨ alphaStatPart i a r (fun p ↦ ν'.rowLen p.1) <
          alphaStatPart i a r (fun p ↦ ν.rowLen p.1) := by
  dsimp only
  let S : Finset (Fin (r + 1)) :=
    Finset.univ.filter fun q : Fin (r + 1) ↦ i - a ≤ (partOfCols a r K).rowLen q.1
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rev_partOfCols_rowLen_zero_ge ha hr hK hiK⟩⟩
  let tFin : Fin (r + 1) := S.max' hS_ne
  have ht_ge : i - a ≤ (partOfCols a r K).rowLen tFin.1 :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have ht_lt : ∀ q : Fin (r + 1), tFin.1 < q.1 → (partOfCols a r K).rowLen q.1 < i - a := by
    intro q hq; by_contra hge
    have hle_t : q.1 ≤ tFin.1 := Finset.le_max' S q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Nat.not_lt.mp hge⟩)
    lia
  refine ⟨revCanonLRT ha hr hK hiK, fun ν' T' ↦ ?_⟩
  by_cases hex : ∃ p ≤ r, ∃ c < revCritLine a r i K,
      (revInner a r i K).rowLen p ≤ c ∧ tFin.1 < T'.1 p c
  · obtain ⟨p₀, hp₀, c₀, hc₀L, hc₀_in, hm₀_gt⟩ := hex
    exact Or.inr
      (rev_lrTableau_alpha_lt_of_gt ha hr hK hiK ht_ge ht_lt T' hp₀ hc₀L hc₀_in hm₀_gt)
  · push Not at hex
    exact Or.inl (rev_lrTableau_eq_canon_of_le ha hr hK hiK tFin.2 ht_ge ht_lt T' hex)

theorem natCard_lrTableau_rev_self {a r i : ℕ} {K : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hK : StrictMono K) (hiK : i ≤ K (Fin.last r)) :
    Nat.card (TauCeti.LRTableau (innerDiagram a r (revColIdx i r K))
      (outerDiagram i r (revRowIdx i r K) (revColIdx i r K)) (partOfCols a r K)) = 1 := by
  obtain ⟨T₀, hdic⟩ := rev_lrTableau_dichotomy ha hr hK hiK
  have huniq : ∀ T' : TauCeti.LRTableau (innerDiagram a r (revColIdx i r K))
      (outerDiagram i r (revRowIdx i r K) (revColIdx i r K)) (partOfCols a r K), T' = T₀ := by
    intro T'
    rcases hdic (partOfCols a r K) T' with heq | hlt
    · exact Subtype.ext heq
    · exact absurd hlt (lt_irrefl _)
  have : Unique (TauCeti.LRTableau (innerDiagram a r (revColIdx i r K))
      (outerDiagram i r (revRowIdx i r K) (revColIdx i r K)) (partOfCols a r K)) :=
    ⟨⟨T₀⟩, huniq⟩
  exact Nat.card_unique

theorem alphaStat_lt_of_lrTableau_ne {d a r i : ℕ} {K : Fin (r + 1) → ℕ} {ν' : YoungDiagram}
    (ha : a ≤ r) (hr : r ≤ i) (hi : i ≤ d / 2) (hK : StrictMono K)
    (hiK : i ≤ K (Fin.last r)) (hK_le : ∀ q, K q ≤ d - r)
    (hne : ν' ≠ partOfCols a r K)
    (hneT : Nonempty (TauCeti.LRTableau (innerDiagram a r (revColIdx i r K))
      (outerDiagram i r (revRowIdx i r K) (revColIdx i r K)) ν')) :
    alphaStat i r (colsOfPart a r ν') < alphaStat i r K := by
  obtain ⟨T'⟩ := hneT
  obtain ⟨T₀, hdic⟩ := rev_lrTableau_dichotomy ha hr hK hiK
  have hlt_part : alphaStatPart i a r (fun p ↦ ν'.rowLen p.1) <
      alphaStatPart i a r (fun p ↦ (partOfCols a r K).rowLen p.1) := by
    rcases hdic ν' T' with heq | hlt
    · exfalso; apply hne
      refine YoungDiagram.rowLen_injective ?_; rw [← T'.2.1, heq, T₀.2.1]
    · exact hlt
  obtain ⟨_, hlow', _, _⟩ := lrTableau_bounds ha hr hi (strictMono_revRowIdx hK)
    (revRowIdx_le hr (Fin.last r)) (strictMono_revColIdx hK)
    (revColIdx_le hr hi hK_le (Fin.last r)) T'
  have hbridge1 : alphaStatPart i a r (fun p ↦ ν'.rowLen p.1) = alphaStat i r (colsOfPart a r ν') :=
    alphaStatPart_eq_alphaStat fun q ↦ by
      simp only [colsOfPart_def]
      have hge : r - a ≤ ν'.rowLen q.rev.1 :=
        hlow'.trans (ν'.rowLen_anti _ _ (by simp [Fin.val_rev]))
      lia
  have hbridge2 : alphaStatPart i a r (fun p ↦ (partOfCols a r K).rowLen p.1) = alphaStat i r K :=
    alphaStatPart_eq_alphaStat fun q ↦ by
      rw [rowLen_partOfCols hK q.rev, Fin.rev_rev]
      have hge := strictMono_le_apply hK q; lia
  rwa [hbridge1, hbridge2] at hlt_part

private lemma sum_lr_alpha_isolation {d a r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ r) (hr : r ≤ i) (hi : i ≤ d / 2)
    (K : Fin (r + 1) → Fin (d - r + 1)) (hK : StrictMono K) (hiK : i ≤ (K (Fin.last r)).1)
    (inner outer : YoungDiagram)
    (hin_eq : inner = innerDiagram a r (revColIdx i r fun q ↦ (K q).1))
    (hout_eq : outer = outerDiagram i r (revRowIdx i r fun q ↦ (K q).1)
      (revColIdx i r fun q ↦ (K q).1)) :
    (∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) : ℝ) *
          maxMinor (toeplitzMatrix d r F) (colsOfPartFin d a r (YoungDiagram.ofPartition ν))) =
      maxMinor (toeplitzMatrix d r F) K +
        ∑ ν' ∈ Finset.univ.filter (fun ν' : (outer.card - inner.card).Partition ↦
            alphaStat i r (fun q ↦ (colsOfPartFin d a r (YoungDiagram.ofPartition ν') q).1) <
              alphaStat i r (fun q ↦ (K q).1)),
          (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν')) : ℝ) *
            maxMinor (toeplitzMatrix d r F)
              (colsOfPartFin d a r (YoungDiagram.ofPartition ν')) := by
  let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
  have hKf : StrictMono Kf := fun _ _ h ↦ hK h
  have hK_le : ∀ q, Kf q ≤ d - r := fun q ↦ Nat.lt_succ_iff.mp (K q).2
  obtain ⟨T₀, _⟩ := rev_lrTableau_dichotomy ha hr hKf hiK
  have hcard_eq : (partOfCols a r Kf).card = outer.card - inner.card := by
    have hc := T₀.card_eq; rw [hin_eq, hout_eq]; dsimp only [Kf] at hc ⊢; lia
  let ν₀ : (outer.card - inner.card).Partition := (partOfCols a r Kf).toPartition hcard_eq
  have hofν₀ : YoungDiagram.ofPartition ν₀ = partOfCols a r Kf :=
    YoungDiagram.ofPartition_toPartition hcard_eq
  have hK_eq : colsOfPartFin d a r (YoungDiagram.ofPartition ν₀) = K := by
    funext q; refine Fin.ext ?_
    rw [hofν₀, colsOfPartFin_val_of_le (by rw [colsOfPart_partOfCols hKf]; exact hK_le q)]
    exact congrFun (colsOfPart_partOfCols hKf) q
  have hcard_ν₀ : Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν₀)) = 1 := by
    rw [hofν₀, hin_eq, hout_eq]
    exact natCard_lrTableau_rev_self ha hr hKf hiK
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν₀), hcard_ν₀, Nat.cast_one, one_mul, hK_eq]
  congr 1
  have hsub : Finset.univ.filter (fun ν' : (outer.card - inner.card).Partition ↦
        alphaStat i r (fun q ↦ (colsOfPartFin d a r (YoungDiagram.ofPartition ν') q).1) <
          alphaStat i r Kf) ⊆ Finset.univ.erase ν₀ := by
    intro ν' hν'; rw [Finset.mem_filter] at hν'
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ ν'⟩
    subst heq; have hlt := hν'.2; rw [hK_eq] at hlt; exact lt_irrefl _ hlt
  refine (Finset.sum_subset hsub fun ν' hν' hnot ↦ ?_).symm
  rw [Finset.mem_erase] at hν'
  by_cases hcz : Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν')) = 0
  · simp [hcz]
  · exfalso; apply hnot
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ ν', ?_⟩
    obtain ⟨T'⟩ := (natCard_lrTableau_ne_zero_iff inner outer (YoungDiagram.ofPartition ν')).mp hcz
    have hne : YoungDiagram.ofPartition ν' ≠ partOfCols a r Kf := by
      rw [← hofν₀]; exact fun h ↦ hν'.1 (YoungDiagram.ofPartition_injective h)
    have hT'_cast : TauCeti.LRTableau (innerDiagram a r (revColIdx i r Kf))
        (outerDiagram i r (revRowIdx i r Kf) (revColIdx i r Kf)) (YoungDiagram.ofPartition ν') := by
      rwa [← hin_eq, ← hout_eq]
    obtain ⟨_, _, _, hup⟩ := lrTableau_bounds ha hr hi (strictMono_revRowIdx hKf)
      (revRowIdx_le hr (Fin.last r)) (strictMono_revColIdx hKf)
      (revColIdx_le hr hi hK_le (Fin.last r)) hT'_cast
    have hfun : (fun q ↦ (colsOfPartFin d a r (YoungDiagram.ofPartition ν') q).1) =
        colsOfPart a r (YoungDiagram.ofPartition ν') :=
      funext fun q ↦ colsOfPartFin_val_of_le (colsOfPart_le ha (by lia) hup q)
    rw [hfun]
    exact alphaStat_lt_of_lrTableau_ne ha hr hi hKf hiK hK_le hne ⟨hT'_cast⟩

theorem minor_toeplitzMatrix_alpha_expansion {d a r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ r) (hr : r ≤ i) (hi : i ≤ d / 2)
    (hvan : ∀ k < a, normCoeffNat d F k = 0)
    (K : Fin (r + 1) → Fin (d - r + 1)) (hK : StrictMono K) (hiK : i ≤ (K (Fin.last r)).1) :
    let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
    let I := revRowIdxFin i r Kf
    let J := revColIdxFin d i r Kf
    let inner := innerDiagram a r (fun q ↦ (J q).1)
    let outer := outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1)
    StrictMono I ∧ StrictMono J ∧
      minor (toeplitzMatrix d i F) I J =
        maxMinor (toeplitzMatrix d r F) K +
          ∑ ν' ∈ Finset.univ.filter (fun ν' : (outer.card - inner.card).Partition ↦
              alphaStat i r (fun q ↦ (colsOfPartFin d a r (YoungDiagram.ofPartition ν') q).1) <
                alphaStat i r Kf),
            (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν')) : ℝ) *
              maxMinor (toeplitzMatrix d r F)
              (colsOfPartFin d a r (YoungDiagram.ofPartition ν')) := by
  dsimp only
  let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
  have hKf : StrictMono Kf := fun _ _ h ↦ hK h
  have hK_le : ∀ q, Kf q ≤ d - r := fun q ↦ Nat.lt_succ_iff.mp (K q).2
  let I := revRowIdxFin i r Kf
  let J := revColIdxFin d i r Kf
  have hI_val : (fun p ↦ (I p).1) = revRowIdx i r Kf := funext fun p ↦ revRowIdxFin_val hr p
  have hJ_val : (fun q ↦ (J q).1) = revColIdx i r Kf :=
    funext fun q ↦ revColIdxFin_val hr hi hK_le q
  have hI_mono : StrictMono I := strictMono_revRowIdxFin hr hKf
  have hJ_mono : StrictMono J := strictMono_revColIdxFin hr hi hKf hK_le
  refine ⟨hI_mono, hJ_mono, ?_⟩
  rw [minor_toeplitzMatrix_eq_sum_lr F ha hr hi hvan I hI_mono J hJ_mono]
  exact sum_lr_alpha_isolation F ha hr hi K hK hiK
    (innerDiagram a r (fun q ↦ (J q).1))
    (outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1))
    (by rw [hJ_val]) (by rw [hI_val, hJ_val])

theorem minor_toeplitzMatrix_alpha_expansion_zero {d r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : r ≤ i) (hi : i ≤ d / 2)
    (K : Fin (r + 1) → Fin (d - r + 1)) (hK : StrictMono K) (hiK : i ≤ (K (Fin.last r)).1) :
    let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
    let I := revRowIdxFin i r Kf
    let J := revColIdxFin d i r Kf
    let inner := innerDiagram 0 r (fun q ↦ (J q).1)
    let outer := outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1)
    StrictMono I ∧ StrictMono J ∧
      minor (toeplitzMatrix d i F) I J =
        maxMinor (toeplitzMatrix d r F) K +
          ∑ ν' ∈ Finset.univ.filter (fun ν' : (outer.card - inner.card).Partition ↦
              alphaStat i r (fun q ↦ (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν') q).1) <
                alphaStat i r Kf),
            (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν')) : ℝ) *
              maxMinor (toeplitzMatrix d r F) (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν')) :=
  minor_toeplitzMatrix_alpha_expansion F (Nat.zero_le r) hr hi
    (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) K hK hiK

private lemma sum_lr_alpha_tail_eq_zero {d r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : r ≤ i) (hi : i ≤ d / 2)
    (K : Fin (r + 1) → Fin (d - r + 1)) (hK : StrictMono K)
    (hmin : ∀ K' : Fin (r + 1) → Fin (d - r + 1), StrictMono K' →
      alphaStat i r (fun q ↦ (K' q).1) < alphaStat i r (fun q ↦ (K q).1) →
      maxMinor (toeplitzMatrix d r F) K' = 0)
    (inner outer : YoungDiagram)
    (hin_eq : inner = innerDiagram 0 r (revColIdx i r fun q ↦ (K q).1))
    (hout_eq : outer = outerDiagram i r (revRowIdx i r fun q ↦ (K q).1)
      (revColIdx i r fun q ↦ (K q).1)) :
    (∑ ν' ∈ Finset.univ.filter (fun ν' : (outer.card - inner.card).Partition ↦
          alphaStat i r (fun q ↦ (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν') q).1) <
            alphaStat i r (fun q ↦ (K q).1)),
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν')) : ℝ) *
          maxMinor (toeplitzMatrix d r F) (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν'))) =
      0 := by
  let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
  have hKf : StrictMono Kf := fun _ _ h ↦ hK h
  have hK_le : ∀ q, Kf q ≤ d - r := fun q ↦ Nat.lt_succ_iff.mp (K q).2
  refine Finset.sum_eq_zero fun ν' hν' ↦ ?_
  rw [Finset.mem_filter] at hν'
  by_cases hcz : Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν')) = 0
  · simp [hcz]
  · obtain ⟨T'⟩ := (natCard_lrTableau_ne_zero_iff inner outer (YoungDiagram.ofPartition ν')).mp hcz
    have hT' : TauCeti.LRTableau (innerDiagram 0 r (revColIdx i r Kf))
        (outerDiagram i r (revRowIdx i r Kf) (revColIdx i r Kf))
        (YoungDiagram.ofPartition ν') := by rwa [← hin_eq, ← hout_eq]
    obtain ⟨_, hlow', _, hup'⟩ := lrTableau_bounds (Nat.zero_le r) hr hi
      (strictMono_revRowIdx hKf) (revRowIdx_le hr (Fin.last r))
      (strictMono_revColIdx hKf) (revColIdx_le hr hi hK_le (Fin.last r)) hT'
    have hK'_mono : StrictMono (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν')) := by
      intro q₁ q₂ hlt
      change (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν') q₁).1 <
        (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν') q₂).1
      rw [colsOfPartFin_val_of_le (colsOfPart_le (Nat.zero_le r) (by lia) hup' q₁),
        colsOfPartFin_val_of_le (colsOfPart_le (Nat.zero_le r) (by lia) hup' q₂)]
      exact strictMono_colsOfPart hlow' hlt
    rw [hmin _ hK'_mono hν'.2, mul_zero]

theorem minor_eq_maxMinor_of_minimal_alpha {d r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : r ≤ i) (hi : i ≤ d / 2)
    (K : Fin (r + 1) → Fin (d - r + 1)) (hK : StrictMono K) (hiK : i ≤ (K (Fin.last r)).1)
    (hmin : ∀ K' : Fin (r + 1) → Fin (d - r + 1), StrictMono K' →
      alphaStat i r (fun q ↦ (K' q).1) < alphaStat i r (fun q ↦ (K q).1) →
      maxMinor (toeplitzMatrix d r F) K' = 0) :
    ∃ (I : Fin (r + 1) → Fin (i + 1)) (J : Fin (r + 1) → Fin (d - i + 1)),
      StrictMono I ∧ StrictMono J ∧
        minor (toeplitzMatrix d i F) I J = maxMinor (toeplitzMatrix d r F) K := by
  let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
  have hK_le : ∀ q, Kf q ≤ d - r := fun q ↦ Nat.lt_succ_iff.mp (K q).2
  obtain ⟨hI, hJ, hexp⟩ := minor_toeplitzMatrix_alpha_expansion_zero F hr hi K hK hiK
  refine ⟨revRowIdxFin i r Kf, revColIdxFin d i r Kf, hI, hJ, ?_⟩
  rw [hexp]
  have hI_val : (fun p ↦ (revRowIdxFin i r Kf p).1) = revRowIdx i r Kf :=
    funext fun p ↦ revRowIdxFin_val hr p
  have hJ_val : (fun q ↦ (revColIdxFin d i r Kf q).1) = revColIdx i r Kf :=
    funext fun q ↦ revColIdxFin_val hr hi hK_le q
  have hsum_zero := sum_lr_alpha_tail_eq_zero F hr hi K hK hmin
    (innerDiagram 0 r (fun q ↦ (revColIdxFin d i r Kf q).1))
    (outerDiagram i r (fun p ↦ (revRowIdxFin i r Kf p).1)
      (fun q ↦ (revColIdxFin d i r Kf q).1))
    (by rw [hJ_val]) (by rw [hI_val, hJ_val])
  rw [hsum_zero, add_zero]

end RealRooted.BinaryLorentzian
