module

import RealRooted.AffineFamily
public import RealRooted.AffineFamily.Basic
import RealRooted.ProductFamily
public import RealRooted.InterlacingSequenceBasic

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

lemma zipWith_mul_sum_ne_zero_of_get_ne_zero
    {row fs : List ℝ[X]}
    (hlen : row.length = fs.length)
    (hrow_nonneg : ∀ p ∈ row, HasNonnegCoeffs p)
    (hfs_nonneg : ∀ p ∈ fs, HasNonnegCoeffs p)
    (i : Fin row.length)
    (hrowi_ne : row.get i ≠ 0)
    (hfsi_ne : fs.get ⟨i.1, by lia⟩ ≠ 0) :
    ((row.zipWith (· * ·) fs).sum) ≠ 0 :=
  zipWith_mul_sum_ne_zero_of_mem_ne_zero
    hrow_nonneg hfs_nonneg (mem_zipWith_mul_get hlen i) (mul_ne_zero hrowi_ne hfsi_ne)

/-- Auxiliary column family in Brändén's forward matrix proof:
for fixed `s, t`, the `j`th entry is `((C s * X + C t) * row₁[j]) + row₂[j]`. -/
def rowPairAffineSeq (row₁ row₂ : List ℝ[X]) (s t : ℝ) : List ℝ[X] :=
  row₁.zipWith (fun p q => ((C s * X + C t) * p) + q) row₂

lemma length_rowPairAffineSeq {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n) (hrow₂_len : row₂.length = n) :
    (rowPairAffineSeq row₁ row₂ s t).length = n := by
  simp [rowPairAffineSeq, List.length_zipWith, hrow₁_len, hrow₂_len]

lemma get_rowPairAffineSeq {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n) (hrow₂_len : row₂.length = n)
    (i : Fin n) :
    (rowPairAffineSeq row₁ row₂ s t).get
        ⟨i, by
          simp [length_rowPairAffineSeq (n := n) (s := s) (t := t) hrow₁_len
            hrow₂_len]⟩
      =
        ((C s * X + C t) * row₁.get ⟨i, by lia⟩) +
          row₂.get ⟨i, by lia⟩ := by
  simp [rowPairAffineSeq, List.get_eq_getElem]

private lemma pairwise_reverse_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    {s t : ℝ}
    (R : ℝ[X] → ℝ[X] → Prop)
    (hR : ∀ (j₁ j₂ : Fin n), j₁ < j₂ →
      R (((C s * X + C t) * row₁.get ⟨j₂, by lia⟩) + row₂.get ⟨j₂, by lia⟩)
        (((C s * X + C t) * row₁.get ⟨j₁, by lia⟩) + row₂.get ⟨j₁, by lia⟩)) :
    ((rowPairAffineSeq row₁ row₂ s t).reverse).Pairwise R := by
  refine List.Pairwise.reverse ?_
  refine List.pairwise_iff_get.2 ?_
  intro i j hij
  let i' : Fin n :=
    ⟨i, by
      simpa [length_rowPairAffineSeq (n := n) (s := s) (t := t) hrow₁_len
        hrow₂_len] using i.2⟩
  let j' : Fin n :=
    ⟨j, by
      simpa [length_rowPairAffineSeq (n := n) (s := s) (t := t) hrow₁_len
        hrow₂_len] using j.2⟩
  have : i' < j' := by grind
  rw [get_rowPairAffineSeq (n := n) (s := s) (t := t) hrow₁_len hrow₂_len i',
    get_rowPairAffineSeq (n := n) (s := s) (t := t) hrow₁_len hrow₂_len j']
  simp_all

lemma isInterlacingSeq0_reverse_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ < j₂ →
      Has2x2InterlacingProperty0
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsInterlacingSeq0 (rowPairAffineSeq row₁ row₂ s t).reverse := by
  rw [isInterlacingSeq0_iff_pairwise]
  refine pairwise_reverse_rowPairAffineSeq (n := n) (s := s) (t := t)
    hrow₁_len hrow₂_len Interl (fun j₁ j₂ hj => h2x2 j₁ j₂ hj s t hs ht)

lemma isInterlacingSeq_reverse_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ < j₂ →
      Has2x2InterlacingProperty
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsInterlacingSeq (rowPairAffineSeq row₁ row₂ s t).reverse := by
  rw [isInterlacingSeq_iff_pairwise]
  refine pairwise_reverse_rowPairAffineSeq (n := n) (s := s) (t := t)
    hrow₁_len hrow₂_len StrictInterl (fun j₁ j₂ hj => h2x2 j₁ j₂ hj s t hs ht)

lemma isRealRooted_mem_rowPairAffineSeq_of_ne
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (h2x2_diag : ∀ (j : Fin n),
      Has2x2InterlacingProperty0
        (row₁.get ⟨j, by lia⟩)
        (row₁.get ⟨j, by lia⟩)
        (row₂.get ⟨j, by lia⟩)
        (row₂.get ⟨j, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p : ℝ[X]) (hp : p ∈ (rowPairAffineSeq row₁ row₂ s t).reverse)
    (hp_ne : p ≠ 0) : (p ≠ 0 ∧ p.Splits) := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (List.mem_reverse.mp hp)
  let j' : Fin n := ⟨j, by
    simpa only [length_rowPairAffineSeq hrow₁_len hrow₂_len] using j.2⟩
  rw [get_rowPairAffineSeq hrow₁_len hrow₂_len j'] at hp_ne ⊢
  exact ((h2x2_diag j' s t hs ht).toStrictInterl_of_ne hp_ne hp_ne).1

lemma isRealRooted_mem_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (h2x2_diag : ∀ (j : Fin n),
      Has2x2InterlacingProperty
        (row₁.get ⟨j, by lia⟩)
        (row₁.get ⟨j, by lia⟩)
        (row₂.get ⟨j, by lia⟩)
        (row₂.get ⟨j, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p : ℝ[X]) (hp : p ∈ (rowPairAffineSeq row₁ row₂ s t).reverse) :
    p ≠ 0 ∧ p.Splits := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (List.mem_reverse.mp hp)
  let j' : Fin n := ⟨j, by
    simpa only [length_rowPairAffineSeq hrow₁_len hrow₂_len] using j.2⟩
  rw [get_rowPairAffineSeq hrow₁_len hrow₂_len j']
  exact (h2x2_diag j' s t hs ht).1

lemma hasNonnegCoeffs_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ p ∈ rowPairAffineSeq row₁ row₂ s t, HasNonnegCoeffs p := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  simp only [rowPairAffineSeq, List.get_eq_getElem, List.getElem_zipWith] at i ⊢
  exact ((hasNonnegCoeffs_affine_linear hs ht).mul
    (hrow₁_nonneg _ (List.getElem_mem _))).add (hrow₂_nonneg _ (List.getElem_mem _))

/-- For fixed positive `s, t`, the auxiliary affine row family coming from two
matrix rows is an interlacing sequence whose members have nonnegative
coefficients after reversing to the handbook orientation. This is the exact
auxiliary-family package used in the forward matrix proof; it is intentionally
weaker than membership in `𝓕ₙ⁺`, since these affine row entries need not be
individually real-rooted. -/
lemma isInterlacingSeqAndNonneg_reverse_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ < j₂ →
      Has2x2InterlacingProperty
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsInterlacingSeq ((rowPairAffineSeq row₁ row₂ s t).reverse) ∧
      ∀ p ∈ (rowPairAffineSeq row₁ row₂ s t).reverse, HasNonnegCoeffs p := by
  refine
    ⟨isInterlacingSeq_reverse_rowPairAffineSeq
      (n := n) (row₁ := row₁) (row₂ := row₂)
      hrow₁_len hrow₂_len h2x2 hs ht,
    fun p hp ↦ hasNonnegCoeffs_rowPairAffineSeq
      (row₁ := row₁) (row₂ := row₂)
      hrow₁_nonneg hrow₂_nonneg hs.le ht.le p (by grind)⟩

lemma isInterlacingSeq0Nonneg_reverse_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ < j₂ →
      Has2x2InterlacingProperty0
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsInterlacingSeq0Nonneg ((rowPairAffineSeq row₁ row₂ s t).reverse) := by
  refine
    ⟨isInterlacingSeq0_reverse_rowPairAffineSeq
      (n := n) (row₁ := row₁) (row₂ := row₂)
      hrow₁_len hrow₂_len h2x2 hs ht,
    fun p hp ↦ hasNonnegCoeffs_rowPairAffineSeq
      (row₁ := row₁) (row₂ := row₂)
      hrow₁_nonneg hrow₂_nonneg hs.le ht.le p (by grind)⟩

lemma isInterlacingSeqNonneg_reverse_rowPairAffineSeq
    {row₁ row₂ : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ ≤ j₂ →
      Has2x2InterlacingProperty
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsInterlacingSeqNonneg ((rowPairAffineSeq row₁ row₂ s t).reverse) := by
  have haux :=
    isInterlacingSeqAndNonneg_reverse_rowPairAffineSeq
      (n := n) (row₁ := row₁) (row₂ := row₂)
      hrow₁_len hrow₂_len hrow₁_nonneg hrow₂_nonneg
        (fun j₁ j₂ hj => h2x2 j₁ j₂ (le_of_lt hj)) hs ht
  refine
    ⟨fun p hp =>
      ⟨
        isRealRooted_mem_rowPairAffineSeq
          (n := n) hrow₁_len hrow₂_len
          (fun j => h2x2 j j le_rfl) hs ht p hp,
        haux.2 p hp⟩,
      haux.1⟩

/-- Mechanical expansion of the affine row combination used in the forward
matrix theorem. -/
lemma rowPairAffine_combo_eq_zipWith_sum
    {row₁ row₂ fs : List ℝ[X]} {s t : ℝ}
    (hrows : row₁.length = row₂.length) :
    ((C s * X + C t) * ((row₁.zipWith (· * ·) fs).sum)) + ((row₂.zipWith (· * ·) fs).sum)
      = ((rowPairAffineSeq row₁ row₂ s t).zipWith (· * ·) fs).sum := by
  induction row₁ generalizing row₂ fs with
  | nil => cases row₂ <;> simp_all [rowPairAffineSeq]
  | cons a row₁ ih =>
      cases row₂ with
      | nil => simp at hrows
      | cons b row₂ =>
          cases fs with
          | nil => simp
          | cons f fs =>
              simp only [rowPairAffineSeq, List.zipWith_cons_cons, List.sum_cons]
              have h := ih (row₂ := row₂) (fs := fs) (by simpa using hrows)
              dsimp only [rowPairAffineSeq] at h
              linear_combination h

lemma zipWith_mul_sum_reverse_reverse
    {row fs : List ℝ[X]} (hlen : row.length = fs.length) :
    ((row.reverse.zipWith (· * ·) fs.reverse).sum) = ((row.zipWith (· * ·) fs).sum) := by
  rw [← List.reverse_zipWith (f := (· * ·)) hlen]
  simp

/-- Zero-aware fixed-row form with zero-aware input.  Besides weak
interlacing and nonnegative coefficients, the input sequence is assumed to have
real-rooted nonzero entries. -/
theorem interl_zipWith_sum_pair_of_2x2_weak
    {row₁ row₂ fs : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeq0Nonneg fs)
    (hfs_real : ∀ f ∈ fs, f ≠ 0 → (f ≠ 0 ∧ f.Splits)) :
    Interl ((row₁.zipWith (· * ·) fs).sum) ((row₂.zipWith (· * ·) fs).sum) := by
  let F := (row₁.zipWith (· * ·) fs).sum
  let G := (row₂.zipWith (· * ·) fs).sum
  have hF : HasNonnegCoeffs F := hasNonnegCoeffs_zipWith_mul_sum hrow₁_nonneg hfs.2
  have hG : HasNonnegCoeffs G := hasNonnegCoeffs_zipWith_mul_sum hrow₂_nonneg hfs.2
  by_cases hF0 : F = 0
  · exact Or.inl hF0
  by_cases hG0 : G = 0
  · exact Or.inr (Or.inl hG0)
  refine (strictInterl_of_affine_family_nonneg hF0 hG0 hF hG
    fun {s t} hs ht => ?_).toInterl
  let row := rowPairAffineSeq row₁ row₂ s t
  have hlen : row.length = fs.length :=
    (length_rowPairAffineSeq hrow₁_len hrow₂_len).trans hfs_len.symm
  have heq : (C s * X + C t) * F + G = (row.zipWith (· * ·) fs).sum :=
    rowPairAffine_combo_eq_zipWith_sum (hrow₁_len.trans hrow₂_len.symm)
  have hne : (row.reverse.zipWith (· * ·) fs.reverse).sum ≠ 0 := by
    rw [zipWith_mul_sum_reverse_reverse hlen, ← heq]
    exact add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
      (hasNonnegCoeffs_affine_mul hs.le ht.le hF) hG hG0
  have hrr := zipWith_mul_sum_reverse_isRealRooted
    (isInterlacingSeq0Nonneg_reverse_rowPairAffineSeq hrow₁_len hrow₂_len
      hrow₁_nonneg hrow₂_nonneg (fun j₁ j₂ hj => h2x2 j₁ j₂ hj.le) hs ht)
    (fun p hp hp0 => isRealRooted_mem_rowPairAffineSeq_of_ne hrow₁_len hrow₂_len
      (fun j => h2x2 j j le_rfl) hs ht p hp hp0) hfs hfs_real hne
  rwa [zipWith_mul_sum_reverse_reverse hlen, ← heq] at hrr

/-- Zero-aware fixed-row form of the forward matrix theorem. This weak variant
uses `Has2x2InterlacingProperty0` and returns `Interl`, so either output row sum
may vanish. When both sums are nonzero, the proof filters zero auxiliary
affine-row entries and reuses the strict product-family theorem. -/
theorem interl_zipWith_sum_pair_of_2x2
    {row₁ row₂ fs : List ℝ[X]}
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeqNonneg fs) :
    Interl ((row₁.zipWith (· * ·) fs).sum) ((row₂.zipWith (· * ·) fs).sum) :=
  interl_zipWith_sum_pair_of_2x2_weak hrow₁_len hrow₂_len hrow₁_nonneg hrow₂_nonneg h2x2
    hfs_len hfs.toIsInterlacingSeq0Nonneg fun f hf _ => (hfs.1 f hf).1

/-- The strict fixed-row theorem follows from zero-aware preservation once the
nonzero head entries rule out vanishing row sums. -/
theorem strictInterl_zipWith_sum_pair_of_2x2
    {row₁ row₂ fs : List ℝ[X]}
    (hn : 0 < n)
    (hrow₁_len : row₁.length = n)
    (hrow₂_len : row₂.length = n)
    (hrow₁_head_ne : row₁.get ⟨0, by lia⟩ ≠ 0)
    (hrow₂_head_ne : row₂.get ⟨0, by lia⟩ ≠ 0)
    (hrow₁_nonneg : ∀ p ∈ row₁, HasNonnegCoeffs p)
    (hrow₂_nonneg : ∀ p ∈ row₂, HasNonnegCoeffs p)
    (h2x2 : ∀ (j₁ j₂ : Fin n), j₁ ≤ j₂ →
      Has2x2InterlacingProperty
        (row₁.get ⟨j₁, by lia⟩)
        (row₁.get ⟨j₂, by lia⟩)
        (row₂.get ⟨j₁, by lia⟩)
        (row₂.get ⟨j₂, by lia⟩))
    (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeqNonneg fs) :
    StrictInterl ((row₁.zipWith (· * ·) fs).sum) ((row₂.zipWith (· * ·) fs).sum) := by
  have hfs_nonneg : ∀ f ∈ fs, HasNonnegCoeffs f := fun f hf => (hfs.1 f hf).2
  have hfs0_ne : fs.get ⟨0, by lia⟩ ≠ 0 := (hfs.1 _ (List.get_mem _ _)).1.1
  refine (interl_zipWith_sum_pair_of_2x2 hrow₁_len hrow₂_len hrow₁_nonneg hrow₂_nonneg
    (fun j₁ j₂ hj s t hs ht => (h2x2 j₁ j₂ hj s t hs ht).toInterl)
    hfs_len hfs).toStrictInterl_of_ne ?_ ?_
  · exact zipWith_mul_sum_ne_zero_of_get_ne_zero (hrow₁_len.trans hfs_len.symm)
      hrow₁_nonneg hfs_nonneg ⟨0, by lia⟩ hrow₁_head_ne hfs0_ne
  · exact zipWith_mul_sum_ne_zero_of_get_ne_zero (hrow₂_len.trans hfs_len.symm)
      hrow₂_nonneg hfs_nonneg ⟨0, by lia⟩ hrow₂_head_ne hfs0_ne

/-- Two-row, two-column form of the forward matrix theorem.

If each column is interlacing from the first row to the second row, the input
pair `u, v` is interlacing, and the cross affine `2 x 2` test holds, then the
two row sums strictly interlace.  The cross test is the convention
`Has2x2InterlacingProperty p₁ q₁ p₂ q₂`, namely the affine combination of
`q₁, q₂` is in an interlacing relation with the affine combination of `p₁, p₂`. -/
theorem strictInterl_add_mul_pair_of_2x2 {p₁ q₁ p₂ q₂ u v : ℝ[X]}
    (hp : StrictInterl p₁ p₂) (hq : StrictInterl q₁ q₂)
    (hoff : Has2x2InterlacingProperty p₁ q₁ p₂ q₂)
    (huv : StrictInterl u v)
    (hp₁nn : HasNonnegCoeffs p₁) (hq₁nn : HasNonnegCoeffs q₁)
    (hp₂nn : HasNonnegCoeffs p₂) (hq₂nn : HasNonnegCoeffs q₂)
    (hunn : HasNonnegCoeffs u) (hvnn : HasNonnegCoeffs v) :
    StrictInterl (p₁ * u + q₁ * v) (p₂ * u + q₂ * v) := by
  have hrows :
      StrictInterl (([p₁, q₁].zipWith (· * ·) [u, v]).sum)
        (([p₂, q₂].zipWith (· * ·) [u, v]).sum) := by
    refine strictInterl_zipWith_sum_pair_of_2x2 (n := 2) (hn := by norm_num)
      (row₁ := [p₁, q₁]) (row₂ := [p₂, q₂]) (fs := [u, v])
      (hrow₁_len := by simp) (hrow₂_len := by simp)
      (hrow₁_head_ne := by simpa using hp.1.1)
      (hrow₂_head_ne := by simpa using hp.2.1.1)
      (hrow₁_nonneg := by
        simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] using And.intro hp₁nn hq₁nn)
      (hrow₂_nonneg := by
        simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] using And.intro hp₂nn hq₂nn)
      (h2x2 := by
        intro j₁ j₂ hj
        fin_cases j₁ <;> fin_cases j₂
        · simpa using
            has2x2InterlacingProperty_sameColumn_of_strictInterl_nonneg hp hp₁nn hp₂nn
        · simpa using hoff
        · norm_num at hj
        · simpa using
            has2x2InterlacingProperty_sameColumn_of_strictInterl_nonneg hq hq₁nn hq₂nn)
      (hfs_len := by simp)
      (hfs := by
        refine ⟨?_, ?_⟩
        · simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true] using And.intro ⟨huv.1, hunn⟩ ⟨huv.2.1, hvnn⟩
        · rw [isInterlacingSeq_iff_pairwise]
          simp [huv])
  simpa [mul_comm, mul_left_comm] using hrows


end RealRooted
