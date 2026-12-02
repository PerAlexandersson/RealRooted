module

public import RealRooted.MatrixInterlacing.Action
import RealRooted.MatrixInterlacing.AffinePair
public import RealRooted.AffineFamily.Basic
import RealRooted.ProductFamily
public import RealRooted.InterlacingSequenceBasic

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ## Main characterization theorem -/

/-- **Forward direction**: If `n > 0`, `G` has non-negative coefficients, and
    Brändén's affine condition holds for all row/column choices (including the
    boundary cases with repeated indices), then `G` maps `𝓕ₙ⁺ → 𝓕ₘ⁺`. -/
theorem matrix_preserves_interlacing_seq
    (hn : 0 < n)
    (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeqNonneg fs) :
    IsInterlacingSeqNonneg (matPolyAction G fs) := by
  have hhead (i : Fin G.length) : (G.get i).get ⟨0, by simp_all⟩ ≠ 0 :=
    ne_zero_of_self_2x2 _ (hG_affine i i ⟨0, hn⟩ ⟨0, hn⟩ le_rfl le_rfl)
  have hpair (i j : Fin G.length) (hij : i ≤ j) :
      StrictInterl ((G.get i).zipWith (· * ·) fs).sum
        ((G.get j).zipWith (· * ·) fs).sum :=
    strictInterl_zipWith_sum_pair_of_2x2 hn
      (hG_rect _ (G.get_mem i)) (hG_rect _ (G.get_mem j)) (hhead i) (hhead j)
      (hG_nonneg _ (G.get_mem i)) (hG_nonneg _ (G.get_mem j))
      (fun j₁ j₂ hj => hG_affine i j j₁ j₂ hij hj) hfs_len hfs
  constructor
  · intro p hp
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
    exact ⟨(hpair i i le_rfl).1, hasNonnegCoeffs_zipWith_mul_sum
      (hG_nonneg _ (G.get_mem i)) (fun f hf => (hfs.1 f hf).2)⟩
  · rw [isInterlacingSeq_iff_pairwise, List.pairwise_iff_get]
    intro i j hij
    let iG : Fin G.length := ⟨i, by simpa only [length_matPolyAction] using i.2⟩
    let jG : Fin G.length := ⟨j, by simpa only [length_matPolyAction] using j.2⟩
    have h := hpair iG jG hij.le
    dsimp only [matPolyAction] at i j ⊢
    simpa only [List.get_eq_getElem, List.getElem_map] using h
/-- Weak zero-aware forward direction with zero-aware input.  The extra
conclusion records that each nonzero output entry is real-rooted, so this
statement can be iterated. -/
theorem matrix_preserves_interlacing_seq0_of_2x2_weak
    (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeq0Nonneg fs)
    (hfs_real : ∀ f ∈ fs, f ≠ 0 → (f ≠ 0 ∧ f.Splits)) :
    IsInterlacingSeq0Nonneg (matPolyAction G fs) ∧
      ∀ f ∈ matPolyAction G fs, f ≠ 0 → (f ≠ 0 ∧ f.Splits) := by
  have hpair (i j : Fin G.length) (hij : i ≤ j) :
      Interl ((G.get i).zipWith (· * ·) fs).sum
        ((G.get j).zipWith (· * ·) fs).sum :=
    interl_zipWith_sum_pair_of_2x2_weak
      (hG_rect _ (G.get_mem i)) (hG_rect _ (G.get_mem j))
      (hG_nonneg _ (G.get_mem i)) (hG_nonneg _ (G.get_mem j))
      (fun j₁ j₂ hj => hG_affine i j j₁ j₂ hij hj) hfs_len hfs hfs_real
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isInterlacingSeq0_iff_pairwise, List.pairwise_iff_get]
    intro i j hij
    let iG : Fin G.length := ⟨i, by simpa only [length_matPolyAction] using i.2⟩
    let jG : Fin G.length := ⟨j, by simpa only [length_matPolyAction] using j.2⟩
    have h := hpair iG jG hij.le
    dsimp only [matPolyAction] at i j ⊢
    simpa only [List.get_eq_getElem, List.getElem_map] using h
  · intro p hp
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
    exact hasNonnegCoeffs_zipWith_mul_sum (hG_nonneg row hrow) hfs.2
  · intro p hp hp0
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
    exact ((hpair i i le_rfl).toStrictInterl_of_ne hp0 hp0).1

/-- **Weak zero-aware forward direction**: if `G` has non-negative coefficients
and satisfies the weak affine 2×2 condition `Has2x2InterlacingProperty0`, then
it maps strict nonnegative interlacing input sequences to weak zero-aware
nonnegative interlacing output sequences. The weak codomain is what makes zero
output rows harmless. -/
theorem IsInterlacingSeq0Nonneg.matPolyAction_of_2x2
    (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeqNonneg fs) :
    IsInterlacingSeq0Nonneg (matPolyAction G fs) := by
  exact (matrix_preserves_interlacing_seq0_of_2x2_weak G hG_rect hG_nonneg hG_affine
    fs hfs_len hfs.toIsInterlacingSeq0Nonneg (fun f hf _ => hfs.realRooted f hf)).1

/-- Weak zero-aware forward direction with strict input, retaining the fact that
each nonzero output entry is real-rooted.  This is the form used when a matrix
step should be followed by another weak matrix step or by a scalar projection. -/
theorem matrix_preserves_interlacing_seq0_of_2x2_realRooted
    (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeqNonneg fs) :
    IsInterlacingSeq0Nonneg (matPolyAction G fs) ∧
      ∀ f ∈ matPolyAction G fs, f ≠ 0 → (f ≠ 0 ∧ f.Splits) :=
  matrix_preserves_interlacing_seq0_of_2x2_weak
    G hG_rect hG_nonneg hG_affine fs hfs_len
    hfs.toIsInterlacingSeq0Nonneg (fun f hf _hne => hfs.realRooted f hf)

/-- Strict-output form of the weak matrix theorem with zero-aware input,
obtained by discarding zero output entries. -/
theorem matrix_preserves_interlacing_seq0_filter_ne_zero_of_2x2_weak
    (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeq0Nonneg fs)
    (hfs_real : ∀ f ∈ fs, f ≠ 0 → (f ≠ 0 ∧ f.Splits)) :
    IsInterlacingSeqNonneg ((matPolyAction G fs).filter (· ≠ 0)) := by
  have h := matrix_preserves_interlacing_seq0_of_2x2_weak
    G hG_rect hG_nonneg hG_affine fs hfs_len hfs hfs_real
  exact h.1.filter_ne_zero_of_realRooted h.2

/-- Strict-output form of the weak matrix theorem, obtained by discarding zero
output entries. -/
theorem matrix_preserves_interlacing_seq0_filter_ne_zero_of_2x2
    (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty0
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n)
    (hfs : IsInterlacingSeqNonneg fs) :
    IsInterlacingSeqNonneg ((matPolyAction G fs).filter (· ≠ 0)) := by
  have h := matrix_preserves_interlacing_seq0_of_2x2_realRooted
    G hG_rect hG_nonneg hG_affine fs hfs_len hfs
  exact h.1.filter_ne_zero_of_realRooted h.2

end RealRooted

open Polynomial

namespace RealRooted

/-- The matrix criterion, strict forward direction: the affine 2-by-2
conditions imply preservation of nonnegative interlacing sequences. -/
theorem IsInterlacingSeqNonneg.matPolyAction_of_2x2 {n : ℕ} (hn : n ≠ 0) (G : List (List ℝ[X]))
    (hG_rect : ∀ row ∈ G, row.length = n)
    (hG_nonneg : ∀ row ∈ G, ∀ p ∈ row, HasNonnegCoeffs p)
    (hG_affine : ∀ (i₁ i₂ : Fin G.length) (j₁ j₂ : Fin n),
      i₁ ≤ i₂ → j₁ ≤ j₂ →
      Has2x2InterlacingProperty
        ((G.get i₁).get ⟨j₁, by simp_all⟩)
        ((G.get i₁).get ⟨j₂, by simp_all⟩)
        ((G.get i₂).get ⟨j₁, by simp_all⟩)
        ((G.get i₂).get ⟨j₂, by simp_all⟩))
    (fs : List ℝ[X]) (hfs_len : fs.length = n) (hfs : IsInterlacingSeqNonneg fs) :
    IsInterlacingSeqNonneg (matPolyAction G fs) :=
  matrix_preserves_interlacing_seq (Nat.pos_of_ne_zero hn) G hG_rect hG_nonneg
    hG_affine fs hfs_len hfs

end RealRooted
