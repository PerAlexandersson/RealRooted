module

import RealRooted.AffineFamily
public import RealRooted.MatrixInterlacing.Action
public import RealRooted.InterlacingSequenceBasic

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Sparse handbook test family for the converse direction: `1` at `i`,
`α X + β` at `j`, and `0` elsewhere. -/
def sparseLinearPairSeq (n : ℕ) (i j : Fin n) (a b : ℝ) : List ℝ[X] :=
  List.ofFn (fun k : Fin n =>
    if k = i then (1 : ℝ[X]) else if k = j then C a * X + C b else 0)

@[simp] lemma length_sparseLinearPairSeq (n : ℕ) (i j : Fin n) (a b : ℝ) :
    (sparseLinearPairSeq n i j a b).length = n := by
  simp [sparseLinearPairSeq]

lemma get_sparseLinearPairSeq {n : ℕ} (i j : Fin n) (a b : ℝ) (k : Fin n) :
    (sparseLinearPairSeq n i j a b).get
        ⟨k, by simp [length_sparseLinearPairSeq]⟩ =
      (if k = i then (1 : ℝ[X]) else if k = j then C a * X + C b else 0) := by
  simp [sparseLinearPairSeq]

lemma isInterlacingSeq0Nonneg_sparseLinearPairSeq
    {n : ℕ} {i j : Fin n} (hij : i < j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsInterlacingSeq0Nonneg (sparseLinearPairSeq n i j a b) := by
  constructor
  · rw [isInterlacingSeq0_iff_pairwise, sparseLinearPairSeq, List.pairwise_ofFn]
    intro p q hpq
    have hlinear := interl_one_affine_linear (b := b) ha
    split_ifs <;> simp_all only [interl_zero_left, interl_zero_right] <;> grind
  · simp only [sparseLinearPairSeq, List.forall_mem_ofFn_iff]
    intro k
    split_ifs
    · exact hasNonnegCoeffs_one
    · exact hasNonnegCoeffs_affine_linear ha.le hb.le
    · exact hasNonnegCoeffs_zero

/-- The sparse test sequence also lies in the zero-aware real-rooted family. -/
lemma isInterlacingSeq0NonnegRealRooted_sparseLinearPairSeq
    {n : ℕ} {i j : Fin n} (hij : i < j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsInterlacingSeq0NonnegRealRooted (sparseLinearPairSeq n i j a b) := by
  refine ⟨isInterlacingSeq0Nonneg_sparseLinearPairSeq hij ha hb, fun f hf hf0 => ⟨hf0, ?_⟩⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
  split_ifs
  · exact Splits.one
  · exact (isRealRooted_affine_factor (t := b) ha).2
  · exact Splits.zero

/-- Single-support weak test family for the converse: `1` at `i` and `0`
elsewhere. -/
def oneSupportSeq (n : ℕ) (i : Fin n) : List ℝ[X] :=
  List.ofFn (fun k : Fin n => if k = i then (1 : ℝ[X]) else 0)

@[simp] lemma length_oneSupportSeq (n : ℕ) (i : Fin n) :
    (oneSupportSeq n i).length = n := by
  simp [oneSupportSeq]

lemma get_oneSupportSeq {n : ℕ} (i k : Fin n) :
    (oneSupportSeq n i).get
        ⟨k, by simp [length_oneSupportSeq]⟩ =
      (if k = i then (1 : ℝ[X]) else 0) := by
  simp [oneSupportSeq]

/-- The single-support test sequence lies in the zero-aware real-rooted
family. -/
lemma isInterlacingSeq0NonnegRealRooted_oneSupportSeq {n : ℕ} (i : Fin n) :
    IsInterlacingSeq0NonnegRealRooted (oneSupportSeq n i) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isInterlacingSeq0_iff_pairwise, oneSupportSeq, List.pairwise_ofFn]
    intro p q hpq
    split_ifs <;> simp_all only [interl_zero_left, interl_zero_right]; grind
  · simp only [oneSupportSeq, List.forall_mem_ofFn_iff]
    intro k
    split_ifs
    · exact hasNonnegCoeffs_one
    · exact hasNonnegCoeffs_zero
  · intro p hp hp0
    refine ⟨hp0, ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    split_ifs
    · exact Splits.one
    · exact Splits.zero

lemma isInterlacingSeq0Nonneg_oneSupportSeq {n : ℕ} (i : Fin n) :
    IsInterlacingSeq0Nonneg (oneSupportSeq n i) := by
  exact (isInterlacingSeq0NonnegRealRooted_oneSupportSeq i).1

lemma zipWith_mul_replicate_zero_sum_eq_zero (row : List ℝ[X]) :
    ((row.zipWith (· * ·) (List.replicate row.length (0 : ℝ[X]))).sum) = 0 := by
  induction row <;> simp [List.replicate, *]

lemma zipWith_mul_oneSupportSeq_sum_eq_get
    (row : List ℝ[X]) (i : Fin row.length) :
    ((row.zipWith (· * ·) (oneSupportSeq row.length i)).sum) = row.get i := by
  induction row with
  | nil =>
      grind
  | cons a row ih =>
      cases i using Fin.cases with
      | zero =>
          simp [oneSupportSeq, List.ofFn_succ, zipWith_mul_replicate_zero_sum_eq_zero]
      | succ i =>
          have hne : ¬ ((0 : Fin (row.length + 1)) = i.succ) :=
            fun h => Fin.succ_ne_zero i h.symm
          simpa [oneSupportSeq, List.ofFn_succ, hne] using ih i

lemma zipWith_mul_oneSupportSeq_sum_eq_get_of_length
    (row : List ℝ[X]) (hrow_len : row.length = n) (i : Fin n) :
    ((row.zipWith (· * ·) (oneSupportSeq n i)).sum) = row.get ⟨i, by lia⟩ := by
  subst n
  simpa using zipWith_mul_oneSupportSeq_sum_eq_get row i

lemma zipWith_mul_sum_zipWith_add_right
    (row fs gs : List ℝ[X]) :
    fs.length = row.length →
    gs.length = row.length →
    ((row.zipWith (· * ·) (fs.zipWith (· + ·) gs)).sum)
      = ((row.zipWith (· * ·) fs).sum) + ((row.zipWith (· * ·) gs).sum) :=
  fun hfs_len hgs_len => by
  induction row generalizing fs gs with
  | nil =>
      simp
  | cons a row ih =>
      cases fs with
      | nil =>
          simp at hfs_len
      | cons f fs =>
          cases gs with
          | nil =>
              simp at hgs_len
          | cons g gs =>
              simp only [List.length_cons, Nat.succ.injEq] at hfs_len hgs_len
              simp [mul_add, ih _ _ hfs_len hgs_len, add_assoc, add_left_comm]

lemma zipWith_mul_sum_map_mul_right
    (c : ℝ[X]) (row fs : List ℝ[X]) :
    ((row.zipWith (· * ·) (fs.map (fun q => c * q))).sum)
      = c * ((row.zipWith (· * ·) fs).sum) := by
  induction row generalizing fs with
  | nil => simp
  | cons a row ih =>
    cases fs with
    | nil => simp
    | cons f fs => simp [ih, mul_add, mul_left_comm]

lemma sparseLinearPairSeq_eq_zipWith_oneSupport
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℝ) :
    sparseLinearPairSeq n i j a b
      = (oneSupportSeq n i).zipWith (· + ·)
          ((oneSupportSeq n j).map (fun q => (C a * X + C b) * q)) := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [sparseLinearPairSeq, oneSupportSeq, List.getElem_ofFn,
    List.getElem_zipWith, List.getElem_map]
  split_ifs <;> simp_all

lemma zipWith_mul_sparseLinearPairSeq_sum_eq
    (row : List ℝ[X]) (i j : Fin row.length) (hij : i ≠ j) (a b : ℝ) :
    ((row.zipWith (· * ·) (sparseLinearPairSeq row.length i j a b)).sum)
      = row.get i + (C a * X + C b) * row.get j := by
  rw [sparseLinearPairSeq_eq_zipWith_oneSupport i j hij a b,
    zipWith_mul_sum_zipWith_add_right]
  · rw [zipWith_mul_sum_map_mul_right]
    simp [zipWith_mul_oneSupportSeq_sum_eq_get, add_comm]
  · simp
  · simp

lemma zipWith_mul_sparseLinearPairSeq_sum_eq_of_length
    (row : List ℝ[X]) (hrow_len : row.length = n)
    (i j : Fin n) (hij : i ≠ j) (a b : ℝ) :
    ((row.zipWith (· * ·) (sparseLinearPairSeq n i j a b)).sum)
      = row.get ⟨i, by lia⟩
          + (C a * X + C b) * row.get ⟨j, by lia⟩ := by
  subst n
  simpa using zipWith_mul_sparseLinearPairSeq_sum_eq row i j hij a b

/-- Row `i` of the matrix action is the row sum `∑ₖ G[i][k] fs[k]`. -/
lemma get_matPolyAction (G : List (List ℝ[X])) (fs : List ℝ[X]) (i : Fin G.length) :
    (matPolyAction G fs).get ⟨i, by simp⟩ = ((G.get i).zipWith (· * ·) fs).sum := by
  simp [matPolyAction]

end RealRooted
