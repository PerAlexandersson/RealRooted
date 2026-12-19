module

import RealRooted.BernsteinCone
import RealRooted.ChudnovskySeymour.CommonInterleaver
import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.BernsteinBasisTransform
public import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Bernstein
public import RealRooted.Compatibility.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.PFPolynomial
public import RealRooted.InterlacingSequenceBasic

/-!
# Bernstein-image criteria for basis-transform preservers

A coefficient-basis transform sends a degree-bounded Bernstein expansion to
the corresponding weighted sum of its Bernstein-basis images. If those images
form a nonnegative interlacing sequence, Chudnovsky--Seymour compatibility
makes every such nonnegative weighted sum a PF polynomial.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The ordered images of the degree-`d` Bernstein basis under the
coefficient-basis transform determined by `B`. -/
def bernsteinBasisImageRow (B : ℕ → ℝ[X]) (d : ℕ) : List ℝ[X] :=
  List.ofFn fun k : Fin (d + 1) ↦
    Polynomial.basisTransform B (X ^ (k : ℕ) * (1 + X) ^ (d - (k : ℕ)))

private def bernsteinBasisImageWeights
    (B : ℕ → ℝ[X]) (d : ℕ) (q : ℝ[X]) : List (ℝ × ℝ[X]) :=
  List.ofFn fun k : Fin (d + 1) ↦
    (q.coeff k,
      Polynomial.basisTransform B
        (X ^ (k : ℕ) * (1 + X) ^ (d - (k : ℕ))))

private theorem weightedSum_bernsteinBasisImageWeights
    (B : ℕ → ℝ[X]) (d : ℕ) (q : ℝ[X]) :
    weightedSum (bernsteinBasisImageWeights B d q) =
      Polynomial.basisTransform B (Polynomial.bernsteinExpansion d q) := by
  rw [bernsteinBasisImageWeights, weightedSum_ofFn]
  calc
    ∑ k : Fin (d + 1),
          C (q.coeff k) * Polynomial.basisTransform B
            (X ^ (k : ℕ) * (1 + X) ^ (d - (k : ℕ))) =
        ∑ k ∈ Finset.range (d + 1),
          C (q.coeff k) * Polynomial.basisTransform B
            (X ^ k * (1 + X) ^ (d - k)) := by
      simpa using Fin.sum_univ_eq_sum_range
        (fun k ↦ C (q.coeff k) * Polynomial.basisTransform B
          (X ^ k * (1 + X) ^ (d - k))) (d + 1)
    _ = Polynomial.basisTransform B (Polynomial.bernsteinExpansion d q) :=
      (Polynomial.basisTransform_bernsteinExpansion B d q).symm

/-- A compatible Bernstein-image row with nonnegative members sends every
nonnegative Bernstein expansion to a Pólya-frequency polynomial. -/
theorem FamilyCompatible.basisTransform_bernsteinExpansion_isPF
    {B : ℕ → ℝ[X]} {d : ℕ} {q : ℝ[X]}
    (hrow : FamilyCompatible (bernsteinBasisImageRow B d))
    (hnonneg : ∀ p ∈ bernsteinBasisImageRow B d, HasNonnegCoeffs p)
    (hq : HasNonnegCoeffs q) :
    IsPFPolynomial
      (Polynomial.basisTransform B (Polynomial.bernsteinExpansion d q)) := by
  let ws := bernsteinBasisImageWeights B d q
  have hmem : ∀ ap ∈ ws, ap.2 ∈ bernsteinBasisImageRow B d := by
    intro ap hap
    dsimp [ws, bernsteinBasisImageWeights] at hap
    rw [List.mem_ofFn] at hap
    rcases hap with ⟨k, rfl⟩
    rw [bernsteinBasisImageRow, List.mem_ofFn]
    exact ⟨k, rfl⟩
  have hweights : ∀ ap ∈ ws, 0 ≤ ap.1 := by
    intro ap hap
    dsimp [ws, bernsteinBasisImageWeights] at hap
    rw [List.mem_ofFn] at hap
    rcases hap with ⟨k, rfl⟩
    exact hq k
  rw [← weightedSum_bernsteinBasisImageWeights]
  apply IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
  · exact hasNonnegCoeffs_weightedSum ws hweights fun ap hap ↦
      hnonneg ap.2 (hmem ap hap)
  · exact (hrow ws hmem hweights).imp_right And.right

/-- If the images of a Bernstein basis form a nonnegative interlacing
sequence, then every nonnegative combination of those images is PF. -/
theorem IsInterlacingSeqNonneg.basisTransform_bernsteinExpansion_isPF
    {B : ℕ → ℝ[X]} {d : ℕ} {q : ℝ[X]}
    (hrow : IsInterlacingSeqNonneg (bernsteinBasisImageRow B d))
    (hq : HasNonnegCoeffs q) :
    IsPFPolynomial
      (Polynomial.basisTransform B (Polynomial.bernsteinExpansion d q)) := by
  let ws := bernsteinBasisImageWeights B d q
  have hmem : ∀ ap ∈ ws, ap.2 ∈ bernsteinBasisImageRow B d := by
    intro ap hap
    dsimp [ws, bernsteinBasisImageWeights] at hap
    rw [List.mem_ofFn] at hap
    rcases hap with ⟨k, rfl⟩
    rw [bernsteinBasisImageRow, List.mem_ofFn]
    exact ⟨k, rfl⟩
  have hweights : ∀ ap ∈ ws, 0 ≤ ap.1 := by
    intro ap hap
    dsimp [ws, bernsteinBasisImageWeights] at hap
    rw [List.mem_ofFn] at hap
    rcases hap with ⟨k, rfl⟩
    exact hq k
  rw [← weightedSum_bernsteinBasisImageWeights]
  exact hrow.weightedSum_isPFPolynomial ws hmem hweights

/-- A positive-leading polynomial rooted in `[-1, 0]` is sent to a PF
polynomial when its ambient Bernstein-image row is nonnegatively
interlacing. -/
theorem IsInterlacingSeqNonneg.basisTransform_isPF_of_roots_mem_Icc
    {B : ℕ → ℝ[X]} {p : ℝ[X]}
    (hrow : IsInterlacingSeqNonneg
      (bernsteinBasisImageRow B p.natDegree))
    (hp : p.Splits) (hlead : HasPosLeadingCoeff p)
    (hroots : ∀ r ∈ p.roots, r ∈ Set.Icc (-1 : ℝ) 0) :
    IsPFPolynomial (Polynomial.basisTransform B p) := by
  obtain ⟨q, hq, hpq⟩ :=
    exists_nonneg_bernsteinExpansion_of_roots_mem_Icc hp rfl hlead hroots
  rw [hpq]
  exact hrow.basisTransform_bernsteinExpansion_isPF hq

/-- An arbitrary-sign polynomial rooted in `[-1, 0]` is sent to zero or to a
nonzero splitting polynomial with only nonpositive roots when its ambient
Bernstein-image row is nonnegatively interlacing. -/
theorem IsInterlacingSeqNonneg.basisTransform_eq_zero_or_splits_and_roots_nonpos
    {B : ℕ → ℝ[X]} {p : ℝ[X]}
    (hrow : IsInterlacingSeqNonneg
      (bernsteinBasisImageRow B p.natDegree))
    (hp : p.Splits)
    (hroots : ∀ r ∈ p.roots, r ∈ Set.Icc (-1 : ℝ) 0) :
    Polynomial.basisTransform B p = 0 ∨
      (Polynomial.basisTransform B p ≠ 0 ∧
        (Polynomial.basisTransform B p).Splits ∧
          ∀ r ∈ (Polynomial.basisTransform B p).roots, r ≤ 0) := by
  have aux (T : ℝ[X]) (hT : IsPFPolynomial T ∨ IsPFPolynomial (-T)) :
      T = 0 ∨ (T ≠ 0 ∧ T.Splits ∧ ∀ r ∈ T.roots, r ≤ 0) := by
    rcases eq_or_ne T 0 with rfl | h0
    · simp
    refine .inr ⟨h0, ?_, ?_⟩ <;> rcases hT with hT | hT
    · exact (hT.ne_zero_and_splits h0).2
    · simpa using (hT.ne_zero_and_splits (neg_ne_zero.2 h0)).2.neg
    · exact hT.roots_nonpos
    · exact fun r hr ↦ hT.roots_nonpos r (by simpa using hr)
  by_cases hp0 : p = 0
  · simp [hp0]
  refine aux _ ?_
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.2 hp0) with hlead | hlead
  · right
    have hneg : Polynomial.basisTransform B (-p) = -Polynomial.basisTransform B p := by
      simpa using (Polynomial.basisTransformₗ B).map_neg p
    rw [← hneg]
    exact (show IsInterlacingSeqNonneg (bernsteinBasisImageRow B (-p).natDegree) by
      simpa using hrow).basisTransform_isPF_of_roots_mem_Icc hp.neg
      (by simpa [HasPosLeadingCoeff] using hlead) (by simpa using hroots)
  · exact .inl (hrow.basisTransform_isPF_of_roots_mem_Icc hp hlead hroots)

end RealRooted
