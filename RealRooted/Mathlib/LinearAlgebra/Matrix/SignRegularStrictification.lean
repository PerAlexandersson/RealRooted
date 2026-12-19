/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.CauchyBinet
public import RealRooted.Mathlib.LinearAlgebra.Matrix.Gaussian
public import RealRooted.Mathlib.LinearAlgebra.Matrix.SignRegular

/-!
# Strictifying sign-consistent matrices

This file formalizes Karlin, *Total Positivity*, Vol. I, Chapter V, Section 1,
Proposition 1.2. A positive-minor left factor strictifies a full-column-rank
sign-consistent matrix. Karlin applies this with a Gaussian matrix and then
lets the Gaussian parameter tend to infinity.
-/

public section

public section

open Filter
open scoped Topology

namespace Matrix

/-- Positive ordered minors in a left factor strictify a full-column-rank
sign-consistent right factor. -/
theorem IsSignConsistentOrder.isStrictlySignConsistentOrder_mul_of_posMinors
    {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    {l n m q : ℕ} {L : Matrix (Fin l) (Fin n) S}
    {A : Matrix (Fin n) (Fin m) S}
    (hA : A.IsSignConsistentOrder q)
    (hAinj : Function.Injective A.mulVec)
    (hL : ∀ ⦃rows : Fin q → Fin l⦄ ⦃cols : Fin q → Fin n⦄,
      StrictMono rows → StrictMono cols →
        0 < (L.submatrix rows cols).det) :
    (L * A).IsStrictlySignConsistentOrder q := by
  classical
  intro rows rows' cols cols' hrows hrows' hcols hcols'
  obtain ⟨rows₀, hrows₀, hne⟩ :=
    exists_ordered_minor_ne_zero_of_mulVec_injective A hAinj cols hcols
  have key : ∀ ⦃r : Fin q → Fin l⦄ ⦃c : Fin q → Fin m⦄, StrictMono r → StrictMono c →
      0 < ((L * A).submatrix r c).det * (A.submatrix rows₀ cols).det := by
    intro r c hr hc
    rw [det_submatrix_mul_eq_sum_powersetCard, Finset.sum_mul]
    apply Finset.sum_pos'
    · intro s _
      rw [mul_assoc]
      exact mul_nonneg (hL hr (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono).le
        (hA (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono hrows₀ hc hcols)
    · obtain ⟨r₁, hr₁, hne₁⟩ :=
        exists_ordered_minor_ne_zero_of_mulVec_injective A hAinj c hc
      refine ⟨Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono r₁ hr₁),
        Finset.mem_univ _, ?_⟩
      rw [mul_assoc]
      simpa using mul_pos (hL hr hr₁)
        (lt_of_le_of_ne (hA hr₁ hrows₀ hc hcols) (mul_ne_zero hne₁ hne).symm)
  have hd : 0 < (A.submatrix rows₀ cols).det ^ 2 := by positivity
  refine (mul_pos_iff_of_pos_right hd).1 ?_
  convert mul_pos (key hrows hcols) (key hrows' hcols') using 1
  ring

/-- Karlin's Gaussian left multiplier strictifies a full-column-rank
sign-consistent matrix. -/
theorem IsSignConsistentOrder.isStrictlySignConsistentOrder_gaussianMatrix_mul
    {n m q : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.IsSignConsistentOrder q) (hAinj : Function.Injective A.mulVec)
    {a : ℝ} (ha : 0 < a) :
    (gaussianMatrix n a * A).IsStrictlySignConsistentOrder q := by
  apply hA.isStrictlySignConsistentOrder_mul_of_posMinors hAinj
  exact fun rows cols hrows hcols => det_gaussianMatrix_submatrix_pos a rows cols ha hrows hcols

/-- Gaussian left multiplication makes the ordered minors on a fixed column
selector strictly positive when all of their source-row minors are
nonnegative and the right matrix has full column rank. -/
theorem det_gaussianMatrix_mul_pos_of_fixed_column_minors
    {n m q : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hAinj : Function.Injective A.mulVec)
    {a : ℝ} (ha : 0 < a) {rows : Fin q → Fin n} {cols : Fin q → Fin m}
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hA : ∀ sourceRows : Fin q → Fin n, StrictMono sourceRows →
      0 ≤ (A.submatrix sourceRows cols).det) :
    0 < ((gaussianMatrix n a * A).submatrix rows cols).det := by
  classical
  rw [det_submatrix_mul_eq_sum_powersetCard]
  apply Finset.sum_pos'
  · intro s _
    exact mul_nonneg
      (det_gaussianMatrix_submatrix_pos a rows
        (Set.powersetCard.ofFinEmbEquiv.symm s) ha hrows
        (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono).le
      (hA _ (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono)
  · obtain ⟨rows₀, hrows₀, href_ne⟩ :=
      exists_ordered_minor_ne_zero_of_mulVec_injective A hAinj cols hcols
    have href_pos : 0 < (A.submatrix rows₀ cols).det :=
      lt_of_le_of_ne (hA rows₀ hrows₀) href_ne.symm
    let e := OrderEmbedding.ofStrictMono rows₀ hrows₀
    refine ⟨Set.powersetCard.ofFinEmbEquiv e, Finset.mem_univ _, ?_⟩
    simpa [e] using mul_pos
      (det_gaussianMatrix_submatrix_pos a rows rows₀ ha hrows hrows₀)
      href_pos

/-- A Gaussian left factor makes every ordered minor of a full-column-rank
totally nonnegative matrix strictly positive. -/
theorem IsTotallyNonnegRect.det_gaussianMatrix_mul_pos_of_injective
    {n m q : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.IsTotallyNonnegRect) (hAinj : Function.Injective A.mulVec)
    {a : ℝ} (ha : 0 < a) {rows : Fin q → Fin n} {cols : Fin q → Fin m}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((gaussianMatrix n a * A).submatrix rows cols).det := by
  exact det_gaussianMatrix_mul_pos_of_fixed_column_minors hAinj ha hrows hcols
    fun sourceRows hsourceRows => hA hsourceRows hcols

/-- Gaussian left multiplication converges entrywise to the original matrix. -/
theorem tendsto_gaussianMatrix_mul_atTop {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) :
    Tendsto (fun a => gaussianMatrix n a * A) atTop (𝓝 A) := by
  have hmul : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M * A) :=
    continuous_id.matrix_mul continuous_const
  convert hmul.continuousAt.tendsto.comp
    (tendsto_gaussianMatrix_atTop n) using 1
  · funext a
    rfl
  · simp

end Matrix
