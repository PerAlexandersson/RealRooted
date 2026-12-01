/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import RealRooted.Mathlib.LinearAlgebra.Matrix.PosSemidefPencilTransport
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Canonical transport of quadratic Gram certificates

For a nonnegative scalar matrix `[[a,b],[c,d]]`, the canonical correction adds
`min (a*d) (b*c) • Z` to the cross block and leaves residual `|a*d-b*c| • Z`.
It preserves positive semidefiniteness, including zero and singular matrices, and
respects composition exactly. The algebraic composition statements hold for arbitrary
real scalar matrices; only positivity uses nonnegative entries.

The more general correction theorem permits any scalar `r` whose square is at most
`a*b*c*d`. The resulting residual is automatically nonnegative; `r` may be negative.

Source: RealRooted #1991, comment 7307066809.
-/

public section

namespace Matrix

/-- A positive semidefinite matrix can replace each scalar entry of a positive
semidefinite symmetric two-by-two matrix. The determinant inequality includes every
singular case. -/
theorem PosSemidef.fromBlocks_smul {ι : Type*} [Finite ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosSemidef) {p q r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hq : q ^ 2 ≤ p * r) :
    (fromBlocks (p • Z) (q • Z) (q • Z) (r • Z)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
  · rw [IsHermitian, fromBlocks_conjTranspose]
    simp only [conjTranspose_smul, star_trivial, hZ.isHermitian.eq]
  · have hy := hZ.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    have hxy := hZ.dotProduct_mulVec_nonneg
      (p • (v ∘ Sum.inl) + q • (v ∘ Sum.inr))
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hy hxy ⊢
    rw [fromBlocks_mulVec, ← Sum.elim_comp_inl_inr v, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases hp.eq_or_lt with hp | hp
    · have hq0 : q = 0 := by nlinarith
      simpa only [← hp, hq0, zero_mul, zero_add, add_zero] using mul_nonneg hr hy
    · apply (mul_nonneg_iff_of_pos_left hp).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) hy]

/-- The corrected cross block of the canonical quadratic-pencil transport. -/
@[expose] def quadraticPencilTransportCrossBlock {ι : Type*}
    (H₀ H₂ S Z : Matrix ι ι ℝ) (a b c d : ℝ) : Matrix ι ι ℝ :=
  (c * d) • H₀ + (a * d) • S + (b * c) • Sᵀ + (a * b) • H₂ +
    min (a * d) (b * c) • Z

/-- The identity scalar matrix fixes the cross block. -/
@[simp] theorem quadraticPencilTransportCrossBlock_one {ι : Type*}
    (H₀ H₂ S Z : Matrix ι ι ℝ) :
    quadraticPencilTransportCrossBlock H₀ H₂ S Z 1 0 0 1 = S := by
  simp [quadraticPencilTransportCrossBlock]

/-- The skew part of the cross block transforms by the determinant. -/
theorem quadraticPencilTransportCrossBlock_sub_transpose {ι : Type*}
    (H₀ H₂ S Z : Matrix ι ι ℝ)
    (h₀ : H₀ᵀ = H₀) (h₂ : H₂ᵀ = H₂) (hZ : Zᵀ = Z) (a b c d : ℝ) :
    quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d -
        (quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d)ᵀ =
      (a * d - b * c) • (S - Sᵀ) := by
  simp only [quadraticPencilTransportCrossBlock, transpose_add, transpose_smul,
    transpose_transpose, h₀, h₂, hZ]
  module

/-- A scalar correction preserves a quadratic Gram certificate whenever its
two-by-two correction matrix is positive semidefinite. The residual is then
automatically positive semidefinite. -/
theorem posSemidef_quadratic_pencil_transport_of_sq_le {ι : Type*} [Finite ι]
    {H₀ H₁ H₂ S Z : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hB : (fromBlocks H₀ S Sᵀ H₂).PosSemidef)
    (h₁ : H₁ = S + Sᵀ + Z)
    {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : r ^ 2 ≤ (b * d) * (a * c)) :
    ((a * d + b * c - 2 * r) • Z).PosSemidef ∧
      (fromBlocks
        (d ^ 2 • H₀ + (b * d) • H₁ + b ^ 2 • H₂)
        ((c * d) • H₀ + (a * d) • S + (b * c) • Sᵀ + (a * b) • H₂ + r • Z)
        (((c * d) • H₀ + (a * d) • S + (b * c) • Sᵀ + (a * b) • H₂ + r • Z)ᵀ)
        (c ^ 2 • H₀ + (a * c) • H₁ + a ^ 2 • H₂)).PosSemidef ∧
      (2 * c * d) • H₀ + (a * d + b * c) • H₁ + (2 * a * b) • H₂ =
        ((c * d) • H₀ + (a * d) • S + (b * c) • Sᵀ + (a * b) • H₂ + r • Z) +
        ((c * d) • H₀ + (a * d) • S + (b * c) • Sᵀ + (a * b) • H₂ + r • Z)ᵀ +
        (a * d + b * c - 2 * r) • Z := by
  have := Fintype.ofFinite ι
  classical
  have hres : 2 * r ≤ a * d + b * c :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg (a * d - b * c)])
      (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc))
  have hsym : (fromBlocks H₀ S Sᵀ H₂)ᵀ = fromBlocks H₀ S Sᵀ H₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have h₀ : H₀ᵀ = H₀ := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hsym
  have h₂ : H₂ᵀ = H₂ := by
    ext i j
    exact congrArg (fun M => M (Sum.inr i) (Sum.inr j)) hsym
  have hZsym : Zᵀ = Z := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hZ.isHermitian.eq
  refine ⟨hZ.smul (sub_nonneg.mpr hres), ?_, ?_⟩
  · have hcong := hB.conjTranspose_mul_mul_same
      (fromBlocks (d • 1) (c • 1) (b • 1) (a • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    rw [conjTranspose_eq_transpose_of_trivial] at hcong
    have hcorr := hZ.fromBlocks_smul (mul_nonneg hb hd) (mul_nonneg ha hc) hr
    convert hcong.add hcorr using 1
    rw [h₁]
    have hbase := fromBlocks_quadratic_transform_eq H₀ H₂ S Z h₀ h₂ a b c d
    simp only [transpose_smul, transpose_add, transpose_transpose, h₀, h₂, hZsym]
      at hbase ⊢
    ext i j
    have hij := congrArg (fun M => M i j) hbase
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢ <;> linarith
  · rw [h₁]
    simp only [transpose_add, transpose_smul, transpose_transpose, h₀, h₂, hZsym]
    module

/-- The two equivalent scalar descriptions of the canonical residual. -/
private theorem sub_two_mul_min_eq_abs (x y : ℝ) :
    x + y - 2 * min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The canonical cross-block correction preserves positive semidefinite quadratic
Gram certificates, without excluding zero matrices, singular matrices or dimension zero. -/
theorem posSemidef_quadratic_pencil_transport_canonical {ι : Type*} [Finite ι]
    {H₀ H₁ H₂ S Z : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hB : (fromBlocks H₀ S Sᵀ H₂).PosSemidef)
    (h₁ : H₁ = S + Sᵀ + Z)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (|a * d - b * c| • Z).PosSemidef ∧
      (fromBlocks
        (d ^ 2 • H₀ + (b * d) • H₁ + b ^ 2 • H₂)
        (quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d)
        (quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d)ᵀ
        (c ^ 2 • H₀ + (a * c) • H₁ + a ^ 2 • H₂)).PosSemidef ∧
      (2 * c * d) • H₀ + (a * d + b * c) • H₁ + (2 * a * b) • H₂ =
        quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d +
        (quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d)ᵀ +
        |a * d - b * c| • Z := by
  have had := mul_nonneg ha hd
  have hbc := mul_nonneg hb hc
  have hmin := le_min had hbc
  have hr : min (a * d) (b * c) ^ 2 ≤ (b * d) * (a * c) := by
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul (min_le_left (a * d) (b * c)) (min_le_right (a * d) (b * c))
        hmin had
  simpa only [quadraticPencilTransportCrossBlock, sub_two_mul_min_eq_abs] using
    posSemidef_quadratic_pencil_transport_of_sq_le hZ hB h₁ ha hb hc hd hr

/-- The coefficient action of successive scalar substitutions is multiplication of
their two-by-two matrices, in the order of application. -/
theorem quadratic_pencil_transform_comp {ι : Type*}
    (H₀ H₁ H₂ : Matrix ι ι ℝ) (a b c d e f g h : ℝ) :
    let K₀ := d ^ 2 • H₀ + (b * d) • H₁ + b ^ 2 • H₂
    let K₁ := (2 * c * d) • H₀ + (a * d + b * c) • H₁ + (2 * a * b) • H₂
    let K₂ := c ^ 2 • H₀ + (a * c) • H₁ + a ^ 2 • H₂
    (h ^ 2 • K₀ + (f * h) • K₁ + f ^ 2 • K₂,
      (2 * g * h) • K₀ + (e * h + f * g) • K₁ + (2 * e * f) • K₂,
      g ^ 2 • K₀ + (e * g) • K₁ + e ^ 2 • K₂) =
    ((c * f + d * h) ^ 2 • H₀ +
        ((a * f + b * h) * (c * f + d * h)) • H₁ + (a * f + b * h) ^ 2 • H₂,
      (2 * (c * e + d * g) * (c * f + d * h)) • H₀ +
        ((a * e + b * g) * (c * f + d * h) +
          (a * f + b * h) * (c * e + d * g)) • H₁ +
        (2 * (a * e + b * g) * (a * f + b * h)) • H₂,
      (c * e + d * g) ^ 2 • H₀ +
        ((a * e + b * g) * (c * e + d * g)) • H₁ + (a * e + b * g) ^ 2 • H₂) := by
  dsimp
  ext i j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The canonical residual respects composition for every pair of real scalar matrices. -/
theorem quadratic_pencil_residual_comp {ι : Type*}
    (Z : Matrix ι ι ℝ) (a b c d e f g h : ℝ) :
    |e * h - f * g| • (|a * d - b * c| • Z) =
      |(a * e + b * g) * (c * f + d * h) -
        (a * f + b * h) * (c * e + d * g)| • Z := by
  have hdet : (a * e + b * g) * (c * f + d * h) -
      (a * f + b * h) * (c * e + d * g) = (a * d - b * c) * (e * h - f * g) := by
    ring
  rw [hdet, abs_mul, smul_smul, mul_comm]

/-- A scalar form convenient for checking cross-block composition by finite algebra. -/
private theorem min_eq_half (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  linarith [sub_two_mul_min_eq_abs x y]

/-- The canonical cross block respects composition. No positivity or determinant-sign
hypothesis is needed for this identity. The symmetry hypotheses are exactly those of
the endpoint and residual matrices in a quadratic Gram certificate. -/
theorem quadraticPencilTransportCrossBlock_comp {ι : Type*}
    (H₀ H₂ S Z : Matrix ι ι ℝ)
    (h₀ : H₀ᵀ = H₀) (h₂ : H₂ᵀ = H₂) (hZ : Zᵀ = Z)
    (a b c d e f g h : ℝ) :
    quadraticPencilTransportCrossBlock
      (d ^ 2 • H₀ + (b * d) • (S + Sᵀ + Z) + b ^ 2 • H₂)
      (c ^ 2 • H₀ + (a * c) • (S + Sᵀ + Z) + a ^ 2 • H₂)
      (quadraticPencilTransportCrossBlock H₀ H₂ S Z a b c d)
      (|a * d - b * c| • Z) e f g h =
    quadraticPencilTransportCrossBlock H₀ H₂ S Z
      (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  have hdet : (a * e + b * g) * (c * f + d * h) -
      (a * f + b * h) * (c * e + d * g) = (a * d - b * c) * (e * h - f * g) := by
    ring
  simp only [quadraticPencilTransportCrossBlock, transpose_add, transpose_smul,
    transpose_transpose, h₀, h₂, hZ]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, min_eq_half]
  rw [hdet, abs_mul]
  ring

end Matrix
