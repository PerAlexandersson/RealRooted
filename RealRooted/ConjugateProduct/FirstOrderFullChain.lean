/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullRows
public import RealRooted.ConjugateProduct.ClosedDiskRightPositive
public import Mathlib.Analysis.Matrix.PosDef
import RealRooted.ConjugateProduct.FirstOrderFullSylvester
import RealRooted.ConjugateProduct.FirstOrderPositivity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# Full coefficient chains and affine matrix positivity

For positive squared radius, the radial denominator is positive. Sylvester's
criterion therefore identifies the full first-nonzero-positive chain with
positive definiteness of the affine Hermitian pencil for small positive
epsilon. Every coefficient in each row is retained.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

open Filter Topology Matrix
open scoped ComplexOrder

namespace Polynomial

/-- The sign at epsilon zero uses the first nonzero coefficient among the
entire row `0,...,k`, exactly as the code's first-nonzero-positive test. -/
theorem rightPositive_firstOrderFullRow_iff_exists_coeff {k : ℕ}
    (G L : Matrix (Fin k) (Fin k) ℂ) (R : ℝ) :
    (firstOrderFullRow G L R).RightPositive 0 ↔
      ∃ j ≤ k, 0 < (firstOrderFullRow G L R).coeff j ∧
        ∀ i < j, (firstOrderFullRow G L R).coeff i = 0 := by
  rw [rightPositive_iff_exists_coeff, taylor_zero]
  constructor
  · rintro ⟨j, hj, hz⟩
    exact ⟨j, (le_natDegree_of_ne_zero hj.ne').trans (natDegree_firstOrderFullRow_le G L R),
      hj, hz⟩
  · rintro ⟨j, _, hj, hz⟩
    exact ⟨j, hj, hz⟩

/-- Positive evaluation of the exact full row is equivalent to positivity
of its unnormalized Hermitian determinant at a positive squared radius. -/
theorem eval_firstOrderFullRow_pos_iff {k : ℕ} {G L : Matrix (Fin k) (Fin k) ℂ}
    (hG : G.IsHermitian) (hL : L.IsHermitian) {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    0 < (firstOrderFullRow G L R).eval ε ↔ 0 < (G + ε • L).det := by
  have hA := hG.add (hL.smul (star_trivial ε))
  have him : (G + ε • L).det.im = 0 := by
    have hstar : star (G + ε • L).det = (G + ε • L).det := by
      rw [← det_conjTranspose, hA.eq]
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have heps : (ε : ℂ) • L = ε • L := by
    ext i j
    exact (RCLike.real_smul_eq_coe_mul ε (L i j)).symm
  rw [eval_firstOrderFullRow, heps,
    ← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv,
    div_pos_iff_of_pos_right (pow_pos hR _)]
  exact ⟨fun h => RCLike.pos_iff.mpr ⟨h, him⟩, fun h => (RCLike.pos_iff.mp h).1⟩

/-- The complete first-nonzero-positive leading-row chain is exactly
positive definiteness of the affine Hermitian pencil immediately to the right. -/
theorem forall_rightPositive_firstOrderFullRow_iff {n : ℕ}
    {G L : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (hL : L.IsHermitian)
    {R : ℝ} (hR : 0 < R) :
    (∀ k : Fin n,
      (firstOrderFullRow
        (G.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
          (Fin.castLE (Nat.succ_le_of_lt k.isLt)))
        (L.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
          (Fin.castLE (Nat.succ_le_of_lt k.isLt))) R).RightPositive 0) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo 0 δ, (G + ε • L).PosDef := by
  rw [forall_rightPositive_iff_eventually_pos]
  have he :
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : Fin n,
        0 < (firstOrderFullRow
          (G.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
            (Fin.castLE (Nat.succ_le_of_lt k.isLt)))
          (L.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
            (Fin.castLE (Nat.succ_le_of_lt k.isLt))) R).eval ε) ↔
        ∀ᶠ ε : ℝ in 𝓝[>] 0, (G + ε • L).PosDef := by
    apply eventually_congr
    exact Eventually.of_forall fun ε => by
      simp only [eval_firstOrderFullRow_pos_iff (hG.submatrix _) (hL.submatrix _) hR]
      constructor
      · intro h
        apply (hG.add (hL.smul (star_trivial ε))).posDef_of_leading_det_pos
        intro k hk hk0
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
        have hi : j < n := by lia
        have heq : (G + ε • L).submatrix (Fin.castLE hk) (Fin.castLE hk) =
            G.submatrix (Fin.castLE hk) (Fin.castLE hk) +
              ε • L.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
          ext i j
          rfl
        rw [heq]
        exact h ⟨j, hi⟩
      · intro h k
        exact (h.submatrix (Fin.castLE_injective _)).det_pos
  rw [he]
  exact mem_nhdsGT_iff_exists_Ioo_subset

/-- The full coefficient chain is equivalent to a positive semidefinite
constant matrix and strict positivity of the variation on its nonzero kernel.
This criterion includes multiple zero eigenvalues. -/
theorem forall_rightPositive_firstOrderFullRow_iff_posSemidef {n : ℕ}
    {G L : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (hL : L.IsHermitian)
    {R : ℝ} (hR : 0 < R) :
    (∀ k : Fin n,
      (firstOrderFullRow
        (G.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
          (Fin.castLE (Nat.succ_le_of_lt k.isLt)))
        (L.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
          (Fin.castLE (Nat.succ_le_of_lt k.isLt))) R).RightPositive 0) ↔
      G.PosSemidef ∧ ∀ x : Fin n → ℂ, x ≠ 0 → G *ᵥ x = 0 →
        0 < (star x ⬝ᵥ L *ᵥ x).re := by
  rw [forall_rightPositive_firstOrderFullRow_iff hG hL hR]
  exact exists_pos_forall_posDef_add_smul_iff G L hL

end Polynomial
