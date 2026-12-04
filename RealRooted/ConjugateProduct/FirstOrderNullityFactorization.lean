/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import TauCeti.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith

/-!
# Determinant factorization along a vanishing block of rows

When every row in the second block vanishes at `r`, its determinant has
at least one factor `X-r` per such row. If the opposite off-diagonal block
also vanishes, the remaining factor at `r` is the product of the nonsingular
constant-block determinant and the compressed derivative determinant.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

open Matrix

namespace Polynomial

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Division by the linear factor of a root is exact, with no simplicity
or nonzero-polynomial hypothesis. -/
theorem mul_divByMonic_linear_of_eval_eq_zero (p : K[X]) (r : K)
    (hp : p.eval r = 0) : (X - C r) * (p /ₘ (X - C r)) = p := by
  exact mul_divByMonic_eq_iff_isRoot.mpr hp

/-- Dividing each vanishing row by `X-r` factors the determinant. At `r`,
the remaining factor is the determinant of the constant first block times
the determinant of the derivative restricted to the second block. -/
theorem exists_det_eq_pow_mul_of_vanishing_rows
    (G : Matrix (ι ⊕ κ) (ι ⊕ κ) K[X]) (r : K)
    (hrow : ∀ i : κ, ∀ j, (G (.inr i) j).eval r = 0)
    (hcol : ∀ i : ι, ∀ j : κ, (G (.inl i) (.inr j)).eval r = 0) :
    ∃ Q : K[X], G.det = (X - C r) ^ Fintype.card κ * Q ∧
      Q.eval r = ((G.map (eval r)).submatrix Sum.inl Sum.inl).det *
        ((G.map (fun p => p.derivative.eval r)).submatrix Sum.inr Sum.inr).det := by
  classical
  let N : Matrix (ι ⊕ κ) (ι ⊕ κ) K[X] :=
    fun i j => Sum.elim (fun a => G (.inl a) j)
      (fun b => G (.inr b) j /ₘ (X - C r)) i
  have hG : G = fun i j =>
      Sum.elim (fun _ : ι => 1) (fun _ : κ => X - C r) i * N i j := by
    apply Matrix.ext
    rintro (i | i) j
    · simp only [Sum.elim_inl, N, one_mul]
    · simp only [Sum.elim_inr, N]
      exact (mul_divByMonic_linear_of_eval_eq_zero _ r (hrow i j)).symm
  have hdet : G.det = (X - C r) ^ Fintype.card κ * N.det := by
    have hs := det_mul_column
      (Sum.elim (fun _ : ι => 1) (fun _ : κ => X - C r)) N
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ] at hs
    exact (congrArg Matrix.det hG).trans hs
  refine ⟨N.det, hdet, ?_⟩
  have he : N.map (eval r) =
      Matrix.fromBlocks ((G.map (eval r)).submatrix Sum.inl Sum.inl) 0
        ((G.map (fun p => p.derivative.eval r)).submatrix Sum.inr Sum.inl)
        ((G.map (fun p => p.derivative.eval r)).submatrix Sum.inr Sum.inr) := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rfl
    · exact hcol i j
    · exact eval_divByMonic_X_sub_C_self _ r
    · exact eval_divByMonic_X_sub_C_self _ r
  have hm := RingHom.map_det (evalRingHom r) N
  change N.det.eval r = (N.map (eval r)).det at hm
  rw [hm, he, det_fromBlocks_zero₁₂]

/-- The determinant order is bounded below by the number of vanishing
rows; equality holds exactly when the compressed derivative is nonsingular. -/
theorem rootMultiplicity_det_eq_card_iff_of_vanishing_rows
    (G : Matrix (ι ⊕ κ) (ι ⊕ κ) K[X]) (r : K) (hG : G.det ≠ 0)
    (hrow : ∀ i : κ, ∀ j, (G (.inr i) j).eval r = 0)
    (hcol : ∀ i : ι, ∀ j : κ, (G (.inl i) (.inr j)).eval r = 0)
    (hA : ((G.map (eval r)).submatrix Sum.inl Sum.inl).det ≠ 0) :
    Fintype.card κ ≤ G.det.rootMultiplicity r ∧
      (G.det.rootMultiplicity r = Fintype.card κ ↔
        ((G.map (fun p => p.derivative.eval r)).submatrix Sum.inr Sum.inr).det ≠ 0) := by
  obtain ⟨Q, hQ, he⟩ := exists_det_eq_pow_mul_of_vanishing_rows G r hrow hcol
  have hQne : Q ≠ 0 := by
    intro h
    exact hG (by rw [hQ, h, mul_zero])
  have hmult : G.det.rootMultiplicity r = Fintype.card κ + Q.rootMultiplicity r := by
    rw [hQ, rootMultiplicity_mul (hQ ▸ hG), rootMultiplicity_X_sub_C_pow]
  refine ⟨by rw [hmult]; lia, ?_⟩
  rw [hmult, Nat.add_eq_left, rootMultiplicity_eq_zero_iff]
  simp only [hQne, imp_false, IsRoot, he, mul_ne_zero_iff, and_iff_right hA]

end Polynomial
