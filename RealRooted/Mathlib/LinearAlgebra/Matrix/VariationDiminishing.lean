/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import RealRooted.Mathlib.LinearAlgebra.Matrix.SignVariation

/-!
# Strict maximal-minor variation bound

This module proves Karlin's strict maximal-minor variation bound
(*Total Positivity*, Vol. I, Chapter 5, Section 1, Theorem 1.1) in the local
`S^-` convention: if all maximal minors of a rectangular matrix `A` with
`q ≤ m` columns are nonzero and have one common sign, then
`Fin.signVariations (A.mulVec x) ≤ q - 1` for every `x`.  It also records the
convention `Fin.signVariations 0 = 0`; Karlin assigns the zero vector
`S^- = -1`.

The full forward variation-diminishing theorem for finite rectangular totally
nonnegative matrices is `Matrix.IsTotallyNonnegRect.signVariations_mulVec_le`
in `RealRooted.Mathlib.LinearAlgebra.Matrix.SignRegularRankDeficient`, proved
for sign-regular matrices through the sign-block decomposition, strict
approximation, and the rank-deficient reduction.
-/

public section

open scoped BigOperators

namespace Fin

/-- The local `S^-` convention gives the zero vector zero sign variations. -/
@[simp]
lemma signVariations_zero (n : ℕ) :
    signVariations (0 : Fin n → ℝ) = 0 :=
  signVariations_eq_zero_of_forall_nonneg 0 (fun _ ↦ le_rfl)

end Fin

namespace Matrix

/-- A common nonzero sign for all maximal minors makes multiplication by the
rectangular matrix injective. This is the rank step in Karlin, Chapter 5,
Section 1, Theorem 1.1. -/
lemma mulVec_ne_zero_of_strictMaximalMinors
    {m q : ℕ} {A : Matrix (Fin m) (Fin q) ℝ}
    (hqm : q ≤ m)
    (hminor :
      ∀ ⦃rows rows' : Fin q → Fin m⦄,
        StrictMono rows → StrictMono rows' →
          0 < (A.submatrix rows id).det *
            (A.submatrix rows' id).det)
    {x : Fin q → ℝ} (hx : x ≠ 0) :
    A.mulVec x ≠ 0 := by
  let rows : Fin q → Fin m := Fin.castLE hqm
  let B : Matrix (Fin q) (Fin q) ℝ := A.submatrix rows id
  have hrows : StrictMono rows := Fin.strictMono_castLE hqm
  have hdetprod : 0 < B.det * B.det := by simpa [B] using hminor hrows hrows
  have hdet : B.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdetprod
    exact (lt_irrefl 0) hdetprod
  have hunit : IsUnit B :=
    B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  intro hAx
  apply hx
  apply hinj
  ext i
  have hi := congrFun hAx (rows i)
  simpa [B, rows, Matrix.mulVec, dotProduct] using hi

private theorem not_exists_strictlyAlternating_rows_of_strictMaximalMinors
    {m q : ℕ} {A : Matrix (Fin m) (Fin q) ℝ} (hq : 0 < q)
    (hminor :
      ∀ ⦃rows rows' : Fin q → Fin m⦄,
        StrictMono rows → StrictMono rows' →
          0 < (A.submatrix rows id).det *
            (A.submatrix rows' id).det)
    (x : Fin q → ℝ) :
    ¬ ∃ rows : Fin (q + 1) → Fin m,
      StrictMono rows ∧
        Fin.StrictlyAlternates (fun i => A.mulVec x (rows i)) := by
  rintro ⟨rows, hrows, hz⟩
  let B : Matrix (Fin (q + 1)) (Fin q) ℝ := A.submatrix rows id
  let c : Fin (q + 1) → ℝ := fun i =>
    (-1 : ℝ) ^ (i : ℕ) * (B.submatrix i.succAbove id).det
  change Fin.StrictlyAlternates (B.mulVec x) at hz
  have hc : Fin.StrictlyAlternates c := by
    intro i
    simp only [c, Fin.val_castSucc, Fin.val_succ, pow_succ]
    rw [mul_mul_mul_comm]
    refine mul_neg_of_neg_of_pos ?_ ?_
    · rw [← mul_assoc, ← sq, ← pow_mul]
      simp
    · exact hminor (hrows.comp (Fin.strictMono_succAbove i.castSucc))
        (hrows.comp (Fin.strictMono_succAbove i.succ))
  have ne {v : Fin (q + 1) → ℝ} (hv : Fin.StrictlyAlternates v) : v 0 ≠ 0 :=
    left_ne_zero_of_mul (hv ⟨0, hq⟩).ne
  have hdot : c ⬝ᵥ B.mulVec x = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose B c,
      show B.transpose.mulVec c = 0 from transpose_mulVec_alternating_det_submatrix_succAbove B]
    simp
  rcases hc.pointwise_mul_pos_or_neg hz (ne hc) (ne hz) with h | h
  · exact (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty).ne' hdot
  · exact (Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty).ne hdot

/-- Karlin's strict maximal-minor variation bound, in the local `S^-`
convention. Karlin proves the stronger `S^+` bound in Chapter 5, Section 1,
Theorem 1.1. -/
theorem signVariations_mulVec_le_card_sub_one_of_strictMaximalMinors
    {m q : ℕ} {A : Matrix (Fin m) (Fin q) ℝ}
    (hqm : q ≤ m)
    (hminor :
      ∀ ⦃rows rows' : Fin q → Fin m⦄,
        StrictMono rows → StrictMono rows' →
          0 < (A.submatrix rows id).det *
            (A.submatrix rows' id).det)
    (x : Fin q → ℝ) :
    Fin.signVariations (A.mulVec x) ≤ q - 1 := by
  by_cases hq0 : q = 0
  · subst q
    have hzero : A.mulVec x = 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    simp [hzero]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    by_contra hle
    have hlarge : q ≤ Fin.signVariations (A.mulVec x) := by lia
    exact not_exists_strictlyAlternating_rows_of_strictMaximalMinors
      hq hminor x
        (Fin.exists_strictMono_strictlyAlternates_of_le_signVariations
          hq hlarge)

end Matrix
