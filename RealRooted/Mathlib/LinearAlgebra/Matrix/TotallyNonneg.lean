/-
Copyright (c) 2026 Per Alexandersson, √2, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson, √2, Yaël Dillies
-/
module

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rectangular total nonnegativity

We extend Mathlib's total nonnegativity of square matrices `Matrix.IsTotallyNonneg` to
rectangular matrices indexed by partially ordered types: `Matrix.IsTotallyNonnegRect M` says that
every minor `M.submatrix rows cols` with strictly monotone `rows` and `cols` has nonnegative
determinant. We show that it is stable under taking submatrices along strictly monotone maps and
under transposition, and that reversing rows and columns, or scaling rows and columns by
nonnegative scalars, preserves total nonnegativity. We also show that the `2 × 2` minors (and
hence all minors of size at most two) of an entrywise product of totally nonnegative matrices are
nonnegative.

## Main definitions

* `Matrix.IsTotallyNonnegRect`: rectangular total nonnegativity.
* `Matrix.lowerBidiagonal`: the lower-bidiagonal matrix with diagonal `d` and subdiagonal `s`.

## Main statements

* `Matrix.IsTotallyNonnegRect.submatrix`, `Matrix.IsTotallyNonnegRect.transpose`: closure
  properties.
* `Matrix.IsTotallyNonnegRect.nonneg`: all entries of a totally nonnegative matrix are nonnegative.
* `Matrix.IsTotallyNonneg.finRev`: simultaneously reversing rows and columns of a finite totally
  nonnegative matrix preserves total nonnegativity.
* `Matrix.IsTotallyNonneg.scaleRowsCols`: multiplying rows and columns by nonnegative scalars
  preserves total nonnegativity.
* `Matrix.IsTotallyNonneg.hadamard_det_of_card_le_two`: minors of size at most two of the
  Hadamard product of two totally nonnegative matrices are nonnegative.
* `Matrix.det_submatrix_lowerBidiagonal`, `Matrix.isTotallyNonneg_lowerBidiagonal`: every ordered
  minor of the lower-bidiagonal matrix `Matrix.lowerBidiagonal d s` is the product of its diagonal
  entries, so it is totally nonnegative for nonnegative `d` and `s`.
* `Matrix.IsTotallyNonneg.of_apply_eq_mul_add_mul`: replacing each row of a totally nonnegative
  matrix by a nonnegative combination of two of its rows, in an order-compatible way, preserves
  total nonnegativity.
-/

@[expose] public section

namespace Matrix
variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]
  {M : Matrix ι ι R} {i j : ι} {f g : κ → ι}

/-- A rectangular matrix is totally nonnegative if all its square minors have
nonnegative determinant. -/
def IsTotallyNonnegRect (M : Matrix ι κ R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows : Fin n → ι⦄ ⦃cols : Fin n → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (M.submatrix rows cols).det

/-- Square total nonnegativity as rectangular total nonnegativity. -/
protected lemma IsTotallyNonneg.toRect (hM : M.IsTotallyNonneg) :
    M.IsTotallyNonnegRect :=
  hM

/-- Rectangular total nonnegativity specializes to the square predicate. -/
protected lemma IsTotallyNonnegRect.toSquare (hM : M.IsTotallyNonnegRect) :
    M.IsTotallyNonneg :=
  hM

protected lemma IsTotallyNonnegRect.submatrix {ι' κ' : Type*}
    [PartialOrder ι'] [PartialOrder κ'] {M : Matrix ι κ R}
    (hM : M.IsTotallyNonnegRect) {rows : ι' → ι} {cols : κ' → κ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (M.submatrix rows cols).IsTotallyNonnegRect :=
  fun n rows' cols' hrows' hcols' => by
    simpa using hM (hrows.comp hrows') (hcols.comp hcols')

protected lemma IsTotallyNonnegRect.transpose {M : Matrix ι κ R}
    (hM : M.IsTotallyNonnegRect) : M.transpose.IsTotallyNonnegRect := by
  intro n rows cols hrows hcols
  rw [← Matrix.det_transpose, transpose_submatrix]
  exact hM hcols hrows

/-- Simultaneously reversing the rows and columns of a finite totally
nonnegative matrix preserves total nonnegativity. -/
theorem IsTotallyNonneg.finRev {N : ℕ} {A : Matrix (Fin N) (Fin N) R}
    (hA : A.IsTotallyNonneg) :
    (Matrix.reindex Fin.revPerm Fin.revPerm A).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  exact hA (fun _ _ h ↦ Fin.rev_lt_rev.2 (hrows (Fin.rev_lt_rev.2 h)))
    (fun _ _ h ↦ Fin.rev_lt_rev.2 (hcols (Fin.rev_lt_rev.2 h)))

lemma IsTotallyNonnegRect.nonneg {M : Matrix ι κ R}
    (hM : M.IsTotallyNonnegRect) (i : ι) (j : κ) : 0 ≤ M i j := by
  simpa only [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.cons_val_zero] using
    hM (rows := ![i]) (cols := ![j]) (Subsingleton.strictMono _) (Subsingleton.strictMono _)

variable [IsStrictOrderedRing R]

/-- Multiplying rows and columns by nonnegative scalars preserves total
nonnegativity. -/
protected lemma IsTotallyNonneg.scaleRowsCols {M : Matrix ι ι R}
    (hM : M.IsTotallyNonneg) (r c : ι → R)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    (Matrix.of fun i j => r i * (c j * M i j)).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  refine le_of_le_of_eq (mul_nonneg (Finset.prod_nonneg fun i _ => hr (rows i))
    (le_of_le_of_eq
      (mul_nonneg (Finset.prod_nonneg fun j _ => hc (cols j)) (hM hrows hcols))
      (Matrix.det_mul_row (fun j => c (cols j)) (M.submatrix rows cols)).symm))
    (Matrix.det_mul_column (fun i => r (rows i))
      (Matrix.of fun i j => c (cols j) * M (rows i) (cols j))).symm

/-- Every `2 × 2` minor of the entrywise product of two totally nonnegative
matrices is nonnegative.  The analogous statement is false for larger minors
of arbitrary totally nonnegative matrices. -/
theorem IsTotallyNonneg.hadamard_det_fin_two {M N : Matrix ι ι R}
    (hM : M.IsTotallyNonneg) (hN : N.IsTotallyNonneg) {rows cols : Fin 2 → ι}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 ≤ ((Matrix.of fun i j => M i j * N i j).submatrix rows cols).det := by
  have hMdet := hM hrows hcols
  have hNdet := hN hrows hcols
  rw [Matrix.det_fin_two] at hMdet hNdet ⊢
  simp only [Matrix.submatrix_apply, Matrix.of_apply] at hMdet hNdet ⊢
  have hM01 : 0 ≤ M (rows 0) (cols 1) := hM.nonneg _ _
  have hM10 : 0 ≤ M (rows 1) (cols 0) := hM.nonneg _ _
  have hN00 : 0 ≤ N (rows 0) (cols 0) := hN.nonneg _ _
  have hN11 : 0 ≤ N (rows 1) (cols 1) := hN.nonneg _ _
  have h1 := mul_nonneg hMdet (mul_nonneg hN00 hN11)
  have h2 := mul_nonneg (mul_nonneg hM01 hM10) hNdet
  grind

/-- Every minor of size at most two of the entrywise product of two totally
nonnegative matrices is nonnegative. -/
theorem IsTotallyNonneg.hadamard_det_of_card_le_two {M N : Matrix ι ι R}
    (hM : M.IsTotallyNonneg) (hN : N.IsTotallyNonneg)
    {n : ℕ} {rows cols : Fin n → ι} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hn : n ≤ 2) :
    0 ≤ ((Matrix.of fun i j => M i j * N i j).submatrix rows cols).det := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by lia
  · simp
  · simpa [Matrix.det_fin_one] using
      mul_nonneg (hM.nonneg (rows 0) (cols 0)) (hN.nonneg (rows 0) (cols 0))
  · exact hM.hadamard_det_fin_two hN hrows hcols

/-- Simultaneously reversing a rectangular matrix's rows and columns preserves
its total nonnegativity. -/
theorem IsTotallyNonnegRect.finRev {R : Type*} [CommRing R] [PartialOrder R]
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} (hA : A.IsTotallyNonnegRect) :
    (A.submatrix Fin.rev Fin.rev).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  exact hA (fun _ _ h ↦ Fin.rev_lt_rev.2 (hrows (Fin.rev_lt_rev.2 h)))
    (fun _ _ h ↦ Fin.rev_lt_rev.2 (hcols (Fin.rev_lt_rev.2 h)))

/-- A lower-bidiagonal matrix with diagonal `d` and subdiagonal `s`. -/
def lowerBidiagonal (d s : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j => if i = j then d i else if i = j + 1 then s j else 0

omit [PartialOrder R] [IsStrictOrderedRing R] in
@[simp] lemma lowerBidiagonal_apply (d s : ℕ → R) (i j : ℕ) :
    lowerBidiagonal d s i j =
      if i = j then d i else if i = j + 1 then s j else 0 :=
  rfl

omit [PartialOrder R] [IsStrictOrderedRing R] in
/-- Every ordered minor of a lower-bidiagonal matrix is the product of its diagonal entries. -/
theorem det_submatrix_lowerBidiagonal (d s : ℕ → R) {n : ℕ} {rows cols : Fin n → ℕ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((lowerBidiagonal d s).submatrix rows cols).det =
      ∏ i, lowerBidiagonal d s (rows i) (cols i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := (lowerBidiagonal d s).submatrix rows cols
    have hS : S 0 0 * (S.submatrix Fin.succ Fin.succ).det =
        ∏ i, lowerBidiagonal d s (rows i) (cols i) := by
      rw [Fin.prod_univ_succ, submatrix_submatrix,
        ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ)]
      rfl
    rcases lt_or_ge (cols 0) (rows 0) with h | h
    · have hcol (i : Fin n) : S i.succ 0 = 0 := by
        have hi := hrows (Fin.succ_pos i)
        simp [S, show rows i.succ ≠ cols 0 by lia, show rows i.succ ≠ cols 0 + 1 by lia]
      rw [← hS, det_succ_column_zero S, Fin.sum_univ_succ]
      simp [hcol]
    · have hrow (j : Fin n) : S 0 j.succ = 0 := by
        have hj := hcols (Fin.succ_pos j)
        simp [S, show rows 0 ≠ cols j.succ by lia, show rows 0 ≠ cols j.succ + 1 by lia]
      rw [← hS, det_succ_row_zero S, Fin.sum_univ_succ]
      simp [hrow]

/-- Every variable lower-bidiagonal matrix with nonnegative entries is totally
nonnegative. Zero diagonal and subdiagonal entries are allowed. -/
theorem isTotallyNonneg_lowerBidiagonal (d s : ℕ → R)
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i, 0 ≤ s i) :
    (lowerBidiagonal d s).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  rw [det_submatrix_lowerBidiagonal d s hrows hcols]
  refine Finset.prod_nonneg fun i _ => ?_
  simp only [lowerBidiagonal_apply]
  split_ifs
  exacts [hd _, hs _, le_rfl]

/-- Replacing every row `r` of a totally nonnegative matrix `M` by the nonnegative combination
`u r • M (f r) + v r • M (g r)` of two of its rows preserves total nonnegativity, provided every
row used for an earlier row is at most every row used for a later one. -/
theorem IsTotallyNonneg.of_apply_eq_mul_add_mul {M A : Matrix ℕ ℕ R} (hM : M.IsTotallyNonneg)
    {u v : ℕ → R} {f g : ℕ → ℕ} (hu : ∀ r, 0 ≤ u r) (hv : ∀ r, 0 ≤ v r)
    (hfg : ∀ r r', r < r' → max (f r) (g r) ≤ min (f r') (g r'))
    (hA : ∀ r j, A r j = u r * M (f r) j + v r * M (g r) j) :
    A.IsTotallyNonneg := by
  classical
  intro n rows cols hrows hcols
  let P : Fin n → Fin n → R := fun i j => u (rows i) * M (f (rows i)) (cols j)
  let Q : Fin n → Fin n → R := fun i j => v (rows i) * M (g (rows i)) (cols j)
  have hPQ : A.submatrix rows cols = of P + of Q := by
    ext i j
    simp [P, Q, hA]
  have hdet : (of P + of Q).det = ∑ s : Finset (Fin n), (of (s.piecewise P Q)).det :=
    detRowAlternating.map_add_univ P Q
  rw [hPQ, hdet]
  refine Finset.sum_nonneg fun s _ => ?_
  let r (i : Fin n) : ℕ := if i ∈ s then f (rows i) else g (rows i)
  have hs : of (s.piecewise P Q) =
      of fun i j => (if i ∈ s then u (rows i) else v (rows i)) * M.submatrix r cols i j := by
    ext i j
    by_cases hi : i ∈ s <;> simp [P, Q, r, hi]
  rw [hs, det_mul_column]
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · split_ifs
    exacts [hu _, hv _]
  have hr : Monotone r := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    have := hfg _ _ (hrows hij)
    simp only [max_le_iff, le_min_iff] at this
    simp only [r]
    split_ifs <;> lia
  by_cases hinj : Function.Injective r
  · exact hM (hr.strictMono_of_injective hinj) hcols
  · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hinj
    exact (det_zero_of_row_eq hne (by ext q; simp [heq])).ge

end Matrix
