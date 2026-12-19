/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Border
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Cryer
public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Mul
public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg

/-!
# A standard-basis source border for totally nonnegative matrices

We prepend the first standard-basis column to a finite square matrix and prove
rectangular total nonnegativity.  A second construction adjoins a scalar first
row, producing the source-step matrix used in bordered chain recurrences.
-/

@[expose] public section

namespace Matrix

/-- The product of two matrices which vanish strictly above the diagonal also
vanishes strictly above the diagonal. -/
theorem mul_apply_eq_zero_of_lt_of_upper_zero
    {R ι : Type*} [Semiring R] [Fintype ι] [LinearOrder ι]
    (A B : Matrix ι ι R)
    (hA : ∀ i j, i < j → A i j = 0)
    (hB : ∀ i j, i < j → B i j = 0)
    {i j : ι} (hij : i < j) :
    (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i < k
  · rw [hA i k hik, zero_mul]
  · rw [hB k j (lt_of_le_of_lt (le_of_not_gt hik) hij), mul_zero]

/-- On the diagonal, the product of two matrices which vanish strictly above
the diagonal is the product of their diagonal entries. -/
theorem mul_apply_self_of_upper_zero
    {R ι : Type*} [Semiring R] [Fintype ι] [LinearOrder ι]
    (A B : Matrix ι ι R)
    (hA : ∀ i j, i < j → A i j = 0)
    (hB : ∀ i j, i < j → B i j = 0) (i : ι) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · rw [hB k i hki, mul_zero]
    · rw [hA i k hik, zero_mul]
  · simp

/-- Prepend the first standard-basis column to a nonempty square matrix. -/
def prependFirstBasisColumn {R : Type*} [Zero R] [One R] {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    Matrix (Fin (N + 1)) (Fin (N + 2)) R :=
  fun i => Fin.cases (if i = 0 then 1 else 0) (H i)

@[simp]
theorem prependFirstBasisColumn_zero {R : Type*} [Zero R] [One R] {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (i : Fin (N + 1)) :
    prependFirstBasisColumn H i 0 = if i = 0 then 1 else 0 :=
  rfl

@[simp]
theorem prependFirstBasisColumn_succ {R : Type*} [Zero R] [One R] {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (i j : Fin (N + 1)) :
    prependFirstBasisColumn H i j.succ = H i j :=
  rfl

/-- Prepending the first standard-basis column preserves rectangular total
nonnegativity. -/
protected theorem IsTotallyNonneg.prependFirstBasisColumn
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) R}
    (hH : H.IsTotallyNonneg) :
    (prependFirstBasisColumn H).IsTotallyNonnegRect := by
  intro q rows cols hrows hcols
  cases q with
  | zero => simp
  | succ q =>
    by_cases hc0 : cols 0 = 0
    · by_cases hr0 : rows 0 = 0
      · have hne (j : Fin q) : cols j.succ ≠ 0 := (hc0 ▸ hcols (Fin.succ_pos j)).ne'
        have hrne (i : Fin q) : rows i.succ ≠ 0 := (hr0 ▸ hrows (Fin.succ_pos i)).ne'
        choose cols' hcols' using fun j => Fin.exists_succ_eq.2 (hne j)
        have hmono : StrictMono cols' := fun i j hij =>
          Fin.succ_lt_succ_iff.1 (by rw [hcols', hcols']; exact hcols (Fin.succ_lt_succ_iff.2 hij))
        have htail : ((prependFirstBasisColumn H).submatrix rows cols).submatrix Fin.succ
            Fin.succ = H.submatrix (fun i => rows i.succ) cols' := by
          ext i j
          simp [← hcols' j]
        rw [det_succ_column_zero, Fin.sum_univ_succ]
        simpa [hc0, hr0, hrne, htail] using
          hH (fun i j hij => hrows (Fin.succ_lt_succ_iff.2 hij)) hmono
      · rw [det_eq_zero_of_column_eq_zero 0 fun i => ?_]
        have : rows i ≠ 0 := fun hi =>
          hr0 (Fin.le_zero_iff.1 (hi ▸ hrows.monotone (Fin.zero_le i)))
        simp [hc0, this]
    · have hne (j) : cols j ≠ 0 := fun hj =>
        hc0 (Fin.le_zero_iff.1 (hj ▸ hcols.monotone (Fin.zero_le j)))
      choose cols' hcols' using fun j => Fin.exists_succ_eq.2 (hne j)
      have : (prependFirstBasisColumn H).submatrix rows cols = H.submatrix rows cols' := by
        ext i j
        simp [← hcols' j]
      rw [this]
      exact hH hrows fun i j hij => Fin.succ_lt_succ_iff.1 (by rw [hcols', hcols']; exact hcols hij)

/-- Adjoin a scalar first row above a matrix with a prepended first
standard-basis column. -/
def sourceStep {R : Type*} [Zero R] [One R] {N : ℕ} (δ : R)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) R :=
  Fin.cases (Fin.cases δ fun _ => 0) (prependFirstBasisColumn H)

@[simp]
theorem sourceStep_zero_zero {R : Type*} [Zero R] [One R] {N : ℕ} (δ : R)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    sourceStep δ H 0 0 = δ :=
  rfl

@[simp]
theorem sourceStep_zero_succ {R : Type*} [Zero R] [One R] {N : ℕ} (δ : R)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (j : Fin (N + 1)) :
    sourceStep δ H 0 j.succ = 0 :=
  rfl

@[simp]
theorem sourceStep_succ_zero {R : Type*} [Zero R] [One R] {N : ℕ} (δ : R)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (i : Fin (N + 1)) :
    sourceStep δ H i.succ 0 = if i = 0 then 1 else 0 :=
  rfl

@[simp]
theorem sourceStep_succ_succ {R : Type*} [Zero R] [One R] {N : ℕ} (δ : R)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (i j : Fin (N + 1)) :
    sourceStep δ H i.succ j.succ = H i j :=
  rfl

/-- Adjoin an isolated first coordinate with value one to a square matrix. -/
def isolateFirstCoordinate {R : Type*} [Zero R] [One R] {N : ℕ}
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) R :=
  Fin.cases (Fin.cases 1 fun _ => 0)
    (fun i => Fin.cases 0 (G i))

@[simp]
theorem isolateFirstCoordinate_zero_zero {R : Type*} [Zero R] [One R]
    {N : ℕ} (G : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
    isolateFirstCoordinate G 0 0 = 1 :=
  rfl

@[simp]
theorem isolateFirstCoordinate_zero_succ {R : Type*} [Zero R] [One R]
    {N : ℕ} (G : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (j : Fin (N + 1)) :
    isolateFirstCoordinate G 0 j.succ = 0 :=
  rfl

@[simp]
theorem isolateFirstCoordinate_succ_zero {R : Type*} [Zero R] [One R]
    {N : ℕ} (G : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (i : Fin (N + 1)) :
    isolateFirstCoordinate G i.succ 0 = 0 :=
  rfl

@[simp]
theorem isolateFirstCoordinate_succ_succ {R : Type*} [Zero R] [One R]
    {N : ℕ} (G : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (i j : Fin (N + 1)) :
    isolateFirstCoordinate G i.succ j.succ = G i j :=
  rfl

/-- Isolating a first coordinate with value one preserves total
nonnegativity. -/
protected theorem IsTotallyNonneg.isolateFirstCoordinate
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {G : Matrix (Fin (N + 1)) (Fin (N + 1)) R}
    (hG : G.IsTotallyNonneg) :
    (isolateFirstCoordinate G).IsTotallyNonneg := by
  apply IsTotallyNonneg.of_zero_border (isolateFirstCoordinate G)
  · intro j
    rfl
  · intro i
    rfl
  · simp
  · have htrail :
        (isolateFirstCoordinate G).submatrix Fin.succ Fin.succ = G := by
      ext i j
      rfl
    rwa [htrail]

/-- A nonnegative scalar source step over a nonempty totally nonnegative
matrix is totally nonnegative. -/
protected theorem IsTotallyNonneg.sourceStep
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) R}
    (hH : H.IsTotallyNonneg) {δ : R} (hδ : 0 ≤ δ) :
    (sourceStep δ H).IsTotallyNonneg := by
  have lower {m : ℕ} (f g : Fin m → Fin (N + 2)) (hf : StrictMono f)
      (hg : StrictMono g) (hne : ∀ i, f i ≠ 0) :
      0 ≤ ((sourceStep δ H).submatrix f g).det := by
    let u := fun i => (f i).pred (hne i)
    have hu : StrictMono u := fun _ _ h => Fin.pred_lt_pred_iff.mpr (hf h)
    have he : f = Fin.succ ∘ u := funext fun i => (Fin.succ_pred _ _).symm
    rw [he]
    exact hH.prependFirstBasisColumn hu hg
  intro q rows cols hrows hcols
  obtain _ | q := q
  · simp
  by_cases hr : rows 0 = 0
  · have hzero (j : Fin q) : (sourceStep δ H).submatrix rows cols 0 j.succ = 0 := by
      have hj : cols j.succ ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) (hcols j.succ_pos)).ne'
      rw [submatrix_apply, hr, ← Fin.succ_pred _ hj]
      rfl
    rw [det_eq_firstEntry_mul_det_trailing _ hzero]
    apply mul_nonneg
    · rw [submatrix_apply, hr]
      rcases Fin.eq_zero_or_eq_succ (cols 0) with h | ⟨j, h⟩
      · rw [h]
        exact hδ
      · rw [h]
        exact le_rfl
    · exact lower (rows ∘ Fin.succ) (cols ∘ Fin.succ)
        (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ)
        fun i => (lt_of_le_of_lt (Fin.zero_le _) (hrows i.succ_pos)).ne'
  · exact lower rows cols hrows hcols fun i hi =>
      hr (Fin.le_zero_iff.mp (by simpa [hi] using hrows.monotone (Fin.zero_le i)))

end Matrix
