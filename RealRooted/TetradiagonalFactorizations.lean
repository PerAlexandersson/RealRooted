module

public import RealRooted.MatrixInterlacing.ThreeBidiagonalProduction
import RealRooted.TetradiagonalProducts
public import RealRooted.TetradiagonalContinuants
import Mathlib.Tactic

/-!
# Finite and uniform tetradiagonal factorization criteria

The matrix and scalar interfaces in Sections 2--5 of the unpublished manuscript
`four-term-factorization-criterion.md` (RealRooted issue #2102) agree, both on
one finite section and for compatible factor sequences in every dimension.
-/

public section

noncomputable section

namespace RealRooted

/-- Finite coefficient equations and a split of the visible lower entries give
the lower-lower-upper matrix identity, without assumptions beyond the section. -/
theorem tetradiagonalMatrix_eq_threeBidiagonalProduction_of_coefficients
    {d s t ell m u a b : ℕ → ℝ} (N : ℕ) (hm0 : m 0 = 0)
    (hd0 : 0 < N → d 0 = u 0)
    (hd : ∀ i, i + 1 < N → d (i + 1) = u (i + 1) + ell i)
    (hs : ∀ i, i + 1 < N → s (i + 1) = ell i * u i + m i)
    (ht : ∀ i, i + 2 < N → t (i + 2) = m (i + 1) * u i)
    (hab : IsNonnegativeLowerSplitOn ell m a b (N - 1)) :
    tetradiagonalMatrix d s t N =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N := by
  ext i j
  rw [Matrix.threeBidiagonalProduction_apply]
  simp only [tetradiagonalMatrix, Matrix.bandedLowerHessenberg_apply]
  split_ifs with hdiag hsuper hsub htwo
  · cases hi : i.val with
    | zero => simp [Matrix.threeBidiagonalDiag, hd0 (by have := i.isLt; lia)]
    | succ k =>
        have hk : k < N - 1 := by have := i.isLt; lia
        simp only [Matrix.threeBidiagonalDiag, one_mul, mul_one, (hab.1 k hk).2.2]
        exact hd k (by have := i.isLt; lia)
  · norm_num
  · have hj : j.val < N - 1 := by have := i.isLt; lia
    rw [hsub, hs j.val (by have := i.isLt; lia)]
    cases hjv : j.val with
    | zero => simp [hm0, Matrix.threeBidiagonalSub, (hab.1 0 (by lia)).2.2]
    | succ k =>
        simp only [Matrix.threeBidiagonalSub, one_mul, mul_one,
          (hab.1 (k + 1) (by lia)).2.2, hab.2 k (by lia)]
  · rw [htwo, ht j.val (by have := i.isLt; lia), hab.2 j.val (by have := i.isLt; lia)]
  · rfl

/-- A split on the lower entries visible in one section gives its matrix
factorization. There is no assumption on lower entries outside this section. -/
theorem IsPositivePivotReconstruction.matrix_eq_of_splitOn
    {d s t ell m u a b : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstruction d s t ell m u)
    (hab : IsNonnegativeLowerSplitOn ell m a b (N - 1)) :
    tetradiagonalMatrix d s t N =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N := by
  obtain ⟨hd0, hm0, hd, hs, ht⟩ := positivePivotReconstruction_coefficients h
  exact tetradiagonalMatrix_eq_threeBidiagonalProduction_of_coefficients N hm0
    (fun _ => hd0) (fun i _ => hd i) (fun i _ => hs i) (fun i _ => ht i) hab

/-- Reading the diagonal and second lower band of a finite matrix product
recovers its lower split whenever the upper pivots are positive. -/
theorem nonnegativeLowerSplitOn_of_matrix_eq {d s t ell m u a b : ℕ → ℝ} {N : ℕ}
    (hu : ∀ i, i < N → 0 < u i)
    (hd : ∀ i, i + 1 < N → d (i + 1) = u (i + 1) + ell i)
    (ht : ∀ i, i + 2 < N → t (i + 2) = m (i + 1) * u i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : tetradiagonalMatrix d s t N =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) :
    IsNonnegativeLowerSplitOn ell m a b (N - 1) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i + 1 < N := by lia
    have he' := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ =>
      M ⟨i + 1, hi'⟩ ⟨i + 1, hi'⟩) he
    rw [Matrix.threeBidiagonalProduction_diag_succ] at he'
    simp only [tetradiagonalMatrix, Matrix.bandedLowerHessenberg_apply,
      ↓reduceIte, one_mul, mul_one] at he'
    refine ⟨ha i, hb i, ?_⟩
    linarith [hd i (by lia)]
  · intro i hi
    have hi' : i + 2 < N := by lia
    have he' := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ =>
      M ⟨i + 2, hi'⟩ ⟨i, by lia⟩) he
    rw [Matrix.threeBidiagonalProduction_sub_two] at he'
    have hent : tetradiagonalMatrix d s t N ⟨i + 2, hi'⟩ ⟨i, by lia⟩ = t (i + 2) := by
      simp [tetradiagonalMatrix]
      lia
    rw [hent, ht i (by lia)] at he'
    exact (mul_right_cancel₀ (hu i (by lia)).ne' he').symm

/-- On one finite section, nonnegative factor weights solve the matrix equation
exactly when they solve the scalar lower-split equations on its visible prefix. -/
theorem IsPositivePivotReconstruction.matrix_eq_iff_splitOn
    {d s t ell m u a b : ℕ → ℝ} (h : IsPositivePivotReconstruction d s t ell m u)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (N : ℕ) :
    tetradiagonalMatrix d s t N =
        Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N ↔
      IsNonnegativeLowerSplitOn ell m a b (N - 1) := by
  obtain ⟨_, _, hd, _, ht⟩ := positivePivotReconstruction_coefficients h
  exact ⟨nonnegativeLowerSplitOn_of_matrix_eq (fun i _ => h.1 i)
    (fun i _ => hd i) (fun i _ => ht i) ha hb, h.matrix_eq_of_splitOn⟩

/-- With compatible factor sequences, the uniform matrix equation is precisely
the uniform scalar split. -/
theorem IsPositivePivotReconstruction.matrix_eq_iff_split
    {d s t ell m u a b : ℕ → ℝ} (h : IsPositivePivotReconstruction d s t ell m u)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∀ N, tetradiagonalMatrix d s t N =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) ↔
      IsNonnegativeLowerSplit ell m a b := by
  constructor
  · intro he
    refine ⟨ha, hb, ?_, ?_⟩
    · intro i
      exact (((h.matrix_eq_iff_splitOn ha hb (i + 2)).mp (he (i + 2))).1 i (by lia)).2.2
    · intro i
      exact ((h.matrix_eq_iff_splitOn ha hb (i + 3)).mp (he (i + 3))).2 i (by lia)
  · intro hab N
    exact h.matrix_eq_threeBidiagonalProduction hab N

/-- Once positive-pivot elimination exists, the canonical algorithm is an exact
criterion for a compatible nonnegative lower-lower-upper factorization. -/
theorem IsPositivePivotReconstruction.exists_factorization_iff
    {d s t ell m u : ℕ → ℝ} (h : IsPositivePivotReconstruction d s t ell m u)
    (hm : ∀ i, 0 ≤ m i) :
    (∃ a b, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      ∀ N, tetradiagonalMatrix d s t N =
        Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) ↔
      CanonicalLowerSplitSucceeds ell m := by
  rw [canonicalLowerSplitSucceeds_iff hm]
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    exact ⟨a, b, (h.matrix_eq_iff_split ha hb).mp he⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, hab.1, hab.2.1, (h.matrix_eq_iff_split hab.1 hab.2.1).mpr hab⟩

/-- A compatible unit-lower-lower-upper factorization recovers the unique
positive-pivot elimination. The recovered second lower band is zero at index zero. -/
theorem positivePivotReconstruction_of_factorization {d s t a b u : ℕ → ℝ}
    (hu : ∀ i, 0 < u i)
    (he : ∀ N, tetradiagonalMatrix d s t N =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) :
    IsPositivePivotReconstruction d s t (fun i => a i + b i)
      (fun i => if i = 0 then 0 else a i * b (i - 1)) u := by
  have hd0 : d 0 = u 0 := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) (he 1)
    simpa [tetradiagonalMatrix, Matrix.threeBidiagonalProduction_zero_zero] using h
  have hd (i : ℕ) : d (i + 1) = u (i + 1) + (a i + b i) := by
    have h := congrArg (fun M : Matrix (Fin (i + 2)) (Fin (i + 2)) ℝ =>
      M ⟨i + 1, by lia⟩ ⟨i + 1, by lia⟩) (he (i + 2))
    rw [Matrix.threeBidiagonalProduction_diag_succ] at h
    simpa [tetradiagonalMatrix] using h
  have hs (i : ℕ) : s (i + 1) = (a i + b i) * u i +
      (if i = 0 then 0 else a i * b (i - 1)) := by
    have h := congrArg (fun M : Matrix (Fin (i + 2)) (Fin (i + 2)) ℝ =>
      M ⟨i + 1, by lia⟩ ⟨i, by lia⟩) (he (i + 2))
    rw [Matrix.threeBidiagonalProduction_apply] at h
    cases i <;> simpa [tetradiagonalMatrix, Matrix.threeBidiagonalSub] using h
  have ht (i : ℕ) : t (i + 2) = a (i + 1) * b i * u i := by
    have h := congrArg (fun M : Matrix (Fin (i + 3)) (Fin (i + 3)) ℝ =>
      M ⟨i + 2, by lia⟩ ⟨i, by lia⟩) (he (i + 3))
    rw [Matrix.threeBidiagonalProduction_sub_two] at h
    simpa [tetradiagonalMatrix, show i ≠ i + 2 + 1 by lia] using h
  refine ⟨hu, hd0.symm, by simp, ?_, ?_, ?_⟩
  · intro i
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    exact (eq_div_iff (hu i).ne').mpr (ht i).symm
  · intro i
    apply (eq_div_iff (hu i).ne').mpr
    linarith [hs i]
  · intro i
    linarith [hd i]

/-- The complete uniform coefficient criterion: compatible nonnegative lower
factors and positive upper pivots exist exactly when positive-pivot reconstruction
and the zero-aware canonical lower split succeed. This characterizes the specified
factorization class, rather than all real-rooted recurrences. -/
theorem exists_tetradiagonalFactorization_iff (d s t : ℕ → ℝ) :
    (∃ a b u, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 < u i) ∧
      ∀ N, tetradiagonalMatrix d s t N =
        Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) ↔
      ∃ ell m u, IsPositivePivotReconstruction d s t ell m u ∧
        (∀ i, 0 ≤ m i) ∧ CanonicalLowerSplitSucceeds ell m := by
  constructor
  · rintro ⟨a, b, u, ha, hb, hu, he⟩
    let ell i := a i + b i
    let m i := if i = 0 then 0 else a i * b (i - 1)
    have hm (i : ℕ) : 0 ≤ m i := by
      dsimp only [m]
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (ha i) (hb (i - 1))
    have hab : IsNonnegativeLowerSplit ell m a b := by
      refine ⟨ha, hb, fun _ => rfl, ?_⟩
      intro i
      simp [m]
    exact ⟨ell, m, u, positivePivotReconstruction_of_factorization hu he, hm,
      (canonicalLowerSplitSucceeds_iff hm).mpr ⟨a, b, hab⟩⟩
  · rintro ⟨ell, m, u, h, hm, hcanon⟩
    obtain ⟨a, b, ha, hb, he⟩ := h.exists_factorization_iff hm |>.mpr hcanon
    exact ⟨a, b, u, ha, hb, h.1, he⟩

end RealRooted
