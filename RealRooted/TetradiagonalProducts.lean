module

public import RealRooted.MatrixInterlacing.ThreeBidiagonalProduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Matrix products and pivots for tetradiagonal reconstruction

We identify the finite products in the unpublished manuscript
`four-term-factorization-criterion.md`, Sections 2--4 (RealRooted issue #2102).
The lower-band indices follow `IsPositivePivotReconstruction`: `ell 0` is the
entry in row one, and `m 0 = 0` is the boundary value.
-/

@[expose] public section

noncomputable section

namespace RealRooted

/-- The unit lower matrix with two subdiagonals used in tetradiagonal elimination. -/
def lowerTwoBandMatrix (ell m : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.bandedLowerHessenberg (fun _ => 1)
    (fun i => ell (i - 1)) (fun i => m (i - 1)) 0 n

private theorem lowerTwoBandMatrix_mul_upper_zero (ell m u : ℕ → ℝ)
    (n : ℕ) (i : Fin (n + 1)) :
    (lowerTwoBandMatrix ell m (n + 1) *
      Matrix.upperBidiagonalFin (n + 1) u (fun _ => 1)) i 0 =
      lowerTwoBandMatrix ell m (n + 1) i 0 * u 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [Matrix.upperBidiagonalFin_apply, hj, hv]
  · simp

private theorem lowerTwoBandMatrix_mul_upper_succ (ell m u : ℕ → ℝ)
    {n j : ℕ} (hj : j + 1 < n) (i : Fin n) :
    (lowerTwoBandMatrix ell m n * Matrix.upperBidiagonalFin n u (fun _ => 1))
        i ⟨j + 1, hj⟩ =
      lowerTwoBandMatrix ell m n i ⟨j + 1, hj⟩ * u (j + 1) +
        lowerTwoBandMatrix ell m n i ⟨j, by lia⟩ := by
  rw [Matrix.mul_apply]
  have he (k : Fin n) :
      lowerTwoBandMatrix ell m n i k *
          Matrix.upperBidiagonalFin n u (fun _ => 1) k ⟨j + 1, hj⟩ =
        (if k = ⟨j + 1, hj⟩ then lowerTwoBandMatrix ell m n i k * u (j + 1)
          else 0) + (if k = ⟨j, by lia⟩ then lowerTwoBandMatrix ell m n i k else 0) := by
    simp only [Matrix.upperBidiagonalFin_apply, Fin.ext_iff]
    split_ifs <;> simp_all
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

/-- Multiplication of the lower two-band matrix by the unit-superdiagonal upper
factor gives exactly the reconstructed bands, including the first-column boundary. -/
theorem lowerTwoBandMatrix_mul_upper (ell m u : ℕ → ℝ) (hm : m 0 = 0) (n : ℕ) :
    lowerTwoBandMatrix ell m n * Matrix.upperBidiagonalFin n u (fun _ => 1) =
      tetradiagonalMatrix
        (fun i => if i = 0 then u 0 else u i + ell (i - 1))
        (fun i => ell (i - 1) * u (i - 1) + m (i - 1))
        (fun i => m (i - 1) * u (i - 2)) n := by
  ext i j
  rcases j with ⟨j, hj⟩
  cases j with
  | zero =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
          simp only [Fin.mk_zero]
          rw [lowerTwoBandMatrix_mul_upper_zero]
          simp only [lowerTwoBandMatrix, tetradiagonalMatrix,
            Matrix.bandedLowerHessenberg_apply, Fin.val_zero]
          split_ifs <;> grind
  | succ j =>
      rw [lowerTwoBandMatrix_mul_upper_succ ell m u hj]
      simp only [lowerTwoBandMatrix, tetradiagonalMatrix,
        Matrix.bandedLowerHessenberg_apply]
      split_ifs <;> grind

/-- The finite coefficient equations imply `H = B U`; only coefficients visible
in the section are required. The index-zero second-band value is the LU convention. -/
theorem tetradiagonalMatrix_eq_lowerTwoBand_mul_upper {d s t ell m u : ℕ → ℝ}
    (N : ℕ) (hm0 : m 0 = 0) (hd0 : 0 < N → d 0 = u 0)
    (hd : ∀ i, i + 1 < N → d (i + 1) = u (i + 1) + ell i)
    (hs : ∀ i, i + 1 < N → s (i + 1) = ell i * u i + m i)
    (ht : ∀ i, i + 2 < N → t (i + 2) = m (i + 1) * u i) :
    tetradiagonalMatrix d s t N =
      lowerTwoBandMatrix ell m N * Matrix.upperBidiagonalFin N u (fun _ => 1) := by
  rw [lowerTwoBandMatrix_mul_upper ell m u hm0]
  ext i j
  simp only [tetradiagonalMatrix, Matrix.bandedLowerHessenberg_apply]
  by_cases hij : i.val = j.val
  · simp only [ite_eq_left hij]
    cases hi : i.val with
    | zero => simpa only [hi, ↓reduceIte] using hd0 (by have := i.isLt; lia)
    | succ k =>
        simpa only [hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] using hd k (by have := i.isLt; lia)
  · simp only [ite_eq_right hij]
    split_ifs with hsuper hsub htwo
    · rfl
    · rw [hsub, Nat.add_sub_cancel]
      exact hs j.val (by have := i.isLt; lia)
    · rw [htwo]
      have hfirst : j.val + 2 - 1 = j.val + 1 := by lia
      have hsecond : j.val + 2 - 2 = j.val := by lia
      simpa only [hfirst, hsecond] using ht j.val (by have := i.isLt; lia)
    · rfl

/-- The positive-pivot scalar reconstruction is the finite matrix identity `H = B U`. -/
theorem IsPositivePivotReconstruction.matrix_eq {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u) (n : ℕ) :
    tetradiagonalMatrix d s t n =
      lowerTwoBandMatrix ell m n * Matrix.upperBidiagonalFin n u (fun _ => 1) := by
  obtain ⟨hd0, hm0, hd, hs, ht⟩ := positivePivotReconstruction_coefficients h
  exact tetradiagonalMatrix_eq_lowerTwoBand_mul_upper n hm0 (fun _ => hd0)
    (fun i _ => hd i) (fun i _ => hs i) (fun i _ => ht i)

/-- Splitting the two lower bands is precisely multiplication of the two unit
lower bidiagonal sections. The equation for `m 0` is a separate boundary condition. -/
theorem IsNonnegativeLowerSplit.matrix_eq {ell m a b : ℕ → ℝ}
    (h : IsNonnegativeLowerSplit ell m a b) (n : ℕ) :
    lowerTwoBandMatrix ell m n =
      Matrix.lowerBidiagonalFin n (fun _ => 1) a *
        Matrix.lowerBidiagonalFin n (fun _ => 1) b := by
  have hu : Matrix.upperBidiagonalFin n (fun _ => (1 : ℝ)) (fun _ => 0) = 1 := by
    ext i j
    simp [Matrix.upperBidiagonalFin_apply, Matrix.one_apply]
  have he := Matrix.threeBidiagonalProduction_apply
    (fun _ => (1 : ℝ)) a (fun _ => 1) b (fun _ => 1) (fun _ => 0)
  ext i j
  have he' := he n i j
  simp only [Matrix.threeBidiagonalProduction, hu, mul_one] at he'
  rw [he']
  simp only [lowerTwoBandMatrix, Matrix.bandedLowerHessenberg_apply]
  split_ifs with hdiag hsuper hsub htwo
  · cases i.val <;> simp [Matrix.threeBidiagonalDiag]
  · simp
  · cases hj : j.val with
    | zero => simpa [Matrix.threeBidiagonalSub, hj, hsub] using (h.2.2.1 0).symm
    | succ k =>
        simp [Matrix.threeBidiagonalSub, hj, hsub, ← h.2.2.1]
  · rw [show i.val - 1 = j.val + 1 by lia]
    simpa using (h.2.2.2 j.val).symm
  · rfl

/-- Scalar reconstruction and a successful lower split supply every finite
lower-lower-upper factorization with the same factor sequences. -/
theorem IsPositivePivotReconstruction.matrix_eq_threeBidiagonalProduction
    {d s t ell m u a b : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u)
    (hab : IsNonnegativeLowerSplit ell m a b) (n : ℕ) :
    tetradiagonalMatrix d s t n =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) n := by
  rw [h.matrix_eq n, hab.matrix_eq n]
  rfl

/-- The unit lower factor has determinant one in every dimension. -/
theorem det_lowerTwoBandMatrix (ell m : ℕ → ℝ) (n : ℕ) :
    (lowerTwoBandMatrix ell m n).det = 1 := by
  have htri : (lowerTwoBandMatrix ell m n).IsLowerTriangular := by
    intro i j hij
    have hv : i.val < j.val := hij
    simp only [lowerTwoBandMatrix, Matrix.bandedLowerHessenberg_apply]
    split_ifs <;> lia
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [lowerTwoBandMatrix]

/-- The determinant of a lower-two-band times upper-bidiagonal product depends
only on the upper diagonal. -/
theorem det_lowerTwoBand_mul_upper (ell m u : ℕ → ℝ) (n : ℕ) :
    (lowerTwoBandMatrix ell m n * Matrix.upperBidiagonalFin n u (fun _ => 1)).det =
      ∏ i ∈ Finset.range n, u i := by
  rw [Matrix.det_mul, det_lowerTwoBandMatrix, one_mul,
    Matrix.det_of_isUpperTriangular (Matrix.upperBidiagonalFin_blockTriangular n u _)]
  simpa only [Matrix.upperBidiagonalFin_apply, ↓reduceIte] using
    Fin.prod_univ_eq_prod_range u n

/-- The determinant of the reconstructed section is the product of its upper pivots. -/
theorem IsPositivePivotReconstruction.det_eq_prod {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u) (n : ℕ) :
    (tetradiagonalMatrix d s t n).det = ∏ i ∈ Finset.range n, u i := by
  rw [h.matrix_eq, det_lowerTwoBand_mul_upper]

/-- Every reconstructed leading determinant is strictly positive, including dimension zero. -/
theorem IsPositivePivotReconstruction.det_pos {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u) (n : ℕ) :
    0 < (tetradiagonalMatrix d s t n).det := by
  rw [h.det_eq_prod]
  exact Finset.prod_pos fun i _ => h.1 i

/-- The signed constant term of the recurrence is the leading determinant. -/
theorem det_tetradiagonalMatrix_eq_eval_zero (d s t : ℕ → ℝ) (n : ℕ) :
    (tetradiagonalMatrix d s t n).det =
      (-1) ^ n * (tetradiagonalPolynomial d s t n).eval 0 := by
  rw [tetradiagonalPolynomial_eq_charpoly, Matrix.det_eq_sign_charpoly_coeff]
  simp only [Fintype.card_fin, Polynomial.coeff_zero_eq_eval_zero]

/-- Upper pivots are successive leading-determinant ratios. -/
theorem IsPositivePivotReconstruction.pivot_eq_det_ratio {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u) (n : ℕ) :
    u n = (tetradiagonalMatrix d s t (n + 1)).det /
      (tetradiagonalMatrix d s t n).det := by
  rw [h.det_eq_prod, h.det_eq_prod, Finset.prod_range_succ]
  exact (mul_div_cancel_left₀ (u n) (Finset.prod_pos fun i _ => h.1 i).ne').symm

/-- The pivot-ratio identity expressed using only the recurrence polynomials. -/
theorem IsPositivePivotReconstruction.pivot_eq_eval_ratio {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u) (n : ℕ) :
    u n = ((-1) ^ (n + 1) * (tetradiagonalPolynomial d s t (n + 1)).eval 0) /
      ((-1) ^ n * (tetradiagonalPolynomial d s t n).eval 0) := by
  simpa only [det_tetradiagonalMatrix_eq_eval_zero] using h.pivot_eq_det_ratio n

/-- A nonpositive initial pivot rejects this nonsingular factorization certificate.
It makes no assertion about real-rootedness of the recurrence. -/
theorem not_isPositivePivotReconstruction_of_nonpos {d s t ell m u : ℕ → ℝ}
    (hd : d 0 ≤ 0) : ¬ IsPositivePivotReconstruction d s t ell m u := by
  intro h
  have hu := h.1 0
  rw [h.2.1] at hu
  exact (not_lt_of_ge hd) hu

end RealRooted
