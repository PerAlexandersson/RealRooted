module

public import RealRooted.EulerBidiagonal.VaryingRows
public import RealRooted.PFPolynomial
public import RealRooted.SimpleRoots
import RealRooted.EulerBidiagonal.Preservation
import RealRooted.QuadraticRoot

/-!
# Moving Euler-square rows: the sharp range `c ≥ -2`

For a real parameter `c`, the moving Euler-square rows are
`P 0 = 1`, `P (n + 1) = ((θ + n + c) ^ 2 + X) P n`, with `θ = X d/dX`; coefficientwise
`p (n + 1) k = (n + k + c) ^ 2 p n k + p n (k - 1)`.  They are the varying-parameter Euler
bidiagonal rows `rowsVar` with both parameters equal to `n + c` at step `n`.  Every row is
monic of degree `n` with nonnegative coefficients, for every real `c`.

* `forall_isPFPolynomial_movingSquareRows_iff`: all rows are Pólya frequency if and only if
  `c ≥ -2` (issue #2330, Theorem 3).  Necessity comes from row two, whose discriminant is
  `4 (c + 2) (2 c ^ 2 + 3 c + 2)` (`movingSquare_discrim`).  Sufficiency is an induction with
  `IsPFPolynomial.eulerBidiagonal_step` once `n + c > 0`; the only step with a zero parameter
  is `c = -2`, `n = 2`, handled by the explicit seed `P 3 = X (X ^ 2 + 8 X + 8)`.
* The theorem does not assert consecutive interlacing: at `c = -2` the root `-4` of `P 1` lies
  outside the double root `-2` of `P 2` (`not_strictInterl_movingSquareRows_neg_two`).
* For `c > 0` every row has simple negative roots and consecutive rows strictly interlace
  without common roots (`isNegativeSimple_movingSquareRows`,
  `strictInterl_movingSquareRows_succ`).
* At `c = 0`, `P (n + 1) = X · P' n` for the rows `P'` at `c = 2`
  (`movingSquareRows_zero_succ`, via `step_X_mul`), so every positive-index row has a simple
  zero root and otherwise simple negative roots (`isSimpleRealRooted_movingSquareRows_zero`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.EulerBidiagonal

/-- The moving Euler-square rows of issue #2330: `P 0 = 1` and
`P (n + 1) = ((θ + n + c) ^ 2 + X) P n`, the Euler bidiagonal rows with both parameters
equal to `n + c` at step `n`. -/
def movingSquareRows (c : ℝ) : ℕ → ℝ[X] :=
  rowsVar (fun n => n + c) (fun n => n + c)

/-- The zeroth moving Euler-square row is `1`. -/
@[simp] theorem movingSquareRows_zero (c : ℝ) : movingSquareRows c 0 = 1 := rfl

/-- The moving Euler-square recurrence `P (n + 1) = ((θ + n + c) ^ 2 + X) P n`. -/
theorem movingSquareRows_succ (c : ℝ) (n : ℕ) :
    movingSquareRows c (n + 1) = step (n + c) (n + c) (movingSquareRows c n) := rfl

/-- The coefficient recurrence `p (n + 1) k = (n + k + c) ^ 2 p n k + p n (k - 1)`. -/
theorem coeff_movingSquareRows_succ (c : ℝ) (n k : ℕ) :
    (movingSquareRows c (n + 1)).coeff k =
      ((n : ℝ) + k + c) ^ 2 * (movingSquareRows c n).coeff k +
        if k = 0 then 0 else (movingSquareRows c n).coeff (k - 1) := by
  rw [movingSquareRows_succ, coeff_step]
  ring

/-- Every moving Euler-square row has nonnegative coefficients, for every real `c`. -/
theorem hasNonnegCoeffs_movingSquareRows (c : ℝ) (n : ℕ) :
    HasNonnegCoeffs (movingSquareRows c n) := by
  induction n with
  | zero => simpa using hasNonnegCoeffs_one
  | succ n ih =>
      intro k
      rw [coeff_movingSquareRows_succ]
      split_ifs
      · simpa using mul_nonneg (sq_nonneg _) (ih k)
      · exact add_nonneg (mul_nonneg (sq_nonneg _) (ih k)) (ih _)

private theorem coeff_movingSquareRows_self_and_gt (c : ℝ) (n : ℕ) :
    (movingSquareRows c n).coeff n = 1 ∧
      ∀ k, n < k → (movingSquareRows c n).coeff k = 0 := by
  induction n with
  | zero => exact ⟨by simp, fun k hk => by simp [coeff_one, hk.ne']⟩
  | succ n ih =>
      refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_movingSquareRows_succ, ih.2 _ (by lia)]
        simpa using ih.1
      · rw [coeff_movingSquareRows_succ, ih.2 _ (by lia)]
        split_ifs
        · simp
        · rw [ih.2 (k - 1) (by lia)]
          simp

/-- The `n`-th moving Euler-square row has degree `n`. -/
theorem natDegree_movingSquareRows (c : ℝ) (n : ℕ) :
    (movingSquareRows c n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (coeff_movingSquareRows_self_and_gt c n).2)
    (by simp [(coeff_movingSquareRows_self_and_gt c n).1])

/-- Every moving Euler-square row is monic. -/
theorem monic_movingSquareRows (c : ℝ) (n : ℕ) : (movingSquareRows c n).Monic := by
  rw [Monic, leadingCoeff, natDegree_movingSquareRows]
  exact (coeff_movingSquareRows_self_and_gt c n).1

/-- The first moving Euler-square row is `X + c ^ 2`. -/
theorem movingSquareRows_one (c : ℝ) : movingSquareRows c 1 = X + C (c ^ 2) := by
  rw [movingSquareRows_succ, movingSquareRows_zero, step_eq_second_derivative]
  simp only [derivative_one, derivative_zero, mul_zero, add_zero, mul_one]
  simp only [Nat.cast_zero, zero_add, map_mul, map_pow]
  ring

/-- The second moving Euler-square row is
`X ^ 2 + (c ^ 2 + (c + 2) ^ 2) X + c ^ 2 (c + 1) ^ 2`. -/
theorem movingSquareRows_two (c : ℝ) :
    movingSquareRows c 2 =
      X ^ 2 + C (c ^ 2 + (c + 2) ^ 2) * X + C (c ^ 2 * (c + 1) ^ 2) := by
  rw [movingSquareRows_succ, movingSquareRows_one, step_eq_second_derivative]
  simp only [derivative_add, derivative_X, derivative_C, derivative_one, add_zero, mul_zero,
    mul_one]
  simp only [Nat.cast_one, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- Discriminant identity (7) of issue #2330 for the second row. -/
theorem movingSquare_discrim (c : ℝ) :
    (c ^ 2 + (c + 2) ^ 2) ^ 2 - 4 * (c ^ 2 * (c + 1) ^ 2) =
      4 * (c + 2) * (2 * c ^ 2 + 3 * c + 2) := by
  ring

/-- The second discriminant factor is positive: `8 (2 c ^ 2 + 3 c + 2) = (4 c + 3) ^ 2 + 7`. -/
private theorem discrim_factor_pos (c : ℝ) : 0 < 2 * c ^ 2 + 3 * c + 2 := by
  nlinarith [sq_nonneg (4 * c + 3)]

/-- The second moving Euler-square row is real-rooted exactly when `c ≥ -2`. -/
theorem splits_movingSquareRows_two_iff (c : ℝ) :
    (movingSquareRows c 2).Splits ↔ -2 ≤ c := by
  rw [movingSquareRows_two, monicQuadraticPoly_splits_iff_discrim_nonneg, movingSquare_discrim]
  have hq := discrim_factor_pos c
  constructor
  · intro h
    by_contra hc
    nlinarith
  · intro hc
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq.le

/-- Row-two necessity: if the second row is Pólya frequency, then `c ≥ -2`. -/
theorem neg_two_le_of_isPFPolynomial_movingSquareRows_two {c : ℝ}
    (h : IsPFPolynomial (movingSquareRows c 2)) : -2 ≤ c :=
  (splits_movingSquareRows_two_iff c).1 h.splits

/-- For `c < -2` the second row is not Pólya frequency. -/
theorem not_isPFPolynomial_movingSquareRows_two {c : ℝ} (hc : c < -2) :
    ¬ IsPFPolynomial (movingSquareRows c 2) :=
  fun h => absurd (neg_two_le_of_isPFPolynomial_movingSquareRows_two h) (not_le.2 hc)

/-- At `c = -2` the first row is `X + 4`. -/
theorem movingSquareRows_neg_two_one : movingSquareRows (-2) 1 = X + C 4 := by
  rw [movingSquareRows_one]
  norm_num

private theorem movingSquareRows_neg_two_two_expand :
    movingSquareRows (-2) 2 = X ^ 2 + C 4 * X + C 4 := by
  rw [movingSquareRows_two]
  norm_num

/-- At `c = -2` the second row is `(X + 2) ^ 2`. -/
theorem movingSquareRows_neg_two_two : movingSquareRows (-2) 2 = (X + C 2) ^ 2 := by
  rw [movingSquareRows_neg_two_two_expand]
  simp only [map_ofNat]
  ring

/-- At `c = -2` the third row is `X (X ^ 2 + 8 X + 8)`; it is produced by the step with
zero parameters. -/
theorem movingSquareRows_neg_two_three :
    movingSquareRows (-2) 3 = X * (X ^ 2 + C 8 * X + C 8) := by
  rw [movingSquareRows_succ, movingSquareRows_neg_two_two_expand, step_eq_second_derivative]
  simp only [derivative_add, derivative_X_pow, derivative_X, derivative_C, derivative_mul,
    add_zero, mul_one, zero_mul, zero_add]
  simp only [Nat.cast_ofNat, map_add, map_mul, map_neg, map_one, map_ofNat, map_natCast]
  ring

/-- The `c = -2` seed `X (X ^ 2 + 8 X + 8)` is Pólya frequency. -/
private theorem isPFPolynomial_neg_two_three : IsPFPolynomial (movingSquareRows (-2) 3) := by
  have hq : ((X ^ 2 + C 8 * X + C 8 : ℝ[X])).Splits :=
    monicQuadraticPoly_splits_iff_discrim_nonneg.2 (by norm_num)
  refine .of_realRooted_nonneg (hasNonnegCoeffs_movingSquareRows _ 3) ?_
  rw [movingSquareRows_neg_two_three]
  exact Splits.X.mul hq

/-- Sufficiency: for `c ≥ -2` every moving Euler-square row is Pólya frequency. -/
theorem isPFPolynomial_movingSquareRows {c : ℝ} (hc : -2 ≤ c) :
    ∀ n, IsPFPolynomial (movingSquareRows c n)
  | 0 => by simpa using IsPFPolynomial.one
  | 1 => .of_realRooted_nonneg (hasNonnegCoeffs_movingSquareRows c 1)
      (Splits.of_natDegree_le_one (natDegree_movingSquareRows c 1).le)
  | 2 => .of_realRooted_nonneg (hasNonnegCoeffs_movingSquareRows c 2)
      ((splits_movingSquareRows_two_iff c).2 hc)
  | n + 3 => by
      rw [movingSquareRows_succ]
      by_cases h : 0 < ((n + 2 : ℕ) : ℝ) + c
      · exact (isPFPolynomial_movingSquareRows hc (n + 2)).eulerBidiagonal_step h.le h.le
          (mul_pos h h)
      · have hn : n = 0 := by
          by_contra hn
          have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          push_cast at h
          linarith
        subst hn
        have hc' : c = -2 := by
          push_cast at h
          linarith
        subst hc'
        rw [← movingSquareRows_succ]
        exact isPFPolynomial_neg_two_three

/-- **Theorem 3 of issue #2330.**  All moving Euler-square rows are Pólya frequency if and
only if `c ≥ -2`. -/
theorem forall_isPFPolynomial_movingSquareRows_iff (c : ℝ) :
    (∀ n, IsPFPolynomial (movingSquareRows c n)) ↔ -2 ≤ c :=
  ⟨fun h => neg_two_le_of_isPFPolynomial_movingSquareRows_two (h 2),
    isPFPolynomial_movingSquareRows⟩

/-- The `PF` classification carries no consecutive interlacing: at `c = -2`, the root `-4`
of `P 1 = X + 4` lies outside the double root `-2` of `P 2 = (X + 2) ^ 2`. -/
theorem not_strictInterl_movingSquareRows_neg_two :
    ¬ StrictInterl (movingSquareRows (-2) 1) (movingSquareRows (-2) 2) := by
  intro h
  have hb := (h.rootMultiplicity_bounds (-2)).2
  rw [movingSquareRows_neg_two_one, movingSquareRows_neg_two_two,
    show (X + C 2 : ℝ[X]) = X - C (-2) by rw [C_neg, sub_neg_eq_add],
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (by norm_num)] at hb
  lia

/-- For `c > 0` every moving Euler-square row has simple negative roots. -/
theorem isNegativeSimple_movingSquareRows {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IsNegativeSimple (movingSquareRows c n) := by
  have hm : ∀ m : ℕ, 0 < (m : ℝ) + c := fun m => add_pos_of_nonneg_of_pos m.cast_nonneg hc
  exact isNegativeSimple_rowsVar (fun m => (hm m).le) (fun m => (hm m).le)
    (fun m => mul_pos (hm m) (hm m)) n

/-- For `c > 0` consecutive moving Euler-square rows strictly interlace without common
roots. -/
theorem strictInterl_movingSquareRows_succ {c : ℝ} (hc : 0 < c) (n : ℕ) :
    StrictInterl (movingSquareRows c n) (movingSquareRows c (n + 1)) ∧
      ∀ r, ¬ ((movingSquareRows c n).IsRoot r ∧ (movingSquareRows c (n + 1)).IsRoot r) := by
  have hm : ∀ m : ℕ, 0 < (m : ℝ) + c := fun m => add_pos_of_nonneg_of_pos m.cast_nonneg hc
  exact strictInterl_rowsVar_succ (fun m => (hm m).le) (fun m => (hm m).le)
    (fun m => mul_pos (hm m) (hm m)) (fun m => by push_cast; linarith) n

/-- Identity (8) of issue #2330: `P^(0) (n + 1) = X · P^(2) n`. -/
theorem movingSquareRows_zero_succ (n : ℕ) :
    movingSquareRows 0 (n + 1) = X * movingSquareRows 2 n := by
  induction n with
  | zero =>
      rw [movingSquareRows_one]
      simp
  | succ n ih =>
      rw [movingSquareRows_succ, ih, step_X_mul, movingSquareRows_succ (2 : ℝ),
        show ((n + 1 : ℕ) : ℝ) + 0 + 1 = (n : ℝ) + 2 by push_cast; ring]

/-- At `c = 0` every positive-index row has simple real roots: one simple zero root, and
otherwise the simple negative roots of the `c = 2` row. -/
theorem isSimpleRealRooted_movingSquareRows_zero (n : ℕ) :
    IsSimpleRealRooted (movingSquareRows 0 (n + 1)) ∧
      (movingSquareRows 0 (n + 1)).roots = 0 ::ₘ (movingSquareRows 2 n).roots ∧
      ∀ r ∈ (movingSquareRows 2 n).roots, r < 0 := by
  have hq := isNegativeSimple_movingSquareRows two_pos n
  have h0 : ¬ (movingSquareRows 2 n).IsRoot 0 := fun h =>
    lt_irrefl _ (hq.2.2.2.2 0 ((mem_roots hq.1).2 h))
  have hXq : X * movingSquareRows 2 n ≠ 0 := mul_ne_zero X_ne_zero hq.1
  rw [movingSquareRows_zero_succ]
  refine ⟨⟨hXq, Splits.X.mul hq.2.1, hq.2.2.1.X_mul h0⟩, ?_, hq.2.2.2.2⟩
  rw [roots_mul hXq, roots_X, Multiset.singleton_add]

end RealRooted.EulerBidiagonal
