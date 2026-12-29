module

public import RealRooted.Applications.OEIS.A157012
public import RealRooted.GeneralizedEulerian
import RealRooted.EulerianMixedCompatibility.LevelConvexity
import RealRooted.EulerianMixedCompatibility.EulerForcingRoots
import RealRooted.MaWang.CriticalSign
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Level-set reductions for OEIS A157012 and A366159

We formalize the two remaining structural reductions of RealRooted issue #2515. Both reduce
real-rootedness of a row to a statement about constant shifts of a real-rooted polynomial, via
the general lemmas of `RealRooted.EulerianMixedCompatibility.LevelConvexity`.

**A157012.** Write `S_N = (2 + N t) P_{N-1} + t (1 - t) P_{N-1}'`, so that the normalized rows
satisfy `P_N = S_N - 1` (`A157012.row_succ_eq_levelStep_sub`). The Euler step `S_N` is
real-rooted whenever `P_{N-1}` is, and the sequence-specific step of the issue is
real-rootedness of `S_N - 2`: it equals `t` times the deflated row `D_N = (P_N - 1) / t`
(`A157012.levelStep_sub_two_eq`), whose roots are simple and negative. Since constant shifts
splitting form an interval, `S_N - 1 = P_N` splits (`A157012.row_succ_splits_of_levelStep`).
This gives an induction proof of real-rootedness of all rows (`A157012.row_splits_of_levels`)
that uses only the deflated rows.

**A366159.** In the Eulerian variable the rows are `Q_N = A_{N+2}(u) - u^(N+1)`: the Eulerian
polynomial with its leading monomial deleted (`A366159.eulerianRow`). The OEIS rows are
`(1 + t)^N Q_N(t / (1 + t))`. By palindromicity `u * Q_N^rev = A_{N+2} - 1`, so `Q_N` is
real-rooted if and only if `A_{N+2} - 1` is (`A366159.eulerianRow_splits_iff`), if and only if
`A_{N+2}(ξ) ≥ 1` at every positive local maximum `ξ` of `A_{N+2}`
(`A366159.eulerianRow_splits_iff_critical`). Here `generalizedEulerian 1 m` is the Eulerian
polynomial `A_{m+1}` of degree `m`. The link to the OEIS rows and the A157012 recurrence in `u`
are in `ThetaLevelTransforms`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A157012

/-- The Euler step `S_{n+1} = (2 + (n + 1) X) P_n + X (1 - X) P_n'` of A157012, before the
constant correction `-1`. -/
def levelStep (n : ℕ) : ℝ[X] :=
  (C 2 + C ((n : ℝ) + 1) * X) * row n + (X - X ^ 2) * (row n).derivative

/-- The A157012 rows are unit downward shifts of the Euler steps: `P_{n+1} = S_{n+1} - 1`. -/
theorem row_succ_eq_levelStep_sub (n : ℕ) : row (n + 1) = levelStep n - C 1 := by
  rw [row_succ, levelStep, C_1]

/-- The Euler step is the anchored Euler insertion step with boundary weight `2`. -/
theorem levelStep_eq_eulerInsertionStep (n : ℕ) :
    levelStep n = eulerInsertionStep 2 n (row n) := by
  simp only [levelStep, eulerInsertionStep]
  ring

/-- The Euler step of a real-rooted row is real-rooted. -/
theorem levelStep_splits_of_row_splits {n : ℕ} (h : (row n).Splits) :
    (levelStep n).Splits := by
  rw [levelStep_eq_eulerInsertionStep]
  exact splits_eulerInsertionStep
    (EulerForcing.row_hasNonnegCoeffs (fun _ => zero_le_two) n)
    (EulerForcing.row_degree_pos _ n).2 h (EulerForcing.row_degree_pos _ n).1.le

/-- The shifted Euler step `S_{n+1} - 2` is `X` times the deflated row `(P_{n+1} - 1) / X`. -/
theorem levelStep_sub_two_eq (n : ℕ) :
    levelStep n - C 2 = X * EulerForcing.deflatedRow (fun _ => 2) (n + 1) := by
  have h := EulerForcing.row_eq_one_add_X_mul (fun _ => (2 : ℝ)) (n + 1)
  have h' := row_succ_eq_levelStep_sub n
  simp only [row] at h'
  rw [h, ← C_1] at h'
  have h2 : (C 2 : ℝ[X]) = C 1 + C 1 := by rw [← C_add]; norm_num
  rw [h2]
  linear_combination -h'

/-- **The sequence-specific step of #2515 for A157012:** `S_{n+1} - 2` is real-rooted, with
simple roots `0` and the negative roots of the deflated row. -/
theorem levelStep_sub_two_splits (n : ℕ) : (levelStep n - C 2).Splits := by
  obtain ⟨hcard, -, -⟩ := EulerForcing.deflatedRow_roots (c := fun _ => 2)
    (fun _ => le_rfl) (n := n + 1) (by lia)
  rw [levelStep_sub_two_eq]
  exact Splits.X.mul (splits_iff_card_roots.mpr
    (hcard.trans (EulerForcing.deflatedRow_natDegree _ _).symm))

/-- **The A157012 reduction.** If the Euler step `S_{n+1}` and its shift `S_{n+1} - 2` are
real-rooted, then so is the row `P_{n+1} = S_{n+1} - 1`. -/
theorem row_succ_splits_of_levelStep {n : ℕ} (h0 : (levelStep n).Splits)
    (h2 : (levelStep n - C 2).Splits) : (row (n + 1)).Splits := by
  rw [row_succ_eq_levelStep_sub]
  exact splits_sub_C_of_le_of_le (a := 0) (by simpa using h0) h2 zero_le_one one_le_two

/-- Every A157012 row is real-rooted, by induction through the level reduction. -/
theorem row_splits_of_levels (n : ℕ) : (row n).Splits := by
  induction n with
  | zero => exact Splits.one
  | succ n ih =>
    exact row_succ_splits_of_levelStep (levelStep_splits_of_row_splits ih)
      (levelStep_sub_two_splits n)

end RealRooted.Applications.OEIS.A157012

namespace RealRooted.Applications.OEIS.A366159

/-- The A366159 rows in the Eulerian variable: `Q_n = A_{n+2}(u) - u^(n+1)`, the Eulerian
polynomial `A_{n+2} = generalizedEulerian 1 (n + 1)` with its leading monomial deleted. -/
def eulerianRow (n : ℕ) : ℝ[X] := generalizedEulerian 1 (n + 1) - X ^ (n + 1)

/-- Ordinary Eulerian polynomials have simple roots. -/
private lemma hasSimpleRoots_eulerian : ∀ m : ℕ, HasSimpleRoots (generalizedEulerian 1 m)
  | 0 => hasSimpleRoots_of_natDegree_le_one (generalizedEulerian_monic 1 0).ne_zero
      (by rw [generalizedEulerian_natDegree]; lia)
  | m + 1 => by
    have ih := hasSimpleRoots_eulerian m
    have hpos : ∀ k, HasPosLeadingCoeff (generalizedEulerian 1 k) := fun k => by
      simp [HasPosLeadingCoeff, (generalizedEulerian_monic 1 k).leadingCoeff]
    refine (strictInterl_package_of_eval_mul_derivative_neg_succ
      (generalizedEulerian_splits one_pos m) (hpos m) (hpos (m + 1))
      (generalizedEulerian_natDegree 1 m) (generalizedEulerian_natDegree 1 (m + 1))
      fun r hr => ?_).2.2.2.2.1
    have hr0 : r < 0 := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
      (generalizedEulerian_invariants one_pos m).2.1 (by simp) r
      ((mem_roots (hpos m).ne_zero).2 hr)
    have hd := ih.eval_derivative_ne_zero hr
    have hval : (generalizedEulerian 1 (m + 1)).eval r =
        r * (1 - r) * (generalizedEulerian 1 m).derivative.eval r := by
      rw [generalizedEulerian_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one, hr.eq_zero]
      ring
    rw [hval]
    nlinarith [mul_pos (mul_pos (neg_pos.2 hr0) (by linarith : (0 : ℝ) < 1 - r))
      (sq_pos_of_ne_zero hd)]

/-- The row `Q_n` has degree at most `n`. -/
theorem natDegree_eulerianRow_le (n : ℕ) : (eulerianRow n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have hN' : n + 1 ≤ N := by exact_mod_cast hN
  rw [eulerianRow, coeff_sub, coeff_X_pow]
  rcases hN'.eq_or_lt with h | h
  · subst h
    simp [coeff_top_generalizedEulerian_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [generalizedEulerian_natDegree]; lia),
      ite_eq_right (by lia), sub_zero]

/-- **Palindromic reversal.** `X * reflect n Q_n = A_{n+2} - 1`. -/
theorem X_mul_reflect_eulerianRow (n : ℕ) :
    X * reflect n (eulerianRow n) = generalizedEulerian 1 (n + 1) - C 1 := by
  ext i
  rcases i with _ | j
  · simp
  rw [coeff_X_mul, coeff_reflect, coeff_sub, coeff_C, ite_eq_right (by lia), sub_zero]
  by_cases hj : j ≤ n
  · rw [revAt_le hj, eulerianRow, coeff_sub, coeff_X_pow, ite_eq_right (by lia), sub_zero]
    exact coeff_symm_generalizedEulerian 1 (n + 1) (n - j) (j + 1) (by lia)
  · rw [revAt_eq_self_of_lt (by lia), coeff_eq_zero_of_natDegree_lt
      ((natDegree_eulerianRow_le n).trans_lt (by lia)),
      coeff_eq_zero_of_natDegree_lt (by rw [generalizedEulerian_natDegree]; lia)]

/-- `Q_n` is real-rooted if and only if `A_{n+2} - 1` is. -/
theorem eulerianRow_splits_iff (n : ℕ) :
    (eulerianRow n).Splits ↔ (generalizedEulerian 1 (n + 1) - C 1).Splits := by
  rw [← X_mul_reflect_eulerianRow, splits_mul_iff_right X_ne_zero Splits.X,
    splits_reflect_iff (natDegree_eulerianRow_le n)]

/-- **The A366159 reduction.** The Eulerian polynomial with its leading monomial deleted,
`Q_n = A_{n+2} - u^(n+1)`, is real-rooted if and only if `A_{n+2}(ξ) ≥ 1` at every positive
local maximum `ξ` of `A_{n+2}`. -/
theorem eulerianRow_splits_iff_critical (n : ℕ) :
    (eulerianRow n).Splits ↔ ∀ ξ, (generalizedEulerian 1 (n + 1)).derivative.IsRoot ξ →
      0 < (generalizedEulerian 1 (n + 1)).eval ξ →
        1 ≤ (generalizedEulerian 1 (n + 1)).eval ξ := by
  rw [eulerianRow_splits_iff]
  exact splits_sub_C_iff_le_critical_values (generalizedEulerian_splits one_pos _)
    (hasSimpleRoots_eulerian _) (by rw [generalizedEulerian_natDegree]; lia) zero_le_one

end RealRooted.Applications.OEIS.A366159
