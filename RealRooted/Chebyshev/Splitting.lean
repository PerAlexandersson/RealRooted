module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic

/-!
# Chebyshev polynomials split over the reals

The families `T`, `U`, `C` and `S` split over the reals for every integer index.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/SplitsFamilies.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Chebyshev

private lemma splits_T_nat (n : ℕ) : (Polynomial.Chebyshev.T ℝ (n : ℤ)).Splits := by
  rw [Polynomial.splits_iff_card_roots, Polynomial.Chebyshev.roots_T_real,
    Polynomial.Chebyshev.natDegree_T]
  change (Finset.image (fun k : ℕ => Real.cos ((2 * k + 1) * Real.pi / (2 * n)))
    (Finset.range n)).card = n
  rw [Finset.card_image_of_injOn, Finset.card_range]
  exact (Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_T_real_nodup n)

private lemma splits_U_nat (n : ℕ) : (Polynomial.Chebyshev.U ℝ (n : ℤ)).Splits := by
  rw [Polynomial.splits_iff_card_roots, Polynomial.Chebyshev.roots_U_real,
    Finset.card_val, Finset.card_image_of_injOn, Finset.card_range,
    Polynomial.Chebyshev.natDegree_U_natCast]
  exact (Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup n)

/-- Every Chebyshev polynomial of the first kind splits over the reals. -/
theorem splits_T (n : ℤ) : (Polynomial.Chebyshev.T ℝ n).Splits := by
  cases n with
  | ofNat n => exact splits_T_nat n
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by lia, Polynomial.Chebyshev.T_neg]
      exact splits_T_nat (n + 1)

/-- Every Chebyshev polynomial of the second kind splits over the reals. -/
theorem splits_U (n : ℤ) : (Polynomial.Chebyshev.U ℝ n).Splits := by
  cases n with
  | ofNat n => exact splits_U_nat n
  | negSucc n =>
      cases n with
      | zero => simp [Polynomial.Chebyshev.U_neg_one]
      | succ n =>
          rw [show Int.negSucc (n + 1) = -(n : ℤ) - 2 by lia,
            Polynomial.Chebyshev.U_neg_sub_two, Polynomial.splits_neg_iff]
          exact splits_U_nat n

/-- Every Chebyshev polynomial of the rescaled first kind splits over the reals. -/
theorem splits_C (n : ℤ) : (Polynomial.Chebyshev.C ℝ n).Splits := by
  rw [Polynomial.Chebyshev.C_eq_two_mul_T_comp_half_mul_X]
  exact (Splits.C (2 : ℝ)).mul
    ((splits_T n).comp_of_natDegree_le_one (by compute_degree!))

/-- Every Chebyshev polynomial of the rescaled second kind splits over the reals. -/
theorem splits_S (n : ℤ) : (Polynomial.Chebyshev.S ℝ n).Splits := by
  rw [Polynomial.Chebyshev.S_eq_U_comp_half_mul_X]
  exact (splits_U n).comp_of_natDegree_le_one (by compute_degree!)

end RealRooted.Chebyshev
