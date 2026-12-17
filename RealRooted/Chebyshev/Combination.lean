module

public import RealRooted.Chebyshev.Splitting
import RealRooted.Favard.Affine.Basic

/-!
# Combinations of adjacent Chebyshev polynomials

Every real linear combination `C a * S n + C b * S (n - 1)` of two adjacent rescaled Chebyshev
polynomials of the second kind splits over the reals: for `a ≠ 0` it is a multiple of a family
satisfying the Chebyshev recurrence with a modified first row, which splits by Favard's theorem.

Ported from `sqrt-of-2/real-rooted-oeis-proofs`, file `ProofsOeis/Tactic/SplitsChebyshev.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Chebyshev

private lemma splits_S_add_C_mul_S_sub_one_nat (c : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.S ℝ (n : ℤ) + C c * Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1)).Splits := by
  let P (k : ℕ) : ℝ[X] :=
    Polynomial.Chebyshev.S ℝ (k : ℤ) + C c * Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)
  have hrec (k : ℕ) : P (k + 2) = X * P (k + 1) - P k := by
    dsimp [P]
    linear_combination (norm := ring_nf)
      Polynomial.Chebyshev.S_add_two ℝ (k : ℤ) + C c * Polynomial.Chebyshev.S_add_one ℝ (k : ℤ)
  apply (isRealRooted_of_favard_affine_param_coeff (P := P) (s := fun _ => 1)
    (α := fun k => match k with | 0 => -c | _ + 1 => 0) (β := fun _ => 1) ?_ ?_ ?_ ?_ ?_ n).2
  · intro k
    norm_num
  · intro k
    norm_num
  · simp [P]
  · simp [P]
  · intro k
    simpa using hrec k

private lemma splits_C_mul_S_add_C_mul_S_sub_one_nat (a b : ℝ) (n : ℕ) :
    (C a * Polynomial.Chebyshev.S ℝ (n : ℤ) +
      C b * Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1)).Splits := by
  by_cases ha : a = 0
  · simp only [ha, map_zero, zero_mul, zero_add]
    exact (splits_S _).C_mul b
  · have h := (splits_S_add_C_mul_S_sub_one_nat (b / a) n).C_mul a
    have hab : a * (b / a) = b := by field_simp
    simpa only [mul_add, ← mul_assoc, ← map_mul, hab] using h

/-- Every real linear combination of two adjacent rescaled Chebyshev polynomials of the second
kind splits over the reals. -/
theorem splits_C_mul_S_add_C_mul_S_sub_one (a b : ℝ) (n : ℤ) :
    (C a * Polynomial.Chebyshev.S ℝ n + C b * Polynomial.Chebyshev.S ℝ (n - 1)).Splits := by
  cases n with
  | ofNat n => exact splits_C_mul_S_add_C_mul_S_sub_one_nat a b n
  | negSucc n =>
      have hn : Int.negSucc n = -(n : ℤ) - 1 := by lia
      have hn' : Int.negSucc n - 1 = -(n : ℤ) - 2 := by lia
      rw [hn', hn, Polynomial.Chebyshev.S_neg_sub_one, Polynomial.Chebyshev.S_neg_sub_two]
      simpa only [map_neg, neg_mul, mul_neg, add_comm] using
        splits_C_mul_S_add_C_mul_S_sub_one_nat (-b) (-a) n

end RealRooted.Chebyshev
