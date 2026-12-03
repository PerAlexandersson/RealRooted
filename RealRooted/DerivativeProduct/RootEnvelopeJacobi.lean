module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Mathlib.RingTheory.Polynomial.Jacobi
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Vandermonde
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Lemmas
import RealRooted.DerivativeProduct.DiamondEndpointCharacters
import Mathlib.Tactic

/-!
# Jacobi identities for the diamond endpoint kernels

We identify the endpoint products in RealRooted issue #2367 with shifted Jacobi
polynomials. Our convention is `shiftedJacobi r α β = P_r^(α,β)(1 - 2X)`.
The binomial expansion is DLMF 18.5.8, https://dlmf.nist.gov/18.5.E8.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted

private theorem sum_choose_mul_choose (M j : ℕ) :
    ∑ k ∈ range (j + 1), M.choose k * j.choose k = (M + j).choose j := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k hk
  rw [Nat.choose_symm (by simpa only [mem_range, Nat.lt_succ_iff] using hk)]

/-- The Bernstein expansion of the shifted Jacobi endpoint kernel. -/
theorem shiftedJacobi_comp_neg_X_eq_sum {r M : ℕ} (hrM : r ≤ M) :
    (shiftedJacobi r 0 (M - r : ℕ)).comp (-X) =
      ∑ k ∈ range (r + 1),
        C ((r.choose k : ℝ) * M.choose k) * X ^ k * (X + 1) ^ (r - k) := by
  ext j
  rw [finsetSum_coeff]
  by_cases hj : j ≤ r
  · have hcoeff : ((shiftedJacobi r 0 (M - r : ℕ)).comp (-X)).coeff j =
        (r.choose j : ℝ) * (M + j).choose j := by
      rw [coeff_comp_neg_X, coeff_shiftedJacobi, ite_eq_left hj]
      have ht : (r : ℝ) + (M - r : ℕ) + j = (M + j : ℕ) := by
        rw [Nat.cast_sub hrM]
        push_cast
        ring
      rw [add_zero, ht, Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hj]
      have hs : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination ((r.choose j : ℝ) * ((M + j).choose j : ℝ)) * hs
    rw [hcoeff]
    have htruncate :
        (∑ k ∈ range (r + 1),
          (C ((r.choose k : ℝ) * M.choose k) * X ^ k * (X + 1) ^ (r - k)).coeff j) =
        ∑ k ∈ range (j + 1),
          (r.choose k : ℝ) * M.choose k * (r - k).choose (j - k) := by
      calc
        _ = ∑ k ∈ range (j + 1),
            (C ((r.choose k : ℝ) * M.choose k) * X ^ k *
              (X + 1) ^ (r - k)).coeff j := by
          symm
          apply sum_subset (range_mono (Nat.add_le_add_right hj 1))
          intro k _ hk
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by
            simpa only [mem_range, Nat.lt_succ_iff] using hk), mul_zero]
        _ = _ := by
          apply sum_congr rfl
          intro k hk
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          simp only [mem_range, Nat.lt_succ_iff] at hk
          rw [ite_eq_left hk, coeff_X_add_one_pow]
    rw [htruncate]
    have hterm : ∀ k ∈ range (j + 1),
        (r.choose k : ℝ) * M.choose k * (r - k).choose (j - k) =
          (r.choose j : ℝ) * ((M.choose k : ℝ) * j.choose k) := by
      intro k hk
      have hk' : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hb := Nat.choose_mul (n := r) (k := j) (s := k) hk'
      have hbR : (r.choose j : ℝ) * j.choose k =
          (r.choose k : ℝ) * (r - k).choose (j - k) := by exact_mod_cast hb
      linear_combination -(M.choose k : ℝ) * hbR
    rw [sum_congr rfl hterm, ← mul_sum]
    congr 1
    exact_mod_cast (sum_choose_mul_choose M j).symm
  · rw [coeff_comp_neg_X, coeff_shiftedJacobi, ite_eq_right hj, zero_mul]
    symm
    apply sum_eq_zero
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hX : ((X + 1 : ℝ[X]) ^ (r - k)).natDegree = r - k := by simp
    have hd : (C ((r.choose k : ℝ) * M.choose k) * X ^ k *
        (X + 1) ^ (r - k)).natDegree ≤ r := by
      calc
        _ ≤ k + (r - k) := natDegree_mul_le_of_le
          (natDegree_C_mul_le _ _ |>.trans (natDegree_X_pow_le k))
          hX.le
        _ = r := Nat.add_sub_of_le hk'
    exact hd.trans_lt (Nat.lt_of_not_ge hj)

end RealRooted

namespace RealRooted

/-- The lower endpoint diamond product is the Jacobi polynomial from issue #2367,
including constant inputs. In classical notation it is
`(X + 1)^M P_r^(0,M-r)(2X + 1)`. -/
theorem betaProduct_one_X_add_one_pow {r M : ℕ} (hrM : r ≤ M) :
    betaProduct 1 ((X + 1) ^ r) ((X + 1) ^ M) =
      (X + 1) ^ M * (shiftedJacobi r 0 (M - r : ℕ)).comp (-X) := by
  have hd : ((X + 1 : ℝ[X]) ^ r).natDegree = r := by
    simp
  have hder (n k : ℕ) :
      (derivative^[k]) ((X + 1 : ℝ[X]) ^ n) =
        C (n.descFactorial k : ℝ) * (X + 1) ^ (n - k) := by
    simpa only [C_1, nsmul_eq_mul, ← C_eq_natCast] using
      iterate_derivative_X_add_pow n k (1 : ℝ)
  rw [betaProduct_one_eq, derivProduct, hd, shiftedJacobi_comp_neg_X_eq_sum hrM, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkM : k ≤ M := hkr.trans hrM
  have hc : (1 / (k.factorial : ℝ) ^ 2) * r.descFactorial k * M.descFactorial k =
      (r.choose k : ℝ) * M.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have he : k + (r - k) + (M - k) = M + (r - k) := by lia
  rw [hder, hder, mul_pow]
  calc
    _ = (C (1 / (k.factorial : ℝ) ^ 2) * C (r.descFactorial k : ℝ) *
        C (M.descFactorial k : ℝ)) * X ^ k *
        ((X + 1) ^ k * (X + 1) ^ (r - k) * (X + 1) ^ (M - k)) := by ring
    _ = C ((r.choose k : ℝ) * M.choose k) * X ^ k *
        (X + 1) ^ (M + (r - k)) := by
      rw [← C_mul, ← C_mul, hc, ← pow_add, ← pow_add, he]
    _ = _ := by rw [pow_add]; ring

end RealRooted

namespace RealRooted

/-- The upper endpoint diamond product is `X^M P_r^(M-r,0)(2X + 1)`.
The identity includes zero degrees and hence all constant endpoint factors. -/
theorem betaProduct_one_X_pow {r M : ℕ} (hrM : r ≤ M) :
    betaProduct 1 (X ^ r) (X ^ M) =
      X ^ M * (shiftedJacobi r (M - r : ℕ) 0).comp (-X) := by
  let S : ℝ[X] := C (-1) * X + C (-1)
  have he : S + 1 = -X := by simp only [S, C_neg, C_1]; ring
  have hpow (n : ℕ) : ((X + 1) ^ n).comp S = C ((-1 : ℝ) ^ n) * X ^ n := by
    rw [pow_comp, add_comp, X_comp, one_comp, he, neg_pow]
    simp
  have hJ : (shiftedJacobi r (M - r : ℕ) 0).comp (-X) =
      C ((-1 : ℝ) ^ r) * (shiftedJacobi r 0 (M - r : ℕ)).comp (X + 1) := by
    rw [shiftedJacobi_reflection, mul_comp, C_comp, comp_assoc]
    congr 2
    simp [add_comm]
  have h := congrArg (fun p : ℝ[X] => p.comp S) (betaProduct_one_X_add_one_pow hrM)
  rw [betaProduct_comp_neg_X_sub_one, hpow, hpow, betaProduct_C_mul_left,
    betaProduct_C_mul_right, mul_comp, hpow, comp_assoc] at h
  have hS : (-X : ℝ[X]).comp S = X + 1 := by
    simp only [neg_comp, X_comp, S, C_neg, C_1]
    ring
  rw [hS] at h
  have hs : C ((-1 : ℝ) ^ r) * C ((-1 : ℝ) ^ r) = (1 : ℝ[X]) := by
    rw [← C_mul, ← mul_pow]
    norm_num
  apply mul_left_cancel₀ (a := C ((-1 : ℝ) ^ M))
    (C_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
  rw [hJ]
  linear_combination C ((-1 : ℝ) ^ r) * h -
    (C ((-1 : ℝ) ^ M) * betaProduct 1 (X ^ r) (X ^ M)) * hs

end RealRooted
