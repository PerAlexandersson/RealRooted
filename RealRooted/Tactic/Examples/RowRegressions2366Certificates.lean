module

public import RealRooted.Basic
public import RealRooted.Tactic.Examples.RowRegressions2366
public import Mathlib.Algebra.Polynomial.Derivative
import RealRooted.CombinatorialExamples.BigDescentsOddBinom
import RealRooted.LinearPowerFamily
import RealRooted.Hadamard
import RealRooted.NarayanaTransformation
import RealRooted.Tactic.RowInterlacing

/-!
# Original certificate-context regressions for #2366

The A181543 recurrence, supporting cube-binomial certificate, and endpoint goals are copied
from `sqrt-of-2/real-rooted-oeis-proofs`, revision `97fb3191`, `ProofsOeis/A181543.lean`.
Only supporting proofs are split into coefficient ranges; the original endpoint calls remain.
A181543 reuses its earlier strict certificate and degree equation. A111910 reuses its earlier
split Schur model and proved model identity. No target conclusion is assumed.
-/

@[expose] public section

open RealRooted Polynomial

namespace RealRooted.Tactic.Examples.RowRegressions2366Certificates

noncomputable section

/-- The original downstream recurrence for A181543. -/
def A181543 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => ((C (((1 / ((-5 + ((3 + (n : ℝ))) ^ (2) + (-2 * (n : ℝ))))) * (12 + (9 * (n : ℝ)))))
      * X + C (((1 / ((-5 + ((3 + (n : ℝ))) ^ (2) + (-2 * (n : ℝ))))) * (-12 + (-9 * (n : ℝ))))) *
      X ^ 2)) * (A181543 (n + 1)).derivative + ((C (((1 / ((-5 + ((3 + (n : ℝ))) ^ (2) + (-2 * (n
      : ℝ))))) * (11 + (-1 * ((3 + (n : ℝ))) ^ (2)) + (6 * (n : ℝ))))) + C (((1 / ((-5 + ((3 + (n
      : ℝ))) ^ (2) + (-2 * (n : ℝ))))) * (-58 + (-27 * (n : ℝ)) + (8 * ((3 + (n : ℝ))) ^ (2))))) *
      X)) * A181543 (n + 1) + ((C (((1 / ((-5 + ((3 + (n : ℝ))) ^ (2) + (-2 * (n : ℝ))))) * (-16 +
      (-8 * (n : ℝ)) + (2 * ((3 + (n : ℝ))) ^ (2))))) + C (((1 / ((-5 + ((3 + (n : ℝ))) ^ (2) +
      (-2 * (n : ℝ))))) * (-32 + (-16 * (n : ℝ)) + (4 * ((3 + (n : ℝ))) ^ (2))))) * X + C (((1 /
      ((-5 + ((3 + (n : ℝ))) ^ (2) + (-2 * (n : ℝ))))) * (-16 + (-8 * (n : ℝ)) + (2 * ((3 + (n :
      ℝ))) ^ (2))))) * X ^ 2)) * A181543 n

/-- Schur–Szegő composition with binomial-cube coefficients. -/
private def cubePoly (n : ℕ) : ℝ[X] :=
  schurSzegoComp n (narayanaPolynomial 0 n) (narayanaPolynomial 0 n)

private lemma coeff_cubePoly_of_le {n k : ℕ} (hk : k ≤ n) :
    (cubePoly n).coeff k = (Nat.choose n k : ℝ) ^ 3 := by
  rw [cubePoly, coeff_schurSzegoComp_of_le hk]
  rw [coeff_narayanaPolynomial_of_le hk]
  simp only [narayanaTransformCoeff, add_zero, zero_add, Nat.choose_self, Nat.cast_one,
    div_one]
  grind

private lemma coeff_cubePoly_of_lt {n k : ℕ} (hk : n < k) :
    (cubePoly n).coeff k = 0 :=
  coeff_schurSzegoComp_eq_zero_of_lt hk _ _

private lemma coeff_X_mul_all (p : ℝ[X]) (k : ℕ) :
    (X * p).coeff k = if 1 ≤ k then p.coeff (k - 1) else 0 := by
  rw [show X = X ^ 1 by simp, coeff_X_pow_mul']

private lemma choose_ratio (x y : ℕ) (h : y ≤ x) :
    (x.choose y : ℝ) =
      x.factorial / (y.factorial * (x - y).factorial) := by
  have hne : (y.factorial : ℝ) * (x - y).factorial ≠ 0 := by positivity
  rw [eq_div_iff hne]
  have hfac : (x.choose y : ℝ) * (y.factorial * (x - y).factorial) =
      x.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial h]
    grind
  assumption

/-- The normalized derivative-lag operator in the original cube-binomial model. -/
private def cubeNext (n : ℕ) : ℝ[X] :=
      (C ((9 * (n : ℝ) + 12) / (n + 2) ^ 2) * X -
          C ((9 * (n : ℝ) + 12) / (n + 2) ^ 2) * X ^ 2) *
          (cubePoly (n + 1)).derivative +
      (C ((2 - (n : ℝ) ^ 2) / (n + 2) ^ 2) +
          C ((8 * (n : ℝ) ^ 2 + 21 * n + 14) / (n + 2) ^ 2) * X) *
          cubePoly (n + 1) +
      (C (2 * (n + 1 : ℝ) ^ 2 / (n + 2) ^ 2) +
          C (4 * (n + 1 : ℝ) ^ 2 / (n + 2) ^ 2) * X +
          C (2 * (n + 1 : ℝ) ^ 2 / (n + 2) ^ 2) * X ^ 2) *
          cubePoly n

/-- The constant and linear coefficients satisfy the model recurrence. -/
private lemma cubePoly_coeff_rec_small (n k : ℕ) (hk : k < 2) :
    (cubePoly (n + 2)).coeff k = (cubeNext n).coeff k := by
  unfold cubeNext
  ring_nf
  simp only [mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_mul_all, coeff_derivative]
  by_cases hk0 : k = 0
  · subst k
    simp_rw [coeff_cubePoly_of_le (Nat.zero_le _)]
    norm_num
    field_simp
    ring
  have hk1 : k = 1 := by lia
  subst k
  simp_rw [coeff_cubePoly_of_le (Nat.zero_le _)]
  by_cases hn : n = 0
  · subst n
    rw [coeff_cubePoly_of_le (n := 2) (by lia),
      coeff_cubePoly_of_le (n := 1) (by lia)]
    rw [coeff_cubePoly_of_lt (n := 0) (k := 1) (by norm_num)]
    norm_num
  simp_rw [coeff_cubePoly_of_le (n := 2 + n) (k := 1) (by lia)]
  simp_rw [coeff_cubePoly_of_le (n := 1 + n) (k := 1) (by lia)]
  simp_rw [coeff_cubePoly_of_le (n := n) (k := 1) (by lia)]
  norm_num
  grind

/-- Interior coefficients satisfy the model recurrence by factorial ratios. -/
private lemma cubePoly_coeff_rec_interior (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    (cubePoly (n + 2)).coeff k = (cubeNext n).coeff k := by
  unfold cubeNext
  ring_nf
  simp only [mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_mul_all, coeff_derivative]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  simp only [show 1 ≤ j + 2 by lia, show 2 ≤ j + 2 by assumption, ite_true]
  rw [coeff_cubePoly_of_le (by lia), coeff_cubePoly_of_le (by lia),
    coeff_cubePoly_of_le (by lia), coeff_cubePoly_of_le (by lia),
    coeff_cubePoly_of_le (by lia), coeff_cubePoly_of_le (by lia)]
  simp only [Nat.add_sub_cancel_right]
  rw [coeff_cubePoly_of_le (by lia), coeff_cubePoly_of_le (by assumption)]
  have hs1 : j + 2 - 1 = j + 1 := by lia
  have hs2 : a + (j + 2) - (j + 2) = a := by lia
  have hs3 : 1 + (a + (j + 2)) - (j + 2) = a + 1 := by lia
  have hs4 : 1 + (a + (j + 2)) - (j + 1) = a + 2 := by lia
  have hs5 : a + (j + 2) - (j + 1) = a + 1 := by lia
  have hs6 : 2 + (a + (j + 2)) - (j + 2) = a + 2 := by lia
  have hs7 : a + (j + 2) - j = a + 2 := by lia
  simp only [hs1]
  rw [choose_ratio (2 + (a + (j + 2))) (j + 2) (by lia),
    choose_ratio (1 + (a + (j + 2))) (j + 2) (by lia),
    choose_ratio (1 + (a + (j + 2))) (j + 1) (by lia),
    choose_ratio (a + (j + 2)) (j + 2) (by assumption),
    choose_ratio (a + (j + 2)) (j + 1) (by lia),
    choose_ratio (a + (j + 2)) j (by lia)]
  simp only [hs2, hs3, hs4, hs5, hs6, hs7]
  simp only [Nat.factorial_succ]
  rw [show (2 + (a + (j + 2))).factorial =
      (2 + (a + (j + 2))) * (1 + (a + (j + 2))).factorial by
        rw [show 2 + (a + (j + 2)) = (1 + (a + (j + 2))) + 1 by lia,
          Nat.factorial_succ],
    show (1 + (a + (j + 2))).factorial =
      (1 + (a + (j + 2))) * (a + (j + 2)).factorial by
        rw [show 1 + (a + (j + 2)) = (a + (j + 2)) + 1 by lia,
          Nat.factorial_succ]]
  push_cast
  field_simp
  ring

/-- The penultimate coefficient satisfies the model recurrence. -/
private lemma cubePoly_coeff_rec_succ (n k : ℕ) (hk : k = n + 1) (hn1 : 1 ≤ n) :
    (cubePoly (n + 2)).coeff k = (cubeNext n).coeff k := by
  unfold cubeNext
  ring_nf
  simp only [mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_mul_all, coeff_derivative]
  subst k
  simp only [show 1 ≤ n + 1 by lia, ite_true]
  by_cases htwo : 2 ≤ n + 1
  · simp only [htwo, ite_true]
    have hs1 : n + 1 - 1 = n := by lia
    have hs2 : n + 1 - 2 = n - 1 := by lia
    have hs4 : n - 1 + 1 = n := by lia
    simp only [hs1, hs2, hs4]
    simp_rw [coeff_cubePoly_of_le (n := 2 + n) (k := n + 1) (by lia)]
    simp_rw [coeff_cubePoly_of_le (n := 1 + n) (k := n + 1) (by lia)]
    simp_rw [coeff_cubePoly_of_le (n := 1 + n) (k := n) (by lia)]
    simp_rw [coeff_cubePoly_of_le (n := n) (k := n) (by lia)]
    simp_rw [coeff_cubePoly_of_le (n := n) (k := n - 1) (by lia)]
    simp_rw [coeff_cubePoly_of_lt (n := n) (k := n + 1) (by lia)]
    have hcomm : n + 1 = 1 + n := by lia
    simp only [hcomm, Nat.choose_self, Nat.cast_one, one_pow]
    rw [choose_ratio (2 + n) (1 + n) (by lia),
      choose_ratio (1 + n) n (by lia),
      choose_ratio n (n - 1) (by lia)]
    have hd1 : 1 + n - n = 1 := by lia
    have hd2 : n - (n - 1) = 1 := by lia
    have hd3 : 2 + n - (1 + n) = 1 := by lia
    simp only [hd1, hd2, hd3, Nat.factorial_one, Nat.cast_one]
    rw [show (2 + n).factorial = (2 + n) * (1 + n).factorial by
          rw [show 2 + n = (1 + n) + 1 by lia, Nat.factorial_succ],
      show (1 + n).factorial = (1 + n) * n.factorial by
          rw [show 1 + n = n + 1 by lia, Nat.factorial_succ],
      show n.factorial = n * (n - 1).factorial by
          calc
            n.factorial = ((n - 1) + 1).factorial := by simp_all
            _ = ((n - 1) + 1) * (n - 1).factorial := Nat.factorial_succ _
            _ = n * (n - 1).factorial := by simp_all]
    push_cast
    have : ((n - 1 : ℕ) : ℝ) + 1 = n := by simp_all
    have hncast' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
    field_simp
    grind
  · lia

/-- The leading coefficient satisfies the model recurrence. -/
private lemma cubePoly_coeff_rec_succ_succ (n k : ℕ) (hk : k = n + 2) :
    (cubePoly (n + 2)).coeff k = (cubeNext n).coeff k := by
  unfold cubeNext
  ring_nf
  simp only [mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_mul_all, coeff_derivative]
  subst k
  simp only [show 1 ≤ n + 2 by lia, show 2 ≤ n + 2 by lia, ite_true]
  have hs1 : n + 2 - 1 = n + 1 := by lia
  have hs2 : n + 2 - 2 = n := by lia
  simp only [hs1, hs2]
  simp_rw [coeff_cubePoly_of_le (n := 2 + n) (k := n + 2) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := 1 + n) (k := n + 2) (by lia)]
  simp_rw [coeff_cubePoly_of_le (n := 1 + n) (k := n + 1) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := n) (k := n + 1) (by lia)]
  simp_rw [coeff_cubePoly_of_le (n := n) (k := n) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := n) (k := n + 2) (by lia)]
  have hcomm2 : 2 + n = n + 2 := by lia
  have hcomm1 : 1 + n = n + 1 := by lia
  simp only [hcomm2, hcomm1, Nat.choose_self, Nat.cast_one, one_pow]
  field_simp
  ring

/-- Coefficients beyond the degree vanish on both sides of the model recurrence. -/
private lemma cubePoly_coeff_rec_above (n k : ℕ) (hkbig : n + 2 < k) :
    (cubePoly (n + 2)).coeff k = (cubeNext n).coeff k := by
  unfold cubeNext
  ring_nf
  simp only [mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_mul_all, coeff_derivative]
  simp only [show 1 ≤ k by lia, show 2 ≤ k by lia, ite_true]
  simp_rw [coeff_cubePoly_of_lt (n := 2 + n) (k := k) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := 1 + n) (k := k) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := 1 + n) (k := k - 1 + 1) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := 1 + n) (k := k - 1) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := n) (k := k) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := n) (k := k - 1) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := n) (k := k - 2) (by lia)]
  simp_rw [coeff_cubePoly_of_lt (n := 1 + n) (k := k - 2 + 1) (by lia)]
  ring

/-- The original model recurrence, assembled from its coefficient ranges. -/
private lemma cubePoly_rec (n : ℕ) :
    cubePoly (n + 2) =
      (C ((9 * (n : ℝ) + 12) / (n + 2) ^ 2) * X -
          C ((9 * (n : ℝ) + 12) / (n + 2) ^ 2) * X ^ 2) *
          (cubePoly (n + 1)).derivative +
      (C ((2 - (n : ℝ) ^ 2) / (n + 2) ^ 2) +
          C ((8 * (n : ℝ) ^ 2 + 21 * n + 14) / (n + 2) ^ 2) * X) *
          cubePoly (n + 1) +
      (C (2 * (n + 1 : ℝ) ^ 2 / (n + 2) ^ 2) +
          C (4 * (n + 1 : ℝ) ^ 2 / (n + 2) ^ 2) * X +
          C (2 * (n + 1 : ℝ) ^ 2 / (n + 2) ^ 2) * X ^ 2) *
          cubePoly n := by
  change cubePoly (n + 2) = cubeNext n
  ext k
  rcases lt_or_ge k 2 with hk | hk
  · exact cubePoly_coeff_rec_small n k hk
  rcases le_or_gt k n with hkn | hkn
  · exact cubePoly_coeff_rec_interior n k hk hkn
  by_cases hk1 : k = n + 1
  · exact cubePoly_coeff_rec_succ n k hk1 (by lia)
  by_cases hk2 : k = n + 2
  · exact cubePoly_coeff_rec_succ_succ n k hk2
  exact cubePoly_coeff_rec_above n k (by lia)

private lemma A181543_eq_cubePoly (n : ℕ) : A181543 n = cubePoly n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      ext k
      cases k with
      | zero =>
          rw [coeff_cubePoly_of_le (by lia)]
          norm_num [A181543]
      | succ k =>
          rw [coeff_cubePoly_of_lt (by lia)]
          simp [A181543, coeff_one]
  | one =>
      ext k
      rcases k with (_ | _ | k)
      · rw [coeff_cubePoly_of_le (by lia)]
        norm_num [A181543]
      · rw [coeff_cubePoly_of_le (by lia)]
        norm_num [A181543, coeff_one, coeff_X]
      · rw [coeff_cubePoly_of_lt (by lia)]
        simp [A181543, coeff_one, coeff_X]
  | more n ih0 ih1 =>
      rw [A181543, ih0, ih1, cubePoly_rec]
      ring_nf
      grind

private theorem A181543_coeff_of_le {n k : ℕ} (hk : k ≤ n) :
    (A181543 n).coeff k = (Nat.choose n k : ℝ) ^ 3 := by
  rw [A181543_eq_cubePoly]
  exact coeff_cubePoly_of_le hk

private theorem A181543_coeff_of_lt {n k : ℕ} (hk : n < k) :
    (A181543 n).coeff k = 0 := by
  rw [A181543_eq_cubePoly]
  exact coeff_cubePoly_of_lt hk
private theorem A181543_natDegree (n : ℕ) : (A181543 n).natDegree = n := by rr_row_natDegree

private lemma A181543_eq_hadamard (n : ℕ) :
    A181543 n =
      hadamardProduct ((X + 1 : ℝ[X]) ^ n) (narayanaPolynomial 0 n) := by
  ext k
  rw [coeff_hadamardProduct, Polynomial.coeff_X_add_one_pow]
  by_cases hk : k ≤ n
  · rw [A181543_coeff_of_le hk, coeff_narayanaPolynomial_of_le hk]
    simp only [narayanaTransformCoeff, add_zero, zero_add, Nat.choose_self, Nat.cast_one,
      div_one]
    ring
  · have hnk : n < k := Nat.lt_of_not_ge hk
    rw [A181543_coeff_of_lt hnk, coeff_narayanaPolynomial_of_lt hnk,
      Nat.choose_eq_zero_of_lt hnk]
    simp

private lemma prec_narayana_zero_succ (n : ℕ) :
    StrictInterl (narayanaPolynomial 0 n) (narayanaPolynomial 0 (n + 1)) := by
  cases n with
  | zero =>
      rw [narayanaPolynomial_zero_right, narayanaPolynomial_one]
      simpa using strictInterl_X_add_C_pow_succ 1 0
  | succ n =>
      simpa [Nat.succ_eq_add_one] using strictInterl_narayanaPolynomial_succ 0 n

private lemma A181543_ne_zero_aux (n : ℕ) : A181543 n ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) h
  rw [A181543_coeff_of_le (Nat.zero_le n)] at hcoeff
  norm_num at hcoeff

private lemma A181543_prec_aux (n : ℕ) :
    StrictInterl (A181543 n) (A181543 (n + 1)) := by
  have hprec0 :=
    RealRooted.StrictInterl.interl_hadamardProduct
      (f := (X + 1 : ℝ[X]) ^ n)
      (g := (X + 1 : ℝ[X]) ^ (n + 1))
      (p := narayanaPolynomial 0 n)
      (q := narayanaPolynomial 0 (n + 1))
      (by simpa [add_comm] using
        (hasNonnegCoeffs_linear_pow (a := 1) (b := 1)
          (by norm_num) (by norm_num) n))
      (by simpa [add_comm] using
        (hasNonnegCoeffs_linear_pow (a := 1) (b := 1)
          (by norm_num) (by norm_num) (n + 1)))
      (hasNonnegCoeffs_narayanaPolynomial 0 n)
      (hasNonnegCoeffs_narayanaPolynomial 0 (n + 1))
      (by simpa using strictInterl_X_add_C_pow_succ 1 n)
      (prec_narayana_zero_succ n)
  rw [← A181543_eq_hadamard n,
    ← A181543_eq_hadamard (n + 1)] at hprec0
  exact (RealRooted.Interl.toStrictInterl_of_ne (hprec0))
    (A181543_ne_zero_aux n) (A181543_ne_zero_aux (n + 1))

/-- The original interlacing call from #2366. -/
theorem A181543_interlaces (n : ℕ) : RealRooted.Interlaces (A181543 n) (A181543 (n + 1)) := by
  rr_row_interlaces

/-- The original splitting call from #2366. -/
theorem A181543_splits (n : ℕ) : (A181543 n).Splits := by rr_row_splits

namespace EqualityReuse

/-- A named model with a checked splitting certificate. -/
private def splitModel (n : ℕ) : ℝ[X] := (X + 2) ^ n

private theorem splitModel_splits (n : ℕ) : (splitModel n).Splits :=
  (Polynomial.Splits.X_add_C 2).pow n

/-- An unrelated row with a nonsplit quadratic, used to reject incomplete certificates. -/
private def unrelatedRows (_ : ℕ) : ℝ[X] := 1 + X + X ^ 2

/-- An intermediate named row for the bounded equality search. -/
private def middleRows (n : ℕ) : ℝ[X] := X ^ n + 3

private theorem unrelatedRows_splits_of_false (h : False) (n : ℕ) :
    (unrelatedRows n).Splits := h.elim

private theorem unrelatedRows_eq_of_false (h : False) (n : ℕ) :
    unrelatedRows n = splitModel n := h.elim

example (n : ℕ) : (splitModel n).Splits := by
  rr_row_splits (via := reuse)

example (hmodel : ∀ n, unrelatedRows n = middleRows n)
    (hnext : ∀ n, middleRows n = splitModel n) :
    ∀ n, (unrelatedRows n).Splits := by
  rr_row_splits (via := reuse)

-- Neither an incomplete splitting certificate nor an incomplete equality is a proof.
example : True := by
  fail_if_success
    have : ∀ n, (unrelatedRows n).Splits := by
      intro n
      rr_row_splits (via := reuse)
  trivial

end EqualityReuse

namespace A111910Context

open RealRooted.Tactic.Examples.RowRegressions2366 (A111910)

/-!
The original A111910 context at downstream `97fb3191` already proves equality with this
split Schur model. We retain those coefficient arguments, splitting the update proof into
coefficient ranges. The endpoint must use only the general `reuse` route.
-/

private def A111910Schur (n : ℕ) : ℝ[X] :=
  C ((2 * (n : ℝ) + 2)⁻¹) *
    schurSzegoComp n
      (BigDescents.oddBinomPolyReal (2 * n + 2))
      (narayanaPolynomial 1 n)

private def A111910Coeff (n k : ℕ) : ℝ :=
  ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ)) /
    ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n + 1 - k) : ℝ) *
      (Nat.factorial (2 * k + 1) : ℝ) *
      (Nat.factorial (2 * n + 1 - 2 * k) : ℝ))

private def A111910CommonFactor (n k : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ) * (Nat.factorial (2 * n + 1) : ℝ)) /
    ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n + 3 - k) : ℝ) *
      (Nat.factorial (2 * k + 1) : ℝ) *
      (Nat.factorial (2 * n + 5 - 2 * k) : ℝ))

private lemma A111910Coeff_succ_succ_factor {n k : ℕ} :
    A111910Coeff (n + 2) k =
      4 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) *
        (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) *
          A111910CommonFactor n k := by
  have hn₁ := factorial_succ_cast n
  have hn₂ := factorial_succ_cast (n + 1)
  have hn₃ := factorial_succ_cast (n + 2)
  have h2n₂ := factorial_succ_cast (2 * n + 1)
  have h2n₃ := factorial_succ_cast (2 * n + 2)
  have h2n₄ := factorial_succ_cast (2 * n + 3)
  have h2n₅ := factorial_succ_cast (2 * n + 4)
  rw [A111910Coeff, A111910CommonFactor]
  grind

private lemma A111910Coeff_succ_factor {n k : ℕ} (hk : k ≤ n) :
    A111910Coeff (n + 1) k =
      4 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) *
        ((n : ℝ) + 3 - k) * ((n : ℝ) + 2 - k) *
          (2 * (n : ℝ) + 5 - 2 * k) * A111910CommonFactor n k := by
  have hn₁ := factorial_succ_cast n
  have hn₂ := factorial_succ_cast (n + 1)
  have h2n₂ := factorial_succ_cast (2 * n + 1)
  have h2n₃ := factorial_succ_cast (2 * n + 2)
  have hs₁ := factorial_succ_cast (n + 2 - k)
  have hs₂ := factorial_succ_cast (2 * n + 3 - 2 * k)
  have hs₃ := factorial_succ_cast (2 * n + 3 - 2 * k + 1)
  rw [A111910Coeff, A111910CommonFactor]
  push_cast at hn₁ hn₂ h2n₂ h2n₃ hs₁ hs₂ hs₃ ⊢
  simp only [show n + 1 + 1 = n + 2 by lia,
    show 2 * (n + 1) + 1 = 2 * n + 3 by lia]
  rw [show n + 3 - k = (n + 2 - k) + 1 by lia,
    show 2 * n + 5 - 2 * k = (2 * n + 3 - 2 * k) + 1 + 1 by lia]
  rw [hs₁, hs₃, hs₂, hn₂, hn₁, h2n₃, h2n₂]
  field_simp
  rw [Nat.cast_sub (by lia : k ≤ n + 2),
    Nat.cast_sub (by lia : 2 * k ≤ 2 * n + 3)]
  grind

private lemma A111910Coeff_succ_pred_factor {n k : ℕ} (hk : 2 ≤ k) :
    A111910Coeff (n + 1) (k - 1) =
      4 * (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) *
        ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) *
          A111910CommonFactor n k := by
  have hn₁ := factorial_succ_cast n
  have hn₂ := factorial_succ_cast (n + 1)
  have h2n₂ := factorial_succ_cast (2 * n + 1)
  have h2n₃ := factorial_succ_cast (2 * n + 2)
  have hk₁ := factorial_succ_cast k
  have h2k₁ := factorial_succ_cast (2 * k - 1 + 1)
  have h2k₀ := factorial_succ_cast (2 * k - 1)
  rw [A111910Coeff, A111910CommonFactor]
  push_cast at hn₁ hn₂ h2n₂ h2n₃ hk₁ h2k₁ h2k₀ ⊢
  simp only [show n + 1 + 1 = n + 2 by lia,
    show 2 * (n + 1) + 1 = 2 * n + 3 by lia,
    show k - 1 + 1 = k by lia,
    show n + 1 + 1 - (k - 1) = n + 3 - k by lia,
    show 2 * (k - 1) + 1 = 2 * k - 1 by lia]
  rw [show 2 * n + 3 - 2 * (k - 1) = 2 * n + 5 - 2 * k by lia]
  rw [show k + 1 = k + 1 by simp,
    show 2 * k + 1 = (2 * k - 1) + 1 + 1 by lia]
  rw [hk₁, h2k₁, h2k₀, hn₂, hn₁, h2n₃, h2n₂]
  field_simp
  rw [Nat.cast_sub (by lia : 1 ≤ 2 * k)]
  grind

private lemma A111910Coeff_factor {n k : ℕ} (hk : k ≤ n) :
    A111910Coeff n k =
      4 * ((n : ℝ) + 1) * ((n : ℝ) + 3 - k) * ((n : ℝ) + 2 - k) ^ 2 *
        ((n : ℝ) + 1 - k) * (2 * (n : ℝ) + 5 - 2 * k) *
          (2 * (n : ℝ) + 3 - 2 * k) * A111910CommonFactor n k := by
  have hn₁ := factorial_succ_cast n
  have hs₁ := factorial_succ_cast (n + 1 - k)
  have hs₂ := factorial_succ_cast (n + 1 - k + 1)
  have ht₁ := factorial_succ_cast (2 * n + 1 - 2 * k)
  have ht₂ := factorial_succ_cast (2 * n + 1 - 2 * k + 1)
  have ht₃ := factorial_succ_cast (2 * n + 1 - 2 * k + 2)
  have ht₄ := factorial_succ_cast (2 * n + 1 - 2 * k + 3)
  rw [A111910Coeff, A111910CommonFactor]
  push_cast at hn₁ hs₁ hs₂ ht₁ ht₂ ht₃ ht₄ ⊢
  rw [show n + 3 - k = (n + 1 - k) + 1 + 1 by lia,
    show 2 * n + 5 - 2 * k = (2 * n + 1 - 2 * k) + 1 + 1 + 1 + 1 by lia]
  rw [hs₂, hs₁, ht₄, ht₃, ht₂, ht₁, hn₁]
  field_simp
  rw [Nat.cast_sub (by lia : k ≤ n + 1),
    Nat.cast_sub (by lia : 2 * k ≤ 2 * n + 1)]
  grind

private lemma A111910Coeff_pred_factor {n k : ℕ} (hk₀ : 1 ≤ k) (hk₁ : k ≤ n) :
    A111910Coeff n (k - 1) =
      4 * (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((n : ℝ) + 1) *
        ((n : ℝ) + 3 - k) * ((n : ℝ) + 2 - k) *
          (2 * (n : ℝ) + 5 - 2 * k) * A111910CommonFactor n k := by
  have hn₁ := factorial_succ_cast n
  have hkfac := factorial_succ_cast k
  have h2k₁ := factorial_succ_cast (2 * k - 1)
  have h2k₂ := factorial_succ_cast (2 * k - 1 + 1)
  have hs₁ := factorial_succ_cast (n + 2 - k)
  have ht₁ := factorial_succ_cast (2 * n + 3 - 2 * k)
  have ht₂ := factorial_succ_cast (2 * n + 3 - 2 * k + 1)
  rw [A111910Coeff, A111910CommonFactor]
  push_cast at hn₁ hkfac h2k₁ h2k₂ hs₁ ht₁ ht₂ ⊢
  simp only [show k - 1 + 1 = k by lia,
    show n + 1 - (k - 1) = n + 2 - k by lia,
    show 2 * (k - 1) + 1 = 2 * k - 1 by lia]
  rw [show 2 * n + 1 - 2 * (k - 1) = 2 * n + 3 - 2 * k by lia,
    show n + 3 - k = (n + 2 - k) + 1 by lia,
    show 2 * k + 1 = (2 * k - 1) + 1 + 1 by lia,
    show 2 * n + 5 - 2 * k = (2 * n + 3 - 2 * k) + 1 + 1 by lia]
  rw [hkfac, h2k₂, h2k₁, hs₁, ht₂, ht₁, hn₁]
  field_simp
  rw [Nat.cast_sub (by lia : 1 ≤ 2 * k),
    Nat.cast_sub (by lia : k ≤ n + 2),
    Nat.cast_sub (by lia : 2 * k ≤ 2 * n + 3)]
  grind

private lemma A111910Coeff_pred_pred_factor {n k : ℕ} (hk : 2 ≤ k) :
    A111910Coeff n (k - 2) =
      4 * (k : ℝ) ^ 2 * ((k : ℝ) - 1) * ((k : ℝ) + 1) *
        (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) * ((n : ℝ) + 1) *
          A111910CommonFactor n k := by
  have hn₁ := factorial_succ_cast n
  have hk₀ := factorial_succ_cast (k - 1)
  have hk₁ := factorial_succ_cast (k - 1 + 1)
  have h2k₀ := factorial_succ_cast (2 * k - 3)
  have h2k₁ := factorial_succ_cast (2 * k - 3 + 1)
  have h2k₂ := factorial_succ_cast (2 * k - 3 + 1 + 1)
  have h2k₃ := factorial_succ_cast (2 * k - 3 + 1 + 1 + 1)
  rw [A111910Coeff, A111910CommonFactor]
  push_cast at hn₁ hk₀ hk₁ h2k₀ h2k₁ h2k₂ h2k₃ ⊢
  simp only [show k - 2 + 1 = k - 1 by lia,
    show n + 1 - (k - 2) = n + 3 - k by lia,
    show 2 * (k - 2) + 1 = 2 * k - 3 by lia]
  rw [show 2 * n + 1 - 2 * (k - 2) = 2 * n + 5 - 2 * k by lia,
    show k + 1 = (k - 1) + 1 + 1 by lia,
    show 2 * k + 1 = (2 * k - 3) + 1 + 1 + 1 + 1 by lia]
  rw [hk₁, hk₀, h2k₃, h2k₂, h2k₁, h2k₀, hn₁]
  field_simp
  rw [Nat.cast_sub (by lia : 1 ≤ k),
    Nat.cast_sub (by lia : 3 ≤ 2 * k)]
  grind

private lemma A111910Coeff_rec_interior {n k : ℕ} (hk₀ : 2 ≤ k) (hk₁ : k ≤ n) :
    (((n : ℝ) + 4) * (2 * (n : ℝ) + 7)) * A111910Coeff (n + 2) k =
      (6 * (3 * (n : ℝ) + 7) * k + (-2 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 22)) *
          A111910Coeff (n + 1) k
        + (-6 * (3 * (n : ℝ) + 7) * ((k : ℝ) - 1) +
              (16 * (n : ℝ) ^ 2 + 65 * (n : ℝ) + 64)) *
            A111910Coeff (n + 1) (k - 1)
        + (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3)) *
            (A111910Coeff n k + 2 * A111910Coeff n (k - 1) +
              A111910Coeff n (k - 2)) := by
  rw [A111910Coeff_succ_succ_factor,
    A111910Coeff_succ_factor hk₁,
    A111910Coeff_succ_pred_factor hk₀,
    A111910Coeff_factor hk₁,
    A111910Coeff_pred_factor (by lia) hk₁,
    A111910Coeff_pred_pred_factor hk₀]
  ring

private lemma A111910Coeff_eq_choose {n k : ℕ} (hk : k ≤ n) :
    A111910Coeff n k =
      (Nat.choose (n + 1) k : ℝ) * (Nat.choose (2 * n + 1) (2 * k) : ℝ) /
        (((k : ℝ) + 1) * ((2 * k : ℕ) + 1 : ℝ)) := by
  have hk₁ : k ≤ n + 1 := hk.trans (Nat.le_succ n)
  have hk₂ : 2 * k ≤ 2 * n + 1 := by lia
  rw [A111910Coeff, Nat.cast_choose ℝ hk₁, Nat.cast_choose ℝ hk₂]
  have hkfac := factorial_succ_cast k
  have h2kfac := factorial_succ_cast (2 * k)
  grind

private lemma A111910Coeff_symm {n k : ℕ} (hk : k ≤ n) :
    A111910Coeff n (n - k) = A111910Coeff n k := by
  unfold A111910Coeff
  simp only [show n - k + 1 = n + 1 - k by lia,
    show n + 1 - (n - k) = k + 1 by lia,
    show 2 * (n - k) + 1 = 2 * n + 1 - 2 * k by lia,
    show 2 * n + 1 - 2 * (n - k) = 2 * k + 1 by lia]
  ring

private lemma A111910_oddBinom_nonneg (n : ℕ) :
    HasNonnegCoeffs (BigDescents.oddBinomPolyReal (2 * n + 2)) := by
  intro k
  rw [BigDescents.coeff_oddBinomPolyReal]
  positivity

private lemma A111910_oddBinom_pf (n : ℕ) :
    IsPFPolynomial (BigDescents.oddBinomPolyReal (2 * n + 2)) := by
  apply IsPFPolynomial.of_realRooted_nonneg (A111910_oddBinom_nonneg n)
  exact (BigDescents.oddBinomPolyReal_isRealRooted (2 * n + 2) (by lia)).2

private lemma A111910Schur_splits (n : ℕ) : (A111910Schur n).Splits := by
  have hcomp :
      (schurSzegoComp n
        (BigDescents.oddBinomPolyReal (2 * n + 2))
        (narayanaPolynomial 1 n)).Splits := by
    apply splits_schurSzegoComp_of_isPF n
      (BigDescents.oddBinomPolyReal (2 * n + 2))
      (narayanaPolynomial 1 n)
      (A111910_oddBinom_pf n)
    · exact BigDescents.oddBinomPolyReal_ne_zero (2 * n + 2) (by lia)
    · rw [BigDescents.oddBinomPolyReal_natDegree (2 * n + 2) (by lia)]
      lia
    · exact (narayanaPolynomialRootLocation 1 n).ne_zero_and_splits
        (by
          intro hzero
          have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) hzero
          simp at hcoeff)
        |>.1
    · exact natDegree_narayanaPolynomial_le 1 n
    · exact (narayanaPolynomialRootLocation 1 n).eq_zero_or_splits.resolve_left
        (by
          intro hzero
          have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) hzero
          simp at hcoeff)
  exact (Polynomial.Splits.C ((2 * (n : ℝ) + 2)⁻¹)).mul hcomp

private lemma coeff_A111910Schur_of_le {n k : ℕ} (hk : k ≤ n) :
    (A111910Schur n).coeff k =
      (Nat.choose (n + 1) k : ℝ) * (Nat.choose (2 * n + 1) (2 * k) : ℝ) /
        (((k : ℝ) + 1) * ((2 * k : ℕ) + 1 : ℝ)) := by
  rw [A111910Schur, coeff_C_mul, coeff_schurSzegoComp_of_le hk,
    BigDescents.coeff_oddBinomPolyReal,
    coeff_narayanaPolynomial_of_le hk]
  simp only [narayanaTransformCoeff]
  have hchoose : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_choose_ne_zero (R := ℝ) hk
  have hodd := Nat.add_one_mul_choose_eq (2 * n + 1) (2 * k)
  have hodd_cast :
      ((2 * n + 2 : ℕ) : ℝ) * (Nat.choose (2 * n + 1) (2 * k) : ℝ) =
        (Nat.choose (2 * n + 2) (2 * k + 1) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hodd
  have hnpos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2kpos : (0 : ℝ) < ((2 * k : ℕ) + 1 : ℝ) := by positivity
  rw [show 1 + k = k + 1 by lia, Nat.choose_succ_self_right]
  field_simp
  grind

private lemma coeff_A111910Schur_eq_coeff {n k : ℕ} (hk : k ≤ n) :
    (A111910Schur n).coeff k = A111910Coeff n k := by
  rw [coeff_A111910Schur_of_le hk, A111910Coeff_eq_choose hk]

private lemma coeff_A111910Schur_eq_zero_of_lt {n k : ℕ} (hk : n < k) :
    (A111910Schur n).coeff k = 0 := by
  rw [A111910Schur, coeff_C_mul,
    coeff_schurSzegoComp_eq_zero_of_lt hk]
  simp

@[simp] private lemma coeff_zero_A111910Schur (n : ℕ) :
    (A111910Schur n).coeff 0 = 1 := by
  rw [coeff_A111910Schur_of_le (Nat.zero_le n)]
  simp

@[simp] private lemma coeff_self_A111910Schur (n : ℕ) :
    (A111910Schur n).coeff n = 1 := by
  rw [coeff_A111910Schur_of_le le_rfl,
    show n + 1 = n + 1 by simp, Nat.choose_succ_self_right,
    show 2 * n + 1 = 2 * n + 1 by simp, Nat.choose_succ_self_right]
  have h₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < (2 * n : ℕ) + 1 := by positivity
  field_simp
  simp

private lemma coeff_one_A111910Schur (n : ℕ) (hn : 1 ≤ n) :
    (A111910Schur n).coeff 1 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  rw [coeff_A111910Schur_of_le hn, Nat.choose_one_right,
    Nat.cast_choose_two]
  grind

private lemma coeff_A111910Schur_symm {n k : ℕ} (hk : k ≤ n) :
    (A111910Schur n).coeff (n - k) = (A111910Schur n).coeff k := by
  rw [coeff_A111910Schur_eq_coeff (Nat.sub_le n k),
    coeff_A111910Schur_eq_coeff hk, A111910Coeff_symm hk]

private lemma coeff_pred_A111910Schur (n : ℕ) (hn : 1 ≤ n) :
    (A111910Schur n).coeff (n - 1) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  rw [coeff_A111910Schur_symm hn, coeff_one_A111910Schur n hn]

private lemma A111910_succ_normalized (n : ℕ) :
    A111910 (n + 2) =
      C (6 * (3 * (n : ℝ) + 7) / (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
          ((X - X ^ 2) * (A111910 (n + 1)).derivative)
        + (C ((-2 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 22) /
              (((n : ℝ) + 4) * (2 * (n : ℝ) + 7)))
            + C ((16 * (n : ℝ) ^ 2 + 65 * (n : ℝ) + 64) /
              (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) * X) *
          A111910 (n + 1)
        + C (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) /
              (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
            ((1 + 2 * X + X ^ 2) * A111910 n) := by
  rw [A111910]
  apply Polynomial.funext
  intro r
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    eval_one, eval_ofNat]
  grind

/-- The normalized Schur update, expanded for coefficient comparisons. -/
private def schurNext (n : ℕ) : ℝ[X] :=
  C (6 * (3 * (n : ℝ) + 7) / (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
      (X * (A111910Schur (n + 1)).derivative) -
    C (6 * (3 * (n : ℝ) + 7) / (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
      (X * (X * (A111910Schur (n + 1)).derivative)) +
    (C ((-2 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 22) /
        (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) * A111910Schur (n + 1) +
      C ((16 * (n : ℝ) ^ 2 + 65 * (n : ℝ) + 64) /
        (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) * (X * A111910Schur (n + 1))) +
    C (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) /
        (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
      (A111910Schur n + 2 * (X * A111910Schur n) + X * (X * A111910Schur n))

/-- Constant coefficients satisfy the Schur update. -/
private lemma schurNext_coeff_zero (n : ℕ) :
    (A111910Schur (n + 2)).coeff 0 = (schurNext n).coeff 0 := by
  unfold schurNext
  simp only [coeff_zero_A111910Schur, neg_mul, coeff_add, coeff_sub,
    mul_coeff_zero, coeff_C_zero, coeff_X_zero, zero_mul, mul_zero, sub_self,
    mul_one, add_zero, zero_add, coeff_ofNat_mul]
  have h₁ : (n : ℝ) + 4 ≠ 0 := by positivity
  have h₂ : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  grind

/-- Linear coefficients satisfy the Schur update. -/
private lemma schurNext_coeff_one (n : ℕ) :
    (A111910Schur (n + 2)).coeff 1 = (schurNext n).coeff 1 := by
  unfold schurNext
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_X_mul_zero, coeff_derivative, coeff_ofNat_mul]
  cases n with
  | zero =>
      simp [coeff_one_A111910Schur, coeff_A111910Schur_eq_zero_of_lt]
      norm_num
  | succ n =>
      rw [coeff_one_A111910Schur (n + 3) (by lia),
        coeff_one_A111910Schur (n + 2) (by lia),
        coeff_one_A111910Schur (n + 1) (by lia)]
      simp only [coeff_zero_A111910Schur]
      have h₁ : ((n : ℝ) + 1) + 4 ≠ 0 := by positivity
      have h₂ : 2 * ((n : ℝ) + 1) + 7 ≠ 0 := by positivity
      grind

/-- Interior coefficients satisfy the Schur update by factorial ratios. -/
private lemma schurNext_coeff_interior (n k : ℕ) (hk : k + 2 ≤ n) :
    (A111910Schur (n + 2)).coeff (k + 2) = (schurNext n).coeff (k + 2) := by
  unfold schurNext
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_derivative, coeff_ofNat_mul]
  rw [coeff_A111910Schur_eq_coeff (by lia : k + 2 ≤ n + 2),
    coeff_A111910Schur_eq_coeff (by lia : k + 2 ≤ n + 1),
    coeff_A111910Schur_eq_coeff (by lia : k + 1 ≤ n + 1),
    coeff_A111910Schur_eq_coeff hk,
    coeff_A111910Schur_eq_coeff (by lia : k + 1 ≤ n),
    coeff_A111910Schur_eq_coeff (by lia : k ≤ n)]
  have hrec := A111910Coeff_rec_interior
    (n := n) (k := k + 2) (by lia) hk
  have h₁ : (n : ℝ) + 4 ≠ 0 := by positivity
  have h₂ : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  grind

/-- The top two coefficients and coefficients above the degree satisfy the Schur update. -/
private lemma schurNext_coeff_boundary (n k : ℕ) (hk : ¬ k + 2 ≤ n) :
    (A111910Schur (n + 2)).coeff (k + 2) = (schurNext n).coeff (k + 2) := by
  unfold schurNext
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_derivative, coeff_ofNat_mul]
  have hcases :
      k + 2 = n + 1 ∨ k + 2 = n + 2 ∨ n + 2 < k + 2 := by lia
  rcases hcases with hnext | htop | habove
  · have hn : n = k + 1 := by lia
    subst n
    have ht :
        (A111910Schur (k + 3)).coeff (k + 2) =
          ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) + 1) *
            (2 * ((k + 3 : ℕ) : ℝ) + 1) / 6 := by
      simpa only [show k + 3 - 1 = k + 2 by lia] using
        coeff_pred_A111910Schur (k + 3) (by lia)
    have hq :
        (A111910Schur (k + 2)).coeff (k + 1) =
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) *
            (2 * ((k + 2 : ℕ) : ℝ) + 1) / 6 := by
      simpa only [show k + 2 - 1 = k + 1 by lia] using
        coeff_pred_A111910Schur (k + 2) (by lia)
    have hr :
        (A111910Schur (k + 1)).coeff k =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
            (2 * ((k + 1 : ℕ) : ℝ) + 1) / 6 := by
      simpa only [show k + 1 - 1 = k by lia] using
        coeff_pred_A111910Schur (k + 1) (by lia)
    rw [ht, coeff_self_A111910Schur, hq,
      coeff_A111910Schur_eq_zero_of_lt (by lia : k + 1 < k + 2),
      coeff_self_A111910Schur, hr]
    have h₁ : ((k : ℝ) + 1) + 4 ≠ 0 := by positivity
    have h₂ : 2 * ((k : ℝ) + 1) + 7 ≠ 0 := by positivity
    grind
  · have hn : n = k := by lia
    subst n
    rw [coeff_self_A111910Schur,
      coeff_A111910Schur_eq_zero_of_lt (by lia : k + 1 < k + 2),
      coeff_self_A111910Schur,
      coeff_A111910Schur_eq_zero_of_lt (by lia : k < k + 2),
      coeff_A111910Schur_eq_zero_of_lt (by lia : k < k + 1),
      coeff_self_A111910Schur]
    have h₁ : (k : ℝ) + 4 ≠ 0 := by positivity
    have h₂ : 2 * (k : ℝ) + 7 ≠ 0 := by positivity
    grind
  · rw [coeff_A111910Schur_eq_zero_of_lt (by assumption : n + 2 < k + 2),
      coeff_A111910Schur_eq_zero_of_lt (by lia : n + 1 < k + 2),
      coeff_A111910Schur_eq_zero_of_lt (by lia : n + 1 < k + 1),
      coeff_A111910Schur_eq_zero_of_lt (by lia : n < k + 2),
      coeff_A111910Schur_eq_zero_of_lt (by lia : n < k + 1),
      coeff_A111910Schur_eq_zero_of_lt (by lia : n < k)]
    ring

private lemma A111910Schur_succ (n : ℕ) :
    A111910Schur (n + 2) =
      C (6 * (3 * (n : ℝ) + 7) / (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
          ((X - X ^ 2) * (A111910Schur (n + 1)).derivative)
        + (C ((-2 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 22) /
              (((n : ℝ) + 4) * (2 * (n : ℝ) + 7)))
            + C ((16 * (n : ℝ) ^ 2 + 65 * (n : ℝ) + 64) /
              (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) * X) *
          A111910Schur (n + 1)
        + C (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) /
              (((n : ℝ) + 4) * (2 * (n : ℝ) + 7))) *
            ((1 + 2 * X + X ^ 2) * A111910Schur n) := by
  have heq : A111910Schur (n + 2) = schurNext n := by
    ext k
    rcases k with _ | _ | k
    · exact schurNext_coeff_zero n
    · exact schurNext_coeff_one n
    · by_cases hk : k + 2 ≤ n
      · exact schurNext_coeff_interior n k hk
      · exact schurNext_coeff_boundary n k hk
  rw [heq]
  unfold schurNext
  ring

private lemma A111910Schur_zero : A111910Schur 0 = 1 := by
  ext k
  rcases k with _ | k
  · simp
  · rw [coeff_A111910Schur_eq_zero_of_lt (by lia : 0 < k + 1),
      coeff_one, ite_eq_right (by lia)]

private lemma A111910Schur_one : A111910Schur 1 = 1 + X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · rw [coeff_self_A111910Schur, coeff_add, coeff_one, coeff_X]
    simp
  · rw [coeff_A111910Schur_eq_zero_of_lt (by lia : 1 < k + 2)]
    simp only [coeff_add, coeff_one, coeff_X]
    simp

private lemma A111910_eq_schur : ∀ n : ℕ, A111910 n = A111910Schur n
  | 0 => by rw [show A111910 0 = 1 from rfl, A111910Schur_zero]
  | 1 => by rw [show A111910 1 = 1 + X from rfl, A111910Schur_one]
  | n + 2 => by
      rw [A111910_succ_normalized n, A111910_eq_schur (n + 1),
        A111910_eq_schur n, ← A111910Schur_succ n]

/-- The original A111910 splitting call, using its proved model identity and splitting. -/
theorem A111910_splits (n : ℕ) : (A111910 n).Splits := by rr_row_splits

end A111910Context

end
end RealRooted.Tactic.Examples.RowRegressions2366Certificates

-- Check the transitive axioms of the recovered original endpoints.
open Lean in
run_cmd do
  let names : Array Lean.Name := #[
    ``RealRooted.Tactic.Examples.RowRegressions2366.A079508_splits_of_closed_model,
    ``RealRooted.Tactic.Examples.RowRegressions2366Certificates.A181543_interlaces,
    ``RealRooted.Tactic.Examples.RowRegressions2366Certificates.A181543_splits,
    ``RealRooted.Tactic.Examples.RowRegressions2366Certificates.A111910Context.A111910_splits
  ]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← Lean.Elab.Command.liftCoreM <| Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Row regression axiom audit: {name} depends on {axiomName}"
