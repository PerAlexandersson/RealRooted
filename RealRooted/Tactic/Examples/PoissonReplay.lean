module

public import RealRooted.Tactic.Examples.PoissonReplayGenerated
public import RealRooted.Transforms.PoissonTransport
public import RealRooted.Touchard
import RealRooted.CombinatorialExamples.Touchard
import RealRooted.QuadraticRoot
import RealRooted.Tactic.Row.Frontend
import RealRooted.Tactic.Recurrence.Degree

/-!
# Poisson recurrence replay regressions

The generated cubic recurrence has an unconditional PF proof from the
factorization of its Poisson factor, including a repeated negative root.
A separate example identifies independently defined raised-square rows as
a fixed Poisson transform of the Touchard polynomials.

The remaining tests cover symbolic row-dependent factors, zero factors,
the zero parameter, the finite coefficient bound, and the explicit
certificate hint's failure boundaries. PF factors and all prefix seeds
remain separate obligations; no interlacing conclusion is inferred.
-/

@[expose] public section

open Polynomial RealRooted
open scoped BigOperators

noncomputable section

namespace RealRooted.Tactic.Examples.PoissonReplay

open PoissonReplayGenerated

private theorem generated_factorization (n : ℕ) :
    poissonFactor n =
      (X + C (1 / 2 : ℝ)) * (X + C (3 / 2 : ℝ)) ^ 2 := by
  apply Polynomial.funext
  intro x
  norm_num [poissonFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X] <;> ring

private theorem generated_factor_isPFPolynomial (n : ℕ) :
    IsPFPolynomial (poissonFactor (n + 1)) := by
  rw [generated_factorization]
  exact (isPFPolynomial_X_add_C (by norm_num : (0 : ℝ) ≤ 1 / 2)).mul
    ((isPFPolynomial_X_add_C (by norm_num : (0 : ℝ) ≤ 3 / 2)).pow 2)

private theorem generated_seeds_isPFPolynomial (i : ℕ) (hi : i < 1) :
    IsPFPolynomial (rows i) := by
  have hi0 : i = 0 := by lia
  subst i
  simpa [rows] using IsPFPolynomial.one

private def cubicCertificate : Poisson.RecurrenceCertificate rows :=
  certificate generated_factor_isPFPolynomial generated_seeds_isPFPolynomial

/-- The generated cubic recurrence is PF at every row; its factor has a
repeated root at `-3/2`. -/
theorem isPFPolynomial_generated_rows (n : ℕ) : IsPFPolynomial (rows n) :=
  cubicCertificate.isPFPolynomial n

example (n : ℕ) : (rows n).Splits := by
  rr_row_splits (certificate := cubicCertificate)

example (n : ℕ) : (rows n).Splits := by
  rr_row_splits (via := poisson) (certificate := cubicCertificate)

example : ∀ n : ℕ, (rows n).Splits := by
  rr_row_splits (certificate := cubicCertificate)

example (P : ℕ → ℝ[X]) (cert : Poisson.RecurrenceCertificate P) (n : ℕ) :
    (P n).Splits := by
  rr_row_splits (certificate := cert)

example (n : ℕ) : (rows n).Splits := by
  rr_row_splits (certificate := PoissonReplayGenerated.certificate
    generated_factor_isPFPolynomial generated_seeds_isPFPolynomial)

/--
info: Try these:
  [apply] rr_row_splits (via := poisson) (certificate := cubicCertificate)
-/
#guard_msgs in
example (n : ℕ) : (rows n).Splits := by
  rr_row_splits? (certificate := cubicCertificate)

/-- Rows defined directly by the raising recurrence, with a square seed. -/
def raisedSquare : ℕ → ℝ[X]
  | 0 => (1 + X) ^ 2
  | n + 1 => X * (raisedSquare n + (raisedSquare n).derivative)

private theorem square_isPFPolynomial : IsPFPolynomial ((1 + X : ℝ[X]) ^ 2) := by
  simpa only [add_comm] using isPFPolynomial_X_add_one.pow 2

private theorem touchard_isPFPolynomial (n : ℕ) : IsPFPolynomial (touchard n) :=
  IsPFPolynomial.of_realRooted_nonneg
    (touchard_nonnegCoeffs n) (isRealRooted_touchard n).2

private def raisingUpdate (_ : ℕ) (w : Fin 1 → ℝ[X]) : ℝ[X] :=
  X * (w 0 + (w 0).derivative)

private theorem raisedSquare_certificate :
    RecurrenceTransformCertificate (Poisson.starC 1 ((1 + X) ^ 2))
      touchard raisedSquare 0 1 raisingUpdate raisingUpdate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    simp [raisingUpdate, touchard_succ, mul_add]
  · intro n
    simp [raisingUpdate, raisedSquare]
  · intro i hi
    have hi0 : i = 0 := by lia
    subst i
    simp [raisedSquare]
  · intro n w
    simpa [raisingUpdate] using
      Poisson.starC_affine_raising 1 1 0 ((1 + X) ^ 2) (w 0)

/-- The fixed transform identity follows from its finite seed and the
raising commutation identity, not from the definition of the target. -/
theorem raisedSquare_eq_starC (n : ℕ) :
    raisedSquare n = Poisson.starC 1 ((1 + X) ^ 2) (touchard n) := by
  refine Poisson.eq_starC_of_raising_recurrence (P := touchard) (Q := raisedSquare)
    1 ((1 + X) ^ 2) 0
    (fun _ => 1) (fun _ => 0) ?_ ?_ ?_ n
  · intro i hi
    have hi0 : i = 0 := by lia
    subst i
    simp [raisedSquare]
  · intro m
    simp only [Nat.zero_add, map_one, map_zero, one_mul, zero_mul, add_zero,
      touchard_succ]
    ring
  · intro m
    simp [raisedSquare]

/-- Fixed Poisson transport uses an independent PF theorem for its source. -/
theorem isPFPolynomial_raisedSquare (n : ℕ) : IsPFPolynomial (raisedSquare n) := by
  simpa using raisedSquare_certificate.isPFPolynomial_of_starC
    zero_le_one square_isPFPolynomial (fun m => by simpa using touchard_isPFPolynomial m) n

example (n : ℕ) : (raisedSquare n).Splits := by
  simpa using raisedSquare_certificate.splits_of_starC
    zero_le_one square_isPFPolynomial (fun m => by simpa using touchard_isPFPolynomial m) n

example (n : ℕ) : raisedSquare n = Poisson.starC 1 ((1 + X) ^ 2) (touchard n) := by
  simpa using raisedSquare_certificate.eq_transform n

/-- A normal-ordered differential recurrence with a symbolic row index. -/
def indexedRows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
      (X + C (n + 1 : ℝ)) ^ 2 * indexedRows n +
        C 2 * X * (X + C (n + 1 : ℝ)) * (indexedRows n).derivative +
        X ^ 2 * (indexedRows n).derivative.derivative

private def indexedCoefficients (n : ℕ) : ℕ → ℝ[X]
  | 0 => (X + C (n + 1 : ℝ)) ^ 2
  | 1 => C 2 * X * (X + C (n + 1 : ℝ))
  | 2 => X ^ 2
  | _ + 3 => 0

private theorem indexed_factorial_identity (n j : ℕ) (hj : j ≤ 2) :
    C (j.factorial : ℝ) * indexedCoefficients n j =
      C ((1 : ℝ) ^ j) * X ^ j * (derivative^[j]) ((X + C (n + 1 : ℝ)) ^ 2) := by
  interval_cases j <;> apply Polynomial.funext <;> intro x <;>
    norm_num [indexedCoefficients, Function.iterate_succ_apply, derivative_mul,
      derivative_pow, Nat.factorial, eval_add, eval_mul, eval_pow, eval_C, eval_X] <;> ring

private def indexedCertificate : Poisson.RecurrenceCertificate indexedRows where
  start := 0
  parameter := fun _ => 1
  factor := fun n => (X + C (n + 1 : ℝ)) ^ 2
  nonneg_parameter := fun _ => zero_le_one
  factor_isPFPolynomial := fun n =>
    (isPFPolynomial_X_add_C (by positivity : (0 : ℝ) ≤ n + 1)).pow 2
  seeds_isPFPolynomial := by
    intro i hi
    have hi0 : i = 0 := by lia
    subst i
    exact IsPFPolynomial.one
  recurrence := by
    intro n
    simp only [Nat.zero_add]
    rw [indexedRows]
    simpa [indexedCoefficients, Finset.sum_range_succ,
      Function.iterate_succ_apply] using
      Poisson.sum_mul_iterate_derivative_eq_starC
        (indexed_factorial_identity n) (by simp) (indexedRows n)

example (n : ℕ) : IsPFPolynomial (indexedRows n) := indexedCertificate.isPFPolynomial n

example (n : ℕ) : (indexedRows n).Splits := by
  rr_row_splits (certificate := indexedCertificate)

private def zeroRows : ℕ → ℝ[X]
  | 0 => 1
  | _ + 1 => 0

private def zeroCertificate : Poisson.RecurrenceCertificate zeroRows where
  start := 0
  parameter := fun _ => 1
  factor := fun _ => 0
  nonneg_parameter := fun _ => zero_le_one
  factor_isPFPolynomial := fun _ => IsPFPolynomial.zero
  seeds_isPFPolynomial := by
    intro i hi
    have hi0 : i = 0 := by lia
    subst i
    exact IsPFPolynomial.one
  recurrence := by
    intro n
    simp [zeroRows]

example (n : ℕ) : zeroRows n = 0 ∨ (zeroRows n).Splits :=
  zeroCertificate.eq_zero_or_splits n

example (n : ℕ) : (zeroRows n).Splits := by
  rr_row_splits (certificate := zeroCertificate)

example (c : ℝ) (p : ℝ[X]) : Poisson.starC c (C (3 : ℝ)) p = C 3 * p := by
  simpa only [mul_one, Poisson.starC_one_left] using Poisson.starC_C_mul_left c 3 1 p

example : IsPFPolynomial (Poisson.starC 1 (C (3 : ℝ)) ((1 + X) ^ 2)) :=
  Poisson.preservesPF_constant 1 3 (by norm_num) _ square_isPFPolynomial

private def productRows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X + 1) ^ 2 * productRows n

private def productCertificate : Poisson.RecurrenceCertificate productRows where
  start := 0
  parameter := fun _ => 0
  factor := fun _ => (X + 1) ^ 2
  nonneg_parameter := fun _ => le_rfl
  factor_isPFPolynomial := fun _ => isPFPolynomial_X_add_one.pow 2
  seeds_isPFPolynomial := by
    intro i hi
    have hi0 : i = 0 := by lia
    subst i
    exact IsPFPolynomial.one
  recurrence := by
    intro n
    simp [productRows]

example (n : ℕ) : (productRows n).Splits := by
  rr_row_splits (certificate := productCertificate)

-- A degree-two factor needs its second derivative coefficient even when
-- the input record advertises only a first-order differential operator.
example : (C (Nat.factorial 2 : ℝ) * 0 : ℝ[X]) ≠
    C ((1 : ℝ) ^ 2) * X ^ 2 * (derivative^[2]) ((X + 1) ^ 2) := by
  intro h
  have hvalue := congrArg (fun p : ℝ[X] => p.eval 1) h
  norm_num [Function.iterate_succ_apply, derivative_pow, derivative_mul] at hvalue

-- The second coefficient is X², not 2X²: the factorial is essential.
example : (C (Nat.factorial 2 : ℝ) * (C 2 * X ^ 2) : ℝ[X]) ≠
    C ((1 : ℝ) ^ 2) * X ^ 2 * (derivative^[2]) ((X + 1) ^ 2) := by
  intro h
  have hvalue := congrArg (fun p : ℝ[X] => p.eval 1) h
  norm_num [Function.iterate_succ_apply, derivative_pow, derivative_mul] at hvalue

-- A nonzero extra coefficient above the factor degree is also rejected.
example : (C (Nat.factorial 3 : ℝ) * X ^ 3 : ℝ[X]) ≠
    C ((1 : ℝ) ^ 3) * X ^ 3 * (derivative^[3]) ((X + 1) ^ 2) := by
  intro h
  have hvalue := congrArg (fun p : ℝ[X] => p.eval 1) h
  norm_num [Function.iterate_succ_apply, derivative_pow, derivative_mul] at hvalue

example : ¬ IsPFPolynomial (Poisson.starC (-1) (X + 1) (X + 1)) := by
  have hform : Poisson.starC (-1) (X + 1) (X + 1) = X ^ 2 + C 1 * X + C 1 := by
    rw [Poisson.starC_eq_sum_range (N := 2) (by simp)]
    norm_num [Finset.sum_range_succ, Function.iterate_succ_apply] <;> ring
  intro hp
  have hsplit := hp.splits
  rw [hform] at hsplit
  exact (monicQuadraticPoly_not_splits_iff_discrim_neg.mpr (by norm_num)) hsplit

private theorem quadratic_not_isPFPolynomial : ¬ IsPFPolynomial ((X ^ 2 + 1) : ℝ[X]) := by
  intro hp
  have hbad : ¬ ((X ^ 2 + C 0 * X + C 1) : ℝ[X]).Splits :=
    monicQuadraticPoly_not_splits_iff_discrim_neg.mpr (by norm_num)
  exact hbad (by simpa using hp.splits)

-- Recognition of an operator does not discharge PF of its left factor.
example : ¬ IsPFPolynomial (Poisson.starC 1 (X ^ 2 + 1) 1) := by
  simpa using quadratic_not_isPFPolynomial

private def badPrefixRows : ℕ → ℝ[X]
  | 0 => X ^ 2 + 1
  | _ + 1 => 1

example (n : ℕ) : badPrefixRows (1 + n + 1) =
    Poisson.starC 1 1 (badPrefixRows (1 + n)) := by
  simp [badPrefixRows, Nat.add_comm]

-- A valid tail with PF seed at index one does not certify its bad prefix.
example : ¬ Nonempty (Poisson.RecurrenceCertificate badPrefixRows) := by
  rintro ⟨cert⟩
  exact quadratic_not_isPFPolynomial (by
    simpa [badPrefixRows] using cert.isPFPolynomial 0)

-- Even an easy target must reject a certificate for another row family,
-- a bare proof of the desired conclusion, or a missing certificate.
example (n : ℕ) : (touchard n).Splits := by
  fail_if_success rr_row_splits (certificate := cubicCertificate)
  fail_if_success rr_row_splits (certificate := (isRealRooted_touchard n).2)
  fail_if_success rr_row_splits (via := poisson)
  exact (isRealRooted_touchard n).2

example (n : ℕ) : (rows n).Splits := by
  fail_if_success rr_row_splits (via := rowModel) (certificate := cubicCertificate)
  fail_if_success rr_row_splits (thm := isRealRooted_touchard) (certificate := cubicCertificate)
  fail_if_success rr_row_splits (degree := 0) (certificate := cubicCertificate)
  fail_if_success rr_row_splits (drop := 0) (certificate := cubicCertificate)
  fail_if_success
    rr_row_splits (certificate := cubicCertificate) (certificate := cubicCertificate)
  rr_row_splits (certificate := cubicCertificate)

example (n : ℕ) : Interlaces (touchard n) (touchard (n + 1)) := by
  fail_if_success rr_row_interlaces (certificate := cubicCertificate)
  exact interlaces_touchard_succ n

example (n : ℕ) : StrictInterl (touchard n) (touchard (n + 1)) := by
  fail_if_success rr_row_strictInterl (certificate := cubicCertificate)
  exact strictInterl_touchard_succ n

example (n : ℕ) : (touchard n).natDegree = n := by
  fail_if_success rr_row_natDegree (certificate := cubicCertificate)
  exact natDegree_touchard n

end RealRooted.Tactic.Examples.PoissonReplay
