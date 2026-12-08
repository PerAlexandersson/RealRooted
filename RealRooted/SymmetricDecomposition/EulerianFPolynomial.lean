module

public import RealRooted.SymmetricDecomposition.FPolynomial
public import RealRooted.EulerOperator
public import RealRooted.GeneralizedEulerian
import RealRooted.SymmetricDecomposition.FPolynomialRecurrence
import RealRooted.Interlacing.WindowInduction

/-!
# Eulerian f-polynomial recurrence models

The A019538 differential recurrence is the f-transform of the existing ordinary
Eulerian model `generalizedEulerian 1 n`. A lag-two derivative recurrence, with
seeds zero and one, is its interval Euler image on the positive-index tail.
These shared identities and the weak interlacing transport implement the
library part of issue #2285 without an OEIS-specific or stretch import.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The Eulerian recurrence with constant seed identifies the existing unit
parameter generalized Eulerian family. -/
theorem eq_generalizedEulerian_one_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1)
    (hrec : ∀ n, P (n + 1) = X * (1 - X) * (P n).derivative +
      (1 + C ((n : ℝ) + 1) * X) * P n) (n : ℕ) :
    P n = generalizedEulerian 1 n := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
      rw [hrec, generalizedEulerian_succ, ih]
      simp only [one_mul, map_one]
      ring

/-- A019538's differential recurrence identifies the ordinary Eulerian
`fPolynomial` transform, without importing an OEIS or stretch module. -/
theorem eq_fPolynomial_generalizedEulerian_one_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1)
    (hrec : ∀ n, P (n + 1) = X * (1 + X) * (P n).derivative +
      (1 + 2 * X) * P n) (n : ℕ) :
    P n = fPolynomial n (generalizedEulerian 1 n) := by
  have ha : fPolynomial 2 (X * (1 - X) : ℝ[X]) = X := by
    norm_num [fPolynomial_two, Polynomial.coeff_one]
    ring
  have hb (k : ℕ) : fPolynomial 1 (1 + C ((k : ℝ) + 1) * X) =
      (1 + C ((k : ℝ) + 2) * X : ℝ[X]) := by
    norm_num [fPolynomial_one, Polynomial.coeff_one, map_add, map_ofNat]
    ring
  apply eq_fPolynomial_of_derivRec
    (a := fun _ => X * (1 - X)) (b := fun k => 1 + C ((k : ℝ) + 1) * X)
  · intro k
    compute_degree!
  · intro k
    compute_degree!
  · intro k
    rw [generalizedEulerian_succ]
    simp only [one_mul, map_one]
    ring
  · intro k
    exact (generalizedEulerian_natDegree 1 k).le
  · intro k
    rw [hrec, ha, hb]
    simp only [map_add, map_ofNat]
    ring
  · simpa [generalizedEulerian, fPolynomial, Polynomial.coeff_one] using hzero

/-- A nonzero nonnegative-coefficient f-transform has a positive top coefficient
and no coefficients above its ambient degree. -/
theorem fPolynomial_coeff_top_pos_and_above {p : ℝ[X]} {n : ℕ}
    (hdeg : p.natDegree ≤ n) (hp : HasNonnegCoeffs p) (hp0 : p ≠ 0) :
    0 < (fPolynomial n p).coeff n ∧
      ∀ k > n, (fPolynomial n p).coeff k = 0 := by
  constructor
  · rw [coeff_fPolynomial_top_eq_eval_one hdeg]
    exact eval_one_pos_of_hasNonnegCoeffs hp hp0
  · intro k hk
    exact coeff_eq_zero_of_natDegree_lt ((fPolynomial_natDegree_le n p).trans_lt hk)

/-- The nonzero tail of the lag-two Eulerian recurrence is an interval Euler
step. The initial zero row is part of the hypotheses, so it is never silently
included in a nonzero interlacing assertion. -/
theorem eq_intervalEulerOperator_of_eulerian_recurrences
    {P Q : ℕ → ℝ[X]} (hPzero : P 0 = 1)
    (hP : ∀ n, P (n + 1) = X * (1 + X) * (P n).derivative + (1 + 2 * X) * P n)
    (hQzero : Q 0 = 0) (hQone : Q 1 = 1)
    (hQ : ∀ n, Q (n + 2) = X * (1 + X) * (Q (n + 1)).derivative -
      C ((n : ℝ) + 2) * X ^ 2 * (1 + X) * (Q n).derivative +
      (1 + C ((n : ℝ) + 3) * X) * Q (n + 1) -
      C ((n : ℝ) + 2) * X ^ 2 * Q n) (n : ℕ) :
    Q (n + 1) = (1 - C (n : ℝ) * X) * P n + X * (1 + X) * (P n).derivative := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [hPzero] using hQone
  | one =>
      rw [show 1 + 1 = 0 + 2 by lia, hQ, hQzero, hQone]
      simp only [hP 0, hPzero, Nat.cast_zero, Nat.cast_one, derivative_one,
        derivative_zero, derivative_add, derivative_mul, derivative_X, derivative_ofNat,
        mul_zero, sub_zero, zero_add, map_one, mul_one,
        map_ofNat]
      ring
  | more n ih ih_succ =>
      rw [show n + 2 + 1 = (n + 1) + 2 by lia, hQ, ih_succ, ih]
      simp only [hP (n + 1), hP n, derivative_add, derivative_sub, derivative_mul,
        derivative_C, derivative_X, derivative_one, derivative_ofNat]
      push_cast
      simp only [map_add, map_one, map_ofNat, derivative_zero]
      ring

/-- The nonzero Eulerian tail construction preserves adjacent weak interlacing.
The ambient degrees are those of the source rows, as used in recurrence models. -/
theorem Interlaces.fPolynomial_thetaPlusOne {p q : ℝ[X]} (h : Interlaces p q)
    (hp : HasNonnegCoeffs p) (hq : HasNonnegCoeffs q) :
    Interlaces (fPolynomial p.natDegree (RealRooted.thetaPlusOne p))
      (fPolynomial q.natDegree (RealRooted.thetaPlusOne q)) := by
  have ht := h.thetaPlusOne
  have hpone : ∀ r ∈ (RealRooted.thetaPlusOne p).roots, r < 1 := fun r hr =>
    (roots_nonpos_of_hasNonnegCoeffs hp.thetaPlusOne r hr).trans_lt zero_lt_one
  have hqone : ∀ r ∈ (RealRooted.thetaPlusOne q).roots, r < 1 := fun r hr =>
    (roots_nonpos_of_hasNonnegCoeffs hq.thetaPlusOne r hr).trans_lt zero_lt_one
  have hp1 : ¬ (RealRooted.thetaPlusOne p).IsRoot 1 :=
    (eval_one_pos_of_hasNonnegCoeffs hp.thetaPlusOne ht.2.1.1).ne'
  have hq1 : ¬ (RealRooted.thetaPlusOne q).IsRoot 1 :=
    (eval_one_pos_of_hasNonnegCoeffs hq.thetaPlusOne ht.1.1).ne'
  have hpos := ht.toStrictInterl.fPolynomial_natDegree_of_roots_lt_one hpone hqone
  have hi := hpos.toInterlaces (by
    rw [natDegree_fPolynomial_natDegree hp1, natDegree_fPolynomial_natDegree hq1]
    exact ht.2.2.1)
  simpa only [natDegree_thetaPlusOne_of_ne_zero h.2.1.1,
    natDegree_thetaPlusOne_of_ne_zero h.1.1] using hi

end RealRooted
