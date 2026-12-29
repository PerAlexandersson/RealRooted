/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Order.Field.Rat
import RealRooted.CombinatorialExamples.CaoFu.Roots
import Mathlib.Tactic

/-!
# Rational comparison certificates for the Cao–Fu pencil

We make the comparison grid of Cao–Fu,
*Real-rooted Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*,
arXiv:2610.40496v1, Lemma 4.1, checkable by exact rational arithmetic.
The crown coefficients are computed from integer transfer traces, and a
rational grid with strict comparisons proves that every member of the
wheel-whirl segment `H_r - λ t B_(r-1)`, `0 ≤ λ ≤ 1`, has `2r-2` simple negative
roots. We certify every rank `3 ≤ r ≤ 11` in this way.

The general-rank analytic comparison estimates, Lemmas 4.2–4.5 of the paper,
remain open in RealRooted issue #2189; this file proves no case beyond rank 11.
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted.CaoFu

/-- The one-based minimum-entry transfer matrix `K_(q+1)` with natural entries. -/
def natTransferMatrix (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℕ :=
  Matrix.of fun i j => min i.val j.val + 1

/-- The real transfer trace is the cast of the natural transfer trace. -/
theorem transferTrace_eq_natCast (r q : ℕ) :
    transferTrace r q = ((Matrix.trace (natTransferMatrix q ^ r) : ℕ) : ℝ) := by
  have h := AddMonoidHom.map_trace (Nat.castRingHom ℝ) (natTransferMatrix q ^ r)
  rw [← RingHom.mapMatrix_apply, map_pow] at h
  have hK : (Nat.castRingHom ℝ).mapMatrix (natTransferMatrix q) =
      Matrix.of fun i j : Fin (q + 1) => (min i.val j.val + 1 : ℝ) := by
    ext i j
    simp [natTransferMatrix]
  rw [show ((Matrix.trace (natTransferMatrix q ^ r) : ℕ) : ℝ) =
    Nat.castRingHom ℝ (Matrix.trace (natTransferMatrix q ^ r)) from rfl, h, hK]
  rfl

/-- Binomial coefficients through descending factorials, which reduce in
linear time; the kernel evaluates the recursive `Nat.choose` exponentially. -/
def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- `fastChoose` agrees with `Nat.choose`. -/
@[simp] theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The numerator coefficient of Cao–Fu, equation (1.1), as an integer. -/
def numeratorCoeffInt (r i : ℕ) : ℤ :=
  ∑ j ∈ range (i + 1), (-1 : ℤ) ^ j * (fastChoose (2 * r + 1) j : ℤ) *
    ((Matrix.trace (natTransferMatrix (i - j) ^ r) : ℕ) : ℤ)

/-- The real numerator coefficient is the cast of the integer one. -/
theorem numeratorCoeff_eq_intCast (r i : ℕ) :
    numeratorCoeff r i = (numeratorCoeffInt r i : ℝ) := by
  simp only [numeratorCoeff, numeratorCoeffInt, transferTrace_eq_natCast, fastChoose_eq]
  push_cast
  rfl

/-- The integer coefficients of the rank-`n+2` crown polynomial, completed by
the reciprocity of Cao–Fu, Lemma 3.3. -/
def crownCoeffInt (n i : ℕ) : ℤ :=
  numeratorCoeffInt (n + 2) (min i (2 * (n + 1) - i))

private theorem lowerPolynomial_coeff (n i : ℕ) :
    (lowerPolynomial n).coeff i = if i ≤ n then numeratorCoeff (n + 2) i else 0 := by
  rw [lowerPolynomial, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i ≤ n <;> simp [hi]

private theorem crownPolynomial_coeff_le (n i : ℕ) (hi : i ≤ n + 1) :
    (crownPolynomial n).coeff i = numeratorCoeff (n + 2) i := by
  rw [crownPolynomial, coeff_add, coeff_add, coeff_reflect, revAt_le (by lia),
    lowerPolynomial_coeff, lowerPolynomial_coeff,
    ite_eq_right (show ¬2 * (n + 1) - i ≤ n by lia), coeff_C_mul_X_pow, add_zero]
  by_cases h : i = n + 1
  · subst i
    simp
  · rw [ite_eq_left (by lia), ite_eq_right h, add_zero]

/-- Every coefficient of the crown polynomial is the integer coefficient. -/
theorem crownPolynomial_coeff_eq_intCast {n i : ℕ} (hi : i ≤ 2 * (n + 1)) :
    (crownPolynomial n).coeff i = (crownCoeffInt n i : ℝ) := by
  rw [crownCoeffInt, ← numeratorCoeff_eq_intCast]
  by_cases hlow : i ≤ n + 1
  · rw [min_eq_left (by lia), crownPolynomial_coeff_le n i hlow]
  · have h := congrArg (fun P : ℝ[X] => P.coeff i) (crownPolynomial_reflect n)
    simp only [coeff_reflect, revAt_le hi] at h
    rw [min_eq_right (by lia), ← h, crownPolynomial_coeff_le n _ (by lia)]

/-- The crown polynomial evaluated at a rational point, by exact arithmetic. -/
def crownEvalRat (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ range (2 * (n + 1) + 1), (crownCoeffInt n i : ℚ) * x ^ i

/-- The correction `t B_(n+1)(t)` evaluated at a rational point. -/
def correctionEvalRat (n : ℕ) (x : ℚ) : ℚ :=
  x * ∑ i ∈ range (n + 2), (fastChoose (n + 1) i : ℚ) ^ 2 * x ^ i

/-- Real evaluation of the crown polynomial at a rational point is rational. -/
theorem crownPolynomial_eval_ratCast (n : ℕ) (x : ℚ) :
    (crownPolynomial n).eval (x : ℝ) = (crownEvalRat n x : ℝ) := by
  rw [eval_eq_sum_range' ((crownPolynomial_natDegree_le n).trans_lt (Nat.lt_succ_self _)),
    crownEvalRat]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  rw [crownPolynomial_coeff_eq_intCast (by have := mem_range.mp hi; lia)]

/-- Real evaluation of the correction at a rational point is rational. -/
theorem correction_eval_ratCast (n : ℕ) (x : ℚ) :
    (correction n).eval (x : ℝ) = (correctionEvalRat n x : ℝ) := by
  rw [correction, eval_mul, eval_X, binomialSquare, eval_finsetSum, correctionEvalRat]
  push_cast
  simp

/-- A rational comparison grid certifies Cao–Fu, Theorems 1.1–1.2, in one rank:
every member of the segment has full degree and simple negative roots. The grid
hypotheses are decidable, so they can be checked by exact computation. -/
theorem pencil_roots_of_rat_grid {n : ℕ} (hn : n ≠ 0) (x : Fin (n + 2) → ℚ)
    (hstep : ∀ i : Fin (n + 1), x i.castSucc < x i.succ)
    (hleft : x 0 = -1) (hright : x (Fin.last (n + 1)) = 0)
    (hdom : ∀ i, |correctionEvalRat n (x i)| <
      (-1 : ℚ) ^ (n + 1 - i.val) * crownEvalRat n (x i))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil n lam).natDegree = 2 * (n + 1) ∧ (pencil n lam).Splits ∧
      (pencil n lam).roots.Nodup ∧ ∀ z ∈ (pencil n lam).roots, z < 0 := by
  refine pencil_roots_of_sign_domination hn (fun i => (x i : ℝ))
    (Rat.cast_strictMono.comp (Fin.strictMono_iff_lt_succ.mpr hstep))
    (by simp [hleft]) (by simp [hright]) (fun i => ?_) hlam hlam₁
  rw [correction_eval_ratCast, crownPolynomial_eval_ratCast]
  exact_mod_cast hdom i

private theorem pencil_roots_1 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 1 lam).natDegree = 2 * (1 + 1) ∧ (pencil 1 lam).Splits ∧
      (pencil 1 lam).roots.Nodup ∧ ∀ z ∈ (pencil 1 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/3, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_2 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 2 lam).natDegree = 2 * (2 + 1) ∧ (pencil 2 lam).Splits ∧
      (pencil 2 lam).roots.Nodup ∧ ∀ z ∈ (pencil 2 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/6, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_3 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 3 lam).natDegree = 2 * (3 + 1) ∧ (pencil 3 lam).Splits ∧
      (pencil 3 lam).roots.Nodup ∧ ∀ z ∈ (pencil 3 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/5, -1/14, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_4 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 4 lam).natDegree = 2 * (4 + 1) ∧ (pencil 4 lam).Splits ∧
      (pencil 4 lam).roots.Nodup ∧ ∀ z ∈ (pencil 4 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/4, -1/9, -1/32, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_5 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 5 lam).natDegree = 2 * (5 + 1) ∧ (pencil 5 lam).Splits ∧
      (pencil 5 lam).roots.Nodup ∧ ∀ z ∈ (pencil 5 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/3, -1/6, -1/17, -1/67, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_6 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 6 lam).natDegree = 2 * (6 + 1) ∧ (pencil 6 lam).Splits ∧
      (pencil 6 lam).roots.Nodup ∧ ∀ z ∈ (pencil 6 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/3, -1/5, -1/11, -1/30, -1/139, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_7 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 7 lam).natDegree = 2 * (7 + 1) ∧ (pencil 7 lam).Splits ∧
      (pencil 7 lam).roots.Nodup ∧ ∀ z ∈ (pencil 7 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/3, -1/4, -1/8, -1/18, -1/54, -1/284, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_8 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 8 lam).natDegree = 2 * (8 + 1) ∧ (pencil 8 lam).Splits ∧
      (pencil 8 lam).roots.Nodup ∧ ∀ z ∈ (pencil 8 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -1/2, -1/3, -1/4, -1/7, -1/13, -1/29, -1/94, -1/573, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

private theorem pencil_roots_9 {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil 9 lam).natDegree = 2 * (9 + 1) ∧ (pencil 9 lam).Splits ∧
      (pencil 9 lam).roots.Nodup ∧ ∀ z ∈ (pencil 9 lam).roots, z < 0 :=
  pencil_roots_of_rat_grid (by norm_num)
    ![-1, -2/3, -1/2, -1/4, -1/6, -1/10, -1/19, -1/46, -1/163, -1/1147, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlam hlam₁

/-- Cao–Fu, Theorem 1.2 for the explicit polynomials in every rank `3 ≤ r ≤ 11`:
each member of the wheel-whirl segment has degree `2r-2` and simple negative
roots. Each rank is certified by an explicit rational comparison grid. -/
theorem pencil_rank_roots_of_le_eleven {r : ℕ} (hr : 3 ≤ r) (hr₁ : r ≤ 11)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil (r - 2) lam).natDegree = 2 * r - 2 ∧ (pencil (r - 2) lam).Splits ∧
      (pencil (r - 2) lam).roots.Nodup ∧ ∀ z ∈ (pencil (r - 2) lam).roots, z < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by lia⟩
  rw [show n + 2 - 2 = n by lia, show 2 * (n + 2) - 2 = 2 * (n + 1) by lia]
  have hn₁ : 1 ≤ n := by lia
  have hn₂ : n ≤ 9 := by lia
  interval_cases n
  · exact pencil_roots_1 hlam hlam₁
  · exact pencil_roots_2 hlam hlam₁
  · exact pencil_roots_3 hlam hlam₁
  · exact pencil_roots_4 hlam hlam₁
  · exact pencil_roots_5 hlam hlam₁
  · exact pencil_roots_6 hlam hlam₁
  · exact pencil_roots_7 hlam hlam₁
  · exact pencil_roots_8 hlam hlam₁
  · exact pencil_roots_9 hlam hlam₁

end RealRooted.CaoFu
