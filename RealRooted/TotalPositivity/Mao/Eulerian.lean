/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.TotalPositivity.Mao.Uniform
public import RealRooted.GeneralizedEulerian
public import RealRooted.CombinatorialExamples.TypeBEulerian
public import RealRooted.CombinatorialExamples.StirlingPermutations
public import RealRooted.TuranHurwitz.Recurrence
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Order-three total positivity of Eulerian triangles

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2608_29224/UniformExtensions.lean`.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224,
Theorem 4.1 and Corollary 4.2.

The ordinary and type B triangles use the existing polynomial definitions. The colored
triangle uses `TuranHurwitz.coloredEulerian`. The general Stirling recurrence is stated
for arbitrary rows, and its `m = 2` application uses the existing `stirlingPermutations`.
Rows and columns are shifted as in the paper: ordinary rows enumerate permutations of
size `n + 1`; Stirling rows enumerate size `n + 1` with exponent shifted down by one.
-/

public section

open Polynomial

namespace RealRooted.Mao

/-- The generalized Eulerian triangle is TN of order three with positive admissible minors.
The ordinary Eulerian triangle is `c = 1`, and the type B triangle is `c = 2`. -/
theorem generalizedEulerian_isTotallyNonnegOfOrder_three {c : ℝ} (hc : 0 < c) :
    Matrix.IsTotallyNonnegOfOrder 3 (fun n k ↦ (generalizedEulerian c n).coeff k : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3
        (fun n k ↦ (generalizedEulerian c n).coeff k : Matrix ℕ ℕ ℝ) := by
  apply coeff_isTotallyNonnegOfOrder_three_of_recurrence
    (α := fun _ ↦ 1) (β := c) rfl
    (fun n ↦ by simpa only [mul_comm] using generalizedEulerian_succ c n) hc
    (fun _ ↦ zero_lt_one) (fun _ ↦ by simpa only [sub_self, zero_add] using hc.le)

/-- The ordinary Eulerian triangle, in RealRooted's generalized Eulerian convention. -/
theorem eulerian_isTotallyNonnegOfOrder_three :
    Matrix.IsTotallyNonnegOfOrder 3 (fun n k ↦ (generalizedEulerian 1 n).coeff k : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3
        (fun n k ↦ (generalizedEulerian 1 n).coeff k : Matrix ℕ ℕ ℝ) :=
  generalizedEulerian_isTotallyNonnegOfOrder_three zero_lt_one

/-- The existing type B Eulerian triangle satisfies both conclusions of Corollary 4.2. -/
theorem typeBEulerian_isTotallyNonnegOfOrder_three :
    Matrix.IsTotallyNonnegOfOrder 3 (fun n k ↦ (typeBEulerian n).coeff k : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3
        (fun n k ↦ (typeBEulerian n).coeff k : Matrix ℕ ℕ ℝ) := by
  refine coeff_isTotallyNonnegOfOrder_three_of_recurrence
    (α := fun _ ↦ 1) (β := 2) typeBEulerian_zero ?_ (by norm_num)
    (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
  intro n
  simpa only [typeBEulerianCoeffA, typeBEulerianCoeffB, mul_comm (n : ℝ) 2] using
    typeBEulerian_succ n

/-- The existing colored Eulerian triangle satisfies Corollary 4.2 for at least two colors. -/
theorem coloredEulerian_isTotallyNonnegOfOrder_three {r : ℕ} (hr : 2 ≤ r) :
    Matrix.IsTotallyNonnegOfOrder 3
      (fun n k ↦ (TuranHurwitz.coloredEulerian r n).coeff k : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3
        (fun n k ↦ (TuranHurwitz.coloredEulerian r n).coeff k : Matrix ℕ ℕ ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine coeff_isTotallyNonnegOfOrder_three_of_recurrence
    (α := fun _ ↦ (r : ℝ) - 1) (β := r) rfl ?_ (by linarith)
    (fun _ ↦ by linarith)
    (fun _ ↦ by simp only [sub_self, zero_add]; positivity)
  intro n
  change TuranHurwitz.family _ (n + 1) = _
  rw [TuranHurwitz.family_succ]
  simp only [TuranHurwitz.coloredEulerian, TuranHurwitz.shiftedVariable, add_zero, mul_zero,
    zero_mul, zero_add,
    map_zero, map_one]
  simp only [map_add, map_sub, map_mul, map_one, map_zero]
  ring

/-- The full `m`-Stirling recurrence of Corollary 4.2, with no root or minor assumption.
The model identity is the explicit recurrence boundary; no combinatorial enumeration model
for general `m` is introduced here. -/
theorem stirling_isTotallyNonnegOfOrder_three {m : ℕ} (hm : 1 ≤ m) {P : ℕ → ℝ[X]}
    (h0 : P 0 = 1)
    (hrec : ∀ n, P (n + 1) =
      (1 + C ((m : ℝ) * ((n : ℝ) + 1)) * X) * P n +
        X * (1 - X) * (P n).derivative) :
    Matrix.IsTotallyNonnegOfOrder 3 (fun n k ↦ (P n).coeff k : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3 (fun n k ↦ (P n).coeff k : Matrix ℕ ℕ ℝ) := by
  refine coeff_isTotallyNonnegOfOrder_three_of_recurrence
    (α := fun n ↦ ((m : ℝ) - 1) * n + m) (β := 1) h0 ?_ zero_lt_one ?_ ?_
  · exact fun n => by
      simp only [hrec n, map_one, one_mul]
      congr 4
      ring
  · exact fun n => by nlinarith [n.cast_nonneg (α := ℝ), (Nat.one_le_cast (α := ℝ)).2 hm]
  · exact fun n => by nlinarith [(n.cast_succ : ((n + 1 : ℕ) : ℝ) = n + 1)]

/-- Removing the forced factor `X` from shifted Stirling-permutation rows gives the
`m = 2` recurrence used in Mao's paper. -/
private lemma divX_stirlingPermutations_succ (n : ℕ) :
    (stirlingPermutations (n + 2)).divX =
      (1 + C (2 * ((n : ℝ) + 1)) * X) * (stirlingPermutations (n + 1)).divX +
        X * (1 - X) * ((stirlingPermutations (n + 1)).divX).derivative := by
  have hx (j : ℕ) : X * (stirlingPermutations (j + 1)).divX =
      stirlingPermutations (j + 1) := by
    have hzero : (stirlingPermutations (j + 1)).coeff 0 = 0 := by
      rw [stirlingPermutations_succ, stirlingPermutationsCoeffA,
        stirlingPermutationsCoeffB]
      simp only [mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        zero_add]
    simpa only [hzero, map_zero, add_zero] using
      X_mul_divX_add (stirlingPermutations (j + 1))
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  rw [hx (n + 1), stirlingPermutations_succ, stirlingPermutationsCoeffA,
    stirlingPermutationsCoeffB]
  conv_lhs => rw [← hx n, derivative_mul, derivative_X]
  simp only [one_mul, map_add, map_mul, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
  ring

/-- The existing Stirling-permutation polynomials, with the paper's row and exponent shifts. -/
theorem stirlingPermutations_isTotallyNonnegOfOrder_three :
    Matrix.IsTotallyNonnegOfOrder 3
      (fun n k ↦ (stirlingPermutations (n + 1)).coeff (k + 1) : Matrix ℕ ℕ ℝ) ∧
      Matrix.HasPosAdmissibleMinors 3
        (fun n k ↦ (stirlingPermutations (n + 1)).coeff (k + 1) : Matrix ℕ ℕ ℝ) := by
  have hseed : (stirlingPermutations (0 + 1)).divX = 1 := by
    rw [stirlingPermutations_one]
    simpa using (divX_X_pow (R := ℝ) (n := 1))
  have h := stirling_isTotallyNonnegOfOrder_three (m := 2) (by decide)
    (P := fun n ↦ (stirlingPermutations (n + 1)).divX)
    hseed divX_stirlingPermutations_succ
  simpa only [Polynomial.coeff_divX] using h

end RealRooted.Mao
