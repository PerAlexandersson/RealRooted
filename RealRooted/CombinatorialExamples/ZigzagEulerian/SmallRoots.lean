/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.ZigzagEulerian.Definitions
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The initial zig-zag Eulerian rows

This records the splitness and simple negative roots of the first four actual
permutation sums, as in the small cases of `thm:zigzagEulerian`.
-/

public section

open Polynomial

namespace RealRooted.ZigzagEulerian

private theorem zigzagEulerianPolynomial_three_root_properties :
    (zigzagEulerianPolynomial 3).natDegree = 1 ∧
      (zigzagEulerianPolynomial 3).Splits ∧
      (zigzagEulerianPolynomial 3).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial 3).roots, r < 0 := by
  have hrow : zigzagEulerianPolynomial 3 = X + 1 := by
    rw [zigzagEulerianPolynomial_three]
    ring
  have hroots : (zigzagEulerianPolynomial 3).roots = {-1} := by
    rw [hrow]
    simpa using (Polynomial.roots_X_add_C (1 : ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrow]
    simp
  · rw [hrow]
    simpa [add_comm] using (Polynomial.Splits.X_add_C (1 : ℝ))
  · rw [hroots]
    simp
  · intro r hr
    rw [hroots] at hr
    simp only [Multiset.mem_singleton] at hr
    linarith

private theorem zigzagEulerianPolynomial_four_root_properties :
    (zigzagEulerianPolynomial 4).natDegree = 2 ∧
      (zigzagEulerianPolynomial 4).Splits ∧
      (zigzagEulerianPolynomial 4).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial 4).roots, r < 0 := by
  have hrow : zigzagEulerianPolynomial 4 =
      C (1 : ℝ) * X ^ 2 + C (3 : ℝ) * X + C (1 : ℝ) := by
    rw [zigzagEulerianPolynomial_four]
    norm_num only [map_one, map_ofNat]
    ring
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs0 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)
  have hs3 : Real.sqrt 5 < 3 := by nlinarith
  have hroots : (zigzagEulerianPolynomial 4).roots =
      {(-3 - Real.sqrt 5) / 2, (-3 + Real.sqrt 5) / 2} := by
    rw [hrow]
    exact (Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero one_ne_zero).2
      ⟨by ring, by nlinarith⟩
  have hdeg : (zigzagEulerianPolynomial 4).natDegree = 2 := by
    rw [hrow]
    exact Polynomial.natDegree_quadratic one_ne_zero
  have hneq : (-3 - Real.sqrt 5) / 2 ≠ (-3 + Real.sqrt 5) / 2 := fun h => by linarith
  refine ⟨hdeg, Polynomial.splits_iff_card_roots.mpr (by rw [hroots, hdeg]; simp),
    by rw [hroots]; simp [hneq], fun r hr => ?_⟩
  rw [hroots] at hr
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> linarith

/-- The first four actual zig-zag Eulerian rows have the expected degree,
split over `ℝ`, and have distinct strictly negative roots. The root condition
is vacuous for the constant rows `n = 1, 2`.
-/
theorem zigzagEulerianPolynomial_small_roots {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    (zigzagEulerianPolynomial n).natDegree = n - 2 ∧
      (zigzagEulerianPolynomial n).Splits ∧
      (zigzagEulerianPolynomial n).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial n).roots, r < 0 := by
  interval_cases n
  · simp [zigzagEulerianPolynomial_one]
  · simp [zigzagEulerianPolynomial_two]
  · simpa using zigzagEulerianPolynomial_three_root_properties
  · simpa using zigzagEulerianPolynomial_four_root_properties

end RealRooted.ZigzagEulerian
