/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Hermite
import RealRooted.ConjugateProduct.Signature
public import TauCeti.LinearAlgebra.Matrix.Signature
import RealRooted.ConjugateProduct.RootCounts
import Mathlib.Tactic.Linarith

/-!
# Endpoint root counts from weighted Hermite signatures

The endpoint corollaries in Section 3 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
All counts are of distinct real roots; the endpoint may be a multiple root.
-/

public section

namespace Polynomial

/-- At a root, twice the number of distinct roots strictly to its right is the
sum of the unweighted and linear-weight Hermite signatures, minus one. -/
theorem two_mul_card_roots_gt_eq_signatures_sub_one {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) {R : ℝ} (hR : p.IsRoot R) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      Matrix.signature (weightedHermiteMatrix p 1) +
        Matrix.signature (weightedHermiteMatrix p (X - C R)) - 1 := by
  classical
  rw [weightedHermiteMatrix_signature hp hd, weightedHermiteMatrix_signature hp hd]
  simp only [eval_one, sign_one, SignType.coe_one, Finset.sum_const, nsmul_eq_mul,
    mul_one, eval_sub, eval_X, eval_C]
  exact two_mul_card_roots_gt_eq_card_add_sum_sign_sub_one hp.ne_zero hR

/-- The squared and linear endpoint weights count distinct roots strictly to
the right of every endpoint, whether or not the endpoint itself is a root. -/
theorem two_mul_card_roots_gt_eq_signatures {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) (R : ℝ) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      Matrix.signature (weightedHermiteMatrix p ((X - C R) ^ 2)) +
        Matrix.signature (weightedHermiteMatrix p (X - C R)) := by
  classical
  rw [weightedHermiteMatrix_signature hp hd, weightedHermiteMatrix_signature hp hd]
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact two_mul_card_roots_gt_eq_sum_sign p R

/-- A real root is largest exactly when the two endpoint Hermite signatures
sum to one. The root is allowed to be repeated. -/
theorem signatures_eq_one_iff_isGreatest {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) {R : ℝ} (hR : p.IsRoot R) :
    Matrix.signature (weightedHermiteMatrix p 1) +
        Matrix.signature (weightedHermiteMatrix p (X - C R)) = 1 ↔
      IsGreatest {r : ℝ | p.IsRoot r} R := by
  classical
  have he := two_mul_card_roots_gt_eq_signatures_sub_one hp hd hR
  have hz : (p.roots.toFinset.filter fun r => R < r).card = 0 ↔
      ∀ r : ℝ, p.IsRoot r → r ≤ R := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [Multiset.mem_toFinset, mem_roots hp.ne_zero, not_lt]
  constructor
  · intro h
    have hc : ((p.roots.toFinset.filter fun r => R < r).card : ℤ) = 0 := by lia
    have hc' : (p.roots.toFinset.filter fun r => R < r).card = 0 := by exact_mod_cast hc
    exact ⟨hR, hz.mp hc'⟩
  · intro h
    have hc := hz.mpr h.2
    rw [hc, Nat.cast_zero, mul_zero] at he
    lia

end Polynomial
