/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.Polynomial.Factorization
public import Mathlib.Tactic

/-!
# A real quadratic divisor of every polynomial of degree at least two

This is the nonmonic corollary of Mathlib's
`Polynomial.IsMonicOfDegree.eq_isMonicOfDegree_two_mul_isMonicOfDegree`.
-/

public section

noncomputable section

namespace Polynomial

/-- Every real polynomial of degree at least two has a monic quadratic divisor. -/
theorem exists_monic_natDegree_two_dvd (p : ℝ[X]) (hp : 2 ≤ p.natDegree) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = 2 ∧ q ∣ p := by
  classical
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hmonic : IsMonicOfDegree (normalize p) (p.natDegree - 2 + 2) := by
    refine ⟨?_, monic_normalize hp0⟩
    simp only [natDegree_normalize]
    lia
  obtain ⟨q, r, hq, _, hfactor⟩ :=
    hmonic.eq_isMonicOfDegree_two_mul_isMonicOfDegree
  refine ⟨q, hq.monic, hq.natDegree_eq, ?_⟩
  apply dvd_normalize_iff.mp
  exact ⟨r, hfactor⟩

/-- The coefficient form of a real monic quadratic. -/
theorem Monic.eq_X_sq_add_C_mul_X_add_C {q : ℝ[X]} (hq : q.Monic)
    (hdeg : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have hlead : q.coeff 2 = 1 := by simpa [hdeg] using hq.coeff_natDegree
  calc
    q = ∑ i ∈ Finset.range 3, C (q.coeff i) * X ^ i := by
      simpa [hdeg] using q.as_sum_range_C_mul_X_pow
    _ = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      simp [Finset.sum_range_succ, hlead]
      ring

/-- A real monic quadratic splits into two real linear factors or a
conjugate-pair factor with positive imaginary parameter. -/
theorem Monic.eq_mul_X_sub_C_or_sq_add_C_sq {q : ℝ[X]} (hq : q.Monic)
    (hdeg : q.natDegree = 2) :
    (∃ a t : ℝ, q = (X - C a) * (X - C t)) ∨
      (∃ a b : ℝ, 0 < b ∧ q = (X - C a) ^ 2 + C (b ^ 2)) := by
  have hshape := Monic.eq_X_sq_add_C_mul_X_add_C hq hdeg
  generalize q.coeff 1 = k at hshape
  generalize q.coeff 0 = p at hshape
  subst hshape
  by_cases hdisc : 0 ≤ k ^ 2 - 4 * p
  · obtain ⟨a, t, rfl, rfl⟩ : ∃ a t : ℝ, k = -(a + t) ∧ p = a * t :=
      ⟨(-k + √(k ^ 2 - 4 * p)) / 2, (-k - √(k ^ 2 - 4 * p)) / 2, by ring,
        by nlinarith [Real.sq_sqrt hdisc]⟩
    refine Or.inl ⟨a, t, ?_⟩
    simp only [map_neg, map_add, map_mul]
    ring
  · have hdisc' : 0 < 4 * p - k ^ 2 := by linarith
    obtain ⟨a, b, hb, rfl, rfl⟩ : ∃ a b : ℝ, 0 < b ∧ k = -(2 * a) ∧ p = a ^ 2 + b ^ 2 :=
      ⟨-k / 2, √(4 * p - k ^ 2) / 2, half_pos (Real.sqrt_pos.2 hdisc'), by ring,
        by nlinarith [Real.sq_sqrt hdisc'.le]⟩
    refine Or.inr ⟨a, b, hb, ?_⟩
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring

end Polynomial
