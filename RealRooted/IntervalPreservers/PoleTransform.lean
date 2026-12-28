module

public import RealRooted.IntervalPreservers.Main
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp

/-!
# Moving an omitted output point to infinity

We keep the exact image target in `eq:pole`. The transform is defined
in a degree box and permits lower-degree original outputs. Its top
coefficient is the original evaluation at the omitted point.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The transformed target, including the added zero and no closure
(`eq:pole`). -/
@[expose] def poleTarget (a : ℝ) (J : Set ℝ) : Set ℝ :=
  {0} ∪ ((fun u : ℝ => 1 / (u - a)) '' J)

/-- Output transformation `y^D f(a+1/y)` in its degree box (`eq:pole`). -/
@[expose] def poleTransform (D : ℕ) (a : ℝ) (p : ℂ[X]) : ℂ[X] :=
  mobiusTransform D (a : ℂ) 1 1 0 p

/-- The transform of zero is zero (`eq:pole`). -/
@[simp] theorem poleTransform_zero (D : ℕ) (a : ℝ) : poleTransform D a 0 = 0 := by
  exact mobiusTransform_zero D (a : ℂ) 1 1 0

/-- The transform is bounded by the chosen degree box (`eq:pole`). -/
theorem poleTransform_natDegree_le (D : ℕ) (a : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ D) :
    (poleTransform D a p).natDegree ≤ D := natDegree_mobiusTransform_le D _ _ _ _ hp

/-- No nonzero output in the degree box is killed by the transform
(`eq:pole`). -/
theorem poleTransform_ne_zero (D : ℕ) (a : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ D)
    (hp0 : p ≠ 0) : poleTransform D a p ≠ 0 := by
  exact mobiusTransform_ne_zero D (a : ℂ) 1 1 0 hp0 hp (by norm_num)

/-- Rational evaluation of the transform, away from zero (`eq:pole`). -/
theorem poleTransform_eval (D : ℕ) (a : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ D)
    (y : ℂ) (hy : y ≠ 0) :
    (poleTransform D a p).eval y = y ^ D * p.eval ((a : ℂ) + 1 / y) := by
  rw [poleTransform, eval_mobiusTransform D (a : ℂ) 1 1 0 hp (by simpa using hy)]
  simp only [one_mul, add_zero]
  congr 2
  field_simp

/-- The top coefficient is the value at the omitted original point,
even when the original output has degree less than `D` (`eq:pole`). -/
theorem poleTransform_coeff_top (D : ℕ) (a : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ D) :
    (poleTransform D a p).coeff D = p.eval (a : ℂ) := by
  rw [poleTransform, mobiusTransform_eq_sum D _ _ _ _ hp, finsetSum_coeff,
    eval_eq_sum_range' (n := D + 1) (by lia)]
  apply sum_congr rfl
  intro k hk
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [C_1, C_0, one_mul, add_zero, coeff_C_mul]
  rw [coeff_mul_X_pow', ite_eq_left (Nat.sub_le D k), Nat.sub_sub_self hkD]
  have hlin : (C (a : ℂ) * X + 1).natDegree ≤ 1 := by compute_degree
  have hpow := coeff_pow_of_natDegree_le (p := C (a : ℂ) * X + 1) hlin (m := k)
  have hcoef : (C (a : ℂ) * X + 1).coeff 1 = (a : ℂ) := by
    norm_num [coeff_add, coeff_C_mul, coeff_X, coeff_one]
  rw [hcoef, Nat.mul_one] at hpow
  exact congrArg (fun z : ℂ => p.coeff k * z) hpow

/-- Roots at a nonzero transformed point correspond exactly to roots
at its reciprocal affine preimage (`eq:pole`). -/
theorem poleTransform_isRoot_iff (D : ℕ) (a : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ D)
    (y : ℂ) (hy : y ≠ 0) :
    (poleTransform D a p).IsRoot y ↔ p.IsRoot ((a : ℂ) + 1 / y) := by
  simp only [IsRoot.def, poleTransform_eval D a p hp y hy, mul_eq_zero,
    pow_ne_zero D hy, false_or]

/-- A root away from the pole goes to its exact reciprocal point
(`eq:pole`). -/
theorem poleTransform_inverse_isRoot_iff (D : ℕ) (a : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ D)
    (z : ℂ) (hz : z ≠ (a : ℂ)) :
    (poleTransform D a p).IsRoot ((z - (a : ℂ))⁻¹) ↔ p.IsRoot z := by
  rw [poleTransform_isRoot_iff D a p hp _ (inv_ne_zero (sub_ne_zero.mpr hz))]
  have he : (a : ℂ) + 1 / (z - (a : ℂ))⁻¹ = z := by rw [one_div, inv_inv]; ring
  rw [he]

end

end

end RealRooted.IntervalPreservers
