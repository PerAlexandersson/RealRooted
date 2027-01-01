/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial fractions for the inverse of a polynomial with distinct roots

If `p = a ∏_{i ∈ s} (X - z i)` has distinct roots `z i` and `p(0) = 1`, then the power series
`1 / p` is the finite exponential sum `∑ i, -(z i p'(z i))⁻¹ (z i)⁻ⁿ`
(`coeff_invOfUnit_eq_sum`). Each summand is the geometric series of one Lagrange basis
polynomial. This is the residue formula used for the Hessenberg sections
(`RealRooted.Toeplitz.HessenbergSeries`) and for the trinomial rows
(`RealRooted.Toeplitz.TrinomialAccumulation`).
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.Toeplitz

private theorem geometric_mul_sub {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    PowerSeries.mk (fun n => z⁻¹ ^ n) *
      ((X - C z : K[X]) : PowerSeries K) = PowerSeries.C (-z) := by
  ext n
  cases n <;> simp [mul_sub, pow_succ', hz]

/-- **Partial fractions.** If `p = a ∏_{i ∈ s} (X - z i)` has distinct roots and `p(0) = 1`,
then the coefficients of the power series `1 / p` are the exponential sums
`∑ i, -(z i p'(z i))⁻¹ (z i)⁻ⁿ`. -/
theorem coeff_invOfUnit_eq_sum {K ι : Type*} [Field K]
    (p : K[X]) (hp : p.coeff 0 = 1) (s : Finset ι) (z : ι → K)
    (hs : s.Nonempty) (hz : Set.InjOn z s) (a : K)
    (hfactor : p = C a * Lagrange.nodal s z) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (p : PowerSeries K) 1) =
      ∑ i ∈ s, -(z i * p.derivative.eval (z i))⁻¹ * (z i)⁻¹ ^ n := by
  classical
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hfactor] at hp
  have hzn (i : ι) (hi : i ∈ s) : z i ≠ 0 := by
    intro h
    have hr : p.eval (z i) = 0 := by simp [hfactor, Lagrange.eval_nodal_at_node hi]
    simp [h, ← Polynomial.coeff_zero_eq_eval_zero, hp] at hr
  have hd (i : ι) : p.derivative.eval (z i) =
      a * (Lagrange.nodal s z).derivative.eval (z i) := by simp [hfactor]
  have hb (i : ι) (hi : i ∈ s) :
      C (p.derivative.eval (z i))⁻¹ * (C a * Lagrange.nodal (s.erase i) z) =
        Lagrange.basis s z i := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
      ← Lagrange.nodal_erase_eq_nodal_div hi,
      Lagrange.nodalWeight_eq_eval_derivative_nodal hi, hd]
    simp only [mul_inv_rev, ← mul_assoc, ← map_mul]
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  let F : PowerSeries K := ∑ i ∈ s,
    PowerSeries.C (-(z i * p.derivative.eval (z i))⁻¹) *
      PowerSeries.mk (fun n => (z i)⁻¹ ^ n)
  have hmul : F * (p : PowerSeries K) = 1 := by
    simp only [F, Finset.sum_mul]
    have he (i : ι) (hi : i ∈ s) :
        PowerSeries.C (-(z i * p.derivative.eval (z i))⁻¹) *
            PowerSeries.mk (fun n => (z i)⁻¹ ^ n) * (p : PowerSeries K) =
          ((Lagrange.basis s z i : K[X]) : PowerSeries K) := by
      have hp' : p = (X - C (z i)) * (C a * Lagrange.nodal (s.erase i) z) := by
        rw [hfactor, Lagrange.nodal_eq_mul_nodal_erase hi]
        ring
      conv_lhs => arg 2; rw [hp']
      rw [Polynomial.coe_mul, ← mul_assoc,
        mul_assoc (PowerSeries.C _), geometric_mul_sub (z i) (hzn i hi),
        ← map_mul]
      rw [show -(z i * p.derivative.eval (z i))⁻¹ * -z i = (p.derivative.eval (z i))⁻¹ by
        field_simp [hzn i hi], ← Polynomial.coe_C, ← Polynomial.coe_mul, hb i hi]
    rw [Finset.sum_congr rfl he]
    simpa [map_sum] using congrArg Polynomial.coeToPowerSeries.ringHom
      (Lagrange.sum_basis hz hs)
  have heq : F = PowerSeries.invOfUnit (p : PowerSeries K) 1 :=
    left_inv_eq_right_inv hmul (PowerSeries.mul_invOfUnit _ _ (by simpa using hp))
  rw [← heq]
  simp only [F, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

end RealRooted.Toeplitz
