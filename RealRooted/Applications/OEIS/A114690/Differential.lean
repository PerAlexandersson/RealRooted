/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-!
# The differential recurrence of the weak-ascent Motzkin series

We retain the structural quadratic-to-ODE-to-recurrence argument from
`ProofsOeis/A114690.lean` at revision `1cb15754`, as prescribed by the
unpublished, refereed short proof of A114690 and RealRooted issue #2216.
-/

@[expose] public section

noncomputable section

namespace RealRooted.A114690

open Polynomial

/-- The time variable in the weak-ascent Motzkin series. -/
def seriesZ : PowerSeries ℝ[X] := PowerSeries.X

/-- The weak-ascent parameter in the coefficient ring. -/
def seriesX : PowerSeries ℝ[X] := PowerSeries.C X

/-- A quadratic Motzkin-series equation implies its first-order differential
equation.  This is the algebraic elimination step behind the generated
order-four recurrence. -/
theorem ode_of_quadratic (F : PowerSeries ℝ[X])
    (hquad :
      F = 1 + seriesZ * F +
        seriesZ ^ 2 * (1 - seriesX) * F +
        seriesZ ^ 2 * seriesX * F ^ 2) :
    seriesZ *
          (1 - 2 * seriesZ -
            (1 + 2 * seriesX) * seriesZ ^ 2 +
            2 * (1 - seriesX) * seriesZ ^ 3 +
            (1 - seriesX) ^ 2 * seriesZ ^ 4) *
        PowerSeries.derivative F =
      (-2 + 3 * seriesZ +
          (1 + 2 * seriesX) * seriesZ ^ 2 +
          (seriesX - 1) * seriesZ ^ 3) * F +
        (2 + 2 * (1 - seriesX) * seriesZ ^ 2) := by
  let A : PowerSeries ℝ[X] := seriesX * seriesZ ^ 2
  let B : PowerSeries ℝ[X] :=
    seriesZ + seriesZ ^ 2 * (1 - seriesX) - 1
  let D : PowerSeries ℝ[X] := B ^ 2 - 4 * A
  let Q : PowerSeries ℝ[X] :=
    seriesX * seriesZ ^ 3 +
      2 * seriesX * seriesZ ^ 2 -
      seriesZ ^ 3 + seriesZ ^ 2 +
      3 * seriesZ - 2
  let R : PowerSeries ℝ[X] :=
    -2 * seriesX * seriesZ ^ 2 +
      2 * seriesZ ^ 2 + 2
  let L : PowerSeries ℝ[X] :=
    seriesZ * D * PowerSeries.derivative F -
      Q * F - R
  have hq : A * F ^ 2 + B * F + 1 = 0 := by
    dsimp [A, B]
    linear_combination -hquad
  have hq' :
      (2 * A * F + B) * PowerSeries.derivative F +
          (2 * seriesX * seriesZ) * F ^ 2 +
          (1 + 2 * seriesZ * (1 - seriesX)) * F = 0 := by
    have h := congrArg (PowerSeries.derivative) hq
    simp only [map_zero] at h
    simp [A, B, seriesX, seriesZ, pow_two,
      Derivation.leibniz, smul_eq_mul] at h
    dsimp [A, B, seriesX, seriesZ] at h ⊢
    ring_nf at h ⊢
    exact h
  have hid :
      (2 * A * F + B) * L - seriesZ * D *
          ((2 * A * F + B) * PowerSeries.derivative F +
            (2 * seriesX * seriesZ) * F ^ 2 +
            (1 + 2 * seriesZ * (1 - seriesX)) * F) =
        -2 * (seriesX * seriesZ ^ 2 -
            seriesZ ^ 2 - 1) *
          (seriesX * seriesZ ^ 2 -
            seriesZ ^ 2 - seriesZ + 1) *
          (A * F ^ 2 + B * F + 1) := by
    dsimp [A, B, D, Q, R, L]
    ring
  rw [hq, hq'] at hid
  simp only [mul_zero, sub_zero] at hid
  have hfactor : 2 * A * F + B ≠ 0 := by
    intro hz
    have hc := congrArg
      (PowerSeries.constantCoeff : PowerSeries ℝ[X] →+* ℝ[X]) hz
    simp [A, B, seriesX, seriesZ] at hc
  have hL : L = 0 := (mul_eq_zero.mp hid).resolve_left hfactor
  dsimp [A, B, D, Q, R, L, seriesX, seriesZ] at hL ⊢
  linear_combination hL

/-- Extracting coefficient `z^(n+5)` from the Motzkin-series differential
equation gives the denominator-free recurrence used by `A114690`. -/
theorem coeff_recurrence_of_ode (F : PowerSeries ℝ[X])
    (hode :
      seriesZ *
            (1 - 2 * seriesZ -
              (1 + 2 * seriesX) * seriesZ ^ 2 +
              2 * (1 - seriesX) * seriesZ ^ 3 +
              (1 - seriesX) ^ 2 * seriesZ ^ 4) *
          PowerSeries.derivative F =
        (-2 + 3 * seriesZ +
            (1 + 2 * seriesX) * seriesZ ^ 2 +
            (seriesX - 1) * seriesZ ^ 3) * F +
          (2 + 2 * (1 - seriesX) * seriesZ ^ 2))
    (n : ℕ) :
    ((n : ℝ[X]) + 7) * PowerSeries.coeff (n + 5) F =
      (2 * (n : ℝ[X]) + 11) * PowerSeries.coeff (n + 4) F +
        ((n : ℝ[X]) + 4) * (1 + 2 * X) *
          PowerSeries.coeff (n + 3) F +
        (2 * (n : ℝ[X]) + 5) * (X - 1) *
          PowerSeries.coeff (n + 2) F -
        ((n : ℝ[X]) + 1) * (X - 1) ^ 2 *
          PowerSeries.coeff (n + 1) F := by
  have hode' :
      PowerSeries.X ^ 1 * PowerSeries.derivative F -
            PowerSeries.C (2 : ℝ[X]) *
              (PowerSeries.X ^ 2 * PowerSeries.derivative F) -
            PowerSeries.X ^ 3 * PowerSeries.derivative F -
            PowerSeries.C (2 * X) *
              (PowerSeries.X ^ 3 * PowerSeries.derivative F) +
            PowerSeries.C (2 : ℝ[X]) *
              (PowerSeries.X ^ 4 * PowerSeries.derivative F) -
            PowerSeries.C (2 * X) *
              (PowerSeries.X ^ 4 * PowerSeries.derivative F) +
            PowerSeries.X ^ 5 * PowerSeries.derivative F -
            PowerSeries.C (2 * X) *
              (PowerSeries.X ^ 5 * PowerSeries.derivative F) +
            PowerSeries.C (X ^ 2) *
              (PowerSeries.X ^ 5 * PowerSeries.derivative F) =
        PowerSeries.C (-2 : ℝ[X]) * F +
            PowerSeries.C (3 : ℝ[X]) * (PowerSeries.X ^ 1 * F) +
            PowerSeries.X ^ 2 * F +
            PowerSeries.C (2 * X) * (PowerSeries.X ^ 2 * F) +
            PowerSeries.C X * (PowerSeries.X ^ 3 * F) -
            PowerSeries.X ^ 3 * F +
            PowerSeries.C (2 : ℝ[X]) +
            PowerSeries.C (2 : ℝ[X]) * PowerSeries.X ^ 2 -
            PowerSeries.C (2 * X) * PowerSeries.X ^ 2 := by
    dsimp [seriesX, seriesZ] at hode
    simp only [map_mul, map_pow, map_neg, map_ofNat] at hode ⊢
    linear_combination hode
  have h := congrArg (PowerSeries.coeff (n + 5)) hode'
  simp only [map_add, map_sub] at h
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  simp only [ite_eq_left (by lia : 1 ≤ n + 5), ite_eq_left (by lia : 2 ≤ n + 5),
    ite_eq_left (by lia : 3 ≤ n + 5), ite_eq_left (by lia : 4 ≤ n + 5),
    ite_eq_left (by lia : 5 ≤ n + 5)] at h
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C,
    PowerSeries.coeff_X_pow, ite_eq_right (by lia : n + 5 ≠ 0),
    ite_eq_right (by lia : n + 5 ≠ 2)] at h
  push_cast at h ⊢
  linear_combination h

end RealRooted.A114690
