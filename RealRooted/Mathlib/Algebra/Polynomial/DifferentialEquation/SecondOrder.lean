/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Tactic

/-!
# Algebraic lemmas for second-order polynomial differential equations

The results in this file do not depend on a particular classical polynomial
family. They isolate an ordinary-point simple-root criterion and a factorized
second-derivative elimination identity.
-/

public section

namespace Polynomial

/-- A nonzero polynomial solution of a second-order ODE cannot have a multiple
root at an ordinary point of the leading coefficient. No nonvanishing
assumption on either lower-order coefficient is needed. -/
theorem eval_derivative_ne_zero_of_second_order_ode
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {T A B C₀ : R[X]} {r : R}
    (hT : T ≠ 0)
    (hode : A * T.derivative.derivative + B * T.derivative + C₀ * T = 0)
    (hr : T.IsRoot r) (hAr : A.eval r ≠ 0) :
    T.derivative.eval r ≠ 0 := by
  intro hder_eval
  have hd : T.derivative.IsRoot r := hder_eval
  have h1 := derivative_rootMultiplicity_of_root hr
  have h2 := derivative_rootMultiplicity_of_root hd
  have hk : 2 ≤ T.rootMultiplicity r := (one_lt_rootMultiplicity_iff_isRoot hT).2 ⟨hr, hd⟩
  have hT1 : T.derivative ≠ 0 := by
    intro h0
    rw [h0, rootMultiplicity_zero] at h1
    lia
  have hT2 : T.derivative.derivative ≠ 0 :=
    derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hT1 hd)).ne'
  have hA : A ≠ 0 := fun h => hAr (by simp [h])
  have hA0 : A.rootMultiplicity r = 0 := rootMultiplicity_eq_zero fun h => hAr h
  have hdvd : (X - C r) ^ (T.rootMultiplicity r - 1) ∣ A * T.derivative.derivative := by
    have e : A * T.derivative.derivative = -(B * T.derivative + C₀ * T) := by
      linear_combination hode
    rw [e]
    refine (dvd_add (dvd_mul_of_dvd_right ?_ B) (dvd_mul_of_dvd_right ?_ C₀)).neg_right
    · exact (le_rootMultiplicity_iff hT1).mp h1.ge
    · exact (pow_dvd_pow _ (by lia)).trans (pow_rootMultiplicity_dvd T r)
  have := (le_rootMultiplicity_iff (mul_ne_zero hA hT2)).mpr hdvd
  rw [rootMultiplicity_mul (mul_ne_zero hA hT2), hA0, h2] at this
  lia

/-- Eliminate the second derivative from a factorized second-order ODE after
multiplying by one copy of the right factor. -/
theorem second_derivative_reduce_of_second_order_ode
    {R : Type*} [CommRing R]
    (T U V B C₀ : R[X]) (c₀ c₁ c₂ : R)
    (hode : V * U * T.derivative.derivative +
      B * T.derivative + C₀ * T = 0) :
    V * (C c₀ * T + C c₁ * (U * T.derivative) +
      C c₂ * (U ^ 2 * T.derivative.derivative)) =
      (C c₀ * V - C c₂ * U * C₀) * T +
        (C c₁ * V * U - C c₂ * U * B) * T.derivative := by
  linear_combination C c₂ * U * hode

end Polynomial
