/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.EulerOperator.Darboux.Basic
import RealRooted.MaWang.DerivativeStep
public import Mathlib.Tactic
import RealRooted.MaWang.Weak.Endpoint
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

/-!
# Interlacing consequences of unit-interval Darboux operators

This file separates the ordered real-root theory from the coefficient-ring
algebra in `RealRooted.EulerOperator.Darboux.Basic`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A sign-normalized Darboux output is in an interlacing relation when the input is
real-rooted on `[0,1]` and the expected degree and leading-coefficient data
hold. -/
theorem strictInterl_neg_darbouxOperator_of_roots_mem_Icc
    {a b : ℝ} {p : ℝ[X]}
    (hp : p.Splits) (hdegp : 1 ≤ p.natDegree)
    (hp_pos : HasPosLeadingCoeff p)
    (houtput_pos : HasPosLeadingCoeff (-darbouxOperator a b p))
    (hdeg_lo : p.natDegree ≤ (-darbouxOperator a b p).natDegree)
    (hdeg_hi : (-darbouxOperator a b p).natDegree ≤ p.natDegree + 1)
    (hroots : ∀ r ∈ p.roots, 0 ≤ r ∧ r ≤ 1) :
    StrictInterl p (-darbouxOperator a b p) := by
  have hrecur :
      -darbouxOperator a b p =
        (C (-a) + C b * X) * p + (-X * (1 - X)) * p.derivative := by
    apply Polynomial.funext
    intro x
    simp [darbouxOperator]
    ring
  rw [hrecur] at houtput_pos hdeg_lo hdeg_hi ⊢
  apply MaWang.strictInterl_derivative_of_nonpos_of_pos_natDegree hp hdegp
      hdeg_lo hdeg_hi houtput_pos hp_pos
  intro r hr
  have hr_mem : r ∈ p.roots := (mem_roots hp_pos.ne_zero).mpr hr
  have hr_window := hroots r hr_mem
  simp only [eval_mul, eval_neg, eval_X, eval_sub, eval_one]
  nlinarith

/-- A degree-raising Darboux output weakly interlaces its input under the same
unit-interval sign hypotheses. -/
theorem darbouxOperator_interlaces_of_roots_mem_Icc
    {a b : ℝ} {p : ℝ[X]}
    (hp : p.Splits) (hdegp : 1 ≤ p.natDegree)
    (hp_pos : HasPosLeadingCoeff p)
    (houtput_pos : HasPosLeadingCoeff (-darbouxOperator a b p))
    (hdeg : (darbouxOperator a b p).natDegree = p.natDegree + 1)
    (hroots : ∀ r ∈ p.roots, 0 ≤ r ∧ r ≤ 1) :
    Interlaces p (darbouxOperator a b p) := by
  have hStrictInterl_neg : StrictInterl p (-darbouxOperator a b p) :=
    strictInterl_neg_darbouxOperator_of_roots_mem_Icc hp hdegp hp_pos houtput_pos
      (by rw [natDegree_neg, hdeg]; lia)
      (by rw [natDegree_neg, hdeg]) hroots
  have hStrictInterl : StrictInterl p (darbouxOperator a b p) := by
    simpa using StrictInterl.C_mul_right hStrictInterl_neg (a := (-1 : ℝ)) (by norm_num)
  exact hStrictInterl.toInterlaces (by rw [hdeg])

/-- Moving both Darboux parameters by a nonnegative shift orients the two
outputs once the shifted output interlaces the input and has roots at most
one. -/
theorem darbouxOperator_shift_strictInterl
    {a b s : ℝ} {p : ℝ[X]}
    (hs : 0 ≤ s)
    (hinter : Interlaces p (darbouxOperator (a + s) (b + s) p))
    (hp_pos : HasPosLeadingCoeff p)
    (hbase_pos : HasPosLeadingCoeff (darbouxOperator a b p))
    (hdeg : (darbouxOperator a b p).natDegree =
      (darbouxOperator (a + s) (b + s) p).natDegree)
    (hroots : ∀ r ∈ (darbouxOperator (a + s) (b + s) p).roots, r ≤ 1) :
    StrictInterl (darbouxOperator (a + s) (b + s) p) (darbouxOperator a b p) := by
  have hrecur : darbouxOperator a b p =
      C 1 * darbouxOperator (a + s) (b + s) p + (C s * (X - C 1)) * p := by
    apply Polynomial.funext
    intro x
    simp [darbouxOperator]
    ring
  rw [hrecur] at hdeg hbase_pos ⊢
  refine strictInterl_of_interlaces_evalCoeff_nonpos hinter hp_pos hbase_pos hdeg.ge
    (by lia) fun r hr => ?_
  have := hroots r ((mem_roots hinter.1.1).mpr hr)
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  nlinarith

end RealRooted
