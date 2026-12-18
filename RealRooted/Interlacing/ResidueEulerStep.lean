module

import RealRooted.Interlacing.NegativeRoots
public import RealRooted.Interlacing.OuterDifference
public import RealRooted.Interlacing.ResidueCriterion
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.MaWang.StrictStep
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.WagnerRightSum.Sign
public import RealRooted.Basic.Coefficients

/-!
# Residue-controlled Euler steps

This file packages a strict Ma--Wang step whose derivative-sign auxiliary is
obtained from the positive-point residue criterion. An additional interlacing
tail with nonnegative weight preserves the strict sign at every old root.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- An Euler derivative step with a residue-controlled predecessor and an
additional interlacing tail. -/
def residueEulerStep (a b : ℝ) (f h r : ℝ[X]) : ℝ[X] :=
  X * (1 - X) * f.derivative +
    (1 + C ((f.natDegree : ℝ) + 1) * X) * f -
      C a * X * h + C b * X * r

/-- The Euler step separates into its old row, residue auxiliary, and
interlacing tail. -/
theorem residueEulerStep_eq (a b : ℝ) (f h r : ℝ[X]) :
    residueEulerStep a b f h r =
      (1 + X) * f + X * residueAuxiliary 1 a f h + C b * X * r := by
  simp [residueEulerStep, residueAuxiliary]
  ring

/-- The residue-controlled Euler step raises degree exactly once and preserves
the leading coefficient. -/
theorem natDegree_and_leadingCoeff_residueEulerStep
    {f h r : ℝ[X]} (hf : f ≠ 0)
    (hhdeg : h.natDegree < f.natDegree)
    (hrdeg : r.natDegree < f.natDegree) (a b : ℝ) :
    (residueEulerStep a b f h r).natDegree = f.natDegree + 1 ∧
      (residueEulerStep a b f h r).leadingCoeff = f.leadingCoeff := by
  let tail : ℝ[X] := -C a * X * h + C b * X * r
  have hhX : (X * h).natDegree ≤ f.natDegree := by
    calc
      (X * h).natDegree ≤ X.natDegree + h.natDegree := natDegree_mul_le
      _ ≤ f.natDegree := by simp only [natDegree_X]; lia
  have hrX : (X * r).natDegree ≤ f.natDegree := by
    calc
      (X * r).natDegree ≤ X.natDegree + r.natDegree := natDegree_mul_le
      _ ≤ f.natDegree := by simp only [natDegree_X]; lia
  have hleft : (-C a * X * h).natDegree ≤ f.natDegree := by
    simpa [mul_assoc] using (natDegree_C_mul_le (-a) (X * h)).trans hhX
  have hright : (C b * X * r).natDegree ≤ f.natDegree := by
    simpa [mul_assoc] using (natDegree_C_mul_le b (X * r)).trans hrX
  have htail : tail.natDegree ≤ f.natDegree :=
    (natDegree_add_le _ _).trans (max_le hleft hright)
  have htop :
      ((-1 : ℝ) * (f.natDegree : ℝ) + ((f.natDegree : ℝ) + 1)) *
          f.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hf
  have hdegree :=
    Polynomial.natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
      f tail 1 (-1) 1 ((f.natDegree : ℝ) + 1) htail htop
  have hform :
      residueEulerStep a b f h r =
        (C 1 * X + C (-1) * X ^ 2) * f.derivative +
          (C 1 + C ((f.natDegree : ℝ) + 1) * X) * f + tail := by
    simp [residueEulerStep, tail]
    ring
  rw [hform]
  refine ⟨hdegree.1, hdegree.2.trans ?_⟩
  ring

/-- A monic input gives a monic residue-controlled Euler step. -/
theorem monic_residueEulerStep
    {f h r : ℝ[X]} (hf : f.Monic)
    (hhdeg : h.natDegree < f.natDegree)
    (hrdeg : r.natDegree < f.natDegree) (a b : ℝ) :
    (residueEulerStep a b f h r).Monic := by
  rw [Monic.def,
    (natDegree_and_leadingCoeff_residueEulerStep hf.ne_zero hhdeg hrdeg a b).2,
    hf.leadingCoeff]

/-- A positive-point residue gap, together with a nonnegative interlacing
tail, gives a strict interlacing successor with simple negative roots. -/
theorem residueEulerStep_strict_package
    {f h r : ℝ[X]}
    (hf_pos : HasPosLeadingCoeff f) (hfdeg : 1 ≤ f.natDegree)
    (hf_simple : HasSimpleRoots f)
    (hf_neg : ∀ x, f.IsRoot x → x < 0)
    (hhf : StrictInterl h f) (hh_pos : HasPosLeadingCoeff h)
    (hhdeg : h.degree < f.natDegree)
    (hrf : Interlaces r f) (hr_pos : HasPosLeadingCoeff r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgap : a * h.eval 1 < f.eval 1) :
    Interlaces (residueAuxiliary 1 a f h) f ∧
      StrictInterl f (residueEulerStep a b f h r) ∧
      (∀ x, f.IsRoot x → ¬ (residueEulerStep a b f h r).IsRoot x) ∧
      HasSimpleRoots (residueEulerStep a b f h r) ∧
      ∀ x, (residueEulerStep a b f h r).IsRoot x → x < 0 := by
  have hhNat : h.natDegree < f.natDegree := by
    rw [degree_eq_natDegree hh_pos.ne_zero] at hhdeg
    exact_mod_cast hhdeg
  have hdegree := natDegree_and_leadingCoeff_residueEulerStep
    hf_pos.ne_zero hhNat (Nat.lt_of_succ_le hrf.2.2.1.le) a b
  have hpos : HasPosLeadingCoeff (residueEulerStep a b f h r) := by
    unfold HasPosLeadingCoeff
    rwa [hdegree.2]
  have hneg : ∀ x ∈ f.roots, x < 0 :=
    fun x hx => hf_neg x ((mem_roots hf_pos.ne_zero).mp hx)
  have hone : ∀ x ∈ f.roots, x < 1 := fun x hx => (hneg x hx).trans zero_lt_one
  have haux : ∀ x, f.IsRoot x →
      0 < (residueAuxiliary 1 a f h).eval x * f.derivative.eval x :=
    fun _ hx => residueAuxiliary_eval_mul_derivative_pos hhf hf_pos hh_pos hfdeg hhdeg
      hf_simple ha hone hgap hx
  have hX : ∀ x, f.IsRoot x → X.eval x < 0 := by simpa using hf_neg
  have htail : ∀ x, f.IsRoot x → (C b * X * r).eval x * f.derivative.eval x ≤ 0 := by
    intro x hx
    rw [eval_mul, eval_mul, eval_C, eval_X, mul_assoc (b * x)]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb (hf_neg x hx).le)
      (hrf.toStrictInterl.eval_mul_eval_derivative_nonneg hr_pos hf_pos hx)
  have hrec := residueEulerStep_eq a b f h r
  obtain ⟨hi, hs⟩ := strictInterl_and_hasSimpleRoots_of_auxiliary_sign_succ_add_tail
    hhf.2.1.2 hf_pos hpos hfdeg hdegree.1 hrec haux hX htail
  refine ⟨residueAuxiliary_interlaces hhf hf_pos hh_pos hfdeg hhdeg hf_simple ha hone hgap,
    hi, noCommonRoot_of_auxiliary_sign_add_tail hrec haux hX htail, hs,
    roots_neg_of_interlaces_of_eval_zero_pos (hi.toInterlaces hdegree.1.symm) hpos ?_ hf_neg⟩
  simpa [residueEulerStep] using eval_pos_of_all_roots_lt hf_pos.ne_zero hhf.2.1.2 hf_pos hneg

end RealRooted
