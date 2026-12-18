/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.LaguerreInequalities.CriticalPoint
public import RealRooted.LaguerreInequalities.Forms
import RealRooted.LaguerreInequalities.SignAlternation

/-!
# Two Laguerre inequalities and derivative descent

For a real polynomial `f` let `L₁ f = f' ^ 2 - f * f''` and
`L₂ f = (3 * f'' ^ 2 - 4 * f' * f''' + f * f⁽⁴⁾) / 12`
(`RealRooted.laguerreForm`, `RealRooted.secondLaguerreForm`).  We prove, for every nonzero `f`,

`f` splits over `ℝ` if and only if `f'` splits and `L₁ f t ≥ 0`, `L₂ f t ≥ 0` for all real `t`

(`RealRooted.splits_iff_splits_derivative_and_forms_nonneg`).  Constants and linear polynomials
are the base cases; repeated roots are allowed.

The forward direction is `RealRooted.Forms`: Rolle's theorem and the product formula for
`f (t + i y) * f (t - i y)`.  For the converse write `d = gcd (f, f')`, `f = d * F`, `f' = d * G`.
Then `G` splits and its roots are exactly the critical points of `f` that are not roots of `f`
(`RealRooted.LaguerreInequalities.CriticalPoint`: both forms force `f * f'' < 0` there, so these
critical points are simple).  The sign condition `F * G' < 0` at the roots of `G` makes `F`
alternate in sign, so `F` splits (`RealRooted.splits_of_eval_mul_derivative_neg`), and so does
`f = d * F`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- **Converse direction.** If `f ≠ 0`, `f'` splits and both Laguerre forms of `f` are
nonnegative on `ℝ`, then `f` splits. -/
theorem splits_of_splits_derivative_of_forms_nonneg {f : ℝ[X]} (hf : f ≠ 0)
    (hd : (derivative f).Splits) (h₁ : ∀ t : ℝ, 0 ≤ (laguerreForm f).eval t)
    (h₂ : ∀ t : ℝ, 0 ≤ (secondLaguerreForm f).eval t) : f.Splits := by
  rcases Nat.lt_or_ge f.natDegree 2 with hn | hn
  · exact Splits.of_natDegree_le_one (by lia)
  have hf' : derivative f ≠ 0 := derivative_ne_zero.mpr (by lia)
  obtain ⟨d, hdf, hdf', a, b, hab, hd0⟩ : ∃ d : ℝ[X], d ∣ f ∧ d ∣ derivative f ∧
      ∃ a b : ℝ[X], d = f * a + derivative f * b ∧ d ≠ 0 :=
    ⟨EuclideanDomain.gcd f (derivative f), EuclideanDomain.gcd_dvd_left _ _,
      EuclideanDomain.gcd_dvd_right _ _, _, _, EuclideanDomain.gcd_eq_gcd_ab _ _,
      fun h => hf (EuclideanDomain.gcd_eq_zero_iff.mp h).1⟩
  obtain ⟨F, hF⟩ := hdf
  obtain ⟨G, hG⟩ := hdf'
  have hF0 : F ≠ 0 := (mul_ne_zero_iff.mp (hF ▸ hf : d * F ≠ 0)).2
  have hG0 : G ≠ 0 := (mul_ne_zero_iff.mp (hG ▸ hf' : d * G ≠ 0)).2
  have hbez : F * a + G * b = 1 := by
    apply mul_left_cancel₀ hd0
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hF, ← hG, ← hab, mul_one]
  have hGs : G.Splits := hd.of_dvd hf' (Dvd.intro_left d hG.symm)
  have hds : d.Splits := hd.of_dvd hf' (Dvd.intro G hG.symm)
  rw [hF]
  refine hds.mul (splits_of_eval_mul_derivative_neg hGs ?_ ?_ ?_)
  · have hdeg := natDegree_derivative f
    rw [hG, natDegree_mul hd0 hG0, hF, natDegree_mul hd0 hF0] at hdeg
    rw [hF, natDegree_mul hd0 hF0] at hn
    lia
  · have hlead : G.leadingCoeff = F.leadingCoeff * f.natDegree := by
      apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hd0)
      rw [← mul_assoc, ← leadingCoeff_mul, ← leadingCoeff_mul, ← hG, ← hF,
        leadingCoeff_derivative]
    rw [hlead, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hF0))
      (by exact_mod_cast (show 0 < f.natDegree by lia))
  · intro ρ hρ
    have hGρ : G.eval ρ = 0 := hρ
    have hFρ : F.eval ρ ≠ 0 := by
      intro h
      have := congrArg (eval ρ) hbez
      simp [h, hGρ] at this
    have hfρ : f.eval ρ ≠ 0 := by
      intro h
      have hm := derivative_rootMultiplicity_of_root (show f.IsRoot ρ from h)
      rw [hG, rootMultiplicity_mul (mul_ne_zero hd0 hG0), hF,
        rootMultiplicity_mul (mul_ne_zero hd0 hF0), rootMultiplicity_eq_zero hFρ] at hm
      have := (rootMultiplicity_pos hG0).mpr hρ
      lia
    have key := eval_mul_eval_derivative_derivative_neg_of_forms_nonneg hf' h₁ h₂
      (ρ := ρ) (by rw [hG]; simp [hGρ]) hfρ
    rw [hG, hF, derivative_mul] at key
    simp only [eval_add, eval_mul, hGρ, mul_zero, zero_add] at key
    by_contra! h
    nlinarith [mul_nonneg (sq_nonneg (d.eval ρ)) h]

/-- **Two Laguerre inequalities and derivative descent.**  A real polynomial `f` splits over
`ℝ` if and only if `f'` splits and both Laguerre forms `L₁ f = f' ^ 2 - f * f''` and
`L₂ f = (3 * f'' ^ 2 - 4 * f' * f''' + f * f⁽⁴⁾) / 12` are nonnegative on `ℝ`.
Repeated roots are allowed, and constants and linear polynomials are included. -/
theorem splits_iff_splits_derivative_and_forms_nonneg (f : ℝ[X]) :
    f.Splits ↔ (derivative f).Splits ∧ ∀ t : ℝ,
      0 ≤ (laguerreForm f).eval t ∧ 0 ≤ (secondLaguerreForm f).eval t := by
  refine ⟨splits_derivative_and_forms_nonneg_of_splits, fun ⟨hd, h⟩ => ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · exact Splits.zero
  exact splits_of_splits_derivative_of_forms_nonneg hf hd (fun t => (h t).1) fun t => (h t).2

/-- The second inequality cannot be dropped: `X ^ 4 - 1` has a split derivative and a
nonnegative first Laguerre form `4 t ^ 6 + 12 t ^ 2`, but `L₂ (X ^ 4 - 1) 0 = -2`, so it does
not split. -/
theorem exists_splits_derivative_laguerreForm_nonneg_not_splits :
    ∃ f : ℝ[X], (derivative f).Splits ∧ (∀ t : ℝ, 0 ≤ (laguerreForm f).eval t) ∧ ¬ f.Splits := by
  have h1 : derivative (X ^ 4 - 1 : ℝ[X]) = C 4 * X ^ 3 := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
    norm_num
  refine ⟨X ^ 4 - 1, ?_, ?_, ?_⟩
  · rw [h1]
    exact (Splits.C 4).mul (Splits.pow Splits.X 3)
  · intro t
    simp only [eval_laguerreForm, h1, derivative_mul, derivative_C, derivative_X_pow]
    simp
    nlinarith [sq_nonneg t, pow_two_nonneg (t ^ 2), sq_nonneg (t ^ 3)]
  · intro h
    have := ((splits_iff_splits_derivative_and_forms_nonneg _).mp h).2 0
    simp only [eval_secondLaguerreForm, h1, derivative_mul, derivative_C, derivative_X_pow] at this
    norm_num at this

end RealRooted
