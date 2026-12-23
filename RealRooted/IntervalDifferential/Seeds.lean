/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.IntervalDifferential.Certificates
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import RealRooted.IntervalDifferential.Basic

/-!
# Interval roots of the cubic seed

The odd cubic seed in Appendix C.3 of
`alternating_eulerian_shorter_proof.md` has three distinct roots in `(-1, 1)`.
The coefficient bound here is the bound induced by the input root disk;
its derivation from the complex roots is a separate step.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.IntervalDifferential

/-- The cubic transform factors over the reals with an explicit positive root. -/
theorem zigzagTransform_cubic_factorization (k : ℝ) (hk : k < 11) :
    zigzagTransform (X ^ 3 + C k * X) =
      C 60 * X * (X - C (Real.sqrt ((11 - k) / 20))) *
        (X + C (Real.sqrt ((11 - k) / 20))) := by
  have hs : Real.sqrt ((11 - k) / 20) ^ 2 = (11 - k) / 20 :=
    Real.sq_sqrt (by linarith)
  rw [zigzagTransform_cubic]
  have hc : C (Real.sqrt ((11 - k) / 20)) ^ 2 = C ((11 - k) / 20) := by rw [← map_pow, hs]
  calc
    C 3 * X * (C 20 * X ^ 2 + C (k - 11)) =
      C 60 * X * (X ^ 2 - C ((11 - k) / 20)) := by
        have hscale : C (60 : ℝ) * C ((11 - k) / 20) = C (33 - 3 * k) := by
          rw [← map_mul]
          congr 1
          ring
        simp only [map_sub, map_mul, map_ofNat] at hscale ⊢
        linear_combination X * hscale
    _ = C 60 * X * (X - C (Real.sqrt ((11 - k) / 20))) *
        (X + C (Real.sqrt ((11 - k) / 20))) := by rw [← hc]; ring

/-- Appendix C.3: the odd cubic seed has simple roots strictly inside the interval. -/
theorem zigzagTransform_cubic_roots (k : ℝ) (hk : |k| ≤ 13 / 3) :
    (zigzagTransform (X ^ 3 + C k * X)).Splits ∧
      (zigzagTransform (X ^ 3 + C k * X)).roots.Nodup ∧
      ∀ r ∈ (zigzagTransform (X ^ 3 + C k * X)).roots, -1 < r ∧ r < 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hk
  have ht : 0 < Real.sqrt ((11 - k) / 20) := Real.sqrt_pos.mpr (by linarith)
  have ht1 : Real.sqrt ((11 - k) / 20) < 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (11 - k) / 20 by linarith)]
  rw [zigzagTransform_cubic_factorization k (by linarith)]
  generalize Real.sqrt ((11 - k) / 20) = t at ht ht1
  have hroots : (C 60 * X * (X - C t) * (X + C t)).roots = ({0, t, -t} : Multiset ℝ) := by
    simp [roots_mul, X_sub_C_ne_zero, X_add_C_ne_zero]
  refine ⟨(((Splits.C 60).mul Splits.X).mul (Splits.X_sub_C t)).mul (Splits.X_add_C t), ?_, ?_⟩
  · simp [hroots, ht.ne', ht.ne'.symm, show t ≠ -t by linarith]
  · rw [hroots]
    intro r hr
    rcases (by simpa using hr : r = 0 ∨ r = t ∨ r = -t) with rfl | rfl | rfl <;> constructor <;>
      linarith

end RealRooted.IntervalDifferential
