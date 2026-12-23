/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.CombinatorialExamples.ZigzagEulerian.Degree
import RealRooted.IntervalDifferential.UniversalTransfer
import RealRooted.IntervalDifferential.MobiusRoots
public import RealRooted.CombinatorialExamples.ZigzagEulerian.Identification
import RealRooted.IntervalDifferential.Degree

/-!
# From the centered quotient to the actual zig-zag polynomial

This is the final algebraic reduction in the proof of `thm:zigzagEulerian`.
The parity identity and complex root disk are explicit inputs here.
`ZigzagEulerian.RealRooted` proves these inputs for the actual finite permutation
quotient and obtains the unconditional paper theorem.
-/

public section

open Polynomial RealRooted.IntervalDifferential

noncomputable section

namespace RealRooted.ZigzagEulerian

/-- The centered parity and disk statements imply exact degree and simple
negative roots for the actual alternating-permutation swap enumerator. -/
theorem zigzagEulerianPolynomial_roots_of_centered_disk (n : ℕ) (hn : 5 ≤ n)
    (hparity : (zigzagCenteredQuotient n).comp (-X) = zigzagCenteredQuotient n ∨
      (zigzagCenteredQuotient n).comp (-X) = -zigzagCenteredQuotient n)
    (hdisk : ∀ c : ℂ,
      ((zigzagCenteredQuotient n).map (algebraMap ℝ ℂ)).eval c = 0 →
        Complex.normSq c ≤ 13 / 3) :
    (zigzagEulerianPolynomial n).natDegree = n - 2 ∧
      (zigzagEulerianPolynomial n).Splits ∧
      (zigzagEulerianPolynomial n).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial n).roots, r < 0 := by
  have hn2 : 2 ≤ n := by lia
  have hQ0 := zigzagCenteredQuotient_ne_zero n hn2
  have hQdeg := zigzagCenteredQuotient_natDegree n hn2
  obtain ⟨hsplit, hsimple, hbounds⟩ :=
    zigzagTransform_parity_roots_of_disk _ hQ0 (by rw [hQdeg]; lia) hparity hdisk
  have hGdeg := (zigzagTransform_natDegree _).trans hQdeg
  simpa only [hGdeg] using splits_roots_nodup_neg_of_mobius_eval
    (zigzagEulerianPolynomial_ne_zero n)
    (hGdeg ▸ zigzagEulerianPolynomial_natDegree_le_sub_two hn2)
    (zigzagTransform_ne_zero _ hQ0) hsplit hsimple hbounds fun z hzL _ hzroot => by
      have hz : z + 1 ≠ 0 := by linarith
      refine (mul_eq_zero.mp ((zigzagCenteredQuotient_eval_identity n hn2 z hz).trans ?_)
        ).resolve_left (pow_ne_zero _ hz)
      rw [hzroot, mul_zero]

end RealRooted.ZigzagEulerian
