module

import RealRooted.PolyaFrequency.EventuallyPolynomial
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Cryer.Closure
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.FinTruncation
public import RealRooted.Mathlib.Algebra.Group.ForwardDiff
public import RealRooted.AissenSchoenbergWhitneyBase

/-!
# Causal forward differences with a positive initial value

This opt-in leaf applies the nonsingular finite Cryer closure to finite
Toeplitz truncations. The zero-prefix case remains separate.
-/

public section

open Filter Polynomial Topology

namespace RealRooted

/-- A Pólya-frequency sequence with a nonzero eventual polynomial tail and
a positive initial value has a Pólya-frequency causal forward difference. -/
theorem IsPolyaFreqSeq.causalFwdDiff_of_eventually_polynomial_of_pos_zero
    {a : ℕ → ℝ} (ha : IsPolyaFreqSeq a) {p : ℝ[X]} (hp : p ≠ 0)
    (hap : ∀ᶠ k in atTop, a k = p.eval (k : ℝ)) (ha0 : 0 < a 0) :
    IsPolyaFreqSeq (Function.causalFwdDiff a) := by
  refine Matrix.IsTotallyNonneg.of_fin_truncations (toeplitz (Function.causalFwdDiff a))
    (fun N => (toeplitz (Function.causalFwdDiff a)).submatrix Fin.val Fin.val)
    (fun N i j => rfl) fun N => ?_
  have hup (i j : Fin (N + 1)) (hij : i < j) :
      (toeplitz (Function.causalFwdDiff a)).submatrix Fin.val Fin.val i j = 0 := by
    simp [toeplitz_apply, Nat.not_le_of_gt (Fin.lt_def.mp hij)]
  refine Matrix.HasNonnegInitialColumnMinors.isTotallyNonneg_of_upper_zero_of_det_ne_zero _ ?_
    hup ?_
  · intro m hm rows hrows
    convert ha.causalFwdDiff_initialMinor_nonneg hp hap (rows := fun i => (rows i : ℕ))
      (fun i j hij => Fin.lt_def.mpr (hrows hij)) using 1
    rfl
  · rw [Matrix.det_of_isLowerTriangular _ (fun i j hij => hup i j hij), Finset.prod_ne_zero_iff]
    intro i _
    simp [toeplitz_apply, Function.causalFwdDiff, ne_of_gt ha0]

end RealRooted
