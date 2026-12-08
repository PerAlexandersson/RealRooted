/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullTheoremKernel
import RealRooted.ConjugateProduct.FirstOrderFullTheoremMultiplicity
import RealRooted.ConjugateProduct.FirstOrderNullityUpperSchur
import RealRooted.ConjugateProduct.FirstOrderNullityKernel
import RealRooted.ConjugateProduct.FirstOrderFullContainment

/-!
# Safety of the full first-order Schur boundary test

The full chain gives containment and positivity of the radial derivative on
the actual kernel. Determinant order then equals nullity. The upper nullity
bound makes the sum of squared boundary multiplicities no greater than their
sum, so every boundary root is simple. No lower nullity bound is used.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

/-- The full first-order Schur chain forces every boundary root to be
simple, with the squared radius and complete row convention used in the code. -/
theorem rootMultiplicity_eq_one_of_firstOrderFullSchurRow
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hchain : ∀ k, 0 < k → k ≤ p.natDegree →
      (firstOrderFullSchurRow p k R).RightPositive 0) :
    ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 = R → p.rootMultiplicity z = 1 := by
  have hdisk := forall_isRoot_norm_sq_le_of_firstOrderFullSchurRow hp hR hchain
  have hpos := eventually_posDef_of_firstOrderFullSchurRow hR hchain
  have hker :=
    ((forall_rightPositive_firstOrderFullSchurRow_iff_pos_on_kernel p hR).mp hchain).2
  have horder := Matrix.rootMultiplicity_det_eq_finrank_ker_iff_pos_on_kernel
    (schurPolynomialMatrix p.coeff p.natDegree p.natDegree) R
    (isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree p.natDegree R) hpos
  have heq := horder.2.mpr hker
  have hupper := finrank_ker_schurPolynomialMatrix_le_sum hp hR hdisk
  exact rootMultiplicity_eq_one_of_det_order_le_sum hp hR hdisk (heq ▸ hupper)

/-- Safety direction of Theorem FO: the complete first-order row test
implies closed-disk containment with simple boundary roots. -/
theorem forall_isRoot_and_simple_of_firstOrderFullSchurRow
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hchain : ∀ k, 0 < k → k ≤ p.natDegree →
      (firstOrderFullSchurRow p k R).RightPositive 0) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) ∧
      ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 = R → p.rootMultiplicity z = 1 := by
  exact ⟨forall_isRoot_norm_sq_le_of_firstOrderFullSchurRow hp hR hchain,
    rootMultiplicity_eq_one_of_firstOrderFullSchurRow hp hR hchain⟩

end Polynomial
