/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullSchurRows
public import RealRooted.ConjugateProduct.ClosedDiskRightPositive
import RealRooted.ConjugateProduct.FirstOrderFullTheoremKernel
import RealRooted.ConjugateProduct.FirstOrderFullChain
import RealRooted.ConjugateProduct.FirstOrderFullPerturbation
import RealRooted.ConjugateProduct.FirstOrderRows
import RealRooted.ConjugateProduct.ClosedDiskChain
import RealRooted.ConjugateProduct.ClosedDiskRealMinors
import RealRooted.ConjugateProduct.SchurDeterminantNormalization
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Safety of the full first-order Schur chain

The full coefficient chain forces closed-disk containment. Sylvester's
criterion gives positivity of the corrected affine Schur pencil. Its
correction vanishes on the kernel of the constant matrix, so the actual
radial curve becomes positive definite immediately to the right. The
merged radial RightPositive criterion then gives the closed disk.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open Filter Topology Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace Polynomial

/-- The full first-order Schur chain is safe: at a positive squared radius,
every root belongs to the tested closed disk. No boundary simplicity is assumed. -/
theorem forall_isRoot_norm_sq_le_of_firstOrderFullSchurRow
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hchain : ∀ k, 0 < k → k ≤ p.natDegree → (firstOrderFullSchurRow p k R).RightPositive 0) :
    ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R := by
  have hsmall := eventually_posDef_of_firstOrderFullSchurRow hR hchain
  apply (forall_isRoot_norm_sq_le_iff_rightPositive hp hR.le).mpr
  intro k
  apply (rightPositive_iff_eventually_pos _ _).mpr
  filter_upwards [hsmall, self_mem_nhdsWithin] with s hs hRs
  have hspos : 0 < s := hR.trans hRs
  have hk : k.val + 1 ≤ p.natDegree := by lia
  have hblock := schurPolynomialMatrix_submatrix p.coeff p.natDegree hk
  have hmap : ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
      (eval (s : ℂ))).submatrix (Fin.castLE hk) (Fin.castLE hk) =
        (schurPolynomialMatrix p.coeff p.natDegree (k.val + 1)).map (eval (s : ℂ)) := by
    change ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).submatrix _ _).map
      (eval (s : ℂ)) = _
    rw [hblock]
  have hb : ((schurPolynomialMatrix p.coeff p.natDegree (k.val + 1)).map
      (eval (s : ℂ))).PosDef := by
    rw [← hmap]
    exact hs.submatrix (Fin.castLE_injective hk)
  have hd := hb.det_pos
  rw [eval_realRadialSchurMinor, eval_radialSchurMinor p.coeff hk
    (Complex.ofReal_ne_zero.mpr hspos.ne')]
  have hdet := RingHom.map_det (evalRingHom (s : ℂ))
    (schurPolynomialMatrix p.coeff p.natDegree (k.val + 1))
  change ((schurPolynomialMatrix p.coeff p.natDegree (k.val + 1)).det).eval (s : ℂ) =
    ((schurPolynomialMatrix p.coeff p.natDegree (k.val + 1)).map (eval (s : ℂ))).det at hdet
  rw [hdet]
  have hden : 0 < (s : ℂ) ^ ((k.val + 1) * (k.val + 1 - 1) / 2) := by
    exact pow_pos (by exact_mod_cast hspos) _
  exact (RCLike.pos_iff.mp (div_pos hd hden)).1

end Polynomial
