/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullTheoremSafety
import RealRooted.ConjugateProduct.FirstOrderNullityLowerSchur
import RealRooted.ConjugateProduct.FirstOrderFullTheoremMultiplicity
import RealRooted.ConjugateProduct.FirstOrderFullTheoremKernel
import RealRooted.ConjugateProduct.FirstOrderFullSylvester
import RealRooted.ConjugateProduct.FirstOrderNullityKernel
import RealRooted.ConjugateProduct.FirstOrderNullityOrder
import RealRooted.ConjugateProduct.ClosedDiskChain
import RealRooted.ConjugateProduct.ClosedDiskRealMinors
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith

/-!
# The full first-order Schur boundary theorem

Containment gives positive definiteness immediately to the right of the
squared radius. Simple boundary roots make determinant order no greater
than total boundary multiplicity, while the lower nullity bound gives the
reverse inequality. The derivative compression is therefore positive,
and the complete first-order coefficient chain follows.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open Matrix Filter Topology
open scoped Polynomial ComplexOrder

namespace Polynomial

/-- A contained polynomial has a positive definite Schur curve immediately
to the right of the tested positive squared radius. Boundary roots may repeat. -/
theorem eventually_posDef_schurPolynomialMatrix
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) :
    ∀ᶠ s : ℝ in 𝓝[>] R, ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
      (eval (s : ℂ))).PosDef := by
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] R, ∀ k : Fin p.natDegree,
      0 < (realRadialSchurMinor p (k.val + 1)).eval s :=
    (forall_rightPositive_iff_eventually_pos
      (fun k : Fin p.natDegree => realRadialSchurMinor p (k.val + 1)) R).mp
      ((forall_isRoot_norm_sq_le_iff_rightPositive hp hR.le).mp hdisk)
  filter_upwards [hsmall, self_mem_nhdsWithin] with s hs hRs
  have hspos : 0 < s := hR.trans hRs
  apply (isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree p.natDegree
    s).posDef_of_leading_det_pos
  intro k hk hk0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
  have hd := hs ⟨j, by lia⟩
  rw [eval_realRadialSchurMinor, eval_radialSchurMinor p.coeff hk
    (Complex.ofReal_ne_zero.mpr hspos.ne'), ← Complex.ofReal_pow, Complex.div_ofReal_re,
    div_pos_iff_of_pos_right (pow_pos hspos _)] at hd
  let B := (schurPolynomialMatrix p.coeff p.natDegree (j + 1)).map (eval (s : ℂ))
  have hdet : B.det = ((schurPolynomialMatrix p.coeff p.natDegree (j + 1)).det).eval (s : ℂ) :=
    (RingHom.map_det (evalRingHom (s : ℂ)) _).symm
  have hB := isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree (j + 1) s
  have hmap : ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
      (eval (s : ℂ))).submatrix (Fin.castLE hk) (Fin.castLE hk) = B :=
    congrArg (Matrix.map · (eval (s : ℂ)))
      (schurPolynomialMatrix_submatrix p.coeff p.natDegree hk)
  rw [hmap, Complex.pos_iff]
  exact ⟨hdet ▸ hd, (Complex.conj_eq_iff_im.mp (by
    rw [← Complex.star_def, ← det_conjTranspose, hB.eq])).symm⟩

/-- Completeness direction of Theorem FO: containment and simple boundary
roots imply the complete first-order row test at positive squared radius. -/
theorem firstOrderFullSchurRow_of_forall_isRoot_and_simple
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    (hsimple : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 = R → p.rootMultiplicity z = 1) :
    ∀ k, 0 < k → k ≤ p.natDegree → (firstOrderFullSchurRow p k R).RightPositive 0 := by
  let G := schurPolynomialMatrix p.coeff p.natDegree p.natDegree
  have hpos := eventually_posDef_schurPolynomialMatrix hp hR hdisk
  have hA := isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree p.natDegree R
  have horder := Matrix.rootMultiplicity_det_eq_finrank_ker_iff_pos_on_kernel G R hA hpos
  have hlower := sum_le_finrank_ker_schurPolynomialMatrix hp hR
  have hupper := det_order_le_sum_of_boundary_simple hp hR hdisk hsimple
  have heq := le_antisymm (hupper.trans hlower) horder.1
  have hker := horder.2.mp heq
  have hPSD := Matrix.posSemidef_eval_of_eventually_posDef G R hpos
  exact (forall_rightPositive_firstOrderFullSchurRow_iff_pos_on_kernel p hR).mpr
    ⟨hPSD, hker⟩

/-- Theorem FO, with every coefficient of each full row: at positive
squared radius, the row chain is equivalent to containment with simple
boundary roots. No monic normalization or coefficient-scale change is made. -/
theorem forall_rightPositive_firstOrderFullSchurRow_iff
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∀ k, 0 < k → k ≤ p.natDegree → (firstOrderFullSchurRow p k R).RightPositive 0) ↔
      (∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) ∧
        ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 = R → p.rootMultiplicity z = 1 := by
  exact ⟨forall_isRoot_and_simple_of_firstOrderFullSchurRow hp hR,
    fun h => firstOrderFullSchurRow_of_forall_isRoot_and_simple hp hR h.1 h.2⟩

end Polynomial
