/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullSchurRows
public import RealRooted.ConjugateProduct.ClosedDiskRightPositive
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

private theorem eventually_posDef_of_firstOrderFullSchurRow
    {p : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hchain : ∀ k, 0 < k → k ≤ p.natDegree → (firstOrderFullSchurRow p k R).RightPositive 0) :
    ∀ᶠ s : ℝ in 𝓝[>] R, ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
      (eval (s : ℂ))).PosDef := by
  let G := schurPolynomialMatrix p.coeff p.natDegree p.natDegree
  let A : ℝ → Matrix (Fin p.natDegree) (Fin p.natDegree) ℂ :=
    fun s => G.map (eval (s : ℂ))
  let V := G.map (fun q => q.derivative.eval (R : ℂ))
  let L := firstOrderSchurVariation G (R : ℂ)
  let J : Matrix (Fin p.natDegree) (Fin p.natDegree) ℂ :=
    diagonal fun i => (i.val : ℂ)
  have hA (s : ℝ) : (A s).IsHermitian :=
    isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree p.natDegree s
  have hV : V.IsHermitian :=
    isHermitian_eval_derivative_schurPolynomialMatrix p.coeff p.natDegree p.natDegree R
  have hL : L.IsHermitian :=
    isHermitian_firstOrderSchurVariation p.coeff p.natDegree p.natDegree R
  have hderiv : HasDerivAt A V R := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact ((G i j).hasDerivAt (R : ℂ)).comp_ofReal
  have he : L = (2 * R) • V - J * A R - A R * J := by
    dsimp only [L]
    rw [firstOrderSchurVariation_eq]
    change (2 * (R : ℂ)) • V - J * A R - A R * J = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hc : (RCLike.ofReal (2 * R) : ℂ) = 2 * (R : ℂ) := by
      change ((2 * R : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hc]
  have hrows : ∀ k : Fin p.natDegree,
      (firstOrderFullRow
        ((A R).submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
          (Fin.castLE (Nat.succ_le_of_lt k.isLt)))
        (L.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
          (Fin.castLE (Nat.succ_le_of_lt k.isLt))) R).RightPositive 0 := by
    intro k
    have hblock := schurPolynomialMatrix_submatrix p.coeff p.natDegree
      (Nat.succ_le_of_lt k.isLt)
    have hmap : ((A R).submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
        (Fin.castLE (Nat.succ_le_of_lt k.isLt))) =
        (schurPolynomialMatrix p.coeff p.natDegree (k.val + 1)).map (eval (R : ℂ)) := by
      change (G.submatrix _ _).map (eval (R : ℂ)) = _
      rw [hblock]
    have hvar : L.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
        (Fin.castLE (Nat.succ_le_of_lt k.isLt)) =
        firstOrderSchurVariation
          (schurPolynomialMatrix p.coeff p.natDegree (k.val + 1)) (R : ℂ) := by
      dsimp only [L]
      rw [firstOrderSchurVariation_submatrix, hblock]
    rw [hmap, hvar]
    exact hchain (k.val + 1) (by lia) (by lia)
  have hpencil := (forall_rightPositive_firstOrderFullRow_iff (hA R) hL hR).mp hrows
  exact eventually_posDef_of_corrected_affine_pencil
    hderiv hA hV (by positivity : 0 < 2 * R) hL he hpencil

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
