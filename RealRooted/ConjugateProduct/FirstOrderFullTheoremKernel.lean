/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullSchurRows
public import RealRooted.ConjugateProduct.ClosedDiskRightPositive
public import Mathlib.Analysis.Matrix.PosDef
import RealRooted.ConjugateProduct.FirstOrderFullChain
import RealRooted.ConjugateProduct.FirstOrderRows
import RealRooted.ConjugateProduct.FirstOrderPositivity
import RealRooted.ConjugateProduct.FirstOrderFullPerturbation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith

/-!
# The full Schur chain and derivative positivity on its kernel

The zero-based congruence correction has zero quadratic form on the kernel.
At positive squared radius, the full coefficient chain is therefore exactly
semidefiniteness and positivity of the actual radial derivative on the kernel.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open Matrix Filter Topology
open scoped ComplexOrder Polynomial Matrix.Norms.Elementwise

namespace Polynomial

/-- A row of the full Schur test is exactly the corresponding leading
principal row of the full matrix pencil, with the original normalization. -/
theorem firstOrderFullSchurRow_eq_leading_submatrix (p : ℂ[X]) {k : ℕ}
    (hk : k ≤ p.natDegree) (R : ℝ) :
    firstOrderFullSchurRow p k R =
      firstOrderFullRow
        (((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map (eval (R : ℂ))).submatrix
           (Fin.castLE hk) (Fin.castLE hk))
        ((firstOrderSchurVariation
          (schurPolynomialMatrix p.coeff p.natDegree p.natDegree) (R : ℂ)).submatrix
           (Fin.castLE hk) (Fin.castLE hk)) R := by
  have hblock := schurPolynomialMatrix_submatrix p.coeff p.natDegree hk
  have hmap : ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
      (eval (R : ℂ))).submatrix (Fin.castLE hk) (Fin.castLE hk) =
        (schurPolynomialMatrix p.coeff p.natDegree k).map (eval (R : ℂ)) := by
    change ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).submatrix _ _).map
      (eval (R : ℂ)) = _
    rw [hblock]
  rw [hmap, firstOrderSchurVariation_submatrix, hblock]
  rfl

private theorem re_dotProduct_firstOrderSchurVariation_eq
    {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ[X]) (R : ℝ)
    (hA : (G.map (eval (R : ℂ))).IsHermitian) (x : Fin n → ℂ)
    (hx : (G.map (eval (R : ℂ))) *ᵥ x = 0) :
    (star x ⬝ᵥ firstOrderSchurVariation G (R : ℂ) *ᵥ x).re =
      (2 * R) * (star x ⬝ᵥ (G.map (fun q => q.derivative.eval (R : ℂ))) *ᵥ x).re := by
  let A := G.map (eval (R : ℂ))
  let V := G.map (fun q => q.derivative.eval (R : ℂ))
  let J : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (i.val : ℂ)
  have he : firstOrderSchurVariation G (R : ℂ) = (2 * R) • V - J * A - A * J := by
    rw [firstOrderSchurVariation_eq]
    change (2 * (R : ℂ)) • V - J * A - A * J = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hc : (RCLike.ofReal (2 * R) : ℂ) = 2 * (R : ℂ) := by
      change ((2 * R : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hc]
  have hright : star x ⬝ᵥ A *ᵥ (J *ᵥ x) = 0 := by
    have h := hA.star_dotProduct_mulVec_comm x (J *ᵥ x)
    rw [hx, dotProduct_zero] at h
    exact star_eq_zero.mp h
  simp only [← RCLike.re_eq_complex_re]
  rw [he, sub_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    hx, mulVec_zero, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_zero, hright, sub_zero, sub_zero, RCLike.smul_re]

/-- At positive squared radius, the full first-order chain is equivalent
to semidefiniteness and positive radial derivative on the actual kernel. -/
theorem forall_rightPositive_firstOrderFullSchurRow_iff_pos_on_kernel
    (p : ℂ[X]) {R : ℝ} (hR : 0 < R) :
    (∀ k, 0 < k → k ≤ p.natDegree → (firstOrderFullSchurRow p k R).RightPositive 0) ↔
      ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
        (eval (R : ℂ))).PosSemidef ∧
      ∀ x : Fin p.natDegree → ℂ, x ≠ 0 →
        ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
          (eval (R : ℂ))) *ᵥ x = 0 →
        0 < (star x ⬝ᵥ ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
          (fun q => q.derivative.eval (R : ℂ))) *ᵥ x).re := by
  let G := schurPolynomialMatrix p.coeff p.natDegree p.natDegree
  let A := G.map (eval (R : ℂ))
  let L := firstOrderSchurVariation G (R : ℂ)
  have hA := isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree p.natDegree R
  have hL := isHermitian_firstOrderSchurVariation p.coeff p.natDegree p.natDegree R
  have horders : (∀ k, 0 < k → k ≤ p.natDegree →
      (firstOrderFullSchurRow p k R).RightPositive 0) ↔
      ∀ k : Fin p.natDegree,
        (firstOrderFullRow (A.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
            (Fin.castLE (Nat.succ_le_of_lt k.isLt)))
          (L.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt))
            (Fin.castLE (Nat.succ_le_of_lt k.isLt))) R).RightPositive 0 := by
    constructor
    · intro h k
      rw [← firstOrderFullSchurRow_eq_leading_submatrix]
      exact h (k.val + 1) (by lia) (by lia)
    · intro h k hk hkn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      rw [firstOrderFullSchurRow_eq_leading_submatrix p hkn]
      exact h ⟨j, by lia⟩
  rw [horders, forall_rightPositive_firstOrderFullRow_iff_posSemidef hA hL hR]
  apply and_congr_right
  intro _
  have he (x : Fin p.natDegree → ℂ) (hx : A *ᵥ x = 0) :=
    re_dotProduct_firstOrderSchurVariation_eq G R hA x hx
  constructor <;> intro h x hx hk
  · have hq := h x hx hk
    rw [he x hk] at hq
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < 2 * R)).mp hq
  · change 0 < (star x ⬝ᵥ firstOrderSchurVariation G (R : ℂ) *ᵥ x).re
    rw [he x hk]
    exact mul_pos (by linarith : 0 < 2 * R) (h x hx hk)

/-- A full first-order chain makes the actual radial Schur curve positive
definite immediately to the right, including singular endpoint matrices. -/
theorem eventually_posDef_of_firstOrderFullSchurRow
    {p : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hchain : ∀ k, 0 < k → k ≤ p.natDegree →
      (firstOrderFullSchurRow p k R).RightPositive 0) :
    ∀ᶠ s : ℝ in 𝓝[>] R, ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
      (eval (s : ℂ))).PosDef := by
  let G := schurPolynomialMatrix p.coeff p.natDegree p.natDegree
  let A : ℝ → Matrix (Fin p.natDegree) (Fin p.natDegree) ℂ := fun s => G.map (eval (s : ℂ))
  let V := G.map (fun q => q.derivative.eval (R : ℂ))
  have hV := isHermitian_eval_derivative_schurPolynomialMatrix p.coeff
    p.natDegree p.natDegree R
  obtain ⟨hG, hker⟩ :=
    (forall_rightPositive_firstOrderFullSchurRow_iff_pos_on_kernel p hR).mp hchain
  have hderiv : HasDerivAt A V R := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact ((G i j).hasDerivAt (R : ℂ)).comp_ofReal
  have hker' : ∀ x, x ≠ 0 → A R *ᵥ x = 0 → 0 < RCLike.re (star x ⬝ᵥ V *ᵥ x) := by
    simpa only [RCLike.re_eq_complex_re] using hker
  obtain ⟨δ, hδ, htangent⟩ :=
    (exists_pos_forall_posDef_add_smul_iff (A R) V hV).mpr ⟨hG, hker'⟩
  exact eventually_posDef_of_hasDerivAt_of_posDef_add_smul hderiv
    (isHermitian_eval_schurPolynomialMatrix p.coeff p.natDegree p.natDegree) hG
    (by linarith : 0 < δ / 2) (htangent (δ / 2) ⟨by linarith, by linarith⟩)

end Polynomial
