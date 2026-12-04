/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderNullityFactorization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith

/-!
# Determinant order and derivative compression in a kernel-adapted block

A Hermitian polynomial curve positive definite immediately to the right
has a positive semidefinite derivative on its constant kernel. Polynomial
row factorization identifies equality in the determinant-order bound with
positive definiteness of this derivative compression.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open Filter Topology Matrix
open scoped ComplexOrder Polynomial

namespace Matrix

variable {ι κ : Type*}

/-- The derivative restricted to a constant zero block is positive
semidefinite when the polynomial curve is positive definite to the right. -/
theorem posSemidef_derivative_block_of_eventually_posDef
    (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ[X]) (R : ℝ)
    (hzero : ∀ i j : κ, (G (.inr i) (.inr j)).eval (R : ℂ) = 0)
    (hpos : ∀ᶠ s : ℝ in 𝓝[>] R, (G.map (Polynomial.eval (s : ℂ))).PosDef) :
    ((G.map (fun p => p.derivative.eval (R : ℂ))).submatrix Sum.inr Sum.inr).PosSemidef := by
  classical
  let D : Matrix κ κ ℂ[X] := fun i j =>
    G (.inr i) (.inr j) /ₘ (Polynomial.X - Polynomial.C (R : ℂ))
  have he (s : ℝ) :
      (G.map (Polynomial.eval (s : ℂ))).submatrix Sum.inr Sum.inr =
        (s - R) • D.map (Polynomial.eval (s : ℂ)) := by
    ext i j
    have h := congrArg (Polynomial.eval (s : ℂ))
      (Polynomial.mul_divByMonic_linear_of_eval_eq_zero _ (R : ℂ) (hzero i j))
    change (G (.inr i) (.inr j)).eval (s : ℂ) =
      (s - R) • (D i j).eval (s : ℂ)
    rw [Complex.real_smul, Complex.ofReal_sub]
    simpa only [D, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using h.symm
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] R, (D.map (Polynomial.eval (s : ℂ))).PosSemidef := by
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs hRs
    have ht : 0 < s - R := sub_pos.mpr hRs
    have h := (hs.submatrix Sum.inr_injective).posSemidef.smul (inv_nonneg.mpr ht.le)
    rw [he s, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
    exact h
  have hc : Continuous (fun s : ℝ => D.map (Polynomial.eval (s : ℂ))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (D i j).continuous.comp Complex.continuous_ofReal
  have hlim : Tendsto (fun s : ℝ => D.map (Polynomial.eval (s : ℂ)))
      (𝓝[>] R) (𝓝 (D.map (Polynomial.eval (R : ℂ)))) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD := isClosed_setOfPred_posSemidef.mem_of_tendsto hlim hsmall
  have hderiv : D.map (Polynomial.eval (R : ℂ)) =
      (G.map (fun p => p.derivative.eval (R : ℂ))).submatrix Sum.inr Sum.inr := by
    ext i j
    exact Polynomial.eval_divByMonic_X_sub_C_self _ (R : ℂ)
  rwa [hderiv] at hD

/-- For a kernel-adapted polynomial block matrix positive definite to the
right, determinant order is at least the kernel block size. Equality is
equivalent to positive definiteness of the derivative compression. -/
theorem rootMultiplicity_det_eq_card_iff_posDef_derivative_block
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ[X]) (R : ℝ)
    (hrow : ∀ i : κ, ∀ j, (G (.inr i) j).eval (R : ℂ) = 0)
    (hcol : ∀ i : ι, ∀ j : κ, (G (.inl i) (.inr j)).eval (R : ℂ) = 0)
    (hA : ((G.map (Polynomial.eval (R : ℂ))).submatrix Sum.inl Sum.inl).PosDef)
    (hpos : ∀ᶠ s : ℝ in 𝓝[>] R, (G.map (Polynomial.eval (s : ℂ))).PosDef) :
    Fintype.card κ ≤ G.det.rootMultiplicity (R : ℂ) ∧
      (G.det.rootMultiplicity (R : ℂ) = Fintype.card κ ↔
        ((G.map (fun p => p.derivative.eval (R : ℂ))).submatrix Sum.inr Sum.inr).PosDef) := by
  classical
  have hG : G.det ≠ 0 := by
    obtain ⟨s, hs⟩ := hpos.exists
    have hd := hs.det_pos.ne'
    have hm := RingHom.map_det (Polynomial.evalRingHom (s : ℂ)) G
    intro h
    rw [h, map_zero] at hm
    exact hd hm.symm
  have hD := posSemidef_derivative_block_of_eventually_posDef G R
    (fun i j => hrow i (.inr j)) hpos
  have h := Polynomial.rootMultiplicity_det_eq_card_iff_of_vanishing_rows G (R : ℂ)
    hG hrow hcol hA.det_pos.ne'
  exact ⟨h.1, h.2.trans hD.posDef_iff_det_ne_zero.symm⟩

end Matrix
