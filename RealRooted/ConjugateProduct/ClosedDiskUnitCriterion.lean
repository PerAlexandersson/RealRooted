/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.ClosedDiskSchurCoefficients
import RealRooted.ConjugateProduct.ClosedDiskSchurKernel
import RealRooted.ConjugateProduct.ClosedDiskSchurDeterminants
import RealRooted.Mathlib.Analysis.Complex.Polynomial.SchurCohn
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# The open-disk Schur leading-minor criterion

The Schur-transform induction identifies positivity of every leading minor
with Schur stability, retaining the original coefficient scale. This is the
open-disk step of https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

open scoped ComplexConjugate

/-- The determinant recurrence in real coordinates, with its positive pivot factor. -/
theorem det_unitSchurMatrix_schurTransform_re {p : ℂ[X]}
    (h : ‖p.coeff 0‖ < ‖p.leadingCoeff‖) {k : ℕ}
    (hk : k ≤ p.schurTransform.natDegree) :
    p.schurPivot * (unitSchurMatrix p.schurTransform k).det.re =
      p.schurPivot ^ k * (unitSchurMatrix p (k + 1)).det.re := by
  have hδ : (p.schurPivot : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((schurPivot_pos_iff p).2 h).ne'
  have he := det_schurKernelMatrix_transform
    (fun j => p.coeff (p.natDegree - j)) p.coeff k (by
      simpa only [Nat.sub_zero, coeff_natDegree, ofReal_schurPivot] using hδ)
  simp only [Nat.sub_zero, coeff_natDegree] at he
  rw [← unitSchurMatrix_schurTransform h hk, ← ofReal_schurPivot] at he
  change (p.schurPivot : ℂ) * (unitSchurMatrix p.schurTransform k).det =
    (p.schurPivot : ℂ) ^ k * (unitSchurMatrix p (k + 1)).det at he
  simpa only [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re he

/-- Each transformed leading determinant has the sign of the next original one. -/
theorem det_unitSchurMatrix_schurTransform_pos_iff {p : ℂ[X]}
    (h : ‖p.coeff 0‖ < ‖p.leadingCoeff‖) {k : ℕ}
    (hk : k ≤ p.schurTransform.natDegree) :
    0 < (unitSchurMatrix p.schurTransform k).det.re ↔
      0 < (unitSchurMatrix p (k + 1)).det.re := by
  have hδ := (schurPivot_pos_iff p).2 h
  have he := det_unitSchurMatrix_schurTransform_re h hk
  constructor
  · intro ht
    have hp := mul_pos hδ ht
    rw [he] at hp
    exact (mul_pos_iff_of_pos_left (pow_pos hδ k)).1 hp
  · intro hp
    have ht := mul_pos (pow_pos hδ k) hp
    rw [← he] at ht
    exact (mul_pos_iff_of_pos_left hδ).1 ht

private theorem isSchurStable_iff_minors_degree (n : ℕ) :
    ∀ p : ℂ[X], p ≠ 0 → p.natDegree = n →
      (p.IsSchurStable ↔ ∀ k, 0 < k → k ≤ n → 0 < (unitSchurMatrix p k).det.re) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hd
    cases n with
    | zero =>
      have hC := eq_C_of_natDegree_eq_zero hd
      refine ⟨fun _ k hk hkn => by lia, fun _ => ⟨hp, fun z hz => ?_⟩⟩
      rw [hC, IsRoot.def, eval_C] at hz
      exact (hp (by rw [hC, hz, C_0])).elim
    | succ n =>
      have hn : p.natDegree ≠ 0 := by lia
      have hTd (hlt : ‖p.coeff 0‖ < ‖p.leadingCoeff‖) : p.schurTransform.natDegree = n := by
        rw [natDegree_schurTransform hlt, hd, Nat.add_sub_cancel]
      rw [isSchurStable_iff hn]
      constructor
      · rintro ⟨hlt, hT⟩ k hk hkn
        have := hTd hlt
        rcases k with _ | _ | k
        · lia
        · rw [det_unitSchurMatrix_one, Complex.ofReal_re]
          exact (schurPivot_pos_iff p).2 hlt
        · exact (det_unitSchurMatrix_schurTransform_pos_iff hlt (by lia)).1
            ((ih n (by lia) _ hT.1 this).1 hT (k + 1) (by lia) (by lia))
      · intro hm
        have hlt := (schurPivot_pos_iff p).1 (by
          simpa only [det_unitSchurMatrix_one, Complex.ofReal_re] using hm 1 (by lia) (by lia))
        have := hTd hlt
        exact ⟨hlt, (ih n (by lia) _ (schurTransform_ne_zero_of_norm_lt hlt hn) this).2 fun k _ _ =>
          (det_unitSchurMatrix_schurTransform_pos_iff hlt (by lia)).2
            (hm (k + 1) (by lia) (by lia))⟩

/-- A nonzero polynomial is Schur stable exactly when all leading Schur
minors are positive. Repeated interior roots are allowed. -/
theorem isSchurStable_iff_unitSchurMinors {p : ℂ[X]} (hp : p ≠ 0) :
    p.IsSchurStable ↔
      ∀ k, 0 < k → k ≤ p.natDegree → 0 < (unitSchurMatrix p k).det.re := by
  exact isSchurStable_iff_minors_degree p.natDegree p hp rfl

end Polynomial
