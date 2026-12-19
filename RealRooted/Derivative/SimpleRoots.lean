module

import RealRooted.IteratedDerivativeShift
import RealRooted.SameDegreeDerivative
public import RealRooted.SimpleRoots
import RealRooted.Derivative.FamilyClosure
import RealRooted.Derivative.RootCounting
import RealRooted.Derivative.Algebra

/-!
# Simple roots and strict bounds for derivatives

This file records two root facts for derivatives of split real polynomials.

* If no root has multiplicity above two, the derivative is nonzero, split, and
  has simple roots: a derivative root is either inherited from an exact double
  root or lies away from the roots of the original polynomial, and the latter
  case is ruled out by the strict logarithmic-derivative inequality.
* If all roots are at most `B` and a root at `B` is simple, every derivative
  root is strictly below `B`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A nonconstant split real polynomial with no root of multiplicity above two
has a nonzero, split derivative with simple roots. -/
theorem derivative_ne_zero_splits_hasSimpleRoots_of_rootMultiplicity_le_two
    {f : ℝ[X]} (hf : f.Splits) (hdeg : f.natDegree ≠ 0)
    (hmult : ∀ x : ℝ, f.rootMultiplicity x ≤ 2) :
    f.derivative ≠ 0 ∧ f.derivative.Splits ∧ HasSimpleRoots f.derivative := by
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hdeg
    simp [hf0]
  have hfder0 : f.derivative ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr hdeg
  have hfder_splits : f.derivative.Splits := by
    rcases derivative_eq_zero_or_ne_zero_and_splits hf with hzero | hsplit
    · exact (hfder0 hzero).elim
    · exact hsplit.2
  refine ⟨hfder0, hfder_splits, ?_⟩
  intro x hx
  have hxpos : 0 < f.derivative.rootMultiplicity x :=
    (rootMultiplicity_pos hfder0).mpr hx
  apply Nat.le_antisymm
  · by_contra hle
    have hxmult : 2 ≤ f.derivative.rootMultiplicity x := by lia
    have hxder : f.derivative.derivative.IsRoot x :=
      isRoot_derivative_of_rootMultiplicity_ge_two hxmult
    by_cases hfx : f.IsRoot x
    · have hfmulti : 1 < f.rootMultiplicity x :=
        (one_lt_rootMultiplicity_iff_isRoot hf0).2 ⟨hfx, hx⟩
      have hfmulti_eq : f.rootMultiplicity x = 2 := by
        have hbound := hmult x
        lia
      have hsecond_ne :=
        eval_derivative_derivative_ne_zero_of_rootMultiplicity_eq_two hf0 hfmulti_eq
      exact hsecond_ne (by simpa [Polynomial.IsRoot.def] using hxder)
    · have hfx_eval : f.eval x ≠ 0 := by simpa [Polynomial.IsRoot.def] using hfx
      have hx_eval : f.derivative.eval x = 0 := by simpa [Polynomial.IsRoot.def] using hx
      have hxder_eval : f.derivative.derivative.eval x = 0 := by
        simpa [Polynomial.IsRoot.def] using hxder
      have hstrict := deriv2_mul_lt_deriv_sq_at_non_root hf (by lia) hfx_eval
      rw [hx_eval, hxder_eval] at hstrict
      norm_num at hstrict
  · lia

/-- If a nonconstant split polynomial has all roots at most `B`, and its root
at `B` (when present) is simple, every root of its derivative is below `B`. -/
theorem roots_derivative_lt_of_roots_le_of_rootMultiplicity_eq_one
    {f : ℝ[X]} {B : ℝ} (hf : f.Splits) (hdeg : f.natDegree ≠ 0)
    (hbound : ∀ r ∈ f.roots, r ≤ B)
    (hBsimple : f.IsRoot B → f.rootMultiplicity B = 1) :
    ∀ r ∈ f.derivative.roots, r < B := by
  have hf0 : f ≠ 0 := fun h => hdeg (by simp [h])
  have hfder0 : f.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hdeg
  intro r hr
  by_cases hdeg1 : f.natDegree = 1
  · have hcard := splits_iff_card_roots.mp
      ((derivative_eq_zero_or_ne_zero_and_splits hf).resolve_left hfder0).2
    rw [f.natDegree_derivative, hdeg1, Multiset.card_eq_zero] at hcard
    simp [hcard] at hr
  have hdeg2 : 2 ≤ f.natDegree := by lia
  by_cases hBroot : f.IsRoot B
  · refine lt_of_le_of_ne (roots_derivative_le_of_roots_le hf hdeg2 hbound r hr) fun hrB => ?_
    subst hrB
    exact eval_derivative_ne_zero_of_rootMultiplicity_eq_one hBroot (hBsimple hBroot)
      ((mem_roots hfder0).mp hr)
  · exact roots_derivative_lt_of_roots_lt hf hdeg2 (fun s hs =>
      lt_of_le_of_ne (hbound s hs) fun hsB => hBroot (hsB ▸ (mem_roots hf0).mp hs)) r hr

end RealRooted
