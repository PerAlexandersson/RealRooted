/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Normalized pencils and the Bézoutian quotient

The pencil steps of the Polytool coverage map:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.

The normalization is `P(x,t) = A(t) - φ(x) B(t)`, with `A` and `B` monic,
`deg B < deg A`, and `φ(0) = 0`. Scalar denominators are cleared using one
common nonzero scale for both evaluations. The quotient is polynomial division,
so its value on the diagonal retains repeated roots.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Polynomial

/-- The normalization used by `dominance::bivariate::recognize_pencil`.
The level map has positive degree and vanishes at zero; `B` is monic. -/
structure NormalizedPencil where
  /-- The parameter-independent monic polynomial. -/
  a : ℝ[X]
  /-- The monic coefficient of the level. -/
  b : ℝ[X]
  /-- The polynomial level map. -/
  phi : ℝ[X]
  /-- The characteristic leading coefficient is one. -/
  a_monic : a.Monic
  /-- The level coefficient has leading coefficient one. -/
  b_monic : b.Monic
  /-- The level coefficient has smaller degree. -/
  degree_lt : b.natDegree < a.natDegree
  /-- The constant level is absorbed into `a`. -/
  phi_zero : phi.eval 0 = 0
  /-- The level map is nonconstant. -/
  phi_degree_ne_zero : phi.natDegree ≠ 0

namespace NormalizedPencil

/-- The polynomial at the base level `y`, before composition with `phi`. -/
def atLevel (p : NormalizedPencil) (y : ℂ) : ℂ[X] :=
  p.a.map Complex.ofRealHom - C y * p.b.map Complex.ofRealHom

/-- The base level determined by a point away from the poles of `A/B`. -/
def level (p : NormalizedPencil) (w : ℂ) : ℂ :=
  (p.a.map Complex.ofRealHom).eval w / (p.b.map Complex.ofRealHom).eval w

/-- The polynomial `K(w,t)`, with diagonal values supplied by exact division. -/
def bezout (p : NormalizedPencil) (w : ℂ) : ℂ[X] :=
  (C ((p.b.map Complex.ofRealHom).eval w) * p.a.map Complex.ofRealHom -
    C ((p.a.map Complex.ofRealHom).eval w) * p.b.map Complex.ofRealHom) /ₘ (X - C w)

/-- The quotient `c K(w,wz)`; `c` is the single denominator-clearing scale. -/
def quotient (p : NormalizedPencil) (c w : ℂ) : ℂ[X] :=
  C c * (p.bezout w).comp (C w * X)

/-- Every base-level polynomial stays monic in the characteristic variable. -/
theorem monic_atLevel (p : NormalizedPencil) (y : ℂ) : (p.atLevel y).Monic := by
  apply (p.a_monic.map Complex.ofRealHom).sub_of_left
  apply degree_lt_degree
  have hb : (C y * p.b.map Complex.ofRealHom).natDegree ≤ p.b.natDegree := by
    exact (natDegree_C_mul_le _ _).trans
      natDegree_map_le
  exact hb.trans_lt (by
    rw [natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective]
    exact p.degree_lt)

/-- The normalization `φ(0) = 0` identifies the constant specialization with `A`. -/
theorem atLevel_phi_zero (p : NormalizedPencil) :
    p.atLevel ((p.phi.map Complex.ofRealHom).eval 0) = p.a.map Complex.ofRealHom := by
  rw [atLevel, eval_zero_map, p.phi_zero, map_zero, C_0, zero_mul, sub_zero]

/-- A root away from a pole determines the base level exactly. -/
theorem level_eq_of_isRoot (p : NormalizedPencil) {y w : ℂ}
    (hw : (p.atLevel y).IsRoot w)
    (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) : p.level w = y := by
  apply (div_eq_iff hb).mpr
  exact sub_eq_zero.mp (by simpa only [atLevel, IsRoot.def, eval_sub, eval_mul,
    eval_C, mul_comm] using hw)

/-- The quotient is an exact factorization, including at a repeated root. -/
theorem X_sub_C_mul_bezout (p : NormalizedPencil) (w : ℂ) :
    (X - C w) * p.bezout w =
      C ((p.b.map Complex.ofRealHom).eval w) * p.a.map Complex.ofRealHom -
        C ((p.a.map Complex.ofRealHom).eval w) * p.b.map Complex.ofRealHom := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  simp only [IsRoot.def, eval_sub, eval_mul, eval_C, mul_comm, sub_self]

/-- Off the diagonal, the polynomial quotient has exactly the rational
Bézoutian value `(A(w)B(t) - A(t)B(w))/(w-t)`. -/
theorem eval_bezout (p : NormalizedPencil) {w t : ℂ} (ht : t ≠ w) :
    (p.bezout w).eval t =
      ((p.a.map Complex.ofRealHom).eval w * (p.b.map Complex.ofRealHom).eval t -
        (p.a.map Complex.ofRealHom).eval t * (p.b.map Complex.ofRealHom).eval w) /
        (w - t) := by
  have h := congrArg (fun f : ℂ[X] => f.eval t) (p.X_sub_C_mul_bezout w)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  apply (eq_div_iff (sub_ne_zero.mpr ht.symm)).mpr
  linear_combination -h

/-- Dividing out one occurrence of the chosen root gives the Bézoutian,
up to the explicit nonzero scalar `B(w)`. -/
theorem bezout_eq_C_mul_divByMonic (p : NormalizedPencil) {y w : ℂ}
    (hw : (p.atLevel y).IsRoot w)
    (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) :
    p.bezout w = C ((p.b.map Complex.ofRealHom).eval w) *
      (p.atLevel y /ₘ (X - C w)) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero w)
  rw [p.X_sub_C_mul_bezout]
  have he := (div_eq_iff hb).mp (p.level_eq_of_isRoot hw hb)
  change (p.a.map Complex.ofRealHom).eval w =
    y * (p.b.map Complex.ofRealHom).eval w at he
  rw [mul_left_comm (X - C w), mul_divByMonic_eq_iff_isRoot.mpr hw]
  simp only [atLevel, he, map_mul]
  ring

/-- The remaining roots divided by `w`, with multiplicity. The division
removes exactly one occurrence of `w`, even if `w` is repeated. -/
theorem roots_quotient (p : NormalizedPencil) {c y w : ℂ} (hc : c ≠ 0)
    (hw0 : w ≠ 0) (hw : (p.atLevel y).IsRoot w)
    (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) :
    (p.quotient c w).roots =
      ((p.atLevel y /ₘ (X - C w)).roots.map fun t => t / w) := by
  rw [quotient, roots_C_mul _ hc, p.bezout_eq_C_mul_divByMonic hw hb]
  have he := roots_comp_C_mul_X_add_C
    (C ((p.b.map Complex.ofRealHom).eval w) * (p.atLevel y /ₘ (X - C w)))
    w 0 (isUnit_iff_ne_zero.mpr hw0)
  simpa only [C_0, add_zero, sub_zero, Ring.inverse_eq_inv,
    roots_C_mul _ hb, div_eq_mul_inv, mul_comm] using he

/-- The root multiset formulation of the quotient lemma: erase one copy of
`w` and divide every remaining root by `w`, retaining all other multiplicities. -/
theorem roots_quotient_eq_erase (p : NormalizedPencil) {c y w : ℂ} (hc : c ≠ 0)
    (hw0 : w ≠ 0) (hw : (p.atLevel y).IsRoot w)
    (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) :
    (p.quotient c w).roots = ((p.atLevel y).roots.erase w).map fun t => t / w := by
  classical
  rw [p.roots_quotient hc hw0 hw hb]
  have he := mul_divByMonic_eq_iff_isRoot.mpr hw
  have hr := congrArg (fun f : ℂ[X] => f.roots) he
  rw [roots_mul (by rw [he]; exact (p.monic_atLevel y).ne_zero), roots_X_sub_C,
    Multiset.singleton_add] at hr
  exact congrArg (Multiset.map fun t => t / w)
    (by simpa only [Multiset.erase_cons_head] using
      congrArg (fun s : Multiset ℂ => s.erase w) hr)

/-- A single common scale cancels from the level. Independent scales on `A`
and `B` would change the level and are deliberately absent from this statement. -/
theorem level_eq_scaled_div (p : NormalizedPencil) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    p.level w =
      (c * (p.a.map Complex.ofRealHom).eval w) /
        (c * (p.b.map Complex.ofRealHom).eval w) := by
  rw [mul_div_mul_left _ _ hc]
  rfl

/-- The real numerator used by the compiler has the exact normalized level,
with the same denominator-clearing scale in its numerator and denominator. -/
theorem level_re_eq (p : NormalizedPencil) (c : ℂ) (hc : c ≠ 0) (w : ℂ) :
    (p.level w).re =
      ((c * (p.a.map Complex.ofRealHom).eval w) *
        conj (c * (p.b.map Complex.ofRealHom).eval w)).re /
        ‖c * (p.b.map Complex.ofRealHom).eval w‖ ^ 2 := by
  rw [p.level_eq_scaled_div hc, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  ring

/-- When the level is real, its value is the compiler's normalized real
numerator divided by the squared modulus of the denominator. -/
theorem level_eq_real_of_im_eq_zero (p : NormalizedPencil) {c w : ℂ}
    (hc : c ≠ 0) (hw : (p.level w).im = 0) :
    p.level w =
      ((((c * (p.a.map Complex.ofRealHom).eval w) *
        conj (c * (p.b.map Complex.ofRealHom).eval w)).re /
        ‖c * (p.b.map Complex.ofRealHom).eval w‖ ^ 2 : ℝ) : ℂ) := by
  rw [← p.level_re_eq c hc w]
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using hw

/-- A polynomial with real coefficients commutes with complex conjugation. -/
private theorem eval_map_conj (a : ℝ[X]) (w : ℂ) :
    (a.map Complex.ofRealHom).eval (conj w) =
      conj ((a.map Complex.ofRealHom).eval w) := by
  change (a.map (algebraMap ℝ ℂ)).eval (conj w) =
    conj ((a.map (algebraMap ℝ ℂ)).eval w)
  simpa only [eval_map_algebraMap] using aeval_conj a w

/-- The conjugate-point Bézoutian value is real. This justifies retaining
only its real coordinate in the nonreal-level compiler branch. -/
theorem eval_bezout_conj_im (p : NormalizedPencil) {w : ℂ} (hw : w.im ≠ 0) :
    ((p.bezout w).eval (conj w)).im = 0 := by
  have hwc : conj w ≠ w := fun h => hw (Complex.conj_eq_iff_im.mp h)
  rw [p.eval_bezout hwc, eval_map_conj, eval_map_conj, Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- At a nonreal point away from the poles, the normalized base level is real
if and only if the Bézoutian vanishes at the conjugate point. -/
theorem level_im_eq_zero_iff (p : NormalizedPencil) {w : ℂ} (hw : w.im ≠ 0)
    (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) :
    (p.level w).im = 0 ↔ (p.bezout w).eval (conj w) = 0 := by
  have hwc : conj w ≠ w := fun h => hw (Complex.conj_eq_iff_im.mp h)
  rw [p.eval_bezout hwc, div_eq_zero_iff]
  simp only [sub_ne_zero.mpr hwc.symm, or_false]
  rw [← Complex.conj_eq_iff_im]
  change conj ((p.a.map Complex.ofRealHom).eval w /
    (p.b.map Complex.ofRealHom).eval w) =
      (p.a.map Complex.ofRealHom).eval w / (p.b.map Complex.ofRealHom).eval w ↔ _
  rw [map_div₀, div_eq_div_iff (by simpa only [_root_.map_ne_zero] using hb) hb]
  rw [eval_map_conj, eval_map_conj]
  constructor
  · intro h
    exact sub_eq_zero.mpr h.symm
  · intro h
    exact (sub_eq_zero.mp h).symm

/-- The compiler may test only the real coordinate of `K(w,conj w)`, because
its imaginary coordinate vanishes identically on this branch. -/
theorem level_im_eq_zero_iff_bezout_re (p : NormalizedPencil) {w : ℂ}
    (hw : w.im ≠ 0) (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) :
    (p.level w).im = 0 ↔ ((p.bezout w).eval (conj w)).re = 0 := by
  rw [p.level_im_eq_zero_iff hw hb]
  constructor
  · intro h
    rw [h, Complex.zero_re]
  · intro h
    exact Complex.ext h (p.eval_bezout_conj_im hw)

/-- Clearing the Bézoutian denominators by one nonzero real scale preserves
the compiler's real-coordinate zero test. -/
theorem level_im_eq_zero_iff_scaled_bezout_re (p : NormalizedPencil) {w : ℂ}
    {c : ℝ} (hc : c ≠ 0) (hw : w.im ≠ 0)
    (hb : (p.b.map Complex.ofRealHom).eval w ≠ 0) :
    (p.level w).im = 0 ↔ ((C (c : ℂ) * p.bezout w).eval (conj w)).re = 0 := by
  rw [p.level_im_eq_zero_iff_bezout_re hw hb]
  simp only [eval_mul, eval_C, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_eq_zero, hc, false_or]

end NormalizedPencil

end Polynomial
