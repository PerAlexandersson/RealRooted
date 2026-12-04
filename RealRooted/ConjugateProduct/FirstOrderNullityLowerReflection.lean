/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Resultant
public import Mathlib.Analysis.Complex.Norm
import RealRooted.ConjugateProduct.FirstOrderNullityUpperReflection
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Boundary multiplicities in the reflected gcd

Reflection and invertible linear substitution preserve multiplicity. On the
circle of squared radius `R`, the reflected conjugate point is the original
point. Thus every boundary multiplicity contributes to the polynomial gcd,
without a containment or simplicity hypothesis.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open scoped Polynomial ComplexConjugate

namespace Polynomial

/-- The nonzero reflected point has exactly its original multiplicity,
with reflection taken at the input's original degree. -/
theorem rootMultiplicity_reciprocalConjugate
    (p : ℂ[X]) {r z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) :
    (p.reciprocalConjugate r).rootMultiplicity z =
      p.rootMultiplicity (conj (r / z)) := by
  classical
  have hlin : (C r * X : ℂ[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le r 1
  have hc : ((p.map (starRingEnd ℂ)).comp (C r * X)).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul natDegree_map_le hlin)
  rw [reciprocalConjugate, rootMultiplicity_reflect_eq_inv _ hc hz]
  have he := rootMultiplicity_comp_C_mul_X_add_C (p.map (starRingEnd ℂ)) r 0 z⁻¹
    (isUnit_iff_ne_zero.mpr hr)
  simp only [C_0, add_zero] at he
  rw [he]
  have hf : Function.Injective (starRingEnd ℂ) := by
    intro a b h
    have he := congrArg conj h
    simpa only [Complex.conj_conj] using he
  have hm := eq_rootMultiplicity_map (p := p) (f := starRingEnd ℂ)
    hf (conj (r * z⁻¹))
  simpa only [Complex.conj_conj, div_eq_mul_inv] using hm.symm

/-- Boundary points are fixed by reflected conjugation, so their full
multiplicity survives in the original-degree reciprocal conjugate. -/
theorem rootMultiplicity_reciprocalConjugate_of_norm_sq_eq
    (p : ℂ[X]) {R : ℝ} (hR : 0 < R) {z : ℂ} (hzR : ‖z‖ ^ 2 = R) :
    (p.reciprocalConjugate (R : ℂ)).rootMultiplicity z = p.rootMultiplicity z := by
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hzR
    linarith
  have hmul : z * conj z = (R : ℂ) := by
    simpa only [← Complex.ofReal_pow, hzR] using Complex.mul_conj' z
  have hdiv : (R : ℂ) / z = conj z := by
    apply (div_eq_iff hz).mpr
    exact hmul.symm.trans (mul_comm z (conj z))
  rw [rootMultiplicity_reciprocalConjugate p (Complex.ofReal_ne_zero.mpr hR.ne') hz,
    hdiv, Complex.conj_conj]

/-- Every boundary-root multiplicity contributes to the reflected gcd.
The original polynomial need not be contained in the tested disk. -/
theorem sum_le_natDegree_gcd_reciprocalConjugate
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z) ≤
      (EuclideanDomain.gcd p (p.reciprocalConjugate (R : ℂ))).natDegree := by
  classical
  let q := p.reciprocalConjugate (R : ℂ)
  let g := EuclideanDomain.gcd p q
  have hq : q ≠ 0 := by
    intro h
    exact eval_zero_reciprocalConjugate_ne_zero hp (Complex.ofReal_ne_zero.mpr hR.ne')
      (by change q.eval 0 = 0; rw [h, eval_zero])
  have hle : p.roots.filter (fun z => ‖z‖ ^ 2 = R) ≤ g.roots := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases hz : ‖z‖ ^ 2 = R
    · rw [Multiset.count_filter_of_pos (p := fun z : ℂ => ‖z‖ ^ 2 = R) hz, count_roots, count_roots]
      change p.rootMultiplicity z ≤ (EuclideanDomain.gcd p q).rootMultiplicity z
      rw [rootMultiplicity_gcd p q hp hq]
      change p.rootMultiplicity z ≤ min (p.rootMultiplicity z)
        ((p.reciprocalConjugate (R : ℂ)).rootMultiplicity z)
      rw [rootMultiplicity_reciprocalConjugate_of_norm_sq_eq p hR hz, min_self]
    · rw [Multiset.count_filter_of_neg (p := fun z : ℂ => ‖z‖ ^ 2 = R) hz]
      exact Nat.zero_le _
  rw [← card_filter_roots_eq_sum_rootMultiplicity]
  rw [(IsAlgClosed.splits g).natDegree_eq_card_roots]
  exact Multiset.card_le_card hle

end Polynomial
