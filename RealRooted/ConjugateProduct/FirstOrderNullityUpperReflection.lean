/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Resultant
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Boundary support of the reciprocal-conjugate gcd

At positive squared radius, a common root of a contained polynomial and its
reflected conjugate lies on the boundary. The gcd degree is therefore at
most the total boundary-root multiplicity. No simplicity is assumed.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open scoped Polynomial ComplexConjugate

namespace Polynomial

/-- Reflection at the original degree retains a degree bound even when
zero roots make the reciprocal-conjugate polynomial drop degree. -/
theorem natDegree_reciprocalConjugate_le (p : ℂ[X]) (r : ℂ) :
    (p.reciprocalConjugate r).natDegree ≤ p.natDegree := by
  classical
  have hlin : (C r * X : ℂ[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le r 1
  have hc : ((p.map (starRingEnd ℂ)).comp (C r * X)).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul natDegree_map_le hlin)
  exact natDegree_reflect_le.trans (max_le le_rfl hc)

/-- Away from zero, a root of the reflected conjugate corresponds exactly
to the reflected root of the original polynomial. -/
theorem isRoot_reciprocalConjugate_iff (p : ℂ[X]) (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (p.reciprocalConjugate r).IsRoot z ↔ p.IsRoot (conj (r / z)) := by
  classical
  have hlin : (C r * X : ℂ[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le r 1
  have hc : ((p.map (starRingEnd ℂ)).comp (C r * X)).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul natDegree_map_le hlin)
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have href := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ p.natDegree
    ((p.map (starRingEnd ℂ)).comp (C r * X)) hc
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at href
  have he : (p.reciprocalConjugate r).eval z =
      (p.map (starRingEnd ℂ)).eval (r * z⁻¹) * z ^ p.natDegree := by
    calc
      _ = (((p.map (starRingEnd ℂ)).comp (C r * X)).eval z⁻¹) * z ^ p.natDegree := by
        rw [← href, reciprocalConjugate, inv_pow, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hz), mul_one]
      _ = _ := by rw [eval_comp, eval_mul, eval_C, eval_X]
  have hconj : (p.map (starRingEnd ℂ)).eval (r * z⁻¹) =
      conj (p.eval (conj (r * z⁻¹))) := by
    simpa only [Complex.conj_conj] using
      (eval_map_apply (p := p) (f := starRingEnd ℂ) (conj (r * z⁻¹)))
  simp only [IsRoot, he, hconj, mul_eq_zero, pow_ne_zero _ hz, or_false,
    map_eq_zero, div_eq_mul_inv]

/-- At nonzero radius, the reciprocal-conjugate polynomial has a nonzero
constant term. This includes inputs with structural zero roots. -/
theorem eval_zero_reciprocalConjugate_ne_zero
    {p : ℂ[X]} (hp : p ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    (p.reciprocalConjugate r).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_reciprocalConjugate p r 0 (Nat.zero_le _),
    Nat.sub_zero, coeff_natDegree]
  have hlc : conj p.leadingCoeff ≠ 0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hp
    have he := congrArg conj h
    simpa only [Complex.conj_conj, map_zero] using he
  exact mul_ne_zero hlc (pow_ne_zero _ hr)

/-- Common roots of a disk-contained polynomial and its reflected conjugate
lie on the tested boundary circle. -/
theorem norm_sq_eq_of_isRoot_reciprocalConjugate
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    {z : ℂ} (hz : p.IsRoot z) (hzr : (p.reciprocalConjugate (R : ℂ)).IsRoot z) :
    ‖z‖ ^ 2 = R := by
  classical
  have hz0 : z ≠ 0 := by
    intro h
    exact eval_zero_reciprocalConjugate_ne_zero hp (Complex.ofReal_ne_zero.mpr hR.ne')
      (by simpa only [IsRoot, h] using hzr)
  let w := conj ((R : ℂ) / z)
  have hw : p.IsRoot w := (isRoot_reciprocalConjugate_iff p (R : ℂ) hz0).mp hzr
  have hmul : z * conj w = (R : ℂ) := by
    dsimp only [w]
    rw [Complex.conj_conj]
    field_simp
  have hnorm := congrArg (fun a : ℂ => ‖a‖ ^ 2) hmul
  rw [norm_mul, Complex.norm_conj, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR] at hnorm
  have hle := mul_le_mul_of_nonneg_left (hdisk w hw) (sq_nonneg ‖z‖)
  have hzle := hdisk z hz
  nlinarith

/-- The filtered root multiset counts boundary roots with their full
multiplicities, rather than counting only the distinct boundary values. -/
theorem card_filter_roots_eq_sum_rootMultiplicity (p : ℂ[X]) (R : ℝ) :
    (p.roots.filter (fun z => ‖z‖ ^ 2 = R)).card =
      ∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z := by
  classical
  rw [← Multiset.toFinset_sum_count_eq, Multiset.toFinset_filter]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Multiset.count_filter_of_pos (p := fun z : ℂ => ‖z‖ ^ 2 = R)
    (Finset.mem_filter.mp hz).2, count_roots]

/-- Under disk containment, the reflected gcd degree is bounded above by
the total boundary-root multiplicity. This is the root-theoretic upper bound. -/
theorem natDegree_gcd_reciprocalConjugate_le_sum
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) :
    (EuclideanDomain.gcd p (p.reciprocalConjugate (R : ℂ))).natDegree ≤
      ∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z := by
  classical
  let g := EuclideanDomain.gcd p (p.reciprocalConjugate (R : ℂ))
  have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hgq : g ∣ p.reciprocalConjugate (R : ℂ) := EuclideanDomain.gcd_dvd_right _ _
  have hle : g.roots ≤ p.roots.filter (fun z => ‖z‖ ^ 2 = R) := by
    apply Multiset.le_filter.mpr
    refine ⟨roots.le_of_dvd hp hgp, ?_⟩
    intro z hz
    have hzg : g.IsRoot z := isRoot_of_mem_roots hz
    exact norm_sq_eq_of_isRoot_reciprocalConjugate hp hR hdisk
      (hzg.dvd hgp) (hzg.dvd hgq)
  rw [← card_filter_roots_eq_sum_rootMultiplicity]
  rw [(IsAlgClosed.splits g).natDegree_eq_card_roots]
  exact Multiset.card_le_card hle

end Polynomial
