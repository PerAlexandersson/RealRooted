module

import RealRooted.HermiteBiehler.ConverseLowDegree
public import RealRooted.HermiteBiehler.Forward
public import Mathlib.Basic.Complex.Basic
public import RealRooted.HermiteBiehler.Basic
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Root geometry for the converse Hermite--Biehler theorem

This file proves that stability of the Hermite--Biehler polynomial forces both
real component polynomials to split. The proof compares conjugated root-product
norms and excludes nonreal roots of either component.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

lemma norm_conj_sub_le {z w : ℂ} (hz : 0 < z.im) (hw : w.im ≤ 0) :
    ‖(starRingEnd ℂ) z - w‖ ≤ ‖z - w‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith

lemma norm_conj_sub_lt {z w : ℂ} (hz : 0 < z.im) (hw : w.im < 0) :
    ‖(starRingEnd ℂ) z - w‖ < ‖z - w‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_lt_sqrt (by positivity)
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith

lemma multiset_prod_norm_conj_le {z : ℂ} (hz : 0 < z.im) (S : Multiset ℂ)
    (hS : ∀ w ∈ S, w.im ≤ 0) :
    ‖(S.map fun w => (starRingEnd ℂ) z - w).prod‖ ≤ ‖(S.map fun w => z - w).prod‖ := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have ha := hS a (Multiset.mem_cons_self a s)
    have hs : ∀ w ∈ s, w.im ≤ 0 := fun w hw => hS w (Multiset.mem_cons_of_mem hw)
    exact mul_le_mul (norm_conj_sub_le hz ha) (ih hs) (norm_nonneg _) (norm_nonneg _)

lemma multiset_prod_norm_conj_lt {z : ℂ} (hz : 0 < z.im) (S : Multiset ℂ)
    (hS : ∀ w ∈ S, w.im ≤ 0) {w₀ : ℂ} (hw₀ : w₀ ∈ S) (hneg : w₀.im < 0) :
    ‖(S.map fun w => (starRingEnd ℂ) z - w).prod‖ < ‖(S.map fun w => z - w).prod‖ := by
  obtain ⟨T, rfl⟩ : ∃ T, S = w₀ ::ₘ T :=
    ⟨S.erase w₀, (Multiset.cons_erase hw₀).symm⟩
  have hT : ∀ w ∈ T, w.im ≤ 0 := fun w hw => hS w (Multiset.mem_cons_of_mem hw)
  have hpos : 0 < ‖(T.map fun w => z - w).prod‖ := by
    rw [norm_pos_iff]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨w, hw, hzw⟩ := Multiset.mem_map.1 h
    exact absurd (hT w hw) (by simp [sub_eq_zero.1 hzw] at hz ⊢; linarith)
  simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
  have h1 := norm_conj_sub_lt hz hneg
  have h2 := multiset_prod_norm_conj_le hz T hT
  nlinarith [norm_nonneg ((T.map fun w => (starRingEnd ℂ) z - w).prod),
    norm_nonneg ((starRingEnd ℂ) z - w₀)]

lemma eval_eq_prod_roots_complex (p : ℂ[X]) (x : ℂ) :
    p.eval x = p.leadingCoeff * (p.roots.map fun a => x - a).prod :=
  (IsAlgClosed.splits p).eval_eq_prod_roots x

lemma roots_real_of_stable_norm_eq {p : ℂ[X]} (hp : p ≠ 0)
    (hstab : IsUpperHalfPlaneStable p) {z : ℂ} (hz : 0 < z.im)
    (heq : ‖p.eval ((starRingEnd ℂ) z)‖ = ‖p.eval z‖) :
    ∀ w ∈ p.roots, w.im = 0 := by
  intro w₀ hw₀
  by_contra hne
  have hle : ∀ w ∈ p.roots, w.im ≤ 0 := fun w hw =>
    im_nonpos_of_stable_root hstab (isRoot_of_mem_roots hw)
  have hneg : w₀.im < 0 := lt_of_le_of_ne (hle w₀ hw₀) hne
  have :
      ‖(p.roots.map fun w ↦ starRingEnd ℂ z - w).prod‖ <
        ‖(p.roots.map fun w ↦ z - w).prod‖ :=
    multiset_prod_norm_conj_lt hz p.roots hle hw₀ hneg
  rw [eval_eq_prod_roots_complex p, eval_eq_prod_roots_complex p, norm_mul, norm_mul] at heq
  simp_all

lemma no_upper_root_left_of_stable_of_ne_zero {f g : ℝ[X]}
    (hstab : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial f g))
    (hf : f ≠ 0)
    {z : ℂ} (hz : 0 < z.im) (hroot : (complexify f).eval z = 0) : False := by
  set h := hermiteBiehlerPolynomial f g with hh
  have hgz : (complexify g).eval z ≠ 0 := fun hg₀ ↦
    no_common_nonreal_root_of_stable hstab hz.ne' hroot hg₀
  have hhz : h.eval z ≠ 0 := by simp [hh, hroot, hgz]
  have hconj : h.eval ((starRingEnd ℂ) z) =
      Complex.I * (starRingEnd ℂ) ((complexify g).eval z) := by
    rw [hh, eval_hermiteBiehlerPolynomial, eval_complexify_conj, eval_complexify_conj,
      hroot, map_zero, zero_add]
  have hroots := roots_real_of_stable_norm_eq (fun h0 ↦ hhz (by rw [h0, eval_zero])) hstab hz
    (by simp_all)
  have hR : (h.map (starRingEnd ℂ)).eval z =
      (starRingEnd ℂ) h.leadingCoeff * (h.roots.map fun a ↦ z - a).prod := by
    rw [map_conj_of_roots_real hroots, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have hsum : h + h.map (starRingEnd ℂ) = 2 * complexify f := by
    rw [hh, hermiteBiehler_map_conj, hermiteBiehlerPolynomial]
    ring
  have hev := congrArg (eval z) hsum
  simp only [eval_add, eval_mul, eval_ofNat, hroot, mul_zero, eval_eq_prod_roots_complex h z,
    hR] at hev
  have hR0 : (h.roots.map fun a ↦ z - a).prod ≠ 0 := fun h0 ↦
    hhz (by rw [eval_eq_prod_roots_complex, h0, mul_zero])
  have hlc : (starRingEnd ℂ) h.leadingCoeff = -h.leadingCoeff := eq_neg_of_add_eq_zero_right
    ((mul_eq_zero.1 (show (h.leadingCoeff + (starRingEnd ℂ) h.leadingCoeff) *
      (h.roots.map fun a ↦ z - a).prod = 0 by linear_combination hev)).resolve_right hR0)
  exact hf (f_eq_zero_of_hermiteBiehler_map_conj_neg (map_conj_neg_of_roots_real hlc hroots))

/-- Backward-compatible positive-leading form of
`no_upper_root_left_of_stable_of_ne_zero`. -/
lemma no_upper_root_left_of_stable {f g : ℝ[X]}
    (hstab : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial f g))
    (hf : HasPosLeadingCoeff f)
    {z : ℂ} (hz : 0 < z.im) (hroot : (complexify f).eval z = 0) : False :=
  no_upper_root_left_of_stable_of_ne_zero hstab hf.ne_zero hz hroot

lemma no_upper_root_right_of_stable_of_ne_zero {f g : ℝ[X]}
    (hstab : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial f g))
    (hg : g ≠ 0)
    {z : ℂ} (hz : 0 < z.im) (hroot : (complexify g).eval z = 0) : False := by
  have hstab' : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial (-g) f) := by
    rw [← C_I_mul_hermiteBiehlerPolynomial]
    exact hstab.C_mul (by simp)
  apply no_upper_root_left_of_stable_of_ne_zero hstab' (neg_ne_zero.mpr hg) hz
  simpa only [complexify, Polynomial.map_neg, Polynomial.eval_neg, neg_eq_zero] using hroot

lemma no_upper_root_right_of_stable {f g : ℝ[X]}
    (hstab : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial f g))
    (hg : HasPosLeadingCoeff g)
    {z : ℂ} (hz : 0 < z.im) (hroot : (complexify g).eval z = 0) : False :=
  no_upper_root_right_of_stable_of_ne_zero hstab hg.ne_zero hz hroot

theorem splits_of_stable {f g : ℝ[X]}
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hstab : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial f g)) :
    f.Splits ∧ g.Splits := by
  constructor
  · apply Polynomial.splits_of_all_roots_real
    intro z hz
    by_contra him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · exact no_upper_root_left_of_stable hstab hf (by simp [*]) (complexify_conj_root hz)
    · exact no_upper_root_left_of_stable hstab hf hgt hz
  · apply Polynomial.splits_of_all_roots_real
    intro z hz
    by_contra him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · exact no_upper_root_right_of_stable hstab hg (by simp [*]) (complexify_conj_root hz)
    · exact no_upper_root_right_of_stable hstab hg hgt hz

/-- The real component of a stable Hermite--Biehler polynomial is either zero
or split over the reals. No leading-sign hypothesis is needed. -/
theorem IsUpperHalfPlaneStable.left_eq_zero_or_splits {f g : ℝ[X]}
    (hstab : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial f g)) :
    f = 0 ∨ f.Splits := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    apply Polynomial.splits_of_all_roots_real
    intro z hz
    by_contra him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · exact no_upper_root_left_of_stable_of_ne_zero hstab hf
        (by simpa using hlt) (complexify_conj_root hz)
    · exact no_upper_root_left_of_stable_of_ne_zero hstab hf hgt hz

end RealRooted
