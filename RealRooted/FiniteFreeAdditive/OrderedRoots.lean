module

public import RealRooted.FiniteFreeAdditive
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.Linear
public import RealRooted.OrderedRoots
import RealRooted.OperatorInterlacingUpgrade.RootOrder
import RealRooted.FiniteFreeAdditive.Stability
public import RealRooted.RootLocation.Basic

/-!
# Ordered roots of finite-free additive convolution

This module proves the coordinatewise Weyl bounds for finite-free additive
convolution. Convolution by a fixed split polynomial preserves full-degree
one-root moves by monic normalization and the general directed interlacing theorem.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private theorem finiteFreeAdditiveConvolution_preservesFullDegreeRootMoves
    {d : ℕ} (hd : d ≠ 0) {p : ℝ[X]}
    (hpd : p.natDegree = d) (hp : p.Splits) :
    PreservesFullDegreeRootMoves d
      (fun q => finiteFreeAdditiveConvolution d p q) := by
  classical
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (by rw [hpd]; exact Nat.pos_of_ne_zero hd)
  constructor
  · intro q hqd
    exact natDegree_finiteFreeAdditiveConvolution_eq d hpd hqd hp0
      (ne_zero_of_natDegree_gt (by rw [hqd]; exact Nat.pos_of_ne_zero hd))
  · intro f g hfd hgd hfg
    have hlp := leadingCoeff_ne_zero.mpr hp0
    have hlf := leadingCoeff_ne_zero.mpr hfg.1.1
    have hlg := leadingCoeff_ne_zero.mpr hfg.2.1.1
    have hnorm (q : ℝ[X]) (hq : q ≠ 0) :
        normalize q = C q.leadingCoeff⁻¹ * q := by
      rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hq, mul_comm]
    have hfg' : StrictInterl (normalize f) (normalize g) := by
      rw [hnorm f hfg.1.1, hnorm g hfg.2.1.1]
      exact (hfg.C_mul_left (inv_ne_zero hlf)).C_mul_right (inv_ne_zero hlg)
    have hs := strictInterl_finiteFreeAdditiveConvolution_right (D := d)
      (monic_normalize hp0) (by rw [hnorm p hp0]; exact hp.C_mul _)
      (by rw [natDegree_normalize, hpd])
      (by rw [natDegree_normalize, hgd]) (by rw [natDegree_normalize, hfd]) hfg'
      (hasPosLeadingCoeff_of_monic (monic_normalize hfg.2.1.1))
      (hasPosLeadingCoeff_of_monic (monic_normalize hfg.1.1))
    have hscale (q : ℝ[X]) :
        C (q.leadingCoeff * p.leadingCoeff) *
            finiteFreeAdditiveConvolution d (normalize q) (normalize p) =
          finiteFreeAdditiveConvolution d q p := by
      rw [map_mul, mul_assoc, ← finiteFreeAdditiveConvolution_C_mul_right,
        ← finiteFreeAdditiveConvolution_C_mul_left,
        leadingCoeff_mul_normalize, leadingCoeff_mul_normalize]
    have hs' := (hs.C_mul_left (mul_ne_zero hlf hlp)).C_mul_right (mul_ne_zero hlg hlp)
    rw [hscale, hscale, finiteFreeAdditiveConvolution_comm d f,
      finiteFreeAdditiveConvolution_comm d g] at hs'
    exact hs'

private theorem finiteFreeAdditiveConvolution_X_pow_right
    (d : ℕ) {p : ℝ[X]} (hpd : p.natDegree ≤ d) :
    finiteFreeAdditiveConvolution d p (X ^ d) = p := by
  rw [finiteFreeAdditiveConvolution_comm,
    finiteFreeAdditiveConvolution_eq_sum_iterate_derivative d (X ^ d) hpd]
  rw [Finset.sum_eq_single 0]
  · have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
    simp [hfac]
  · intro i hi hi0
    have hi_le : i ≤ d := by simpa using hi
    have hne : d - i ≠ d := by lia
    simp [coeff_X_pow, hne]
  · simp

private theorem finiteFreeAdditiveConvolution_pow_X_sub_C_right
    (d : ℕ) {p : ℝ[X]} (hpd : p.natDegree ≤ d) (c : ℝ) :
    finiteFreeAdditiveConvolution d p ((X - C c) ^ d) =
      p.comp (X - C c) := by
  have hpow : (X - C c) ^ d = (X ^ d).comp (X + C (-c)) := by
    simp [sub_eq_add_neg]
  rw [hpow, finiteFreeAdditiveConvolution_comp_X_add_C_right d p
      (by simp) (-c), finiteFreeAdditiveConvolution_X_pow_right d hpd]
  simp [sub_eq_add_neg]

private theorem roots_comp_X_sub_C (p : ℝ[X]) (c : ℝ) :
    (p.comp (X - C c)).roots = p.roots.map (fun x => x + c) := by
  rw [show X - C c = X + C (-c) by simp [sub_eq_add_neg],
    roots_comp_X_add_C]
  simp

private theorem sort_roots_comp_X_sub_C (p : ℝ[X]) (c : ℝ) :
    (p.comp (X - C c)).roots.sort (· ≤ ·) =
      (p.roots.sort (· ≤ ·)).map (fun x => x + c) := by
  have hrs : (p.roots.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort p.roots (· ≤ ·)
  have hmap : ((p.roots.sort (· ≤ ·)).map
      (fun x => x + c)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hrs.imp (by intro x y hxy; linarith)
  apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hmap
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq, roots_comp_X_sub_C, ← Multiset.map_coe,
    Multiset.sort_eq]

private theorem orderedRoot_comp_X_sub_C
    (p : ℝ[X]) {n : ℕ} (hcard : p.roots.card = n)
    (c : ℝ) (i : Fin n) :
    orderedRoot (p.comp (X - C c)) n i = orderedRoot p n i + c := by
  have hi : (i : ℕ) < (p.roots.sort (· ≤ ·)).length := by
    rw [Multiset.length_sort, hcard]
    exact i.2
  unfold orderedRoot
  rw [sort_roots_comp_X_sub_C]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hi]
  simp

private theorem RootwiseLE.orderedRoot_le
    {p q : ℝ[X]} (h : RootwiseLE p q) {n : ℕ}
    (hp : p.roots.card = n) (hq : q.roots.card = n) (i : Fin n) :
    orderedRoot p n i ≤ orderedRoot q n i := by
  have hip : i.val < (p.roots.sort (· ≤ ·)).length := by
    simpa using i.2.trans_eq hp.symm
  have hiq : i.val < (q.roots.sort (· ≤ ·)).length := by
    simpa using i.2.trans_eq hq.symm
  unfold orderedRoot
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hiq]
  simpa using h.get hip hiq

/-- **Ordered-root Weyl bounds for finite-free additive convolution.**
If the roots of `q` lie in `[a, b]`, then its convolution with `p` moves the
`i`th ordered root of `p` by an amount between `a` and `b`. -/
theorem orderedRoot_finiteFreeAdditiveConvolution_bounds
    {d : ℕ} {p q : ℝ[X]} {a b : ℝ}
    (hpd : p.natDegree = d) (hqd : q.natDegree = d)
    (hp : p ≠ 0 ∧ p.Splits) (hq : IsRealRootedIn (Set.Icc a b) q)
    (i : Fin d) :
    orderedRoot p d i + a ≤
        orderedRoot (finiteFreeAdditiveConvolution d p q) d i ∧
      orderedRoot (finiteFreeAdditiveConvolution d p q) d i ≤
        orderedRoot p d i + b := by
  have hd : d ≠ 0 := by lia [i.isLt]
  have hqlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
  let qMonic : ℝ[X] := C q.leadingCoeff⁻¹ * q
  have hqMonic : qMonic.Monic := by
    dsimp [qMonic]
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    exact inv_mul_cancel₀ hqlc
  have hqMonic_splits : qMonic.Splits := hq.splits.C_mul q.leadingCoeff⁻¹
  have hqMonic_deg : qMonic.natDegree = d := by
    dsimp [qMonic]
    rw [natDegree_C_mul (inv_ne_zero hqlc), hqd]
  have hqMonic_roots : qMonic.roots = q.roots := by
    dsimp [qMonic]
    exact roots_C_mul q (inv_ne_zero hqlc)
  have hbounds :=
    (finiteFreeAdditiveConvolution_preservesFullDegreeRootMoves hd hpd hp.2).rootwiseLE_bounds
      hqMonic hqMonic_splits hqMonic_deg
      (a := -b) (b := -a)
      (by
        intro r hr
        rw [hqMonic_roots] at hr
        linarith [hq.mem_of_mem_roots hr |>.1])
      (by
        intro r hr
        rw [hqMonic_roots] at hr
        linarith [hq.mem_of_mem_roots hr |>.2])
  have hscale : finiteFreeAdditiveConvolution d p qMonic =
      C q.leadingCoeff⁻¹ * finiteFreeAdditiveConvolution d p q := by
    dsimp [qMonic]
    exact finiteFreeAdditiveConvolution_C_mul_right d _ p q
  have hconv_deg := natDegree_finiteFreeAdditiveConvolution_eq
    d hpd hqd hp.1 hq.ne_zero
  have hconv_splits := splits_finiteFreeAdditiveConvolution
    d hp.2 hq.splits hpd.le hqd.le
  have hp_card : p.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hp.2, hpd]
  have hconv_card : (finiteFreeAdditiveConvolution d p q).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hconv_splits, hconv_deg]
  have hscale_roots :
      (finiteFreeAdditiveConvolution d p qMonic).roots =
        (finiteFreeAdditiveConvolution d p q).roots := by
    rw [hscale, roots_C_mul _ (inv_ne_zero hqlc)]
  have hleft := hbounds.1
  have hright := hbounds.2
  rw [show X + C (-a) = X - C a by simp [sub_eq_add_neg],
    finiteFreeAdditiveConvolution_pow_X_sub_C_right d hpd.le] at hleft
  rw [
    show X + C (-b) = X - C b by simp [sub_eq_add_neg],
    finiteFreeAdditiveConvolution_pow_X_sub_C_right d hpd.le] at hright
  have hleft' : RootwiseLE (p.comp (X - C a))
      (finiteFreeAdditiveConvolution d p q) := by
    unfold RootwiseLE at hleft ⊢
    rwa [hscale_roots] at hleft
  have hright' : RootwiseLE (finiteFreeAdditiveConvolution d p q)
      (p.comp (X - C b)) := by
    unfold RootwiseLE at hright ⊢
    rwa [hscale_roots] at hright
  constructor
  · rw [← orderedRoot_comp_X_sub_C p hp_card a i]
    exact hleft'.orderedRoot_le
      (by simp [roots_comp_X_sub_C, hp_card]) hconv_card i
  · rw [← orderedRoot_comp_X_sub_C p hp_card b i]
    exact hright'.orderedRoot_le hconv_card
      (by simp [roots_comp_X_sub_C, hp_card]) i

end RealRooted
