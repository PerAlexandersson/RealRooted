module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.Basic.ProperPosition
public import RealRooted.OrderedRoots
import RealRooted.FiniteFreeAdditive.LeakeRyderDegrees
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.Linear
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.OperatorPreservesInterlacing
import RealRooted.WagnerX.AffineFactors
import RealRooted.Basic.RootLists
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Root deletion under finite-free additive convolution

A successor-degree interlacing pair remains interlaced after convolution,
even when the convolution kernel has deficient degree. Degree bookkeeping
fixes the orientation of the all-real-rooted pencil. This supplies the
root-deletion step for the Weyl inequalities following Corollary 1.7 in
Leake--Ryder, *On the Further Structure of the Finite Free Convolutions*,
arXiv:1811.06382v1.
-/

public section

open Polynomial

namespace RealRooted

/-- The two coordinate bounds for successor-degree interlacing, in the
library's increasing root order. -/
theorem Interlaces.orderedRoot_bounds_of_natDegree {g f : ℝ[X]} {n : ℕ}
    (h : Interlaces g f) (hgdeg : g.natDegree = n)
    (hfdeg : f.natDegree = n + 1) (i : Fin n) :
    orderedRoot f (n + 1) i.castSucc ≤ orderedRoot g n i ∧
      orderedRoot g n i ≤ orderedRoot f (n + 1) i.succ := by
  obtain ⟨hf, hg, _, rs, ss, hrs, hss, hrs_eq, hss_eq, hint⟩ := h
  have hrs_len : rs.length = n + 1 := by
    rw [← Multiset.coe_card, hrs_eq, Polynomial.splits_iff_card_roots.mp hf.2, hfdeg]
  have hss_len : ss.length = n := by
    rw [← Multiset.coe_card, hss_eq, Polynomial.splits_iff_card_roots.mp hg.2, hgdeg]
  have hrs_canonical : f.roots.sort (· ≤ ·) = rs := by
    rw [← hrs_eq, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) hrs
  have hss_canonical : g.roots.sort (· ≤ ·) = ss := by
    rw [← hss_eq, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) hss
  have hbounds := listInterlaces_getD_bounds ss rs hint (by lia)
  constructor
  · change (f.roots.sort (· ≤ ·)).getD i.val 0 ≤
      (g.roots.sort (· ≤ ·)).getD i.val 0
    simpa only [hrs_canonical, hss_canonical] using hbounds.1 i.val (by lia)
  · change (g.roots.sort (· ≤ ·)).getD i.val 0 ≤
      (f.roots.sort (· ≤ ·)).getD (i.val + 1) 0
    simpa only [hrs_canonical, hss_canonical] using hbounds.2 i.val (by lia)

/-- Successor-degree interlacing is preserved by every nonzero split kernel,
including a deficient-degree kernel, provided the smaller image does not vanish. -/
theorem Interlaces.finiteFreeAdditiveConvolution_of_degree_sum
    {n : ℕ} {f h g : ℝ[X]} (hfh : Interlaces h f)
    (hfn : f.natDegree ≤ n) (hgn : g.natDegree ≤ n)
    (hg : g ≠ 0) (hgs : g.Splits) (hsum : n ≤ h.natDegree + g.natDegree) :
    Interlaces (finiteFreeAdditiveConvolution n h g)
      (finiteFreeAdditiveConvolution n f g) := by
  have hhf := hfh.toStrictInterl
  have hhn : h.natDegree ≤ n := hhf.natDegree_le.trans hfn
  have hh := finiteFreeAdditiveConvolution_ne_zero_and_natDegree
    hhf.1.1 hg hhn hgn hsum
  have hf := finiteFreeAdditiveConvolution_ne_zero_and_natDegree
    hhf.2.1.1 hg hfn hgn (by have := hhf.natDegree_le; lia)
  let T : ℝ[X] →ₗ[ℝ] ℝ[X] :=
    { toFun := fun p => finiteFreeAdditiveConvolution n p g
      map_add' := fun p q => finiteFreeAdditiveConvolution_add_left n p q g
      map_smul' := fun c p => by
        simpa only [smul_eq_C_mul, RingHom.id_apply] using
          finiteFreeAdditiveConvolution_C_mul_left n c p g }
  have horient := interl_or_reverse_map_of_pencil (T := T)
    (allComboRealRooted_of_strictInterl hhf) (fun a b hab => by
      right
      exact splits_finiteFreeAdditiveConvolution n hab.2 hgs
        ((natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le a h).trans hhn)
            ((natDegree_C_mul_le b f).trans hfn))) hgn)
  have hdeg : (finiteFreeAdditiveConvolution n h g).natDegree + 1 =
      (finiteFreeAdditiveConvolution n f g).natDegree := by
    rw [hh.2, hf.2]
    have := hfh.2.2.1
    lia
  apply StrictInterl.toInterlaces (hdeg := hdeg)
  rcases horient with hforward | hreverse
  · exact hforward.toStrictInterl_of_ne hh.1 hf.1
  · have hbad := (hreverse.toStrictInterl_of_ne hf.1 hh.1).natDegree_le
    change (finiteFreeAdditiveConvolution n f g).natDegree ≤
      (finiteFreeAdditiveConvolution n h g).natDegree at hbad
    lia

/-- Deleting any linear factor interlaces the original convolution, even
when neither convolution factor has full ambient degree. -/
theorem interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C
    {n : ℕ} {f g : ℝ[X]} (hf : f ≠ 0) (hfs : f.Splits)
    (hg : g ≠ 0) (hgs : g.Splits) (hfn : f.natDegree < n)
    (hgn : g.natDegree ≤ n) (hsum : n ≤ f.natDegree + g.natDegree) (a : ℝ) :
    Interlaces (finiteFreeAdditiveConvolution n f g)
      (finiteFreeAdditiveConvolution n ((X - C a) * f) g) := by
  have hstep := (interlaces_one_linear (natDegree_X_sub_C a)).toStrictInterl
    |>.mul_common_factor hf hfs
  have hdeg : ((X - C a) * f).natDegree = f.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero a) hf, natDegree_X_sub_C]
    lia
  have hstep' : Interlaces f ((X - C a) * f) := by
    apply StrictInterl.toInterlaces (hdeg := hdeg.symm)
    simpa only [mul_one, mul_comm] using hstep
  exact hstep'.finiteFreeAdditiveConvolution_of_degree_sum
    (by rw [hdeg]; lia) hgn hg hgs hsum

end RealRooted
