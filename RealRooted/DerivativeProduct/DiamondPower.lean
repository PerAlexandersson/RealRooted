module

import RealRooted.DerivativeProduct.ProductPowerRoots
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.DiamondStrict
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.ProductPowerDegree
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.Chebyshev.Levels
import RealRooted.IteratedDerivativeShift
import RealRooted.RootLocation.DerivativeSigns
import Mathlib.Tactic

/-!
# Interval and strict-interior diamond power maps

For a nonconstant kernel, two endpoint tests characterize all-degree interval preservation
by its product-power map. At interior levels the kernel has simple interior roots; consequently
the image of every strictly interior input has simple interior roots, even for repeated input
roots. These sequence maps are distinct from fixed-kernel stability preservers.

Source: RealRooted issue #2363, the two-endpoint and strict-interior consequences;
P. Brändén, *On linear transformations preserving the Pólya frequency property*, Theorem 3.13.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem isRealRootedIn_sub_C_of_posLeadingCoeff {g : ℝ[X]} {a b r L U : ℝ}
    (hp : HasPosLeadingCoeff g) (hd : g.natDegree ≠ 0) (hr : r ∈ Icc a b)
    (ha : IsRealRootedIn (Icc L U) (g - C a)) (hb : IsRealRootedIn (Icc L U) (g - C b)) :
    IsRealRootedIn (Icc L U) (g - C r) := by
  have hne : g - C r ≠ 0 := by
    intro h
    have := congrArg natDegree h
    simp only [natDegree_sub_C, natDegree_zero] at this
    exact hd this
  exact ⟨hne, splits_sub_C_of_mem_Icc hd hr ha.splits hb.splits,
    roots_sub_C_mem_Icc_of_endpoint_roots_mem_Icc hp hd hr ha.splits hb.splits
      (fun _ hx => ha.mem_of_mem_roots hx) (fun _ hx => hb.mem_of_mem_roots hx)⟩

/-- Two interval-rooted constant levels force every intermediate level to be rooted in the
same interval, without a leading-sign restriction. -/
theorem isRealRootedIn_sub_C_of_mem_Icc {g : ℝ[X]} {a b r L U : ℝ}
    (hd : g.natDegree ≠ 0) (hr : r ∈ Icc a b)
    (ha : IsRealRootedIn (Icc L U) (g - C a)) (hb : IsRealRootedIn (Icc L U) (g - C b)) :
    IsRealRootedIn (Icc L U) (g - C r) := by
  have hgne : g ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)
  rcases (leadingCoeff_ne_zero.mpr hgne).lt_or_gt with hneg | hpos
  · have heq (s : ℝ) : -g - C (-s) = C (-1) * (g - C s) := by
      simp only [map_neg, C_1]
      ring
    have h := isRealRootedIn_sub_C_of_posLeadingCoeff
      (hasPosLeadingCoeff_neg hneg) (by simpa using hd)
      (show -r ∈ Icc (-b) (-a) from ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (by rw [heq]; exact hb.C_mul (by norm_num))
      (by rw [heq]; exact ha.C_mul (by norm_num))
    rw [heq] at h
    exact (IsRealRootedIn.C_mul_iff (by norm_num : (-1 : ℝ) ≠ 0)).mp h
  · exact isRealRootedIn_sub_C_of_posLeadingCoeff hpos hd hr ha hb

/-- The all-degree two-endpoint test for diamond power maps, including negative-leading
nonconstant kernels. Outputs are always nonzero and rooted in `[-1, 0]`. -/
theorem forall_isRealRootedIn_diamondPowMap_Icc_iff {g : ℝ[X]} (hg : g.natDegree ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc a b) p → IsRealRootedIn (Icc (-1) 0)
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p)) ↔
        IsRealRootedIn (Icc (-1) 0) (g - C a) ∧
          IsRealRootedIn (Icc (-1) 0) (g - C b) := by
  rw [forall_isRealRootedIn_derivProductPowMap_iff (betaCoeff_zero 1)
    (fun _ _ hf hh => betaProduct_isRealRootedIn_Icc one_pos hf hh)]
  exact ⟨fun h => ⟨h a ⟨le_rfl, hab⟩, h b ⟨hab, le_rfl⟩⟩,
    fun h r hr => isRealRootedIn_sub_C_of_mem_Icc hg hr h.1 h.2⟩

/-- The diamond product of two open-interval kernels has all its roots strictly inside
`(-1, 0)`. -/
theorem IsRealRootedIn.betaProduct_one_Ioo {f g : ℝ[X]}
    (hf : IsRealRootedIn (Ioo (-1) 0) f) (hg : IsRealRootedIn (Ioo (-1) 0) g) :
    IsRealRootedIn (Ioo (-1) 0) (betaProduct 1 f g) := by
  have hout := betaProduct_isRealRootedIn_Icc one_pos (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)
  refine ⟨hout.ne_zero, hout.splits, fun r hr => ?_⟩
  have hrr := (mem_roots hout.ne_zero).mp hr
  have hloc := hout.mem_of_mem_roots hr
  have hn (e : ℝ) (he : e = -1 ∨ e = 0) : (betaProduct 1 f g).eval e ≠ 0 := by
    have hw : (X * (X + 1) : ℝ[X]).eval e = 0 := by
      rcases he with rfl | rfl <;> norm_num
    rw [betaProduct, eval_derivProduct_of_eval_eq_zero hw, betaCoeff_zero, one_mul]
    apply mul_ne_zero
    · intro h
      have hm := hf.mem_of_isRoot h
      rcases he with rfl | rfl <;> linarith [hm.1, hm.2]
    · intro h
      have hm := hg.mem_of_isRoot h
      rcases he with rfl | rfl <;> linarith [hm.1, hm.2]
  exact ⟨lt_of_le_of_ne hloc.1 (Ne.symm (fun he => hn r (Or.inl he) hrr)),
    lt_of_le_of_ne hloc.2 (fun he => hn r (Or.inr he) hrr)⟩

/-- Strictly interior levels of two interval-rooted endpoint levels have simple roots. -/
theorem hasSimpleRoots_sub_C_of_mem_Ioo {g : ℝ[X]} {a b r : ℝ}
    (hd : g.natDegree ≠ 0) (hr : r ∈ Ioo a b)
    (ha : (g - C a).Splits) (hb : (g - C b).Splits) :
    HasSimpleRoots (g - C r) := by
  have hne : g - C r ≠ 0 := by
    intro h
    apply hd
    have := congrArg natDegree h
    simpa using this
  intro x hx
  by_contra hm
  have hmult : 1 < (g - C r).rootMultiplicity x := by
    have := (rootMultiplicity_pos hne).mpr hx
    lia
  have hder := ((one_lt_rootMultiplicity_iff_isRoot hne).mp hmult).2
  have hxval : g.eval x = r := by
    exact sub_eq_zero.mp (by simpa [IsRoot.def] using hx)
  have hzero : g.derivative.eval x = 0 := by simpa using hder
  have h1 := deriv2_mul_lt_deriv_sq_at_non_root ha
    (by rw [natDegree_sub_C]; lia)
    (show (g - C a).eval x ≠ 0 by simp only [eval_sub, eval_C, hxval]; linarith [hr.1])
  have h2 := deriv2_mul_lt_deriv_sq_at_non_root hb
    (by rw [natDegree_sub_C]; lia)
    (show (g - C b).eval x ≠ 0 by simp only [eval_sub, eval_C, hxval]; linarith [hr.2])
  simp only [derivative_sub, derivative_C, sub_zero, eval_sub, eval_C, hxval, hzero,
    zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h1 h2
  have hdd : g.derivative.derivative.eval x < 0 := by
    nlinarith [hr.1]
  nlinarith [hr.2]

private theorem not_isRoot_sub_C_at_endpoint {g : ℝ[X]} {a b r e : ℝ}
    (hd : g.natDegree ≠ 0) (hr : r ∈ Ioo a b)
    (ha : IsRealRootedIn (Icc (-1) 0) (g - C a))
    (hb : IsRealRootedIn (Icc (-1) 0) (g - C b)) (he : e = -1 ∨ e = 0) :
    ¬ (g - C r).IsRoot e := by
  intro hx
  have hval : g.eval e = r := by
    exact sub_eq_zero.mp (by simpa [IsRoot.def] using hx)
  have hlc (s : ℝ) : (g - C s).leadingCoeff = g.leadingCoeff := by
    apply leadingCoeff_sub_of_degree_lt
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  have hdeg (s : ℝ) : (g - C s).natDegree = g.natDegree := natDegree_sub_C
  have hgn : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd))
  rcases he with rfl | rfl
  · have h1 := (ha.mono fun _ hx => hx.1).negOnePow_mul_eval_iterate_derivative_nonneg 0
    have h2 := (hb.mono fun _ hx => hx.1).negOnePow_mul_eval_iterate_derivative_nonneg 0
    simp only [Function.iterate_zero, id, add_zero, hdeg, hlc, eval_sub, eval_C, hval] at h1 h2
    have hn : (-1 : ℝ) ^ g.natDegree * g.leadingCoeff ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hgn
    rcases hn.lt_or_gt with hn | hn <;> nlinarith [hr.1, hr.2]
  · have h1 := (ha.mono fun _ hx => hx.2).leadingCoeff_mul_eval_iterate_derivative_nonneg 0
    have h2 := (hb.mono fun _ hx => hx.2).leadingCoeff_mul_eval_iterate_derivative_nonneg 0
    simp only [Function.iterate_zero, id, hlc, eval_sub, eval_C, hval] at h1 h2
    rcases hgn.lt_or_gt with hn | hn <;> nlinarith [hr.1, hr.2]

/-- The levels strictly between two interval-rooted endpoint levels have simple roots
strictly inside the output interval, without a leading-sign restriction. -/
theorem isRealRootedIn_Ioo_sub_C_and_hasSimpleRoots {g : ℝ[X]} {a b r : ℝ}
    (hd : g.natDegree ≠ 0) (hr : r ∈ Ioo a b)
    (ha : IsRealRootedIn (Icc (-1) 0) (g - C a))
    (hb : IsRealRootedIn (Icc (-1) 0) (g - C b)) :
    IsRealRootedIn (Ioo (-1) 0) (g - C r) ∧ HasSimpleRoots (g - C r) := by
  have hloc := isRealRootedIn_sub_C_of_mem_Icc hd ⟨hr.1.le, hr.2.le⟩ ha hb
  refine ⟨⟨hloc.ne_zero, hloc.splits, fun x hx => ?_⟩,
    hasSimpleRoots_sub_C_of_mem_Ioo hd hr ha.splits hb.splits⟩
  have hxc := hloc.mem_of_mem_roots hx
  have hxr := (mem_roots hloc.ne_zero).mp hx
  have hn := not_isRoot_sub_C_at_endpoint (e := x) hd hr ha hb
  exact ⟨lt_of_le_of_ne hxc.1 (Ne.symm (fun he => hn (Or.inl he) hxr)),
    lt_of_le_of_ne hxc.2 (fun he => hn (Or.inr he) hxr)⟩

/-- Strictly interior source roots give simple interior image roots, even when the source
roots repeat. The two endpoint tests suffice in every source degree. -/
theorem isRealRootedIn_Ioo_diamondPowMap_and_hasSimpleRoots {g : ℝ[X]} {a b : ℝ}
    (hg : g.natDegree ≠ 0)
    (ha : IsRealRootedIn (Icc (-1) 0) (g - C a))
    (hb : IsRealRootedIn (Icc (-1) 0) (g - C b)) {p : ℝ[X]}
    (hp : IsRealRootedIn (Ioo a b) p) :
    IsRealRootedIn (Ioo (-1) 0)
        (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p) ∧
      HasSimpleRoots (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p) := by
  refine IsRealRootedIn.induction_on_X_sub_C (P := fun p =>
    IsRealRootedIn (Ioo (-1) 0)
        (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p) ∧
      HasSimpleRoots (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p))
    (fun c hc => ?_) (fun r hr q _ ih => ?_) hp
  · rw [derivProductPowMap_C]
    exact ⟨IsRealRootedIn.C hc, hasSimpleRoots_of_natDegree_le_one
      (C_ne_zero.mpr hc) (by simp)⟩
  · rw [derivProductPowMap_X_sub_C_mul (betaCoeff_zero 1)]
    have hlevel := isRealRootedIn_Ioo_sub_C_and_hasSimpleRoots hg hr ha hb
    exact ⟨hlevel.1.betaProduct_one_Ioo ih.1,
      hasSimpleRoots_betaProduct_one ⟨ih.1.ne_zero, ih.1.splits, ih.2⟩ hlevel.1 hlevel.2⟩

/-- Simple interior kernels have simple interior diamond powers, including the zeroth row. -/
theorem isRealRootedIn_Ioo_derivProductPow_and_hasSimpleRoots {g : ℝ[X]}
    (hg : IsRealRootedIn (Ioo (-1) 0) g) (hs : HasSimpleRoots g) (n : ℕ) :
    IsRealRootedIn (Ioo (-1) 0) (derivProductPow (X * (X + 1)) (betaCoeff 1) g n) ∧
      HasSimpleRoots (derivProductPow (X * (X + 1)) (betaCoeff 1) g n) := by
  induction n with
  | zero =>
    rw [derivProductPow_zero]
    exact ⟨IsRealRootedIn.one, hasSimpleRoots_of_natDegree_le_one one_ne_zero (by simp)⟩
  | succ n ih =>
    rw [derivProductPow_succ]
    exact ⟨hg.betaProduct_one_Ioo ih.1,
      hasSimpleRoots_betaProduct_one ⟨ih.1.ne_zero, ih.1.splits, ih.2⟩ hg hs⟩

/-- The exact leading coefficient of a diamond power-map image on any nonzero split input. -/
theorem leadingCoeff_diamondPowMap {g p : ℝ[X]} (hg : g.natDegree ≠ 0)
    {S : Set ℝ} (hp : IsRealRootedIn S p) :
    (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p).leadingCoeff =
      p.leadingCoeff * ((p.natDegree * g.natDegree).factorial : ℝ) /
        (g.natDegree.factorial : ℝ) ^ p.natDegree * g.leadingCoeff ^ p.natDegree := by
  rw [leadingCoeff_derivProductPowMap_eq_mul natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hg hp,
    leadingCoeff_derivProductPow_betaCoeff_one (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg))]
  ring

end RealRooted
