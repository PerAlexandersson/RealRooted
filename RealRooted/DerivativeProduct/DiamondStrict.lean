module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.Kernel
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.CommonInterleaver.PairBridge.Compatibility.NonnegativeShift
import RealRooted.WagnerRightSum
import RealRooted.WagnerRightSum.Sign
import RealRooted.CriticalValueContinuation
import RealRooted.RootLocation.DerivativeSigns
import Mathlib.Tactic

/-!
# Simple roots for diamond multiplication

Small perturbations of an interior simple kernel remain interval-rooted. Repeated roots of
a real-rooted pencil in an open parameter interval must be shared roots of its coefficients.
Applying this to constant and linear perturbations of the kernel excludes repeated image
roots in the interior. Endpoint derivatives handle the two boundary points.

Source: P. Brändén, *On linear transformations preserving the Pólya frequency property*,
Corollary 3.5 and Theorem 3.13; RealRooted issue #2363.
-/

public section

open Polynomial Set Filter Topology

namespace RealRooted

/-- A repeated root in the interior of a real-rooted polynomial segment is a root of its
direction. All segment members have positive leading coefficient. -/
theorem isRoot_of_splits_segment_of_one_lt_rootMultiplicity {f h : ℝ[X]} {ε r : ℝ}
    (hε : 0 < ε)
    (hseg : ∀ s ∈ Icc (-ε) ε, HasPosLeadingCoeff (f + C s * h) ∧
      (f + C s * h).Splits)
    (hm : 1 < f.rootMultiplicity r) : h.IsRoot r := by
  let A := f + C (-ε) * h
  let B := f + C ε * h
  have hA := hseg (-ε) ⟨le_rfl, by linarith⟩
  have hB := hseg ε ⟨by linarith, le_rfl⟩
  have hcompat : Compatible A B := by
    intro a b ha hb
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      left
      simp [ha0, hb0]
    have habpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    let s := ε * (b - a) / (a + b)
    have hs : s ∈ Icc (-ε) ε := by
      constructor
      · apply (le_div_iff₀ habpos).mpr
        nlinarith
      · apply (div_le_iff₀ habpos).mpr
        nlinarith
    have heq : C a * A + C b * B = C (a + b) * (f + C s * h) := by
      have hmul : (a + b) * s = ε * (b - a) := by
        dsimp [s]
        field_simp
      dsimp [A, B]
      calc
        C a * (f + C (-ε) * h) + C b * (f + C ε * h) =
            C (a + b) * f + C (ε * (b - a)) * h := by
          simp only [map_add, map_sub, map_mul, map_neg]
          ring
        _ = C (a + b) * (f + C s * h) := by
          rw [mul_add, ← mul_assoc, ← C_mul, hmul]
    right
    rw [heq]
    exact ⟨mul_ne_zero (C_ne_zero.mpr hab) (hseg s hs).1.ne_zero,
      (hseg s hs).2.C_mul _⟩
  obtain ⟨q, hAq, hBq⟩ :=
    chudnovskySeymour_compatiblePairHasCommonInterleaver hA.1 hB.1 hcompat
  have hsum : A + B = C 2 * f := by
    dsimp [A, B]
    have htwo : (C (2 : ℝ) : ℝ[X]) = 2 := C_ofNat 2
    rw [htwo, map_neg]
    ring
  have hsumq := hAq.add_of_right_of_posLeadingCoeff hBq hA.1 hB.1
  have hqm : 0 < q.rootMultiplicity r := by
    have hb := (hsumq.rootMultiplicity_bounds r).1
    rw [hsum, rootMultiplicity_C_mul (by norm_num : (2 : ℝ) ≠ 0)] at hb
    lia
  have hqr := (rootMultiplicity_pos hAq.2.1.1).mp hqm
  have hf0 : f ≠ 0 := by
    simpa using (hseg 0 (by constructor <;> linarith)).1.ne_zero
  have hfr : f.IsRoot r := (rootMultiplicity_pos hf0).mp (by lia)
  have hsumroot : (A + B).IsRoot r := by
    rw [hsum, IsRoot.def, eval_mul, eval_C, hfr.eq_zero, mul_zero]
  have hAr := (isRoot_of_isRoot_right_of_isRoot_add hAq hBq hA.1 hB.1 hqr hsumroot).1
  have hval : -ε * h.eval r = 0 := by
    simpa only [A, IsRoot.def, eval_add, eval_mul, eval_C, hfr.eq_zero, zero_add] using hAr
  exact (mul_eq_zero.mp hval).resolve_left (neg_ne_zero.mpr hε.ne')

/-- A simple positive-leading interval polynomial admits small coefficient perturbations
of no higher degree while retaining its open root interval and leading sign. -/
theorem IsRealRootedIn.eventually_add_C_mul {g h : ℝ[X]} {a b : ℝ}
    (hg : IsRealRootedIn (Ioo a b) g) (hs : HasSimpleRoots g)
    (hp : HasPosLeadingCoeff g) (hd : g.natDegree ≠ 0) (hh : h.natDegree ≤ g.natDegree) :
    ∀ᶠ u : ℝ in 𝓝 0, IsRealRootedIn (Ioo a b) (g + C u * h) ∧
      HasPosLeadingCoeff (g + C u * h) := by
  classical
  let p : ℝ → ℝ[X] := fun u => g + C u * h
  have hcoeff (i : ℕ) : Continuous fun u => (p u).coeff i := by
    simp only [p, coeff_add, coeff_C_mul]
    fun_prop
  have hdeg : ∀ᶠ u in 𝓝 0, (p u).natDegree = g.natDegree := by
    apply Polynomial.eventually_natDegree_eq_of_le_of_continuous_coeff p
      (by simp [p]) (by simpa [p] using hg.ne_zero) _ hcoeff
    intro u
    exact (natDegree_add_le _ _).trans
      (max_le le_rfl ((natDegree_C_mul_le _ _).trans hh))
  obtain ⟨ξ, hξbase, hbranches⟩ := exists_eventually_polynomial_root_branches p hd hdeg
    (by simpa [p] using hg.splits) (by simpa [p] using hs) (by
      intro x _
      simp only [p, eval_add, eval_mul, eval_C]
      exact (((Polynomial.contDiff_aeval g 1).comp contDiff_snd).add
        (contDiff_fst.mul ((Polynomial.contDiff_aeval h 1).comp contDiff_snd))).contDiffAt)
  have hnear : ∀ᶠ u in 𝓝 0, ∀ i, ξ i u ∈ Ioo a b := by
    rw [Filter.eventually_all]
    intro i
    have hi : ξ i 0 ∈ Ioo a b := by
      rw [hξbase]
      apply hg.mem_of_mem_roots
      have := Multiset.mem_toFinset.mp i.2
      simpa [p] using this
    exact ((hbranches.self_of_nhds).2.2.1 i).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hi)
  have hpos : ∀ᶠ u in 𝓝 0, 0 < (p u).coeff g.natDegree :=
    (hcoeff g.natDegree).continuousAt.eventually (Ioi_mem_nhds (by
      simpa [p, coeff_natDegree, HasPosLeadingCoeff] using hp))
  filter_upwards [hbranches, hnear, hpos, hdeg] with u hu hnu hpu hdu
  refine ⟨⟨hu.2.1.ne_zero, hu.1, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := (hu.2.2.2 r).mp ((mem_roots hu.2.1.ne_zero).mp hr)
    exact hnu i
  · change 0 < (p u).leadingCoeff
    rwa [leadingCoeff, hdu]

/-- The derivative of a derivative product at a zero of the weight receives contributions
only from the zeroth and first summands. -/
theorem eval_derivative_derivProduct_of_eval_eq_zero {w : ℝ[X]} {c : ℕ → ℝ} {e : ℝ}
    (he : w.eval e = 0) (f g : ℝ[X]) :
    (derivProduct w c f g).derivative.eval e =
      c 0 * (f.derivative.eval e * g.eval e + f.eval e * g.derivative.eval e) +
        c 1 * w.derivative.eval e * f.derivative.eval e * g.derivative.eval e := by
  rw [derivProduct_eq_sum_range (N := f.natDegree + 3) (by lia), derivative_sum,
    eval_finsetSum]
  have hz (k : ℕ) :
      ((C (c (k + 2)) * w ^ (k + 2) * (derivative^[k + 2]) f *
        (derivative^[k + 2]) g).derivative).eval e = 0 := by
    simp [derivative_mul, derivative_pow, he, pow_succ]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum : ∑ k ∈ Finset.range (f.natDegree + 1),
      ((C (c (k + 1 + 1)) * w ^ (k + 1 + 1) * (derivative^[k + 1 + 1]) f *
        (derivative^[k + 1 + 1]) g).derivative).eval e = 0 :=
    Finset.sum_eq_zero fun k _ => hz k
  rw [hsum]
  simp only [Function.iterate_zero, Function.iterate_one, id, pow_zero, pow_one,
    mul_one, derivative_mul, derivative_C, zero_mul, mul_zero,
    zero_add, add_zero, eval_add, eval_mul, eval_C, he]
  ring

private theorem eval_add_derivative_zero_ne_zero {g : ℝ[X]}
    (hg : IsRealRootedIn (Ioo (-1) 0) g) : g.eval 0 + g.derivative.eval 0 ≠ 0 := by
  have hG : IsRealRootedIn (Iic 0) g := hg.mono fun _ hr => hr.2.le
  have h0 := hG.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
  have h1 := hG.leadingCoeff_mul_eval_iterate_derivative_nonneg 1
  simp only [Function.iterate_zero, Function.iterate_one, id] at h0 h1
  have hg0 : g.eval 0 ≠ 0 := fun h => (hg.mem_of_isRoot h).2.false
  have hlc := leadingCoeff_ne_zero.mpr hg.ne_zero
  have hpos : 0 < g.leadingCoeff * g.eval 0 :=
    lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero hlc hg0))
  intro h
  nlinarith [congrArg (g.leadingCoeff * ·) h]

private theorem eval_sub_derivative_neg_one_ne_zero {g : ℝ[X]}
    (hg : IsRealRootedIn (Ioo (-1) 0) g) : g.eval (-1) - g.derivative.eval (-1) ≠ 0 := by
  have hG : IsRealRootedIn (Ici (-1)) g := hg.mono fun _ hr => hr.1.le
  have h0 := hG.negOnePow_mul_eval_iterate_derivative_nonneg 0
  have h1 := hG.negOnePow_mul_eval_iterate_derivative_nonneg 1
  simp only [Function.iterate_zero, Function.iterate_one, id, add_zero, pow_add, pow_one,
    mul_neg_one] at h0 h1
  have hg0 : g.eval (-1) ≠ 0 := fun h => (hg.mem_of_isRoot h).1.false
  have hlc := leadingCoeff_ne_zero.mpr hg.ne_zero
  have hpos : 0 < (-1 : ℝ) ^ g.natDegree * g.leadingCoeff * g.eval (-1) :=
    lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hlc) hg0))
  intro h
  nlinarith [congrArg (((-1 : ℝ) ^ g.natDegree * g.leadingCoeff) * ·) h]

private theorem eval_derivative_betaProduct_one_ne_zero_at_endpoint {f g : ℝ[X]} {r : ℝ}
    (hf : HasSimpleRoots f) (hg : IsRealRootedIn (Ioo (-1) 0) g) (hfr : f.IsRoot r)
    (he : r = 0 ∨ r = -1) : (betaProduct 1 g f).derivative.eval r ≠ 0 := by
  have hw : (X * (X + 1) : ℝ[X]).eval r = 0 := by
    rcases he with rfl | rfl <;> norm_num
  have hform := eval_derivative_derivProduct_of_eval_eq_zero (c := betaCoeff 1) hw g f
  change (betaProduct 1 g f).derivative.eval r = _ at hform
  rw [betaCoeff_zero, betaCoeff_one_param, hfr.eq_zero] at hform
  have hdf := hf.eval_derivative_ne_zero hfr
  intro hder
  rw [hder] at hform
  rcases he with rfl | rfl
  · have hne := eval_add_derivative_zero_ne_zero hg
    norm_num [derivative_mul] at hform
    exact (mul_ne_zero hdf hne) (by nlinarith [hform])
  · have hne := eval_sub_derivative_neg_one_ne_zero hg
    norm_num [derivative_mul] at hform
    exact (mul_ne_zero hdf hne) (by nlinarith [hform])

private theorem hasSimpleRoots_betaProduct_one_of_posLeadingCoeff {f g : ℝ[X]}
    (hf : IsSimpleRealRooted f) (hfpos : HasPosLeadingCoeff f)
    (hg : IsRealRootedIn (Ioo (-1) 0) g) (hgs : HasSimpleRoots g)
    (hgpos : HasPosLeadingCoeff g) : HasSimpleRoots (betaProduct 1 g f) := by
  by_cases hd : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd, betaProduct_C_left]
    exact hf.2.2.C_mul (fun h => hg.ne_zero (by
      rw [eq_C_of_natDegree_eq_zero hd, h, C_0]))
  have hevent := (hg.eventually_add_C_mul hgs hgpos hd (h := 1) (by simp)).and
    (hg.eventually_add_C_mul hgs hgpos hd
      (h := X) (by rw [natDegree_X]; exact Nat.pos_of_ne_zero hd))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hsmall (u : ℝ) (hu : u ∈ Icc (-ε) ε) :
      (IsRealRootedIn (Ioo (-1) 0) (g + C u * 1) ∧
        HasPosLeadingCoeff (g + C u * 1)) ∧
      (IsRealRootedIn (Ioo (-1) 0) (g + C u * X) ∧
        HasPosLeadingCoeff (g + C u * X)) := by
    apply hball
    change dist u 0 < δ
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hu).trans_lt (half_lt_self hδ)
  have hpos {G : ℝ[X]} (hG : IsRealRootedIn (Ioo (-1) 0) G)
      (hGp : HasPosLeadingCoeff G) : HasPosLeadingCoeff (betaProduct 1 G f) :=
    leadingCoeff_derivProduct_pos natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hG.ne_zero hf.1 hGp hfpos
  have hspl {G : ℝ[X]} (hG : IsRealRootedIn (Ioo (-1) 0) G) :
      (betaProduct 1 G f).Splits :=
    (betaProduct_isRealRootedIn_univ one_pos (hG.mono Ioo_subset_Icc_self)
      ⟨hf.1, hf.2.1, fun _ _ => trivial⟩).splits
  have hout : betaProduct 1 g f ≠ 0 := (hpos hg hgpos).ne_zero
  intro r hr
  by_contra hm
  have hmult : 1 < (betaProduct 1 g f).rootMultiplicity r := by
    have hp := (rootMultiplicity_pos hout).mpr hr
    lia
  have hfr : f.IsRoot r := by
    apply isRoot_of_splits_segment_of_one_lt_rootMultiplicity hε _ hmult
    intro u hu
    have heq : betaProduct 1 g f + C u * f = betaProduct 1 (g + C u * 1) f := by
      rw [betaProduct_add_left, betaProduct_C_mul_left, betaProduct_one_left]
    rw [heq]
    exact ⟨hpos (hsmall u hu).1.1 (hsmall u hu).1.2, hspl (hsmall u hu).1.1⟩
  have hXr : (betaProduct 1 X f).IsRoot r := by
    apply isRoot_of_splits_segment_of_one_lt_rootMultiplicity hε _ hmult
    intro u hu
    rw [← betaProduct_C_mul_left, ← betaProduct_add_left]
    exact ⟨hpos (hsmall u hu).2.1 (hsmall u hu).2.2, hspl (hsmall u hu).2.1⟩
  have hdf := hf.2.2.eval_derivative_ne_zero hfr
  have hw : r * (r + 1) = 0 := by
    have hx := hXr.eq_zero
    rw [betaProduct_X_left] at hx
    norm_num only [inv_one, C_1, one_mul, eval_add, eval_mul, eval_X, eval_one,
      hfr.eq_zero, mul_zero, zero_add] at hx
    exact (mul_eq_zero.mp hx).resolve_right hdf
  have hder : (betaProduct 1 g f).derivative.eval r = 0 :=
    ((one_lt_rootMultiplicity_iff_isRoot hout).mp hmult).2
  apply eval_derivative_betaProduct_one_ne_zero_at_endpoint hf.2.2 hg hfr _ hder
  rcases mul_eq_zero.mp hw with hr0 | hr1
  · exact Or.inl hr0
  · exact Or.inr (by linarith)

/-- A simple kernel with all roots strictly inside `(-1, 0)` preserves simple real roots
on every nonzero simple real-rooted input. Nonzero constant kernels are included. -/
theorem hasSimpleRoots_betaProduct_one {f g : ℝ[X]} (hf : IsSimpleRealRooted f)
    (hg : IsRealRootedIn (Ioo (-1) 0) g) (hgs : HasSimpleRoots g) :
    HasSimpleRoots (betaProduct 1 g f) := by
  let a := f.leadingCoeff⁻¹
  let b := g.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf.1)
  have hb : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
  have hfn : IsSimpleRealRooted (C a * f) :=
    ⟨mul_ne_zero (C_ne_zero.mpr ha) hf.1, hf.2.1.C_mul _, hf.2.2.C_mul ha⟩
  have hgn := hg.C_mul hb
  have hfpos : HasPosLeadingCoeff (C a * f) := by
    change 0 < (C a * f).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hf.1)]
    exact one_pos
  have hgpos : HasPosLeadingCoeff (C b * g) := by
    change 0 < (C b * g).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hg.ne_zero)]
    exact one_pos
  have hs := hasSimpleRoots_betaProduct_one_of_posLeadingCoeff hfn hfpos hgn
    (hgs.C_mul hb) hgpos
  rw [betaProduct_C_mul_left, betaProduct_C_mul_right] at hs
  intro r hr
  have hroot : (C b * (C a * betaProduct 1 g f)).IsRoot r := by
    simp only [IsRoot.def, eval_mul, eval_C, hr.eq_zero, mul_zero]
  have hm := hs r hroot
  rwa [rootMultiplicity_C_mul hb, rootMultiplicity_C_mul ha] at hm

/-- Multiplication by a simple interior diamond kernel preserves nonzero simple
real-rootedness, with arbitrary leading signs and nonzero constants. -/
theorem IsSimpleRealRooted.betaProduct_one {f g : ℝ[X]} (hf : IsSimpleRealRooted f)
    (hg : IsRealRootedIn (Ioo (-1) 0) g) (hgs : HasSimpleRoots g) :
    IsSimpleRealRooted (betaProduct 1 g f) := by
  have hout := betaProduct_isRealRootedIn_univ one_pos (hg.mono Ioo_subset_Icc_self)
    ⟨hf.1, hf.2.1, fun _ _ => trivial⟩
  exact ⟨hout.ne_zero, hout.splits, hasSimpleRoots_betaProduct_one hf hg hgs⟩

/-- A diamond operator preserves simple real-rootedness on every nonzero simple input if
and only if its kernel is simple and all its roots lie strictly in `(-1, 0)`. This includes
nonzero constants; the zero kernel fails the nonzero-output convention. -/
theorem forall_isSimpleRealRooted_betaProduct_one_iff (g : ℝ[X]) :
    (∀ f : ℝ[X], IsSimpleRealRooted f → IsSimpleRealRooted (betaProduct 1 g f)) ↔
      IsRealRootedIn (Ioo (-1) 0) g ∧ HasSimpleRoots g := by
  constructor
  · intro h
    have h1 : IsSimpleRealRooted (1 : ℝ[X]) :=
      ⟨one_ne_zero, Splits.one, hasSimpleRoots_of_natDegree_le_one one_ne_zero (by simp)⟩
    have hgsimple : IsSimpleRealRooted g := by
      simpa only [betaProduct_one_right] using h 1 h1
    have htest : MapsRealRootedIn
        (derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g) 1 univ univ := by
      intro f hd hf
      have hs := h f ⟨hf.ne_zero, hf.splits, hasSimpleRoots_of_natDegree_le_one hf.ne_zero hd⟩
      exact Or.inr ⟨hs.1, hs.2.1, fun _ _ => trivial⟩
    have hclosed : IsRealRootedIn (Icc (-1) 0) g :=
      ((betaProduct_kernel_tfae one_pos hgsimple.1).out 2 3).mp htest
    have hboundary (r : ℝ) (hr : r = 0 ∨ r = -1) : ¬ g.IsRoot r := by
      intro hgr
      let s : ℝ := if r = 0 then 1 else -2
      have hlinear : IsSimpleRealRooted (X - C s) :=
        ⟨X_sub_C_ne_zero s, Splits.X_sub_C s,
          hasSimpleRoots_of_natDegree_le_one (X_sub_C_ne_zero s) (by simp)⟩
      have houtput := h (X - C s) hlinear
      have he : (X * (X + 1) : ℝ[X]).eval r = 0 := by
        rcases hr with rfl | rfl <;> norm_num
      have hroot : (betaProduct 1 g (X - C s)).IsRoot r := by
        change (betaProduct 1 g (X - C s)).eval r = 0
        rw [betaProduct, eval_derivProduct_of_eval_eq_zero he, hgr.eq_zero, mul_zero,
          zero_mul]
      have hdne := houtput.2.2.eval_derivative_ne_zero hroot
      apply hdne
      have heq := eval_derivative_derivProduct_of_eval_eq_zero
        (c := betaCoeff 1) he g (X - C s)
      change (betaProduct 1 g (X - C s)).derivative.eval r = _ at heq
      rw [heq]
      rcases hr with rfl | rfl <;> norm_num [s, derivative_mul, hgr.eq_zero]
    refine ⟨⟨hclosed.ne_zero, hclosed.splits, fun r hr => ?_⟩, hgsimple.2.2⟩
    have hrc := hclosed.mem_of_mem_roots hr
    have hrr := (mem_roots hclosed.ne_zero).mp hr
    exact ⟨lt_of_le_of_ne hrc.1 (Ne.symm (fun he => hboundary r (Or.inr he) hrr)),
      lt_of_le_of_ne hrc.2 (fun he => hboundary r (Or.inl he) hrr)⟩
  · rintro ⟨hg, hs⟩ f hf
    exact hf.betaProduct_one hg hs

end RealRooted
