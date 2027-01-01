module

import RealRooted.DerivativeProduct.DiamondPairs
import RealRooted.DerivativeProduct.BetaPairs
import RealRooted.DerivativeProduct.BetaDegree
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.ProductPower
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.LiuOppositeSigns.JensenRootCount
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Finite diamond products and root counts

The generalized diamond product `betaProductList β` of a finite list preserves interval
roots, positive leading coefficients and degrees, and for `0 < β ≤ 1` the two-pair theorem
iterates over finite products (issue #2369, Theorem 3). The diamond product is the case
`β = 1`; the two-pair theorem also iterates over diamond powers. Simultaneously moving one
root to zero in each factor gives the finite root-count bound of issue #2368, Theorem 4.
-/

@[expose] public section

open Polynomial Set

namespace RealRooted

/-- The diamond product of a finite list, with empty product one. -/
noncomputable def diamondProductList : List ℝ[X] → ℝ[X]
  | [] => 1
  | f :: fs => betaProduct 1 f (diamondProductList fs)

/-- The generalized diamond product of a finite list, with empty product one. -/
noncomputable def betaProductList (β : ℝ) : List ℝ[X] → ℝ[X]
  | [] => 1
  | f :: fs => betaProduct β f (betaProductList β fs)

/-- Finite generalized diamond products of interval kernels remain interval-rooted. -/
theorem isRealRootedIn_betaProductList {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (betaProductList β fs) := by
  induction fs with
  | nil => exact IsRealRootedIn.one
  | cons f fs ih =>
    exact betaProduct_isRealRootedIn_Icc hβ (hf f (by simp))
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- Positive leading coefficients are preserved in finite generalized diamond products. -/
theorem hasPosLeadingCoeff_betaProductList {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, HasPosLeadingCoeff f) : HasPosLeadingCoeff (betaProductList β fs) := by
  induction fs with
  | nil => change 0 < (1 : ℝ[X]).leadingCoeff; norm_num
  | cons f fs ih =>
    exact (hf f (by simp)).betaProduct hβ
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- A finite generalized diamond product of nonzero inputs is nonzero. -/
theorem betaProductList_ne_zero {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, f ≠ 0) : betaProductList β fs ≠ 0 := by
  induction fs with
  | nil => exact one_ne_zero
  | cons f fs ih =>
    exact betaProduct_ne_zero hβ (hf f (by simp))
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- Degrees add in finite generalized diamond products. -/
theorem natDegree_betaProductList {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, f ≠ 0) : (betaProductList β fs).natDegree = (fs.map natDegree).sum := by
  induction fs with
  | nil => simp [betaProductList]
  | cons f fs ih =>
    have ht : ∀ g ∈ fs, g ≠ 0 := fun g hg => hf g (List.mem_cons_of_mem _ hg)
    simp only [betaProductList,
      natDegree_betaProduct hβ (hf f (by simp)) (betaProductList_ne_zero hβ ht),
      List.map_cons, List.sum_cons, ih ht]

/-- The two-pair theorem iterates over any finite number of factors for `0 < β ≤ 1`. -/
theorem strictInterl_betaProductList {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => StrictInterl f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : ∀ f ∈ fs, HasPosLeadingCoeff f) (hhpos : ∀ h ∈ hs, HasPosLeadingCoeff h) :
    StrictInterl (betaProductList β fs) (betaProductList β hs) := by
  induction hpair with
  | nil => exact StrictInterl.refl one_ne_zero Splits.one
  | @cons f h fs hs hfh hpair ih =>
    simp only [List.forall_mem_cons] at hf hh hfpos hhpos
    refine hfh.1.betaProduct_of_two_pairs hβ hβ1 (ih hf.2 hh.2 hfpos.2 hhpos.2) hfh.2 ?_ hf.1 hh.1
      (isRealRootedIn_betaProductList hβ hf.2) (isRealRootedIn_betaProductList hβ hh.2) hfpos.1
      hhpos.1 (hasPosLeadingCoeff_betaProductList hβ hfpos.2)
      (hasPosLeadingCoeff_betaProductList hβ hhpos.2)
    rw [natDegree_betaProductList hβ fun g hg => (hf.2 g hg).ne_zero,
      natDegree_betaProductList hβ fun g hg => (hh.2 g hg).ne_zero]
    exact congrArg List.sum (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2 (hpair.imp fun _ _ hp => hp.2)))

/-- At parameter one, the finite generalized product is the finite diamond product. -/
theorem betaProductList_one (fs : List ℝ[X]) : betaProductList 1 fs = diamondProductList fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [betaProductList, diamondProductList, ih]

/-- A finite diamond product of interval kernels is again an interval kernel. -/
theorem isRealRootedIn_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (diamondProductList fs) := by
  simpa only [betaProductList_one] using isRealRootedIn_betaProductList one_pos hf

/-- Positive leading coefficients are preserved by finite diamond products. -/
theorem hasPosLeadingCoeff_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, HasPosLeadingCoeff f) :
    HasPosLeadingCoeff (diamondProductList fs) := by
  simpa only [betaProductList_one] using hasPosLeadingCoeff_betaProductList one_pos hf

/-- A finite diamond product of nonzero polynomials is nonzero. -/
theorem diamondProductList_ne_zero {fs : List ℝ[X]} (hf : ∀ f ∈ fs, f ≠ 0) :
    diamondProductList fs ≠ 0 := by
  simpa only [betaProductList_one] using betaProductList_ne_zero one_pos hf

/-- Degrees add in a finite diamond product of nonzero polynomials. -/
theorem natDegree_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, f ≠ 0) :
    (diamondProductList fs).natDegree = (fs.map natDegree).sum := by
  simpa only [betaProductList_one] using natDegree_betaProductList one_pos hf

/-- Finite diamond products preserve equal-degree interlacing in every factor. -/
theorem strictInterl_diamondProductList {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => StrictInterl f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h) :
    StrictInterl (diamondProductList fs) (diamondProductList hs) := by
  simpa only [betaProductList_one] using strictInterl_betaProductList one_pos le_rfl hpair
    (fun f hf' => (hf f hf').1) (fun h hh' => (hh h hh').1) (fun f hf' => (hf f hf').2)
    (fun h hh' => (hh h hh').2)

/-- Every diamond power preserves equal-degree interval interlacing, including the zeroth
power and constant kernels. -/
theorem StrictInterl.derivProductPow_betaCoeff_one {f h : ℝ[X]}
    (hfh : StrictInterl f h) (hdeg : f.natDegree = h.natDegree)
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h) (n : ℕ) :
    StrictInterl (derivProductPow (X * (X + 1)) (betaCoeff 1) f n)
      (derivProductPow (X * (X + 1)) (betaCoeff 1) h n) := by
  have hpos {g : ℝ[X]} (hg : HasPosLeadingCoeff g) (k : ℕ) :
      0 < (derivProductPow (X * (X + 1)) (betaCoeff 1) g k).leadingCoeff := by
    have hl : 0 < g.leadingCoeff := hg
    rw [leadingCoeff_derivProductPow_betaCoeff_one hg.ne_zero]
    positivity
  induction n with
  | zero => exact StrictInterl.refl one_ne_zero Splits.one
  | succ n ih =>
    rw [derivProductPow_succ, derivProductPow_succ]
    exact hfh.betaProduct_one_of_two_pairs ih hdeg
      (by simp [natDegree_derivProductPow_betaCoeff_one, hf.ne_zero, hh.ne_zero, hdeg]) hf hh
      (isRealRootedIn_derivProductPow_betaCoeff_one hf n)
      (isRealRootedIn_derivProductPow_betaCoeff_one hh n) hfpos hhpos
      (hpos hfpos n) (hpos hhpos n)

end RealRooted
