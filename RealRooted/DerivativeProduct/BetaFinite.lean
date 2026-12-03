module

public import RealRooted.Basic.Coefficients
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.RootSums
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.ProperPosition
public import RealRooted.FiniteFreeRootCount
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaPairs
import RealRooted.DerivativeProduct.IntervalClosure
import Mathlib.Tactic

/-!
# Finite generalized diamond products

The product of a finite list has the expected degree and root sum. Componentwise root
monotonicity holds for every positive parameter; simultaneous interlacing requires `β ≤ 1`.
Source: the unpublished manuscript in RealRooted issue #2369, Theorem 3 and equation (13).
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- The generalized diamond product of a finite list, with empty product one. -/
def betaProductList (β : ℝ) : List ℝ[X] → ℝ[X]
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

/-- The exact finite root-sum formula, including empty lists and constant factors. -/
theorem roots_sum_betaProductList {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (β + ((fs.map natDegree).sum : ℝ) - 1) * (betaProductList β fs).roots.sum =
      (fs.map fun f => (β + f.natDegree - 1) * f.roots.sum).sum - degreePairSum fs := by
  induction fs with
  | nil => simp [betaProductList, degreePairSum]
  | cons f fs ih =>
    have ht := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have he := roots_sum_betaProduct hβ (hf f (by simp)) (isRealRootedIn_betaProductList hβ ht)
    rw [natDegree_betaProductList hβ (fun g hg => (ht g hg).ne_zero)] at he
    have hcast : ((fs.map natDegree).sum : ℝ) = (fs.map fun f => (f.natDegree : ℝ)).sum := by
      simp [Function.comp_def]
    simp only [betaProductList, List.map_cons, List.sum_cons, degreePairSum, Nat.cast_add]
    rw [← hcast]
    linarith [ih ht]

/-- The exact finite root sum with positive total-degree normalization. -/
theorem roots_sum_betaProductList_eq_div {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hN : (fs.map natDegree).sum ≠ 0) :
    (betaProductList β fs).roots.sum =
      ((fs.map fun f => (β + f.natDegree - 1) * f.roots.sum).sum - degreePairSum fs) /
        (β + ((fs.map natDegree).sum : ℝ) - 1) := by
  have hpos : 0 < β + ((fs.map natDegree).sum : ℝ) - 1 := by
    have hn : (1 : ℝ) ≤ (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  rw [eq_div_iff hpos.ne']
  simpa only [mul_comm] using roots_sum_betaProductList hβ hf

/-- Finite generalized diamond products preserve componentwise root order in all factors. -/
theorem rootwiseLE_betaProductList {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ RootwiseLE fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
    RootwiseLE (betaProductList β fs) (betaProductList β hs) := by
  induction hpair with
  | nil => exact RootwiseLE.refl _
  | @cons f h fs hs hfh hpair ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hF := isRealRootedIn_betaProductList hβ hft
    have hH := isRealRootedIn_betaProductList hβ hht
    have hfirst := hfh.betaProduct hβ hF (hf f (by simp)).ne_zero
      (hh h (by simp)).ne_zero (hf f (by simp)).splits (hh h (by simp)).splits
    rw [betaProduct_comm β _ f, betaProduct_comm β _ h] at hfirst
    exact hfirst.trans ((ih hft hht).betaProduct hβ (hh h (by simp))
      hF.ne_zero hH.ne_zero hF.splits hH.splits)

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
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hftp := fun g hg => hfpos g (List.mem_cons_of_mem f hg)
    have hhtp := fun g hg => hhpos g (List.mem_cons_of_mem h hg)
    have hd : (betaProductList β fs).natDegree = (betaProductList β hs).natDegree := by
      rw [natDegree_betaProductList hβ (fun g hg => (hft g hg).ne_zero),
        natDegree_betaProductList hβ (fun g hg => (hht g hg).ne_zero)]
      apply congrArg List.sum
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hpair.imp (fun _ _ hp => hp.2)
    exact hfh.1.betaProduct_of_two_pairs hβ hβ1 (ih hft hht hftp hhtp) hfh.2 hd
      (hf f (by simp)) (hh h (by simp)) (isRealRootedIn_betaProductList hβ hft)
      (isRealRootedIn_betaProductList hβ hht) (hfpos f (by simp)) (hhpos h (by simp))
      (hasPosLeadingCoeff_betaProductList hβ hftp) (hasPosLeadingCoeff_betaProductList hβ hhtp)

end RealRooted
