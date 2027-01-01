module

public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.DerivativeProduct.RootSums
public import RealRooted.RootLocation.Basic
public import RealRooted.FiniteFreeRootCount
import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootSums
import Mathlib.Tactic

/-!
# Finite generalized diamond products

The product `betaProductList` of a finite list (defined in `DiamondFinite`) has the expected
root sum, and componentwise root monotonicity holds for every positive parameter.
Source: the unpublished manuscript in RealRooted issue #2369, Theorem 3 and equation (13).
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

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

end RealRooted
