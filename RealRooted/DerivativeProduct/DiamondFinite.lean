module

import RealRooted.DerivativeProduct.DiamondPairs
import RealRooted.DerivativeProduct.DiamondEndpoints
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

The two-pair theorem iterates over finite products and powers. Simultaneously moving one
root to zero in each factor gives the finite root-count bound of issue #2368, Theorem 4.
-/

@[expose] public section

open Polynomial Set

namespace RealRooted

/-- The diamond product of a finite list, with empty product one. -/
noncomputable def diamondProductList : List ℝ[X] → ℝ[X]
  | [] => 1
  | f :: fs => betaProduct 1 f (diamondProductList fs)

/-- A finite diamond product of interval kernels is again an interval kernel. -/
theorem isRealRootedIn_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (diamondProductList fs) := by
  induction fs with
  | nil => exact IsRealRootedIn.one
  | cons f fs ih =>
    exact betaProduct_isRealRootedIn_Icc one_pos (hf f (by simp))
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- Positive leading coefficients are preserved by finite diamond products. -/
theorem hasPosLeadingCoeff_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, HasPosLeadingCoeff f) :
    HasPosLeadingCoeff (diamondProductList fs) := by
  induction fs with
  | nil =>
    change 0 < (1 : ℝ[X]).leadingCoeff
    norm_num
  | cons f fs ih =>
    exact (hf f (by simp)).betaProduct_one
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- A finite diamond product of nonzero polynomials is nonzero. -/
theorem diamondProductList_ne_zero {fs : List ℝ[X]} (hf : ∀ f ∈ fs, f ≠ 0) :
    diamondProductList fs ≠ 0 := by
  induction fs with
  | nil => exact one_ne_zero
  | cons f fs ih =>
    exact betaProduct_one_ne_zero (hf f (by simp))
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- Degrees add in a finite diamond product of nonzero polynomials. -/
theorem natDegree_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, f ≠ 0) :
    (diamondProductList fs).natDegree = (fs.map natDegree).sum := by
  induction fs with
  | nil => simp [diamondProductList]
  | cons f fs ih =>
    have ht : ∀ g ∈ fs, g ≠ 0 := fun g hg => hf g (List.mem_cons_of_mem _ hg)
    have hne := diamondProductList_ne_zero ht
    simp only [diamondProductList, natDegree_betaProduct_one (hf f (by simp)) hne,
      List.map_cons, List.sum_cons, ih ht]

/-- Finite diamond products preserve equal-degree interlacing in every factor. -/
theorem strictInterl_diamondProductList {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => StrictInterl f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h) :
    StrictInterl (diamondProductList fs) (diamondProductList hs) := by
  induction hpair with
  | nil => exact StrictInterl.refl one_ne_zero Splits.one
  | @cons f h fs hs hfh hpair ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hdeg : (diamondProductList fs).natDegree = (diamondProductList hs).natDegree := by
      rw [natDegree_diamondProductList (fun g hg => (hft g hg).1.ne_zero),
        natDegree_diamondProductList (fun g hg => (hht g hg).1.ne_zero)]
      have heq : fs.map natDegree = hs.map natDegree := by
        rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
          List.forall₂_map_right_iff]
        exact hpair.imp (fun _ _ hp => hp.2)
      exact congrArg List.sum heq
    exact hfh.1.betaProduct_one_of_two_pairs (ih hft hht) hfh.2 hdeg
      (hf f (by simp)).1 (hh h (by simp)).1
      (isRealRootedIn_diamondProductList (fun g hg => (hft g hg).1))
      (isRealRootedIn_diamondProductList (fun g hg => (hht g hg).1))
      (hf f (by simp)).2 (hh h (by simp)).2
      (hasPosLeadingCoeff_diamondProductList (fun g hg => (hft g hg).2))
      (hasPosLeadingCoeff_diamondProductList (fun g hg => (hht g hg).2))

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
      HasPosLeadingCoeff (derivProductPow (X * (X + 1)) (betaCoeff 1) g k) := by
    induction k with
    | zero =>
      rw [derivProductPow_zero]
      change 0 < (1 : ℝ[X]).leadingCoeff
      norm_num
    | succ k ih =>
      rw [derivProductPow_succ]
      exact hg.betaProduct_one ih
  induction n with
  | zero => exact StrictInterl.refl one_ne_zero Splits.one
  | succ n ih =>
    rw [derivProductPow_succ, derivProductPow_succ]
    exact hfh.betaProduct_one_of_two_pairs ih hdeg
      (by rw [natDegree_derivProductPow_betaCoeff_one hf.ne_zero,
        natDegree_derivProductPow_betaCoeff_one hh.ne_zero, hdeg]) hf hh
      (isRealRootedIn_derivProductPow_betaCoeff_one hf n)
      (isRealRootedIn_derivProductPow_betaCoeff_one hh n) hfpos hhpos
      (hpos hfpos n) (hpos hhpos n)

end RealRooted
