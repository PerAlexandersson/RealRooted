module

import RealRooted.DerivativeProduct.BetaRootSums
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import RealRooted.DerivativeProduct.PoissonPower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Root sums of finite Poisson and diamond products

The next-to-leading coefficient of Brändén's transform gives the degree-weighted diamond
root sum. Iteration gives the finite identities in RealRooted issue #2367, including constant
factors. The pairwise degree correction is the sum of products over all factor pairs.
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- The sum of products of degrees over unordered pairs in a finite factor list. -/
def degreePairSum : List ℝ[X] → ℝ
  | [] => 0
  | f :: fs => f.natDegree * (fs.map fun g => (g.natDegree : ℝ)).sum + degreePairSum fs

/-- The pairwise degree correction depends only on the list of factor degrees. -/
theorem degreePairSum_eq_of_forall₂ {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs) :
    degreePairSum fs = degreePairSum hs := by
  induction hdeg with
  | nil => rfl
  | @cons f h fs hs hfh hdeg ih =>
    have heq : fs.map (fun f => (f.natDegree : ℝ)) =
        hs.map (fun h => (h.natDegree : ℝ)) := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hdeg.imp (fun _ _ hp => congrArg (fun n : ℕ => (n : ℝ)) hp)
    simp only [degreePairSum, hfh, ih, heq]


/-- The normalized next coefficient of a diamond product has the exact degree weights.
This algebraic identity needs only nonzero inputs, without root-location hypotheses. -/
theorem nextCoeff_div_leadingCoeff_betaProduct_one {f g : ℝ[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ((f.natDegree + g.natDegree : ℕ) : ℝ) *
        ((betaProduct 1 f g).nextCoeff / (betaProduct 1 f g).leadingCoeff) =
      f.natDegree * (f.nextCoeff / f.leadingCoeff) +
        g.natDegree * (g.nextCoeff / g.leadingCoeff) + f.natDegree * g.natDegree := by
  simpa only [add_assoc, add_sub_cancel_left, Nat.cast_add] using
    nextCoeff_div_leadingCoeff_betaProduct zero_lt_one hf hg

/-- The two-factor diamond root sum, with no division and including constant factors. -/
theorem roots_sum_betaProduct_one {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) :
    ((f.natDegree + g.natDegree : ℕ) : ℝ) * (betaProduct 1 f g).roots.sum =
      f.natDegree * f.roots.sum + g.natDegree * g.roots.sum -
        f.natDegree * g.natDegree := by
  simpa only [add_assoc, add_sub_cancel_left, Nat.cast_add] using
    roots_sum_betaProduct zero_lt_one hf hg

/-- The finite diamond root-sum identity, multiplied by the total degree so it also
covers lists consisting entirely of constants. -/
theorem roots_sum_diamondProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    ((fs.map natDegree).sum : ℝ) * (diamondProductList fs).roots.sum =
      (fs.map fun f => (f.natDegree : ℝ) * f.roots.sum).sum - degreePairSum fs := by
  induction fs with
  | nil => simp [degreePairSum]
  | cons f fs ih =>
    have ht := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hsum := roots_sum_betaProduct_one (hf f (by simp))
      (isRealRootedIn_diamondProductList ht)
    rw [natDegree_diamondProductList (fun g hg => (ht g hg).ne_zero)] at hsum
    simp only [diamondProductList, List.map_cons, List.sum_cons, degreePairSum,
      Nat.cast_add]
    simp only [Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def] at *
    linarith [ih ht]

/-- The finite diamond sigma identity with its exact positive total-degree normalization. -/
theorem roots_sum_diamondProductList_eq_div {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hN : (fs.map natDegree).sum ≠ 0) :
    (diamondProductList fs).roots.sum =
      ((fs.map fun f => (f.natDegree : ℝ) * f.roots.sum).sum - degreePairSum fs) /
        (fs.map natDegree).sum := by
  rw [eq_div_iff (by exact_mod_cast hN)]
  simpa only [mul_comm] using roots_sum_diamondProductList hf

namespace Poisson

/-- The Poisson product of a finite list, with parameter one and empty product one. -/
def poissonProductList : List ℝ[X] → ℝ[X]
  | [] => 1
  | f :: fs => starC 1 f (poissonProductList fs)

/-- Finite Poisson products preserve nonpositive real roots, including constant factors. -/
theorem isRealRootedIn_poissonProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f) :
    IsRealRootedIn (Iic 0) (poissonProductList fs) := by
  induction fs with
  | nil => exact IsRealRootedIn.one
  | cons f fs ih =>
    exact isRealRootedIn_Iic_starC zero_le_one (hf f (by simp))
      (ih (fun g hg => hf g (List.mem_cons_of_mem f hg)))

/-- A finite Poisson product of nonzero factors is nonzero. -/
theorem poissonProductList_ne_zero {fs : List ℝ[X]} (hf : ∀ f ∈ fs, f ≠ 0) :
    poissonProductList fs ≠ 0 := by
  induction fs with
  | nil => exact one_ne_zero
  | cons f fs ih =>
    exact starC_ne_zero (hf f (by simp))
      (ih (fun g hg => hf g (List.mem_cons_of_mem f hg)))

/-- Degrees add in finite Poisson products. -/
theorem natDegree_poissonProductList {fs : List ℝ[X]} (hf : ∀ f ∈ fs, f ≠ 0) :
    (poissonProductList fs).natDegree = (fs.map natDegree).sum := by
  induction fs with
  | nil => simp [poissonProductList]
  | cons f fs ih =>
    have ht := fun g hg => hf g (List.mem_cons_of_mem f hg)
    simp only [poissonProductList, natDegree_starC (hf f (by simp))
      (poissonProductList_ne_zero ht), ih ht, List.map_cons, List.sum_cons]

/-- The finite Poisson root-sum identity: input root sums minus the pairwise degree sum. -/
theorem roots_sum_poissonProductList {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f) :
    (poissonProductList fs).roots.sum = (fs.map fun f => f.roots.sum).sum -
      degreePairSum fs := by
  induction fs with
  | nil => simp [poissonProductList, degreePairSum]
  | cons f fs ih =>
    have ht := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have htail := isRealRootedIn_poissonProductList ht
    rw [poissonProductList, roots_sum_starC (hf f (by simp)).ne_zero htail.ne_zero
      (hf f (by simp)).splits htail.splits
      (isRealRootedIn_Iic_starC zero_le_one (hf f (by simp)) htail).splits,
      natDegree_poissonProductList (fun g hg => (ht g hg).ne_zero), ih ht]
    simp only [List.map_cons, List.sum_cons, degreePairSum, one_mul]
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def] at *
    ring

end Poisson

end RealRooted
