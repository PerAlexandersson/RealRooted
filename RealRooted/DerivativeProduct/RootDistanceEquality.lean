module

public import RealRooted.RootDistance
public import RealRooted.FiniteFreeRootCount
import RealRooted.DerivativeProduct.RootDistance
public import RealRooted.DerivativeProduct.RootSums
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.RootOrder
import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.PoissonPower
import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Zip
import Mathlib.Tactic

/-!
# Equality in finite product root-distance bounds

The bounds in RealRooted issue #2367 are equalities when all input root movements have the
same direction. Both directions, repeated roots, constant factors and total degree zero are
included in the multiplied identities.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- Finite diamond products preserve coordinatewise root order in all factors at once. -/
theorem rootwiseLE_diamondProductList {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ RootwiseLE fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
    RootwiseLE (diamondProductList fs) (diamondProductList hs) := by
  induction hpair with
  | nil => exact RootwiseLE.refl _
  | @cons f h fs hs hfh hpair ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hF := isRealRootedIn_diamondProductList hft
    have hH := isRealRootedIn_diamondProductList hht
    have hfirst := hfh.betaProduct_one hF (hf f (by simp)).ne_zero
      (hh h (by simp)).ne_zero (hf f (by simp)).splits (hh h (by simp)).splits
    rw [betaProduct_comm 1 _ f, betaProduct_comm 1 _ h] at hfirst
    exact hfirst.trans ((ih hft hht).betaProduct_one (hh h (by simp))
      hF.ne_zero hH.ne_zero hF.splits hH.splits)

private theorem weighted_rootDistance_sum {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs) :
    (fs.zipWith (fun f h => (f.natDegree : ℝ) * rootDistance f h) hs).sum =
      (hs.map fun h => (h.natDegree : ℝ) * h.roots.sum).sum -
        (fs.map fun f => (f.natDegree : ℝ) * f.roots.sum).sum := by
  induction hpair with
  | nil => simp
  | @cons f h fs hs hfh hpair ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons,
      hfh.1.rootDistance_eq, hfh.2, ih]
    ring

/-- Equality in the finite diamond bound when every ordered input root moves upwards,
multiplied by the total degree to include constant-only lists. -/
theorem rootDistance_diamondProductList_mul_eq {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
    ((fs.map natDegree).sum : ℝ) *
        rootDistance (diamondProductList fs) (diamondProductList hs) =
      (fs.zipWith (fun f h => (f.natDegree : ℝ) * rootDistance f h) hs).sum := by
  have hdeg := hpair.imp (fun _ _ hp => hp.2)
  have heq : fs.map natDegree = hs.map natDegree := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hdeg
  rw [(rootwiseLE_diamondProductList (hpair.imp (fun _ _ hp => hp.1)) hf hh).rootDistance_eq,
    mul_sub, heq, roots_sum_diamondProductList hh, ← heq,
    roots_sum_diamondProductList hf, weighted_rootDistance_sum hpair,
    degreePairSum_eq_of_forall₂ hdeg]
  ring

/-- Equality in the normalized diamond bound for common upward input root movements. -/
theorem rootDistance_diamondProductList_eq {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (diamondProductList fs) (diamondProductList hs) =
      (fs.zipWith (fun f h => (f.natDegree : ℝ) / (fs.map natDegree).sum *
        rootDistance f h) hs).sum := by
  rw [sum_zipWith_degree_mul_rootDistance_div, eq_div_iff (by exact_mod_cast hN)]
  simpa only [mul_comm] using rootDistance_diamondProductList_mul_eq hpair hf hh

private theorem weighted_rootDistance_sum_comm {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs) (N : ℝ) :
    (fs.zipWith (fun f h => (f.natDegree : ℝ) / N * rootDistance f h) hs).sum =
      (hs.zipWith (fun h f => (h.natDegree : ℝ) / N * rootDistance h f) fs).sum := by
  induction hdeg with
  | nil => rfl
  | @cons f h fs hs hfh hdeg ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, hfh, rootDistance_comm f h, ih]

/-- Equality in the normalized diamond bound for common downward input root movements. -/
theorem rootDistance_diamondProductList_eq_of_downward {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE h f ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (diamondProductList fs) (diamondProductList hs) =
      (fs.zipWith (fun f h => (f.natDegree : ℝ) / (fs.map natDegree).sum *
        rootDistance f h) hs).sum := by
  have hdeg := hpair.imp (fun _ _ hp => hp.2)
  have heq : fs.map natDegree = hs.map natDegree := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hdeg
  have hrev : List.Forall₂ (fun h f => RootwiseLE h f ∧ h.natDegree = f.natDegree) hs fs :=
    hpair.flip.imp (fun _ _ hp => ⟨hp.1, hp.2.symm⟩)
  have h := rootDistance_diamondProductList_eq hrev hh hf (by rw [← heq]; exact hN)
  rw [← heq] at h
  calc
    rootDistance (diamondProductList fs) (diamondProductList hs) =
        rootDistance (diamondProductList hs) (diamondProductList fs) := rootDistance_comm _ _
    _ = _ := h
    _ = _ := (weighted_rootDistance_sum_comm hdeg _).symm

namespace Poisson

/-- Finite Poisson products preserve coordinatewise root order in all factors. -/
theorem rootwiseLE_poissonProductList {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ RootwiseLE fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Iic 0) h) :
    RootwiseLE (poissonProductList fs) (poissonProductList hs) := by
  induction hpair with
  | nil => exact RootwiseLE.refl _
  | @cons f h fs hs hfh hpair ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hF := isRealRootedIn_poissonProductList hft
    have hH := isRealRootedIn_poissonProductList hht
    have hadm {p : ℝ[X]} (hp : IsRealRootedIn (Iic 0) p) : IsAdmissible 1 p :=
      ⟨hp.ne_zero, hp.splits, fun r hr => by
        simpa only [one_mul, mem_Iic] using hp.mem_of_mem_roots hr⟩
    have hfirst := hfh.starC (hadm hF) (hf f (by simp)).ne_zero
      (hh h (by simp)).ne_zero (hf f (by simp)).splits (hh h (by simp)).splits
    rw [starC_comm 1 _ f, starC_comm 1 _ h] at hfirst
    exact hfirst.trans ((ih hft hht).starC (hadm (hh h (by simp)))
      hF.ne_zero hH.ne_zero hF.splits hH.splits)

private theorem rootDistance_sum {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ RootwiseLE fs hs) :
    (fs.zipWith rootDistance hs).sum =
      (hs.map fun h => h.roots.sum).sum - (fs.map fun f => f.roots.sum).sum := by
  induction hpair with
  | nil => simp
  | @cons f h fs hs hfh hpair ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, hfh.rootDistance_eq, ih]
    ring

/-- Equality in the finite Poisson distance bound for common upward root movements. -/
theorem rootDistance_poissonProductList_eq {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Iic 0) h) :
    rootDistance (poissonProductList fs) (poissonProductList hs) =
      (fs.zipWith rootDistance hs).sum := by
  have hroot := hpair.imp (fun _ _ hp => hp.1)
  rw [(rootwiseLE_poissonProductList hroot hf hh).rootDistance_eq,
    roots_sum_poissonProductList hf, roots_sum_poissonProductList hh,
    rootDistance_sum hroot, degreePairSum_eq_of_forall₂ (hpair.imp (fun _ _ hp => hp.2))]
  ring

/-- Equality in the finite Poisson distance bound for common downward root movements. -/
theorem rootDistance_poissonProductList_eq_of_downward {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE h f ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Iic 0) h) :
    rootDistance (poissonProductList fs) (poissonProductList hs) =
      (fs.zipWith rootDistance hs).sum := by
  have hrev : List.Forall₂ (fun h f => RootwiseLE h f ∧ h.natDegree = f.natDegree) hs fs :=
    hpair.flip.imp (fun _ _ hp => ⟨hp.1, hp.2.symm⟩)
  calc
    rootDistance (poissonProductList fs) (poissonProductList hs) =
        rootDistance (poissonProductList hs) (poissonProductList fs) := rootDistance_comm _ _
    _ = (hs.zipWith rootDistance fs).sum := rootDistance_poissonProductList_eq hrev hh hf
    _ = (fs.zipWith rootDistance hs).sum := by
      congr 1
      rw [List.zipWith_comm]
      apply List.zipWith_congr
      exact hpair.imp (fun f h _ => rootDistance_comm h f)

end Poisson

end RealRooted
