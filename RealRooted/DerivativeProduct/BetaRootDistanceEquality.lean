module

public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.RootLocation.Basic
public import RealRooted.FiniteFreeRootCount
import RealRooted.DerivativeProduct.BetaRootDistance
import RealRooted.DerivativeProduct.RootSums
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Zip
import Mathlib.Tactic

/-!
# Equality in generalized diamond distance bounds

The parameter-dependent distance bound is attained when all ordered input roots move in
the same direction. Source: the unpublished manuscript in RealRooted issue #2369,
equality in equation (14). Constants and repeated roots are included.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem weighted_rootDistance_sum (β : ℝ) {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs) :
    (fs.zipWith (fun f h => (β + f.natDegree - 1) * rootDistance f h) hs).sum =
      (hs.map fun h => (β + h.natDegree - 1) * h.roots.sum).sum -
        (fs.map fun f => (β + f.natDegree - 1) * f.roots.sum).sum := by
  induction hpair with
  | nil => simp
  | @cons f h fs hs hfh hpair ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons,
      hfh.1.rootDistance_eq, hfh.2, ih]
    ring

/-- Equality in the finite diamond bound when every ordered input root moves upwards,
multiplied by the total degree to include constant-only lists. -/
theorem rootDistance_betaProductList_mul_eq {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
    (β + ((fs.map natDegree).sum : ℝ) - 1) *
        rootDistance (betaProductList β fs) (betaProductList β hs) =
      (fs.zipWith (fun f h => (β + f.natDegree - 1) * rootDistance f h) hs).sum := by
  have hdeg := hpair.imp (fun _ _ hp => hp.2)
  have heq : fs.map natDegree = hs.map natDegree := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hdeg
  rw [(rootwiseLE_betaProductList hβ (hpair.imp (fun _ _ hp => hp.1)) hf hh).rootDistance_eq,
    mul_sub, heq, roots_sum_betaProductList hβ hh, ← heq,
    roots_sum_betaProductList hβ hf, weighted_rootDistance_sum β hpair,
    degreePairSum_eq_of_forall₂ hdeg]
  ring

/-- Equality in the normalized diamond bound for common upward input root movements. -/
theorem rootDistance_betaProductList_eq {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (betaProductList β fs) (betaProductList β hs) =
      (fs.zipWith (fun f h => (β + f.natDegree - 1) / (β + (fs.map natDegree).sum - 1) *
        rootDistance f h) hs).sum := by
  have hpos : 0 < β + ((fs.map natDegree).sum : ℝ) - 1 := by
    have hn : (1 : ℝ) ≤ (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  rw [sum_zipWith_betaWeight_mul_rootDistance_div, eq_div_iff hpos.ne']
  simpa only [mul_comm] using rootDistance_betaProductList_mul_eq hβ hpair hf hh

private theorem weighted_rootDistance_sum_comm (β : ℝ) {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs) (N : ℝ) :
    (fs.zipWith (fun f h => (β + f.natDegree - 1) / N * rootDistance f h) hs).sum =
      (hs.zipWith (fun h f => (β + h.natDegree - 1) / N * rootDistance h f) fs).sum := by
  induction hdeg with
  | nil => rfl
  | @cons f h fs hs hfh hdeg ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, hfh, rootDistance_comm f h, ih]

/-- Equality in the normalized diamond bound for common downward input root movements. -/
theorem rootDistance_betaProductList_eq_of_downward {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => RootwiseLE h f ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (betaProductList β fs) (betaProductList β hs) =
      (fs.zipWith (fun f h => (β + f.natDegree - 1) / (β + (fs.map natDegree).sum - 1) *
        rootDistance f h) hs).sum := by
  have hdeg := hpair.imp (fun _ _ hp => hp.2)
  have heq : fs.map natDegree = hs.map natDegree := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hdeg
  have hrev : List.Forall₂ (fun h f => RootwiseLE h f ∧ h.natDegree = f.natDegree) hs fs :=
    hpair.flip.imp (fun _ _ hp => ⟨hp.1, hp.2.symm⟩)
  have h := rootDistance_betaProductList_eq hβ hrev hh hf (by rw [← heq]; exact hN)
  rw [← heq] at h
  calc
    rootDistance (betaProductList β fs) (betaProductList β hs) =
        rootDistance (betaProductList β hs) (betaProductList β fs) := rootDistance_comm _ _
    _ = _ := h
    _ = _ := (weighted_rootDistance_sum_comm β hdeg _).symm

end RealRooted
