module

public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.IntervalClosure
import Mathlib.Tactic

/-!
# Distance bounds for generalized diamond products

The ordered root distance contracts with weights `(β + d - 1)/(β + N - 1)` for every
positive parameter. These estimates do not require the simultaneous two-pair hypothesis.
Source: the unpublished manuscript in RealRooted issue #2369, equation (14).
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem rootDistance_eq_zero_of_degree_zero {f g : ℝ[X]} (hf : f.natDegree = 0) :
    rootDistance f g = 0 := by
  rw [rootDistance, eq_C_of_natDegree_eq_zero hf, roots_C, Multiset.sort_zero,
    List.zipWith_nil_left, List.sum_nil]

/-- Fixed-factor diamond multiplication contracts the root distance with the degree weight,
without division so that constant factors are included. -/
theorem rootDistance_betaProduct_mul_le {β : ℝ} (hβ : 0 < β) {p f h : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hd : f.natDegree = h.natDegree) :
    (β + p.natDegree + f.natDegree - 1) *
        rootDistance (betaProduct β p f) (betaProduct β p h) ≤
      (β + f.natDegree - 1) * rootDistance f h := by
  by_cases hN : p.natDegree + f.natDegree = 0
  · have hf0 : f.natDegree = 0 := by lia
    have hp0 : p.natDegree = 0 := by lia
    have hpf0 : (betaProduct β p f).natDegree = 0 := by
      rw [natDegree_betaProduct hβ hp.ne_zero hf.ne_zero, hp0, hf0]
    simp only [rootDistance_eq_zero_of_degree_zero hf0,
      rootDistance_eq_zero_of_degree_zero hpf0, mul_zero, le_refl]
  · have hscale : 0 < β + p.natDegree + f.natDegree - 1 := by
      have hn : (1 : ℝ) ≤ p.natDegree + f.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hN
      linarith
    apply rootDistance_map_mul_le (S := Icc (-1 : ℝ) 0)
      (T := betaProduct β p)
      (b := (β + p.natDegree - 1) * p.roots.sum - p.natDegree * f.natDegree)
      hscale.le ?_ ?_ hf hh rfl hd.symm
    · intro u v hu hv _ _ huv
      exact huv.betaProduct hβ hp hu.ne_zero hv.ne_zero hu.splits hv.splits
    · intro u hu hud
      have hs := roots_sum_betaProduct hβ hp hu
      rw [hud] at hs
      nlinarith [hs]

/-- The two-factor diamond distance bound, multiplied by the common output degree. -/
theorem rootDistance_betaProduct_le {β : ℝ} (hβ : 0 < β) {f h p q : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hq : IsRealRootedIn (Icc (-1 : ℝ) 0) q)
    (hfh : f.natDegree = h.natDegree) (hpq : p.natDegree = q.natDegree) :
    (β + f.natDegree + p.natDegree - 1) *
        rootDistance (betaProduct β f p) (betaProduct β h q) ≤
      (β + f.natDegree - 1) * rootDistance f h + (β + p.natDegree - 1) * rootDistance p q := by
  have hfp := betaProduct_isRealRootedIn_Icc hβ hf hp
  have hhp := betaProduct_isRealRootedIn_Icc hβ hh hp
  have hhq := betaProduct_isRealRootedIn_Icc hβ hh hq
  have htri := rootDistance_triangle
    (f := betaProduct β f p) (g := betaProduct β h p) (h := betaProduct β h q)
    (by rw [← hfp.splits.natDegree_eq_card_roots, ← hhp.splits.natDegree_eq_card_roots,
        natDegree_betaProduct hβ hf.ne_zero hp.ne_zero,
        natDegree_betaProduct hβ hh.ne_zero hp.ne_zero, hfh])
    (by rw [← hhp.splits.natDegree_eq_card_roots, ← hhq.splits.natDegree_eq_card_roots,
        natDegree_betaProduct hβ hh.ne_zero hp.ne_zero,
        natDegree_betaProduct hβ hh.ne_zero hq.ne_zero, hpq])
  have hleft := rootDistance_betaProduct_mul_le hβ hp hf hh hfh
  have hright := rootDistance_betaProduct_mul_le hβ hh hp hq hpq
  rw [betaProduct_comm β p f, betaProduct_comm β p h] at hleft
  rw [← hfh] at hright
  by_cases hN : f.natDegree + p.natDegree = 0
  · have hf0 : f.natDegree = 0 := by lia
    have hp0 : p.natDegree = 0 := by lia
    have hfp0 : (betaProduct β f p).natDegree = 0 := by
      rw [natDegree_betaProduct hβ hf.ne_zero hp.ne_zero, hf0, hp0]
    simp only [rootDistance_eq_zero_of_degree_zero hf0,
      rootDistance_eq_zero_of_degree_zero hp0, rootDistance_eq_zero_of_degree_zero hfp0,
      mul_zero, add_zero, le_refl]
  · have hscale : 0 ≤ β + f.natDegree + p.natDegree - 1 := by
      have hn : (1 : ℝ) ≤ f.natDegree + p.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hN
      linarith
    linarith [mul_le_mul_of_nonneg_left htri hscale]

/-- The sharp finite diamond estimate, in a form that also covers total degree zero. -/
theorem rootDistance_betaProductList_mul_le {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
    (β + ((fs.map natDegree).sum : ℝ) - 1) *
        rootDistance (betaProductList β fs) (betaProductList β hs) ≤
      (fs.zipWith (fun f h => (β + f.natDegree - 1) * rootDistance f h) hs).sum := by
  induction hdeg with
  | nil => simp [rootDistance, betaProductList]
  | @cons f h fs hs hfh hdeg ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hd : (betaProductList β fs).natDegree = (betaProductList β hs).natDegree := by
      rw [natDegree_betaProductList hβ (fun g hg => (hft g hg).ne_zero),
        natDegree_betaProductList hβ (fun g hg => (hht g hg).ne_zero)]
      apply congrArg List.sum
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hdeg
    have htwo := rootDistance_betaProduct_le hβ (hf f (by simp)) (hh h (by simp))
      (isRealRootedIn_betaProductList hβ hft) (isRealRootedIn_betaProductList hβ hht) hfh hd
    rw [natDegree_betaProductList hβ (fun g hg => (hft g hg).ne_zero)] at htwo
    simp only [betaProductList, List.map_cons, List.sum_cons,
      List.zipWith_cons_cons, Nat.cast_add] at ⊢
    linarith [ih hft hht]

/-- Dividing every parameter-dependent degree weight divides their total sum. -/
theorem sum_zipWith_betaWeight_mul_rootDistance_div (β : ℝ) (fs hs : List ℝ[X]) (N : ℝ) :
    (fs.zipWith (fun f h => (β + f.natDegree - 1) / N * rootDistance f h) hs).sum =
      (fs.zipWith (fun f h => (β + f.natDegree - 1) * rootDistance f h) hs).sum / N := by
  induction fs generalizing hs with
  | nil => simp
  | cons f fs ih =>
    cases hs with
    | nil => simp
    | cons h hs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, ih, add_div]
      ring

/-- The finite root-distance bound with the exact parameter-dependent degree weights. -/
theorem rootDistance_betaProductList_le {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (betaProductList β fs) (betaProductList β hs) ≤
      (fs.zipWith (fun f h => (β + f.natDegree - 1) / (β + (fs.map natDegree).sum - 1) *
        rootDistance f h) hs).sum := by
  have hpos : 0 < β + ((fs.map natDegree).sum : ℝ) - 1 := by
    have hn : (1 : ℝ) ≤ (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  rw [sum_zipWith_betaWeight_mul_rootDistance_div, le_div_iff₀ hpos]
  simpa only [mul_comm] using rootDistance_betaProductList_mul_le hβ hdeg hf hh

end RealRooted
