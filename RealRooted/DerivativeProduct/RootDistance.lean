module

public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.RootSums
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.RootLocation.Basic
public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.DerivativeProduct.Associative
import RealRooted.FiniteFreeRootCount
import RealRooted.DerivativeProduct.RootOrder
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.PoissonPower
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Finite root-distance bounds for Poisson and diamond products

The contraction constants are one for Poisson products and the degree fractions for diamond
products. Equality holds when all input roots move in one common direction. These are the
finite distance theorems of RealRooted issue #2367. Repeated roots, interval endpoints, empty
lists and constant factors are retained.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- Fixed-factor diamond multiplication contracts the root distance with the degree weight,
without division so that constant factors are included. -/
theorem rootDistance_betaProduct_one_mul_le {p f h : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hd : f.natDegree = h.natDegree) :
    ((p.natDegree + f.natDegree : ℕ) : ℝ) *
        rootDistance (betaProduct 1 p f) (betaProduct 1 p h) ≤
      f.natDegree * rootDistance f h := by
  apply rootDistance_map_mul_le (S := Icc (-1 : ℝ) 0)
    (T := betaProduct 1 p) (b := p.natDegree * p.roots.sum - p.natDegree * f.natDegree)
    (by positivity) ?_ ?_ hf hh rfl hd.symm
  · intro u v hu hv _ _ huv
    exact huv.betaProduct_one hp hu.ne_zero hv.ne_zero hu.splits hv.splits
  · intro u hu hud
    have hs := roots_sum_betaProduct_one hp hu
    rw [hud] at hs
    nlinarith [hs]

/-- The two-factor diamond distance bound, multiplied by the common output degree. -/
theorem rootDistance_betaProduct_one_le {f h p q : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hq : IsRealRootedIn (Icc (-1 : ℝ) 0) q)
    (hfh : f.natDegree = h.natDegree) (hpq : p.natDegree = q.natDegree) :
    ((f.natDegree + p.natDegree : ℕ) : ℝ) *
        rootDistance (betaProduct 1 f p) (betaProduct 1 h q) ≤
      f.natDegree * rootDistance f h + p.natDegree * rootDistance p q := by
  have hfp := betaProduct_isRealRootedIn_Icc one_pos hf hp
  have hhp := betaProduct_isRealRootedIn_Icc one_pos hh hp
  have hhq := betaProduct_isRealRootedIn_Icc one_pos hh hq
  have htri := rootDistance_triangle
    (f := betaProduct 1 f p) (g := betaProduct 1 h p) (h := betaProduct 1 h q)
    (by rw [← hfp.splits.natDegree_eq_card_roots, ← hhp.splits.natDegree_eq_card_roots,
        natDegree_betaProduct_one hf.ne_zero hp.ne_zero,
        natDegree_betaProduct_one hh.ne_zero hp.ne_zero, hfh])
    (by rw [← hhp.splits.natDegree_eq_card_roots, ← hhq.splits.natDegree_eq_card_roots,
        natDegree_betaProduct_one hh.ne_zero hp.ne_zero,
        natDegree_betaProduct_one hh.ne_zero hq.ne_zero, hpq])
  have hleft := rootDistance_betaProduct_one_mul_le hp hf hh hfh
  have hright := rootDistance_betaProduct_one_mul_le hh hp hq hpq
  rw [betaProduct_comm 1 p f, betaProduct_comm 1 p h, Nat.add_comm] at hleft
  rw [← hfh] at hright
  have hscale := mul_le_mul_of_nonneg_left htri
    (show (0 : ℝ) ≤ ((f.natDegree + p.natDegree : ℕ) : ℝ) by positivity)
  linarith

/-- The sharp finite diamond estimate, in a form that also covers total degree zero. -/
theorem rootDistance_diamondProductList_mul_le {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
    ((fs.map natDegree).sum : ℝ) *
        rootDistance (diamondProductList fs) (diamondProductList hs) ≤
      (fs.zipWith (fun f h => (f.natDegree : ℝ) * rootDistance f h) hs).sum := by
  induction hdeg with
  | nil => simp
  | @cons f h fs hs hfh hdeg ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hd : (diamondProductList fs).natDegree = (diamondProductList hs).natDegree := by
      rw [natDegree_diamondProductList (fun g hg => (hft g hg).ne_zero),
        natDegree_diamondProductList (fun g hg => (hht g hg).ne_zero)]
      apply congrArg List.sum
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hdeg
    have htwo := rootDistance_betaProduct_one_le (hf f (by simp)) (hh h (by simp))
      (isRealRootedIn_diamondProductList hft) (isRealRootedIn_diamondProductList hht) hfh hd
    rw [natDegree_diamondProductList (fun g hg => (hft g hg).ne_zero)] at htwo
    simp only [diamondProductList, List.map_cons, List.sum_cons,
      List.zipWith_cons_cons] at ⊢
    linarith [ih hft hht]

/-- Dividing the degree weights divides the total weighted root distance. -/
theorem sum_zipWith_degree_mul_rootDistance_div (fs hs : List ℝ[X]) (N : ℝ) :
    (fs.zipWith (fun f h => (f.natDegree : ℝ) / N * rootDistance f h) hs).sum =
      (fs.zipWith (fun f h => (f.natDegree : ℝ) * rootDistance f h) hs).sum / N := by
  induction fs generalizing hs with
  | nil => simp
  | cons f fs ih =>
    cases hs with
    | nil => simp
    | cons h hs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, ih, add_div]
      ring

/-- The finite diamond distance bound with the exact factor `deg(fᵢ) / N`, for `N > 0`. -/
theorem rootDistance_diamondProductList_le {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (diamondProductList fs) (diamondProductList hs) ≤
      (fs.zipWith (fun f h => (f.natDegree : ℝ) / (fs.map natDegree).sum *
        rootDistance f h) hs).sum := by
  rw [sum_zipWith_degree_mul_rootDistance_div,
    le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)]
  simpa only [mul_comm] using rootDistance_diamondProductList_mul_le hdeg hf hh

namespace Poisson

private theorem admissible_one_of_isRealRootedIn {p : ℝ[X]}
    (hp : IsRealRootedIn (Iic 0) p) : IsAdmissible 1 p :=
  ⟨hp.ne_zero, hp.splits, fun r hr => by simpa only [one_mul, mem_Iic] using hp.mem_of_mem_roots hr⟩

/-- Fixed-factor Poisson multiplication does not increase ordered root distance. -/
theorem rootDistance_starC_le {p f h : ℝ[X]}
    (hp : IsRealRootedIn (Iic 0) p) (hf : IsRealRootedIn (Iic 0) f)
    (hh : IsRealRootedIn (Iic 0) h) (hd : f.natDegree = h.natDegree) :
    rootDistance (starC 1 p f) (starC 1 p h) ≤ rootDistance f h := by
  have h := rootDistance_map_le (S := Iic 0) (T := starC 1 p)
    (a := 1) (b := p.roots.sum - p.natDegree * f.natDegree)
    (fun hu hv _ _ huv => huv.starC (admissible_one_of_isRealRootedIn hp)
      hu.ne_zero hv.ne_zero hu.splits hv.splits)
    (fun hu hud => by
      rw [roots_sum_starC hp.ne_zero hu.ne_zero hp.splits hu.splits
        (isRealRootedIn_Iic_starC zero_le_one hp hu).splits, hud]
      ring) hf hh rfl hd.symm
  simpa only [one_mul] using h

/-- The two-factor Poisson distance bound. -/
theorem rootDistance_starC_add_le {f h p q : ℝ[X]}
    (hf : IsRealRootedIn (Iic 0) f) (hh : IsRealRootedIn (Iic 0) h)
    (hp : IsRealRootedIn (Iic 0) p) (hq : IsRealRootedIn (Iic 0) q)
    (hfh : f.natDegree = h.natDegree) (hpq : p.natDegree = q.natDegree) :
    rootDistance (starC 1 f p) (starC 1 h q) ≤ rootDistance f h + rootDistance p q := by
  have hfp := isRealRootedIn_Iic_starC zero_le_one hf hp
  have hhp := isRealRootedIn_Iic_starC zero_le_one hh hp
  have hhq := isRealRootedIn_Iic_starC zero_le_one hh hq
  have htri := rootDistance_triangle
    (f := starC 1 f p) (g := starC 1 h p) (h := starC 1 h q)
    (by rw [← hfp.splits.natDegree_eq_card_roots, ← hhp.splits.natDegree_eq_card_roots,
        natDegree_starC hf.ne_zero hp.ne_zero, natDegree_starC hh.ne_zero hp.ne_zero, hfh])
    (by rw [← hhp.splits.natDegree_eq_card_roots, ← hhq.splits.natDegree_eq_card_roots,
        natDegree_starC hh.ne_zero hp.ne_zero, natDegree_starC hh.ne_zero hq.ne_zero, hpq])
  have hleft := rootDistance_starC_le hp hf hh hfh
  rw [starC_comm 1 p f, starC_comm 1 p h] at hleft
  linarith [rootDistance_starC_le hh hp hq hpq]

/-- The finite Poisson distance bound, including empty lists and constant factors. -/
theorem rootDistance_poissonProductList_le {fs hs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f h => f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Iic 0) h) :
    rootDistance (poissonProductList fs) (poissonProductList hs) ≤
      (fs.zipWith rootDistance hs).sum := by
  induction hdeg with
  | nil => rw [(RootwiseLE.refl _).rootDistance_eq]; simp
  | @cons f h fs hs hfh hdeg ih =>
    have hft := fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hht := fun g hg => hh g (List.mem_cons_of_mem h hg)
    have hd : (poissonProductList fs).natDegree = (poissonProductList hs).natDegree := by
      rw [natDegree_poissonProductList (fun g hg => (hft g hg).ne_zero),
        natDegree_poissonProductList (fun g hg => (hht g hg).ne_zero)]
      apply congrArg List.sum
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hdeg
    have htwo := rootDistance_starC_add_le (hf f (by simp)) (hh h (by simp))
      (isRealRootedIn_poissonProductList hft) (isRealRootedIn_poissonProductList hht) hfh hd
    simp only [poissonProductList, List.zipWith_cons_cons, List.sum_cons]
    linarith [ih hft hht]

end Poisson

end RealRooted
