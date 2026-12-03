module

public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.Transforms.BrandenE.OrderedBell
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.RootSums
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.DerivativeProduct.OrderedBellComparison
import RealRooted.DerivativeProduct.RootDistance
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.DiamondRootCount
import RealRooted.DerivativeProduct.DiamondRecurrence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-!
# Wasserstein comparison for diamond products and ordered Bell references

These are the empirical-measure estimates of RealRooted issue #2367, explicitly for
`β = 1`. Wasserstein distances are written using their finite real values. The exact
ordered-matching identity proves that these values equal `d₁ / degree`.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem degree_sq_mul_wasserstein_toReal {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits) (hd : f.natDegree = g.natDegree) :
    (f.natDegree : ℝ) ^ 2 *
        (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal =
      f.natDegree * rootDistance f g := by
  by_cases hz : f.natDegree = 0
  · simp [hz]
  · rw [wassersteinEDist_empiricalRootMeasure_toReal hf hg hd hz]
    have hzR : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp

private theorem sum_degree_sq_mul_wasserstein_toReal {fs gs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f g => f.natDegree = g.natDegree) fs gs)
    (hf : ∀ f ∈ fs, f.Splits) (hg : ∀ g ∈ gs, g.Splits) (N : ℝ) :
    (fs.zipWith (fun f g => (f.natDegree : ℝ) ^ 2 / N ^ 2 *
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal)
      gs).sum =
      (fs.zipWith (fun f g => (f.natDegree : ℝ) * rootDistance f g) gs).sum / N ^ 2 := by
  induction hdeg with
  | nil => simp
  | @cons f g fs gs hd hdeg ih =>
    have ht := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
      (fun p hp => hg p (List.mem_cons_of_mem _ hp))
    have he := degree_sq_mul_wasserstein_toReal (hf f (by simp)) (hg g (by simp)) hd
    simp only [List.zipWith_cons_cons, List.sum_cons, ht, add_div]
    rw [div_mul_eq_mul_div, he]

/-- The finite diamond Wasserstein contraction with exact squared degree weights.
Constant factors contribute weight zero; the output measures have positive degree. -/
theorem wasserstein_diamondProductList_le {fs gs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f g => f.natDegree = g.natDegree) fs gs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : ∀ g ∈ gs, IsRealRootedIn (Icc (-1 : ℝ) 0) g)
    (hN : (fs.map natDegree).sum ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (diamondProductList fs))
        (empiricalRootMeasure (diamondProductList gs))).toReal ≤
      (fs.zipWith (fun f g => (f.natDegree : ℝ) ^ 2 / ((fs.map natDegree).sum : ℝ) ^ 2 *
        (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal)
        gs).sum := by
  have hd : (diamondProductList fs).natDegree = (diamondProductList gs).natDegree := by
    rw [natDegree_diamondProductList (fun f hm => (hf f hm).ne_zero),
      natDegree_diamondProductList (fun g hm => (hg g hm).ne_zero)]
    apply congrArg List.sum
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hdeg
  have hfd : (diamondProductList fs).natDegree = (fs.map natDegree).sum :=
    natDegree_diamondProductList (fun f hm => (hf f hm).ne_zero)
  rw [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_diamondProductList hf).splits (isRealRootedIn_diamondProductList hg).splits
    hd (hfd.trans_ne hN), hfd, sum_degree_sq_mul_wasserstein_toReal hdeg
      (fun f hm => (hf f hm).splits) (fun g hm => (hg g hm).splits)]
  have hp : (0 : ℝ) < (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [div_le_div_iff₀ hp (sq_pos_of_pos hp)]
  have h := rootDistance_diamondProductList_mul_le hdeg hf hg
  nlinarith

/-- The universal empirical root comparison with the ordered Bell polynomial of total degree.
The bound is the sum of squared factor degrees divided by the squared total degree. -/
theorem wasserstein_diamondProductList_orderedBell_le {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hN : (fs.map natDegree).sum ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (diamondProductList fs))
        (empiricalRootMeasure (orderedBellPolynomial (fs.map natDegree).sum))).toReal ≤
      (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum / ((fs.map natDegree).sum : ℝ) ^ 2 := by
  have hd := natDegree_diamondProductList (fun f hm => (hf f hm).ne_zero)
  rw [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_diamondProductList hf).splits
    (isRealRootedIn_orderedBellPolynomial _).splits
    (by rw [hd, orderedBellPolynomial_natDegree]) (hd.trans_ne hN), hd]
  exact rootDistance_diamondProductList_orderedBell_div_le hf hN

/-- The universal empirical comparison error is at most `D / N` when all factor degrees
are at most `D`, in particular when `D` is their maximum. -/
theorem wasserstein_diamondProductList_orderedBell_le_div {fs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (hN : (fs.map natDegree).sum ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (diamondProductList fs))
        (empiricalRootMeasure (orderedBellPolynomial (fs.map natDegree).sum))).toReal ≤
      (D : ℝ) / (fs.map natDegree).sum :=
  (wasserstein_diamondProductList_orderedBell_le hf hN).trans (sum_degree_sq_div_le hD hN)

/-- Equal-degree positive-degree interval kernels have diamond powers whose empirical
root measures contract by the sharp factor `1 / n`. -/
theorem wasserstein_derivProductPow_betaCoeff_one_le {f g : ℝ[X]} {n : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) (hd : f.natDegree = g.natDegree)
    (hpos : f.natDegree ≠ 0) (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (derivProductPow (X * (X + 1)) (betaCoeff 1) f n))
      (empiricalRootMeasure
        (derivProductPow (X * (X + 1)) (betaCoeff 1) g n))).toReal ≤
        (1 / (n : ℝ)) *
          (TauCeti.wassersteinEDist 1
            (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal := by
  have hfP := isRealRootedIn_derivProductPow_betaCoeff_one hf n
  have hgP := isRealRootedIn_derivProductPow_betaCoeff_one hg n
  have hfd := natDegree_derivProductPow_betaCoeff_one hf.ne_zero n
  have hgd := natDegree_derivProductPow_betaCoeff_one hg.ne_zero n
  rw [wassersteinEDist_empiricalRootMeasure_toReal hfP.splits hgP.splits
    (by rw [hfd, hgd, hd]) (by rw [hfd]; exact Nat.mul_ne_zero hn hpos),
    wassersteinEDist_empiricalRootMeasure_toReal hf.splits hg.splits hd hpos, hfd,
    Nat.cast_mul]
  have h := rootDistance_betaProductPow_div_le one_pos hf hg hd hpos hn
  have hcoef : (1 + (f.natDegree : ℝ) - 1) /
      (1 + (n : ℝ) * f.natDegree - 1) = 1 / (n : ℝ) := by
    have hdR : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast hpos
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  rwa [hcoef] at h

/-- The empirical roots of the `n`th diamond power of any positive-degree interval
kernel are within `1 / n` of the ordered Bell reference of degree `n * deg f`. -/
theorem wasserstein_derivProductPow_orderedBell_le {f : ℝ[X]} {n : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hpos : f.natDegree ≠ 0) (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (derivProductPow (X * (X + 1)) (betaCoeff 1) f n))
      (empiricalRootMeasure (orderedBellPolynomial (n * f.natDegree)))).toReal ≤
        1 / (n : ℝ) := by
  have h := wasserstein_diamondProductList_orderedBell_le_div
    (fs := List.replicate n f) (D := f.natDegree)
    (fun p hp => (List.eq_of_mem_replicate hp) ▸ hf)
    (fun p hp => (List.eq_of_mem_replicate hp) ▸ le_refl _)
    (by simpa only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id] using
      Nat.mul_ne_zero hn hpos)
  have he : (f.natDegree : ℝ) / ((n : ℝ) * f.natDegree) = 1 / (n : ℝ) := by
    have hdR : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast hpos
    field_simp
  simpa only [diamondProductList_replicate, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id, Nat.cast_mul, he] using h

/-- The empirical comparison error tends to zero whenever the largest factor degree
is negligible relative to the total degree. This compares to the finite ordered Bell
reference and does not assume or identify a limiting distribution. -/
theorem tendsto_wasserstein_diamondProductList_orderedBell
    {fs : ℕ → List ℝ[X]} {D : ℕ → ℕ}
    (hf : ∀ n f, f ∈ fs n → IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Filter.Tendsto
      (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n =>
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (diamondProductList (fs n)))
        (empiricalRootMeasure (orderedBellPolynomial ((fs n).map natDegree).sum))).toReal)
      Filter.atTop (nhds 0) := by
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => wasserstein_diamondProductList_orderedBell_le_div (hf n) (hD n) (hN n)) hsmall

namespace Poisson

private theorem degree_mul_wasserstein_toReal {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits) (hd : f.natDegree = g.natDegree) :
    (f.natDegree : ℝ) *
        (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal =
      rootDistance f g := by
  by_cases hz : f.natDegree = 0
  · rw [hz, Nat.cast_zero, zero_mul, rootDistance, eq_C_of_natDegree_eq_zero hz, roots_C,
      Multiset.sort_zero, List.zipWith_nil_left, List.sum_nil]
  · rw [wassersteinEDist_empiricalRootMeasure_toReal hf hg hd hz]
    have hzR : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp

private theorem sum_degree_mul_wasserstein_toReal {fs gs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f g => f.natDegree = g.natDegree) fs gs)
    (hf : ∀ f ∈ fs, f.Splits) (hg : ∀ g ∈ gs, g.Splits) (N : ℝ) :
    (fs.zipWith (fun f g => (f.natDegree : ℝ) / N *
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal)
      gs).sum = (fs.zipWith rootDistance gs).sum / N := by
  induction hdeg with
  | nil => simp
  | @cons f g fs gs hd hdeg ih =>
    have ht := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
      (fun p hp => hg p (List.mem_cons_of_mem _ hp))
    have he := degree_mul_wasserstein_toReal (hf f (by simp)) (hg g (by simp)) hd
    simp only [List.zipWith_cons_cons, List.sum_cons, ht, add_div]
    rw [div_mul_eq_mul_div, he]

/-- The Poisson empirical-measure estimate, with weights `deg fᵢ / N`.
Constant factors are allowed, and the total output degree is positive. -/
theorem wasserstein_poissonProductList_le {fs gs : List ℝ[X]}
    (hdeg : List.Forall₂ (fun f g => f.natDegree = g.natDegree) fs gs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Iic 0) f)
    (hg : ∀ g ∈ gs, IsRealRootedIn (Iic 0) g)
    (hN : (fs.map natDegree).sum ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (poissonProductList fs))
        (empiricalRootMeasure (poissonProductList gs))).toReal ≤
      (fs.zipWith (fun f g => (f.natDegree : ℝ) / (fs.map natDegree).sum *
        (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal)
        gs).sum := by
  have hd : (poissonProductList fs).natDegree = (poissonProductList gs).natDegree := by
    rw [natDegree_poissonProductList (fun f hm => (hf f hm).ne_zero),
      natDegree_poissonProductList (fun g hm => (hg g hm).ne_zero)]
    apply congrArg List.sum
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hdeg
  have hfd : (poissonProductList fs).natDegree = (fs.map natDegree).sum :=
    natDegree_poissonProductList (fun f hm => (hf f hm).ne_zero)
  rw [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_poissonProductList hf).splits (isRealRootedIn_poissonProductList hg).splits
    hd (hfd.trans_ne hN), hfd, sum_degree_mul_wasserstein_toReal hdeg
      (fun f hm => (hf f hm).splits) (fun g hm => (hg g hm).splits)]
  exact div_le_div_of_nonneg_right (rootDistance_poissonProductList_le hdeg hf hg)
    (Nat.cast_nonneg _)

end Poisson

end RealRooted
