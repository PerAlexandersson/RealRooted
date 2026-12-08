module

public import RealRooted.DerivativeProduct.DiamondFinite
import RealRooted.DerivativeProduct.BetaRootCount
import RealRooted.DerivativeProduct.BetaDiameter
import Mathlib.Tactic

/-!
# Uniform root-count bounds for finite diamond products

In each round we move one root of every factor to zero. The two-pair theorem gives an
interlacing chain whose length is the largest factor degree, rather than their sum.

Source: RealRooted issue #2368, Theorem 4 (integer root-count formulation).
-/

public section

open Polynomial Set

namespace RealRooted

/-- The uniform finite root-count bound: for fixed factor degrees, two arbitrary interval
products differ by at most the largest factor degree at every threshold. Dividing by the
common positive total degree gives the Kolmogorov bound of issue #2368, Theorem 4. -/
theorem abs_rootCountAbove_diamondProductList_sub_le {fs hs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h)
    (hdeg : fs.map natDegree = hs.map natDegree)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (t : ℝ) :
    |(((diamondProductList fs).roots.filter (t < ·)).card : ℤ) -
      ((diamondProductList hs).roots.filter (t < ·)).card| ≤ D := by
  simpa only [betaProductList_one] using
    abs_rootCountAbove_betaProductList_sub_le zero_lt_one le_rfl hf hh hdeg hD t

/-- The order at zero of a finite diamond product is the largest input order. -/
theorem rootMultiplicity_diamondProductList_zero {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (diamondProductList fs).rootMultiplicity 0 =
      (fs.map fun f => f.rootMultiplicity 0).foldr max 0 := by
  simpa only [betaProductList_one] using rootMultiplicity_betaProductList_zero zero_lt_one hf

/-- The largest-degree root-count bound is attained by the two endpoint products, for
every prescribed finite list of degrees (issue #2368, sharpness in Theorem 4). -/
theorem exists_rootCountAbove_diamondProductList_endpoints (ds : List ℕ) :
    ∃ t : ℝ, t < 0 ∧
      (((diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter (t < ·)).card : ℤ) -
        ((diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter (t < ·)).card =
          ds.foldr max 0 := by
  simpa only [betaProductList_one] using exists_rootCountAbove_betaProductList_endpoints
    zero_lt_one ds

/-- The finite bound for empirical distribution functions, using counts of roots in
`(-∞, t]` and the common positive total degree as denominator. -/
theorem abs_rootCDF_diamondProductList_sub_le {fs hs : List ℝ[X]} {D N : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h)
    (hdeg : fs.map natDegree = hs.map natDegree) (hN : (fs.map natDegree).sum = N)
    (hNpos : 0 < N) (hD : ∀ f ∈ fs, f.natDegree ≤ D) (t : ℝ) :
    |(((diamondProductList fs).roots.filter (· ≤ t)).card : ℝ) / N -
      (((diamondProductList hs).roots.filter (· ≤ t)).card : ℝ) / N| ≤ (D : ℝ) / N := by
  simpa only [betaProductList_one] using
    abs_rootCDF_betaProductList_sub_le zero_lt_one le_rfl hf hh hdeg hN hNpos hD t

/-- The normalized bound is attained for every prescribed list of factor degrees with
positive total degree, at one threshold strictly below zero. -/
theorem exists_rootCDF_diamondProductList_endpoints (ds : List ℕ) (hds : ds.sum ≠ 0) :
    ∃ t : ℝ, t < 0 ∧
      |(((diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter
          (· ≤ t)).card : ℝ) / ds.sum -
        (((diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter
          (· ≤ t)).card : ℝ) / ds.sum| = ((ds.foldr max 0 : ℕ) : ℝ) / ds.sum := by
  simpa only [betaProductList_one] using exists_rootCDF_betaProductList_endpoints
    zero_lt_one ds hds

/-- A finite diamond product of repeated copies is the canonical diamond power. -/
theorem diamondProductList_replicate (f : ℝ[X]) (n : ℕ) :
    diamondProductList (List.replicate n f) =
      derivProductPow (X * (X + 1)) (betaCoeff 1) f n := by
  simpa only [betaProductList_one] using betaProductList_replicate 1 f n

/-- Equal-degree diamond powers have root-count discrepancy at most the kernel degree. -/
theorem abs_rootCountAbove_derivProductPow_sub_le {f h : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree = h.natDegree) (n : ℕ) (t : ℝ) :
    |(((derivProductPow (X * (X + 1)) (betaCoeff 1) f n).roots.filter (t < ·)).card : ℤ) -
      ((derivProductPow (X * (X + 1)) (betaCoeff 1) h n).roots.filter (t < ·)).card| ≤
        f.natDegree := by
  exact abs_rootCountAbove_betaProductPow_sub_le zero_lt_one le_rfl hf hh hfpos hhpos hdeg n t

/-- For positive-degree kernels the empirical distribution functions of their `n`th diamond
powers differ by at most `1 / n` at every threshold (issue #2368, formula (8)). -/
theorem abs_rootCDF_derivProductPow_sub_le {f h : ℝ[X]} {n : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree = h.natDegree) (hd : f.natDegree ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    |(((derivProductPow (X * (X + 1)) (betaCoeff 1) f n).roots.filter (· ≤ t)).card : ℝ) /
        (n * f.natDegree) -
      (((derivProductPow (X * (X + 1)) (betaCoeff 1) h n).roots.filter (· ≤ t)).card : ℝ) /
        (n * f.natDegree)| ≤ 1 / (n : ℝ) := by
  exact abs_rootCDF_betaProductPow_sub_le zero_lt_one le_rfl hf hh hfpos hhpos hdeg hd hn t

end RealRooted
