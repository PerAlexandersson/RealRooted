module

public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Contraction for arbitrary real-rooted residuals

An admissible generalized diamond kernel contracts the ordered root distance of arbitrary
nonzero real-rooted residuals of the same degree. Residual roots need not lie in the
admissible interval. The root-sum identity and coordinatewise brackets give the exact
parameter-dependent contraction, including constant residuals.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 4, arbitrary-residual fixed-kernel comparison.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The generalized diamond root-sum identity with an arbitrary nonzero split residual. -/
theorem roots_sum_betaProduct_of_splits {β : ℝ} (hβ : 0 < β) {p f : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hf : f ≠ 0) (hfs : f.Splits) :
    (β + p.natDegree + f.natDegree - 1) * (betaProduct β p f).roots.sum =
      (β + p.natDegree - 1) * p.roots.sum +
        (β + f.natDegree - 1) * f.roots.sum - p.natDegree * f.natDegree := by
  have hout := betaProduct_isRealRootedIn_univ hβ hp (IsRealRootedIn.univ_iff.mpr ⟨hf, hfs⟩)
  rw [hout.splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff
      (leadingCoeff_ne_zero.mpr hout.ne_zero),
    hp.splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff (leadingCoeff_ne_zero.mpr hp.ne_zero),
    hfs.sum_roots_eq_neg_nextCoeff_div_leadingCoeff (leadingCoeff_ne_zero.mpr hf)]
  have he := nextCoeff_div_leadingCoeff_betaProduct hβ hp.ne_zero hf
  simp only [neg_div]
  linarith

/-- Arbitrary split residuals satisfy the exact degree-weighted contraction under an
admissible fixed kernel. The multiplication form includes total degree zero. -/
theorem rootDistance_betaProduct_mul_le_of_splits {β : ℝ} (hβ : 0 < β) {p f h : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hf : f ≠ 0) (hh : h ≠ 0)
    (hfs : f.Splits) (hhs : h.Splits) (hd : f.natDegree = h.natDegree) :
    (β + p.natDegree + f.natDegree - 1) *
        rootDistance (betaProduct β p f) (betaProduct β p h) ≤
      (β + f.natDegree - 1) * rootDistance f h := by
  by_cases hN : p.natDegree + f.natDegree = 0
  · have hf0 : f.natDegree = 0 := by lia
    have ho0 : (betaProduct β p f).natDegree = 0 := by
      rw [natDegree_betaProduct hβ hp.ne_zero hf, hN]
    have hfr : f.roots = 0 := by rw [eq_C_of_natDegree_eq_zero hf0, roots_C]
    have hor : (betaProduct β p f).roots = 0 := by
      rw [eq_C_of_natDegree_eq_zero ho0, roots_C]
    simp only [rootDistance, hfr, hor, Multiset.sort_zero,
      List.zipWith_nil_left, List.sum_nil, mul_zero, le_refl]
  · have hscale : 0 ≤ β + p.natDegree + f.natDegree - 1 := by
      have hn : (1 : ℝ) ≤ p.natDegree + f.natDegree := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      linarith
    apply rootDistance_map_mul_le (S := univ) (T := betaProduct β p)
      (b := (β + p.natDegree - 1) * p.roots.sum - p.natDegree * f.natDegree)
      hscale ?_ ?_ (IsRealRootedIn.univ_iff.mpr ⟨hf, hfs⟩)
      (IsRealRootedIn.univ_iff.mpr ⟨hh, hhs⟩) rfl hd.symm
    · intro u v hu hv _ _ huv
      exact huv.betaProduct hβ hp hu.ne_zero hv.ne_zero hu.splits hv.splits
    · intro u hu hud
      have hs := roots_sum_betaProduct_of_splits hβ hp hu.ne_zero hu.splits
      rw [hud] at hs
      linarith

/-- The arbitrary-residual contraction with the exact ratio
`(β + m - 1) / (β + N - 1)` when the output degree is positive. -/
theorem rootDistance_betaProduct_le_of_splits {β : ℝ} (hβ : 0 < β) {p f h : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hf : f ≠ 0) (hh : h ≠ 0)
    (hfs : f.Splits) (hhs : h.Splits) (hd : f.natDegree = h.natDegree)
    (hN : p.natDegree + f.natDegree ≠ 0) :
    rootDistance (betaProduct β p f) (betaProduct β p h) ≤
      (β + f.natDegree - 1) / (β + p.natDegree + f.natDegree - 1) * rootDistance f h := by
  have hpos : 0 < β + p.natDegree + f.natDegree - 1 := by
    have hn : (1 : ℝ) ≤ p.natDegree + f.natDegree := by
      exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  simpa only [mul_comm] using
    rootDistance_betaProduct_mul_le_of_splits hβ hp hf hh hfs hhs hd

end RealRooted
