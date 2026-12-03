module

public import RealRooted.RootDistance
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.Transform
import RealRooted.DerivativeProduct.ProductPowerContraction
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.BetaRootDistance
import RealRooted.DerivativeProduct.OrderedBellComparison
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

/-!
# Finite root-law comparison with arbitrary residuals

The generalized geometric reference comparison extends to admissible products containing
constant factors. An arbitrary split residual contributes its contracted root distance;
the admissible factors contribute the largest-degree error. These are finite statements,
with no assumption about an analytic limiting measure.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 5, finite Wasserstein comparison.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem degree_geometric {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (generalizedGeometricPolynomial β n).natDegree = n := by
  rw [← betaTransform_X_pow, natDegree_betaTransform hβ (pow_ne_zero _ X_ne_zero),
    natDegree_X_pow]

private theorem betaProductList_geometric_degrees {β : ℝ} (hβ : 0 < β) (ds : List ℕ) :
    betaProductList β (ds.map (generalizedGeometricPolynomial β)) =
      generalizedGeometricPolynomial β ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, betaProductList, ih, betaProduct_generalizedGeometricPolynomial hβ,
      List.sum_cons]

private theorem reference_distance_sum_le {β : ℝ} (hβ : 0 < β) (fs : List ℝ[X])
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (fs.zipWith (fun f g => (β + f.natDegree - 1) * rootDistance f g)
      (fs.map fun f => generalizedGeometricPolynomial β f.natDegree)).sum ≤
      (fs.map fun f => (f.natDegree : ℝ) * (β + f.natDegree - 1)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have ht := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    have hb : (β + f.natDegree - 1) *
        rootDistance f (generalizedGeometricPolynomial β f.natDegree) ≤
          f.natDegree * (β + f.natDegree - 1) := by
      by_cases hd : f.natDegree = 0
      · have hr : f.roots = 0 := by rw [eq_C_of_natDegree_eq_zero hd, roots_C]
        simp only [rootDistance, hr, Multiset.sort_zero, List.zipWith_nil_left,
          List.sum_nil, hd, Nat.cast_zero, mul_zero, zero_mul, le_refl]
      · have hdpos : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hd
        have hdist := rootDistance_le_degree_mul_sub (hf f (by simp))
          (isRealRootedIn_generalizedGeometricPolynomial hβ f.natDegree)
          (degree_geometric hβ _).symm
        have hweight : 0 ≤ β + f.natDegree - 1 := by linarith
        have hm := mul_le_mul_of_nonneg_left hdist hweight
        nlinarith
    simpa only [List.map_cons, List.zipWith_cons_cons, List.sum_cons] using add_le_add hb ht

/-- The finite reference comparison in multiplication form, allowing constant factors
and total degree zero. -/
theorem rootDistance_betaProductList_reference_mul_le {β : ℝ} (hβ : 0 < β)
    {fs : List ℝ[X]} (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (β + ((fs.map natDegree).sum : ℝ) - 1) *
        rootDistance (betaProductList β fs)
          (generalizedGeometricPolynomial β (fs.map natDegree).sum) ≤
      (fs.map fun f => (f.natDegree : ℝ) * (β + f.natDegree - 1)).sum := by
  have hpair : List.Forall₂ (fun f g : ℝ[X] => f.natDegree = g.natDegree) fs
      (fs.map fun f => generalizedGeometricPolynomial β f.natDegree) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun f _ => (degree_geometric hβ _).symm
  have hg : ∀ g ∈ fs.map (fun f => generalizedGeometricPolynomial β f.natDegree),
      IsRealRootedIn (Icc (-1 : ℝ) 0) g := by
    intro g hg
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg
    exact isRealRootedIn_generalizedGeometricPolynomial hβ _
  have he := rootDistance_betaProductList_mul_le hβ hpair hf hg
  have href : fs.map (fun f => generalizedGeometricPolynomial β f.natDegree) =
      (fs.map natDegree).map (generalizedGeometricPolynomial β) := by
    simp only [List.map_map, Function.comp_def]
  rw [href, betaProductList_geometric_degrees hβ] at he
  apply he.trans
  simpa only [List.map_map, Function.comp_def] using reference_distance_sum_le hβ fs hf

/-- Bounded factor degrees give the multiplication form of the universal finite reference
error. Constants are allowed, and no division by the total degree is needed. -/
theorem rootDistance_betaProductList_reference_mul_le_of_degree_le {β : ℝ} (hβ : 0 < β)
    {fs : List ℝ[X]} {D : ℕ} (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) :
    (β + ((fs.map natDegree).sum : ℝ) - 1) *
        rootDistance (betaProductList β fs)
          (generalizedGeometricPolynomial β (fs.map natDegree).sum) ≤
      (β + D - 1) * (fs.map natDegree).sum := by
  refine (rootDistance_betaProductList_reference_mul_le hβ hf).trans ?_
  clear hf
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have ht := ih (fun g hg => hD g (List.mem_cons_of_mem _ hg))
    have hd : (f.natDegree : ℝ) ≤ D := by exact_mod_cast hD f (by simp)
    have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) f.natDegree)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    nlinarith

/-- The finite root-law error for an admissible product with one arbitrary real-rooted
residual. The first term is the exact residual cost and the second is the admissible
factor-degree cost. This multiplication form also allows an empty admissible product. -/
theorem rootDistance_betaProduct_residual_reference_mul_le {β : ℝ} (hβ : 0 < β)
    {fs : List ℝ[X]} {r : ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (hr : r ≠ 0) (hrs : r.Splits)
    (hN : (fs.map natDegree).sum + r.natDegree ≠ 0) :
    (β + (fs.map natDegree).sum + r.natDegree - 1) *
        rootDistance (betaProduct β (betaProductList β fs) r)
          (generalizedGeometricPolynomial β ((fs.map natDegree).sum + r.natDegree)) ≤
      (β + r.natDegree - 1) *
          rootDistance r (generalizedGeometricPolynomial β r.natDegree) +
        (β + D - 1) * (fs.map natDegree).sum := by
  have hp := isRealRootedIn_betaProductList hβ hf
  have hpd := natDegree_betaProductList hβ (fun f hm => (hf f hm).ne_zero)
  have hg := isRealRootedIn_generalizedGeometricPolynomial hβ r.natDegree
  have hh := isRealRootedIn_generalizedGeometricPolynomial hβ (fs.map natDegree).sum
  have hF := betaProduct_isRealRootedIn_univ hβ hp (IsRealRootedIn.univ_iff.mpr ⟨hr, hrs⟩)
  have hq := betaProduct_isRealRootedIn_Icc hβ hp hg
  have hG := isRealRootedIn_generalizedGeometricPolynomial hβ
    ((fs.map natDegree).sum + r.natDegree)
  have hfd : (betaProduct β (betaProductList β fs) r).natDegree =
      (fs.map natDegree).sum + r.natDegree := by
    rw [natDegree_betaProduct hβ hp.ne_zero hr, hpd]
  have hqd : (betaProduct β (betaProductList β fs)
      (generalizedGeometricPolynomial β r.natDegree)).natDegree =
        (fs.map natDegree).sum + r.natDegree := by
    rw [natDegree_betaProduct hβ hp.ne_zero hg.ne_zero, hpd, degree_geometric hβ]
  have htri := rootDistance_triangle
    (f := betaProduct β (betaProductList β fs) r)
    (g := betaProduct β (betaProductList β fs)
      (generalizedGeometricPolynomial β r.natDegree))
    (h := generalizedGeometricPolynomial β ((fs.map natDegree).sum + r.natDegree))
    (by rw [← hF.splits.natDegree_eq_card_roots, ← hq.splits.natDegree_eq_card_roots, hfd, hqd])
    (by rw [← hq.splits.natDegree_eq_card_roots, ← hG.splits.natDegree_eq_card_roots,
      hqd, degree_geometric hβ])
  have hleft := rootDistance_betaProduct_mul_le_of_splits hβ hp hr hg.ne_zero hrs hg.splits
    (degree_geometric hβ _).symm
  rw [hpd] at hleft
  have hright := rootDistance_betaProduct_mul_le_of_splits hβ hg hp.ne_zero hh.ne_zero
    hp.splits hh.splits (hpd.trans (degree_geometric hβ _).symm)
  rw [degree_geometric hβ, hpd, betaProduct_comm β _ (betaProductList β fs),
    betaProduct_generalizedGeometricPolynomial hβ, Nat.add_comm r.natDegree] at hright
  have hbound := rootDistance_betaProductList_reference_mul_le_of_degree_le hβ hf hD
  have hpos : 0 ≤ β + (fs.map natDegree).sum + r.natDegree - 1 := by
    have hn : (1 : ℝ) ≤ (fs.map natDegree).sum + r.natDegree := by
      exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  nlinarith [mul_le_mul_of_nonneg_left htri hpos]

/-- The finite normalized root-law estimate from issue #2374: the residual error is of
order `1 / (N * (β + N - 1))` and the admissible factor error has largest-degree weight.
No bound on the location of the residual roots is assumed. -/
theorem rootDistance_betaProduct_residual_reference_div_le {β : ℝ} (hβ : 0 < β)
    {fs : List ℝ[X]} {r : ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (hD0 : D ≠ 0) (hr : r ≠ 0) (hrs : r.Splits)
    (hN : (fs.map natDegree).sum + r.natDegree ≠ 0) :
    rootDistance (betaProduct β (betaProductList β fs) r)
        (generalizedGeometricPolynomial β ((fs.map natDegree).sum + r.natDegree)) /
        ((fs.map natDegree).sum + r.natDegree : ℕ) ≤
      ((β + r.natDegree - 1) *
          rootDistance r (generalizedGeometricPolynomial β r.natDegree)) /
          (((fs.map natDegree).sum + r.natDegree : ℕ) *
            (β + (fs.map natDegree).sum + r.natDegree - 1)) +
        (β + D - 1) / (β + (fs.map natDegree).sum + r.natDegree - 1) := by
  have hNpos : (0 : ℝ) < ((fs.map natDegree).sum + r.natDegree : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hNle : (1 : ℝ) ≤ (fs.map natDegree).sum + r.natDegree := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hden : 0 < β + (fs.map natDegree).sum + r.natDegree - 1 := by linarith
  have hDle : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hweight : 0 ≤ β + D - 1 := by linarith
  have he := rootDistance_betaProduct_residual_reference_mul_le hβ hf hD hr hrs hN
  have hcost := mul_le_mul_of_nonneg_left
    (show ((fs.map natDegree).sum : ℝ) ≤ (fs.map natDegree).sum + r.natDegree by
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)) hweight
  rw [← div_div, ← add_div, div_le_div_iff₀ hNpos hden, add_mul,
    div_mul_cancel₀ _ hNpos.ne']
  simp only [Nat.cast_add]
  nlinarith

end RealRooted
