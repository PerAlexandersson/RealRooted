module

public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.RootDistance
import RealRooted.DerivativeProduct.RootSums
import RealRooted.RootLocation.Basic
import RealRooted.FiniteFreeRootCount
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Forall2
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# The sharp finite generalized diamond diameter

For prescribed factor degrees with positive total `N`, the diameter in normalized ordered
root distance is `(N * (β - 1) + ∑ dᵢ²) / (N * (β + N - 1))`. The two endpoint products
attain it. This normalized distance is the finite one-dimensional Wasserstein distance.
No limiting root measures or analytic comparison theorem is used.

Source: the unpublished root-distribution note in RealRooted #2370, Theorem 3, equation (9).
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- At parameter one, the finite generalized product is the finite diamond product. -/
theorem betaProductList_one (fs : List ℝ[X]) : betaProductList 1 fs = diamondProductList fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [betaProductList, diamondProductList, ih]

private theorem rootwiseLE_of_separated_roots {f g : ℝ[X]}
    (hc : f.roots.card = g.roots.card)
    (h : ∀ x ∈ f.roots, ∀ y ∈ g.roots, x ≤ y) : RootwiseLE f g := by
  refine List.forall₂_iff_get.mpr ⟨by simpa only [Multiset.length_sort] using hc, ?_⟩
  intro i hi hj
  exact h _ (by simpa only [Multiset.mem_sort] using List.get_mem (f.roots.sort (· ≤ ·)) ⟨i, hi⟩)
    _ (by simpa only [Multiset.mem_sort] using List.get_mem (g.roots.sort (· ≤ ·)) ⟨i, hj⟩)

private theorem rootwiseLE_interval_endpoints {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    RootwiseLE ((X + 1) ^ f.natDegree) f ∧ RootwiseLE f (X ^ f.natDegree) := by
  have hl : IsRealRootedIn (Icc (-1 : ℝ) 0) ((X + 1) ^ f.natDegree) :=
    (by
      have h := (IsRealRootedIn.X_sub_C
        (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)).pow f.natDegree
      simpa only [map_neg, C_1, sub_neg_eq_add] using h)
  have hu : IsRealRootedIn (Icc (-1 : ℝ) 0) (X ^ f.natDegree) :=
    (IsRealRootedIn.X (by norm_num)).pow _
  have hlc : ((X + 1 : ℝ[X]) ^ f.natDegree).roots.card = f.roots.card := by
    rw [← hl.splits.natDegree_eq_card_roots, ← hf.splits.natDegree_eq_card_roots,
      natDegree_pow, show (X + 1 : ℝ[X]).natDegree = 1 by
        simpa only [C_1] using natDegree_X_add_C (1 : ℝ), mul_one]
  have huc : f.roots.card = (X ^ f.natDegree : ℝ[X]).roots.card := by
    rw [← hu.splits.natDegree_eq_card_roots, ← hf.splits.natDegree_eq_card_roots,
      natDegree_pow, natDegree_X, mul_one]
  constructor
  · apply rootwiseLE_of_separated_roots hlc
    intro x hx y hy
    have hx' : x = -1 := by
      have hm := hx
      simp only [roots_pow, show (X + 1 : ℝ[X]) = X + C (1 : ℝ) by simp,
        roots_X_add_C, Multiset.nsmul_singleton, Multiset.mem_replicate] at hm
      exact hm.2
    rw [hx']
    exact (hf.mem_of_mem_roots hy).1
  · apply rootwiseLE_of_separated_roots huc
    intro x hx y hy
    have hy' : y = 0 := by
      have hm := hy
      simp only [roots_X_pow, Multiset.nsmul_singleton, Multiset.mem_replicate] at hm
      exact hm.2
    rw [hy']
    exact (hf.mem_of_mem_roots hx).2

private theorem endpoint_factors {ds : List ℕ} (a : ℝ) (ha : -a ∈ Icc (-1 : ℝ) 0) :
    (∀ f ∈ ds.map (fun d => (X + C a : ℝ[X]) ^ d),
      IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (ds.map (fun d => (X + C a : ℝ[X]) ^ d)).map natDegree = ds := by
  constructor
  · intro f hf
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hf
    simpa only [map_neg, sub_neg_eq_add] using (IsRealRootedIn.X_sub_C ha).pow d
  · simp only [List.map_map, Function.comp_def, natDegree_pow, natDegree_X_add_C, mul_one]
    change ds.map id = ds
    exact List.map_id ds

/-- Every product with prescribed factor degrees lies between the two endpoint products
in coordinatewise root order. -/
theorem rootwiseLE_betaProductList_endpoints {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    {ds : List ℕ} (hdeg : fs.map natDegree = ds)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    RootwiseLE (betaProductList β (ds.map fun d => (X + 1) ^ d)) (betaProductList β fs) ∧
      RootwiseLE (betaProductList β fs) (betaProductList β (ds.map fun d => X ^ d)) := by
  have hl := (endpoint_factors (ds := ds) 1 (by norm_num)).1
  have hu := (endpoint_factors (ds := ds) 0 (by norm_num)).1
  simp only [C_1] at hl
  simp only [C_0, add_zero] at hu
  constructor
  · apply rootwiseLE_betaProductList hβ ?_ hl hf
    rw [← hdeg, List.map_map, List.forall₂_map_left_iff, List.forall₂_same]
    exact fun f hmem => (rootwiseLE_interval_endpoints (hf f hmem)).1
  · apply rootwiseLE_betaProductList hβ ?_ hf hu
    rw [← hdeg, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun f hmem => (rootwiseLE_interval_endpoints (hf f hmem)).2

/-- The pairwise degree sum is half the difference between the squared total degree
and the sum of squared degrees. -/
theorem two_mul_degreePairSum (fs : List ℝ[X]) :
    2 * degreePairSum fs = ((fs.map natDegree).sum : ℝ) ^ 2 -
      (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum := by
  induction fs with
  | nil => simp [degreePairSum]
  | cons f fs ih =>
    simp only [degreePairSum, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_list_sum, List.map_map, Function.comp_def] at ih ⊢
    nlinarith [ih]

private theorem sum_degree_weights (β : ℝ) (ds : List ℕ) :
    (ds.map fun d : ℕ => (β + (d : ℝ) - 1) * (d : ℝ)).sum =
      (ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    ring

private theorem endpoint_root_sum_width {β : ℝ} (hβ : 0 < β) (ds : List ℕ) :
    (β + ds.sum - 1) *
        ((betaProductList β (ds.map fun d => X ^ d)).roots.sum -
          (betaProductList β (ds.map fun d => (X + 1) ^ d)).roots.sum) =
      (ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum := by
  obtain ⟨hl, hld⟩ := endpoint_factors (ds := ds) 1 (by norm_num)
  obtain ⟨hu, hud⟩ := endpoint_factors (ds := ds) 0 (by norm_num)
  simp only [C_1] at hl hld
  simp only [C_0, add_zero] at hu hud
  have hsL := roots_sum_betaProductList hβ hl
  have hsU := roots_sum_betaProductList hβ hu
  rw [hld] at hsL
  rw [hud] at hsU
  have hpair : degreePairSum (ds.map fun d => (X + 1 : ℝ[X]) ^ d) =
      degreePairSum (ds.map fun d => (X : ℝ[X]) ^ d) := by
    apply degreePairSum_eq_of_forall₂
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro d _
    simp only [natDegree_pow, show (X + 1 : ℝ[X]).natDegree = 1 by
        simpa only [C_1] using natDegree_X_add_C (1 : ℝ),
      natDegree_X, mul_one]
  have hsumL : ((ds.map fun d => (X + 1 : ℝ[X]) ^ d).map
      fun f => (β + f.natDegree - 1) * f.roots.sum).sum =
        -(ds.map fun d : ℕ => (β + (d : ℝ) - 1) * (d : ℝ)).sum := by
    rw [List.map_map, List.sum_neg, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    dsimp only [Function.comp_def]
    rw [natDegree_pow, show (X + 1 : ℝ[X]).natDegree = 1 by
        simpa only [C_1] using natDegree_X_add_C (1 : ℝ), mul_one,
      roots_pow, show (X + 1 : ℝ[X]) = X + C (1 : ℝ) by simp, roots_X_add_C,
      Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_eq_mul]
    ring
  have hsumU : ((ds.map fun d => (X : ℝ[X]) ^ d).map
      fun f => (β + f.natDegree - 1) * f.roots.sum).sum = 0 := by
    simp only [List.map_map, Function.comp_def, roots_X_pow, Multiset.sum_nsmul,
      Multiset.sum_singleton, nsmul_eq_mul, mul_zero, List.map_const', List.sum_replicate]
  rw [hsumL, hpair] at hsL
  rw [hsumU] at hsU
  rw [← sum_degree_weights]
  nlinarith [hsL, hsU]

private theorem beta_add_total_sub_one_pos {β : ℝ} (hβ : 0 < β) {ds : List ℕ}
    (hN : ds.sum ≠ 0) : 0 < β + ds.sum - 1 := by
  have h : (1 : ℝ) ≤ ds.sum := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  linarith

/-- The endpoint products attain the exact normalized distance in equation (9), for every
positive parameter and every degree list with positive total degree. -/
theorem rootDistance_betaProductList_endpoints {β : ℝ} (hβ : 0 < β) (ds : List ℕ)
    (hN : ds.sum ≠ 0) :
    rootDistance (betaProductList β (ds.map fun d => (X + 1) ^ d))
        (betaProductList β (ds.map fun d => X ^ d)) / ds.sum =
      ((ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum) /
        (ds.sum * (β + ds.sum - 1)) := by
  obtain ⟨hl, hld⟩ := endpoint_factors (ds := ds) 1 (by norm_num)
  simp only [C_1] at hl hld
  have horder := (rootwiseLE_betaProductList_endpoints hβ hld hl).2
  rw [horder.rootDistance_eq]
  have hw := endpoint_root_sum_width hβ ds
  have hden := (beta_add_total_sub_one_pos hβ hN).ne'
  have hNr : (ds.sum : ℝ) ≠ 0 := by exact_mod_cast hN
  apply (div_eq_div_iff hNr (mul_ne_zero hNr hden)).mpr
  nlinarith [hw]

/-- Every pair of generalized products of the prescribed degrees satisfies the sharp
finite normalized root-distance bound, with no restriction on the positive parameter. -/
theorem rootDistance_betaProductList_div_le {β : ℝ} (hβ : 0 < β) {fs hs : List ℝ[X]}
    {ds : List ℕ} (hfdeg : fs.map natDegree = ds) (hhdeg : hs.map natDegree = ds)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hN : ds.sum ≠ 0) :
    rootDistance (betaProductList β fs) (betaProductList β hs) / ds.sum ≤
      ((ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum) /
        (ds.sum * (β + ds.sum - 1)) := by
  obtain ⟨hlf, hfu⟩ := rootwiseLE_betaProductList_endpoints hβ hfdeg hf
  obtain ⟨hlh, hhu⟩ := rootwiseLE_betaProductList_endpoints hβ hhdeg hh
  have heq := (hlf.trans hfu).rootDistance_eq
  rw [← rootDistance_betaProductList_endpoints hβ ds hN, heq]
  exact div_le_div_of_nonneg_right (rootDistance_le_of_rootwiseLE hlf hlh hfu hhu)
    (Nat.cast_nonneg _)

/-- The sharp finite Wasserstein diameter, expressed as an attained greatest normalized
ordered-root distance. Positive factor degrees are allowed without any further restrictions;
zero-degree factors may also be retained. This is Theorem 3, equation (9), of issue #2370. -/
theorem isGreatest_rootDistance_betaProductList {β : ℝ} (hβ : 0 < β) (ds : List ℕ)
    (hN : ds.sum ≠ 0) :
    IsGreatest {r : ℝ | ∃ fs hs : List ℝ[X], fs.map natDegree = ds ∧
      hs.map natDegree = ds ∧ (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) ∧
      r = rootDistance (betaProductList β fs) (betaProductList β hs) / ds.sum}
      (((ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum) /
        (ds.sum * (β + ds.sum - 1))) := by
  constructor
  · obtain ⟨hl, hld⟩ := endpoint_factors (ds := ds) 1 (by norm_num)
    obtain ⟨hu, hud⟩ := endpoint_factors (ds := ds) 0 (by norm_num)
    simp only [C_1] at hl hld
    simp only [C_0, add_zero] at hu hud
    exact ⟨_, _, hld, hud, hl, hu, (rootDistance_betaProductList_endpoints hβ ds hN).symm⟩
  · rintro r ⟨fs, hs, hfd, hhd, hf, hh, rfl⟩
    exact rootDistance_betaProductList_div_le hβ hfd hhd hf hh hN

/-- The two equivalent expressions for the finite diameter in equation (9). The existing
pairwise degree sum is `Q = ∑ i < j, dᵢ * dⱼ`. -/
theorem betaProductList_diameter_eq_sub {β : ℝ} (hβ : 0 < β) (ds : List ℕ)
    (hN : ds.sum ≠ 0) :
    ((ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum) /
        (ds.sum * (β + ds.sum - 1)) =
      1 - 2 * degreePairSum (ds.map fun d => (X : ℝ[X]) ^ d) /
        (ds.sum * (β + ds.sum - 1)) := by
  have h := two_mul_degreePairSum (ds.map fun d => (X : ℝ[X]) ^ d)
  have hd := (endpoint_factors (ds := ds) 0 (by norm_num)).2
  simp only [C_0, add_zero] at hd
  rw [hd] at h
  simp only [List.map_map, Function.comp_def, natDegree_pow, natDegree_X, mul_one] at h
  have hNr : (ds.sum : ℝ) ≠ 0 := by exact_mod_cast hN
  have hden := (beta_add_total_sub_one_pos hβ hN).ne'
  field_simp
  nlinarith [h]

/-- The supremum of all normalized root distances of products with the prescribed degrees
is exactly `1 - 2 * Q / (N * (β + N - 1))`, for every `β > 0` and `N > 0`.
The endpoint theorem supplies polynomials attaining this supremum. -/
theorem sSup_rootDistance_betaProductList {β : ℝ} (hβ : 0 < β) (ds : List ℕ)
    (hN : ds.sum ≠ 0) :
    sSup {r : ℝ | ∃ fs hs : List ℝ[X], fs.map natDegree = ds ∧
      hs.map natDegree = ds ∧ (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) ∧
      r = rootDistance (betaProductList β fs) (betaProductList β hs) / ds.sum} =
      1 - 2 * degreePairSum (ds.map fun d => (X : ℝ[X]) ^ d) /
        (ds.sum * (β + ds.sum - 1)) := by
  have h := isGreatest_rootDistance_betaProductList hβ ds hN
  rw [← betaProductList_diameter_eq_sub hβ ds hN]
  exact h.isLUB.csSup_eq ⟨_, h.1⟩

end RealRooted
