module

import Mathlib.Data.Multiset.Sort
public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaRootDistance
import RealRooted.DerivativeProduct.BetaRootCount
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Empirical root distances of generalized diamond powers

For positive degrees, ordered root distance divided by the common degree is the
one-dimensional Wasserstein distance between empirical root distributions. We prove
its contraction for powers and the finite comparison with generalized geometric polynomials.
Source: the unpublished manuscript in RealRooted issue #2369, equation (15) and the
finite reference bound following it.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- The parameter-dependent distance bound for repeated generalized diamond products. -/
theorem rootDistance_betaProductPow_mul_le {β : ℝ} (hβ : 0 < β) {f h : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hd : f.natDegree = h.natDegree) (n : ℕ) :
    (β + (n : ℝ) * f.natDegree - 1) *
        rootDistance (derivProductPow (X * (X + 1)) (betaCoeff β) f n)
          (derivProductPow (X * (X + 1)) (betaCoeff β) h n) ≤
      n * (β + f.natDegree - 1) * rootDistance f h := by
  have hpair : ∀ n, List.Forall₂ (fun f h : ℝ[X] => f.natDegree = h.natDegree)
      (List.replicate n f) (List.replicate n h) := by
    intro n
    induction n with
    | zero => exact List.Forall₂.nil
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      constructor
      · exact hd
      · exact ih
  have he := rootDistance_betaProductList_mul_le hβ (hpair n)
    (fun p hp => (List.eq_of_mem_replicate hp) ▸ hf)
    (fun p hp => (List.eq_of_mem_replicate hp) ▸ hh)
  rw [betaProductList_replicate, betaProductList_replicate] at he
  have hzip : ∀ n, ((List.replicate n f).zipWith
      (fun f h => (β + f.natDegree - 1) * rootDistance f h) (List.replicate n h)).sum =
        (n : ℝ) * (β + f.natDegree - 1) * rootDistance f h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.zipWith_cons_cons, List.sum_cons, ih, Nat.cast_succ]
      ring
  simpa only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id, hzip]
    using he

/-- Empirical root distributions of positive-degree product powers contract with the
sharp parameter-dependent factor from equation (15). -/
theorem rootDistance_betaProductPow_div_le {β : ℝ} (hβ : 0 < β) {f h : ℝ[X]} {n : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hd : f.natDegree = h.natDegree)
    (hfdeg : f.natDegree ≠ 0) (hn : n ≠ 0) :
    rootDistance (derivProductPow (X * (X + 1)) (betaCoeff β) f n)
        (derivProductPow (X * (X + 1)) (betaCoeff β) h n) / ((n : ℝ) * f.natDegree) ≤
      (β + f.natDegree - 1) / (β + (n : ℝ) * f.natDegree - 1) *
        (rootDistance f h / f.natDegree) := by
  have hdpos : (0 : ℝ) < f.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hfdeg
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hN : (1 : ℝ) ≤ (n : ℝ) * f.natDegree := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hfdeg)
  have hden : 0 < β + (n : ℝ) * f.natDegree - 1 := by linarith
  apply (div_le_iff₀ (mul_pos hnpos hdpos)).mpr
  have heq :
      ((β + f.natDegree - 1) / (β + (n : ℝ) * f.natDegree - 1) *
        (rootDistance f h / f.natDegree)) * ((n : ℝ) * f.natDegree) =
      ((n : ℝ) * (β + f.natDegree - 1) * rootDistance f h) /
        (β + (n : ℝ) * f.natDegree - 1) := by
    field_simp
  rw [heq, le_div_iff₀ hden]
  simpa only [mul_comm] using rootDistance_betaProductPow_mul_le hβ hf hh hd n

/-- The generalized geometric polynomials are interval-rooted for every positive parameter. -/
theorem isRealRootedIn_generalizedGeometricPolynomial {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (generalizedGeometricPolynomial β n) := by
  induction n with
  | zero => exact IsRealRootedIn.one
  | succ n ih =>
    have he := betaTransform_X_mul_eq hβ.ne' (X ^ n)
    rw [← pow_succ', betaTransform_X_pow, betaTransform_X_pow] at he
    rw [he]
    exact (betaProduct_isRealRootedIn_Icc hβ (IsRealRootedIn.X (by norm_num)) ih).C_mul hβ.ne'

/-- Products of generalized geometric reference polynomials add their indices. -/
theorem betaProduct_generalizedGeometricPolynomial {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    betaProduct β (generalizedGeometricPolynomial β m) (generalizedGeometricPolynomial β n) =
      generalizedGeometricPolynomial β (m + n) := by
  rw [← betaTransform_X_pow, ← betaTransform_X_pow, ← betaTransform_mul hβ,
    ← pow_add, betaTransform_X_pow]

private theorem rootDistance_le_degree {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) : rootDistance f g ≤ f.natDegree := by
  have hlist : ∀ xs ys : List ℝ,
      (∀ x ∈ xs, x ∈ Icc (-1 : ℝ) 0) → (∀ y ∈ ys, y ∈ Icc (-1 : ℝ) 0) →
        (xs.zipWith (fun x y => |x - y|) ys).sum ≤ xs.length := by
    intro xs ys hx hy
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => simp only [List.zipWith_nil_right, List.sum_nil]; positivity
      | cons y ys =>
        have hxy : |x - y| ≤ 1 := abs_le.mpr
          ⟨by linarith [(hx x (by simp)).1, (hy y (by simp)).2],
            by linarith [(hx x (by simp)).2, (hy y (by simp)).1]⟩
        have ht := ih ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
          (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one]
        linarith
  have he := hlist (f.roots.sort (· ≤ ·)) (g.roots.sort (· ≤ ·))
    (fun x hx => hf.mem_of_mem_roots (by simpa only [Multiset.mem_sort] using hx))
    (fun y hy => hg.mem_of_mem_roots (by simpa only [Multiset.mem_sort] using hy))
  simpa only [rootDistance, Multiset.length_sort, ← hf.splits.natDegree_eq_card_roots] using he

private theorem betaProductList_geometric (β : ℝ) (hβ : 0 < β) (fs : List ℝ[X]) :
    betaProductList β (fs.map fun f => generalizedGeometricPolynomial β f.natDegree) =
      generalizedGeometricPolynomial β (fs.map natDegree).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, betaProductList, ih, betaProduct_generalizedGeometricPolynomial hβ,
      List.map_cons, List.sum_cons]

private theorem betaReference_distance_sum_le {β : ℝ} (hβ : 0 < β) (fs : List ℝ[X])
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hdeg : ∀ f ∈ fs, f.natDegree ≠ 0) :
    (fs.zipWith (fun f g => (β + f.natDegree - 1) * rootDistance f g)
      (fs.map fun f => generalizedGeometricPolynomial β f.natDegree)).sum ≤
        (fs.map fun f => (f.natDegree : ℝ) * (β + f.natDegree - 1)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have ht := fun g hm => hf g (List.mem_cons_of_mem f hm)
    have hdt := fun g hm => hdeg g (List.mem_cons_of_mem f hm)
    have hdpos : (1 : ℝ) ≤ f.natDegree := by
      exact_mod_cast Nat.pos_of_ne_zero (hdeg f (by simp))
    have hpos : 0 ≤ β + f.natDegree - 1 := by linarith
    have hd := mul_le_mul_of_nonneg_left
      (rootDistance_le_degree (hf f (by simp))
        (isRealRootedIn_generalizedGeometricPolynomial hβ f.natDegree)) hpos
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    linarith [ih ht hdt]

/-- Finite empirical comparison with the generalized geometric reference family. Every
factor degree and the total degree are positive, as required for empirical root measures. -/
theorem rootDistance_betaProductList_reference_div_le {β : ℝ} (hβ : 0 < β)
    {fs : List ℝ[X]} (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hdeg : ∀ f ∈ fs, f.natDegree ≠ 0) (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (betaProductList β fs)
        (generalizedGeometricPolynomial β (fs.map natDegree).sum) / (fs.map natDegree).sum ≤
      (fs.map fun f => (f.natDegree : ℝ) * (β + f.natDegree - 1)).sum /
        (((fs.map natDegree).sum : ℝ) * (β + (fs.map natDegree).sum - 1)) := by
  let gs := fs.map fun f => generalizedGeometricPolynomial β f.natDegree
  have hg : ∀ g ∈ gs, IsRealRootedIn (Icc (-1 : ℝ) 0) g := by
    intro g hm
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hm
    exact isRealRootedIn_generalizedGeometricPolynomial hβ _
  have hpair : List.Forall₂ (fun f g : ℝ[X] => f.natDegree = g.natDegree) fs gs := by
    rw [List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro f _
    rw [← betaTransform_X_pow, natDegree_betaTransform hβ (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow]
  have he := rootDistance_betaProductList_mul_le hβ hpair hf hg
  dsimp [gs] at he
  rw [betaProductList_geometric β hβ] at he
  have hbound := betaReference_distance_sum_le hβ fs hf hdeg
  have hNpos : (0 : ℝ) < (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNle : (1 : ℝ) ≤ (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hden : 0 < β + ((fs.map natDegree).sum : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ hNpos (mul_pos hNpos hden)]
  nlinarith [he.trans hbound]

end RealRooted
