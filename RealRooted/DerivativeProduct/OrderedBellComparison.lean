module

public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.Transforms.BrandenE.OrderedBell
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.RootEnvelope
import RealRooted.DerivativeProduct.RootDistance
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.Diamond
import Mathlib.Tactic

/-!
# Finite comparison with ordered Bell roots

These are the finite reference estimates of RealRooted issue #2367, explicitly at
`β = 1`. Constant factors are retained. The bound is a comparison with the finite
reference polynomial, rather than a rate to a limiting probability measure.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- Root distance on an interval is at most the common degree times its length. -/
theorem rootDistance_le_degree_mul_sub {f g : ℝ[X]} {a b : ℝ}
    (hf : IsRealRootedIn (Icc a b) f) (hg : IsRealRootedIn (Icc a b) g)
    (hd : f.natDegree = g.natDegree) :
    rootDistance f g ≤ f.natDegree * (b - a) := by
  have hlf := X_sub_C_pow_rootwiseLE hf.splits (fun r hr => (hf.mem_of_mem_roots hr).1)
  have hlg := X_sub_C_pow_rootwiseLE hg.splits (fun r hr => (hg.mem_of_mem_roots hr).1)
  have hfu := rootwiseLE_X_sub_C_pow hf.splits (fun r hr => (hf.mem_of_mem_roots hr).2)
  have hgu := rootwiseLE_X_sub_C_pow hg.splits (fun r hr => (hg.mem_of_mem_roots hr).2)
  rw [← hd] at hlg hgu
  have h := rootDistance_le_of_rootwiseLE hlf hlg hfu hgu
  simpa only [roots_pow, roots_X_sub_C, Multiset.sum_nsmul,
    Multiset.sum_singleton, nsmul_eq_mul, mul_sub] using h

/-- Ordered Bell polynomials are nonzero and rooted in the full closed interval `[-1, 0]`. -/
theorem isRealRootedIn_orderedBellPolynomial (n : ℕ) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (orderedBellPolynomial n) := by
  rw [← generalizedGeometricPolynomial_one]
  exact isRealRootedIn_generalizedGeometricPolynomial one_pos n

/-- Diamond multiplication adds the indices of ordered Bell polynomials. -/
theorem betaProduct_one_orderedBellPolynomial (m n : ℕ) :
    betaProduct 1 (orderedBellPolynomial m) (orderedBellPolynomial n) =
      orderedBellPolynomial (m + n) := by
  simpa only [generalizedGeometricPolynomial_one] using
    betaProduct_generalizedGeometricPolynomial one_pos m n

/-- The ordered Bell reference factors collapse to the reference at total degree. -/
theorem diamondProductList_orderedBellPolynomial (ds : List ℕ) :
    diamondProductList (ds.map fun d => orderedBellPolynomial (R := ℝ) d) =
      orderedBellPolynomial ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, diamondProductList, ih, betaProduct_one_orderedBellPolynomial,
      List.sum_cons]

private theorem degree_mul_reference_distance_sum_le (fs : List ℝ[X])
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (fs.zipWith (fun f g => (f.natDegree : ℝ) * rootDistance f g)
      (fs.map fun f => orderedBellPolynomial f.natDegree)).sum ≤
        (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hb := rootDistance_le_degree_mul_sub (hf f (by simp))
      (isRealRootedIn_orderedBellPolynomial f.natDegree)
      (by rw [orderedBellPolynomial_natDegree])
    have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) f.natDegree)
    have ht := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    nlinarith

/-- The ordered Bell reference estimate in a division-free form, including constant-only lists. -/
theorem rootDistance_diamondProductList_orderedBell_mul_le {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    ((fs.map natDegree).sum : ℝ) *
        rootDistance (diamondProductList fs) (orderedBellPolynomial (fs.map natDegree).sum) ≤
      (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum := by
  have hpair : List.Forall₂ (fun f g : ℝ[X] => f.natDegree = g.natDegree) fs
      (fs.map fun f => orderedBellPolynomial f.natDegree) := by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr (fun f _ => (orderedBellPolynomial_natDegree _).symm)
  have hg : ∀ g ∈ fs.map (fun f => orderedBellPolynomial f.natDegree),
      IsRealRootedIn (Icc (-1 : ℝ) 0) g := by
    intro g hm
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hm
    exact isRealRootedIn_orderedBellPolynomial _
  have he := rootDistance_diamondProductList_mul_le hpair hf hg
  have href : fs.map (fun f => orderedBellPolynomial (R := ℝ) f.natDegree) =
      (fs.map natDegree).map (fun d => orderedBellPolynomial d) := by
    simp only [List.map_map, Function.comp_def]
  rw [href, diamondProductList_orderedBellPolynomial] at he
  have hb := degree_mul_reference_distance_sum_le fs hf
  rw [href] at hb
  exact he.trans hb

/-- The universal finite normalized root-distance comparison with `B_N`, with the exact
sum-of-squared-degrees normalization and with constant factors allowed. -/
theorem rootDistance_diamondProductList_orderedBell_div_le {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hN : (fs.map natDegree).sum ≠ 0) :
    rootDistance (diamondProductList fs) (orderedBellPolynomial (fs.map natDegree).sum) /
        (fs.map natDegree).sum ≤
      (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum / ((fs.map natDegree).sum : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [div_le_div_iff₀ hp (sq_pos_of_pos hp)]
  have h := rootDistance_diamondProductList_orderedBell_mul_le hf
  nlinarith

/-- The sum-of-squared-degrees error is at most the largest permitted factor degree over `N`. -/
theorem sum_degree_sq_div_le {fs : List ℝ[X]} {D : ℕ}
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (hN : (fs.map natDegree).sum ≠ 0) :
    (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum / ((fs.map natDegree).sum : ℝ) ^ 2 ≤
      (D : ℝ) / (fs.map natDegree).sum := by
  have hb : (fs.map fun f => (f.natDegree : ℝ) ^ 2).sum ≤
      D * ((fs.map natDegree).sum : ℝ) := by
    clear hN
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have ht := ih (fun g hg => hD g (List.mem_cons_of_mem _ hg))
      have hd : (f.natDegree : ℝ) ≤ D := by exact_mod_cast hD f (by simp)
      have hm := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) f.natDegree)
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      nlinarith
  have hp : (0 : ℝ) < (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  nlinarith

end RealRooted
