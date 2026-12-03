module

import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.RootSums
import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.DerivativeProduct.ProductPower
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Root sums of Poisson and diamond powers

The finite-product formulas specialize to repeated factors. For Poisson powers the root sum
has a quadratic degree correction, while for diamond powers the degree-weighted formula
leaves a linear correction. Source: RealRooted issue #2364, root-sum formulas.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem degreePairSum_replicate (g : ℝ[X]) (n : ℕ) :
    degreePairSum (List.replicate n g) =
      (g.natDegree : ℝ) ^ 2 * n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp only [List.replicate_zero, degreePairSum, Nat.cast_zero, mul_zero,
      zero_mul, zero_div]
  | succ n ih =>
    simp only [List.replicate_succ, degreePairSum, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem diamondPow_eq_list (g : ℝ[X]) (n : ℕ) :
    derivProductPow (X * (X + 1)) (betaCoeff 1) g n =
      diamondProductList (List.replicate n g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivProductPow_succ, ih, List.replicate_succ]; rfl

/-- The sum of the roots of a positive diamond power is
`σ(g) - deg(g) * (n - 1) / 2`, for any nonconstant interval kernel. -/
theorem roots_sum_diamondPow {g : ℝ[X]} (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g)
    (hd : g.natDegree ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (derivProductPow (X * (X + 1)) (betaCoeff 1) g n).roots.sum =
      g.roots.sum - g.natDegree * ((n : ℝ) - 1) / 2 := by
  have hf : ∀ f ∈ List.replicate n g, IsRealRootedIn (Icc (-1 : ℝ) 0) f := by
    intro f hf
    exact (List.eq_of_mem_replicate hf) ▸ hg
  have h := roots_sum_diamondProductList hf
  rw [degreePairSum_replicate] at h
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id] at h
  rw [diamondPow_eq_list]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdR : (g.natDegree : ℝ) ≠ 0 := by exact_mod_cast hd
  apply (mul_left_cancel₀ (mul_ne_zero hnR hdR))
  nlinarith [h]

namespace Poisson

private theorem starCPow_eq_list (g : ℝ[X]) (n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n =
      poissonProductList (List.replicate n g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivProductPow_succ, ih, List.replicate_succ]; rfl

/-- All Poisson powers of a nonpositive-rooted kernel remain nonpositive-rooted. -/
theorem isRealRootedIn_starCPow {g : ℝ[X]} (hg : IsRealRootedIn (Iic 0) g) (n : ℕ) :
    IsRealRootedIn (Iic 0)
      (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n) := by
  rw [starCPow_eq_list]
  exact isRealRootedIn_poissonProductList (fun _ hf => (List.eq_of_mem_replicate hf) ▸ hg)

/-- Poisson powers of a nonzero kernel have degree `n * deg(g)`, including the zeroth power. -/
theorem natDegree_starCPow {g : ℝ[X]} (hg : g ≠ 0) (n : ℕ) :
    (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).natDegree =
      n * g.natDegree := by
  rw [starCPow_eq_list, natDegree_poissonProductList
    (fun _ hf => (List.eq_of_mem_replicate hf) ▸ hg)]
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

/-- The Poisson root-sum formula `σ(R_n) = n σ(g) - d² n(n - 1)/2`, including `n = 0`
and constant nonzero kernels. -/
theorem roots_sum_starCPow {g : ℝ[X]} (hg : IsRealRootedIn (Iic 0) g) (n : ℕ) :
    (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).roots.sum =
      n * g.roots.sum - (g.natDegree : ℝ) ^ 2 * n * ((n : ℝ) - 1) / 2 := by
  rw [starCPow_eq_list, roots_sum_poissonProductList
    (fun _ hf => (List.eq_of_mem_replicate hf) ▸ hg), degreePairSum_replicate]
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-- The mean root of the `n`th Poisson power is `σ(g)/d - d(n - 1)/2`. -/
theorem roots_sum_div_natDegree_starCPow {g : ℝ[X]}
    (hg : IsRealRootedIn (Iic 0) g) (hd : g.natDegree ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).roots.sum /
      (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).natDegree =
        g.roots.sum / g.natDegree - g.natDegree * ((n : ℝ) - 1) / 2 := by
  rw [roots_sum_starCPow hg, natDegree_starCPow hg.ne_zero, Nat.cast_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdR : (g.natDegree : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp

end Poisson

end RealRooted
