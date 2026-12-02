module

import RealRooted.DerivativeProduct.Diamond
public import RealRooted.Transforms.BrandenE.Inverse
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import RealRooted.DerivativeProduct.IntervalClosure
import Mathlib.Tactic

/-!
# Higher derivative recurrences for diamond powers

The product powers of a kernel rooted in `[-1, 0]` remain in that interval. Their defining
recurrence has differential order at most the degree of the kernel, and their exact degree
and leading coefficient follow from the `E`-transform product identity.

Source: P. Brändén, *On linear transformations preserving the Pólya frequency property*,
Theorem 3.13 and the product identity in Section 4; RealRooted issue #2363.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The `E` transform preserves the degree of every nonzero real polynomial. -/
theorem natDegree_brandenE {p : ℝ[X]} (hp : p ≠ 0) :
    (brandenE p).natDegree = p.natDegree :=
  basisTransform_natDegree_eq orderedBellPolynomial_natDegree orderedBellPolynomial_ne_zero hp

/-- The top coefficient of the `E` transform is multiplied by the degree factorial. -/
theorem leadingCoeff_brandenE {p : ℝ[X]} (hp : p ≠ 0) :
    (brandenE p).leadingCoeff = p.leadingCoeff * (p.natDegree.factorial : ℝ) := by
  rw [leadingCoeff, natDegree_brandenE hp]
  change (basisTransform orderedBellPolynomial p).coeff p.natDegree = _
  rw [coeff_basisTransform, Polynomial.sum_def,
    Finset.sum_eq_single_of_mem p.natDegree (natDegree_mem_support_of_ne_zero hp)]
  · rw [coeff_natDegree, coeff_orderedBellPolynomial_self]
  · intro k hk hkn
    rw [coeff_eq_zero_of_natDegree_lt (p := orderedBellPolynomial k) (by
      rw [orderedBellPolynomial_natDegree]
      exact lt_of_le_of_ne (le_natDegree_of_mem_supp k hk) hkn), mul_zero]

/-- A diamond product of nonzero polynomials is nonzero, without root hypotheses. -/
theorem betaProduct_one_ne_zero {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    betaProduct 1 f g ≠ 0 :=
  derivProduct_ne_zero natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hf hg

/-- The degree of a nonzero diamond product is the sum of the input degrees. -/
theorem natDegree_betaProduct_one {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (betaProduct 1 f g).natDegree = f.natDegree + g.natDegree :=
  natDegree_derivProduct natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hf hg

/-- Left diamond multiplication by a nonzero kernel is injective. -/
theorem betaProduct_one_injective {g : ℝ[X]} (hg : g ≠ 0) :
    Function.Injective (betaProduct 1 g) := by
  intro p q hpq
  have hpre : brandenEPreimage g ≠ 0 := fun h => hg (by
    rw [← brandenE_preimage g, h]
    exact brandenE_zero)
  apply_fun brandenEPreimage at hpq
  simp only [betaProduct_one_eq_brandenE, brandenEPreimage_brandenE] at hpq
  simpa only [brandenE_preimage] using congrArg brandenE (mul_left_cancel₀ hpre hpq)

/-- Diamond powers are `E` applied to ordinary powers of the inverse image of the kernel. -/
theorem derivProductPow_betaCoeff_one_eq_brandenE (g : ℝ[X]) (n : ℕ) :
    derivProductPow (X * (X + 1)) (betaCoeff 1) g n =
      brandenE (brandenEPreimage g ^ n) := by
  induction n with
  | zero =>
    rw [derivProductPow_zero, pow_zero, ← betaTransform_one_eq_brandenE, betaTransform_one]
  | succ n ih =>
    rw [derivProductPow_succ, ih]
    change betaProduct 1 g (brandenE (brandenEPreimage g ^ n)) = _
    rw [betaProduct_one_eq_brandenE, brandenEPreimage_brandenE, pow_succ']

/-- Every diamond power of an interval kernel is nonzero and rooted in `[-1, 0]`. -/
theorem isRealRootedIn_derivProductPow_betaCoeff_one {g : ℝ[X]}
    (hg : IsRealRootedIn (Icc (-1) 0) g) (n : ℕ) :
    IsRealRootedIn (Icc (-1) 0)
      (derivProductPow (X * (X + 1)) (betaCoeff 1) g n) := by
  induction n with
  | zero => simpa only [derivProductPow_zero] using IsRealRootedIn.one
  | succ n ih =>
    rw [derivProductPow_succ]
    exact betaProduct_isRealRootedIn_Icc one_pos hg ih

/-- The `n`th diamond power of a nonzero degree-`d` kernel has degree `n * d`. -/
theorem natDegree_derivProductPow_betaCoeff_one {g : ℝ[X]} (hg : g ≠ 0) (n : ℕ) :
    (derivProductPow (X * (X + 1)) (betaCoeff 1) g n).natDegree = n * g.natDegree :=
  natDegree_derivProductPow natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hg n

/-- The exact leading coefficient of a diamond power, including nonzero constant kernels. -/
theorem leadingCoeff_derivProductPow_betaCoeff_one {g : ℝ[X]} (hg : g ≠ 0) (n : ℕ) :
    (derivProductPow (X * (X + 1)) (betaCoeff 1) g n).leadingCoeff =
      ((n * g.natDegree).factorial : ℝ) / (g.natDegree.factorial : ℝ) ^ n *
        g.leadingCoeff ^ n := by
  let p := brandenEPreimage g
  have hp : p ≠ 0 := fun h => hg (by
    rw [← brandenE_preimage g]
    change brandenE p = 0
    rw [h, brandenE_zero])
  have hpg : brandenE p = g := brandenE_preimage g
  have hd : p.natDegree = g.natDegree := by rw [← hpg, natDegree_brandenE hp]
  have hl : p.leadingCoeff * (g.natDegree.factorial : ℝ) = g.leadingCoeff := by
    rw [← hd, ← leadingCoeff_brandenE hp, hpg]
  rw [derivProductPow_betaCoeff_one_eq_brandenE, leadingCoeff_brandenE (pow_ne_zero n hp),
    leadingCoeff_pow, natDegree_pow, hd]
  have hfac : (g.natDegree.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hl, mul_pow]
  field_simp

/-- The finite higher derivative recurrence for the diamond powers. -/
theorem derivProductPow_betaCoeff_one_succ (g : ℝ[X]) (n : ℕ) :
    derivProductPow (X * (X + 1)) (betaCoeff 1) g (n + 1) =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        C (1 / (k.factorial : ℝ) ^ 2) * (X * (X + 1)) ^ k *
          (derivative^[k]) g *
            (derivative^[k]) (derivProductPow (X * (X + 1)) (betaCoeff 1) g n) := by
  rw [derivProductPow_succ]
  change betaProduct 1 g _ = _
  rw [betaProduct_one_eq, derivProduct]

/-- On the cap of degree at most `N`, a nonzero fixed diamond kernel has rank `N + 1`.
In particular there is no low-rank exception on any cap with `N ≥ 2`. -/
theorem finrank_range_diamond_degreeLT {g : ℝ[X]} (hg : g ≠ 0) (N : ℕ) :
    Module.finrank ℝ (LinearMap.range
      ((derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g).comp
        (degreeLT ℝ (N + 1)).subtype)) = N + 1 := by
  have hinj : Function.Injective
      ((derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g).comp
        (degreeLT ℝ (N + 1)).subtype) :=
    (betaProduct_one_injective hg).comp Subtype.val_injective
  rw [LinearMap.finrank_range_of_inj hinj]
  exact (degreeLTEquiv ℝ (N + 1)).finrank_eq.trans (by simp)

/-- A recurrence with the diamond coefficients and initial row one has exactly the canonical
diamond powers as its rows. This supplies a structural recurrence-recognition theorem. -/
theorem eq_derivProductPow_of_diamond_recurrence {Q : ℕ → ℝ[X]} {g : ℝ[X]}
    (h0 : Q 0 = 1)
    (hrec : ∀ n : ℕ, Q (n + 1) = ∑ k ∈ Finset.range (g.natDegree + 1),
      C (1 / (k.factorial : ℝ) ^ 2) * (X * (X + 1)) ^ k *
        (derivative^[k]) g * (derivative^[k]) (Q n)) (n : ℕ) :
    Q n = derivProductPow (X * (X + 1)) (betaCoeff 1) g n := by
  induction n with
  | zero => simpa only [derivProductPow_zero] using h0
  | succ n ih => rw [hrec, ih, derivProductPow_betaCoeff_one_succ]

/-- The higher derivative recurrence recognized as diamond multiplication has nonzero
interval-rooted rows, degree `n * deg g`, and the exact factorial leading coefficient. -/
theorem isRealRootedIn_diamond_recurrence {Q : ℕ → ℝ[X]} {g : ℝ[X]}
    (hg : IsRealRootedIn (Icc (-1) 0) g) (h0 : Q 0 = 1)
    (hrec : ∀ n : ℕ, Q (n + 1) = ∑ k ∈ Finset.range (g.natDegree + 1),
      C (1 / (k.factorial : ℝ) ^ 2) * (X * (X + 1)) ^ k *
        (derivative^[k]) g * (derivative^[k]) (Q n)) (n : ℕ) :
    IsRealRootedIn (Icc (-1) 0) (Q n) ∧ (Q n).natDegree = n * g.natDegree ∧
      (Q n).leadingCoeff = ((n * g.natDegree).factorial : ℝ) /
        (g.natDegree.factorial : ℝ) ^ n * g.leadingCoeff ^ n := by
  rw [eq_derivProductPow_of_diamond_recurrence h0 hrec]
  exact ⟨isRealRootedIn_derivProductPow_betaCoeff_one hg n,
    natDegree_derivProductPow_betaCoeff_one hg.ne_zero n,
    leadingCoeff_derivProductPow_betaCoeff_one hg.ne_zero n⟩

end RealRooted
