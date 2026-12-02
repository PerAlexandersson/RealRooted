/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import RealRooted.Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import RealRooted.RootVieta.Newton
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic.LinearCombination

/-!
# Newton sums of the conjugate-product polynomial

The Newton-sum construction of Section 2 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
The Newton sums are squared moduli of the original power sums.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Polynomial

/-- Newton's recursive coefficient construction over a field. It uses only field
operations and finite sums and can therefore be evaluated over exact fields. -/
noncomputable def coefficientFromNewtonSums {K : Type*} [Field K] (μ : ℕ → K) (k : ℕ) : K :=
  if k = 0 then 1 else
    -(μ k + ∑ a ∈ ((Finset.HasAntidiagonal.antidiagonal k).filter
      (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k)).attach,
        coefficientFromNewtonSums μ a.val.1 * μ a.val.2) / (k : K)
termination_by k
decreasing_by
  exact (Set.mem_Ioo.mp (Finset.mem_filter.mp a.property).2).2

/-- The polynomial of prescribed degree reconstructed from its Newton sums. -/
noncomputable def polynomialFromNewtonSums {K : Type*} [Field K] (D : ℕ) (μ : ℕ → K) : K[X] :=
  ∑ i ∈ Finset.range (D + 1), monomial i (coefficientFromNewtonSums μ (D - i))

/-- The Newton sums of the conjugate product are squared moduli of the original
Newton sums; this includes the zeroth Newton sum. -/
theorem powerSum_roots_conjugateProduct (f : ℂ[X]) (k : ℕ) :
    f.conjugateProduct.roots.powerSum k = (↑(‖f.roots.powerSum k‖ ^ 2) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', roots_conjugateProduct, conjugateProducts,
    Multiset.powerSum, Multiset.map_map]
  change ((f.roots.bind fun a => f.roots.map (Prod.mk a)).map
    (fun p : ℂ × ℂ => (p.1 * conj p.2) ^ k)).sum = _
  rw [Multiset.map_bind, Multiset.sum_bind]
  simp only [Multiset.map_map, Function.comp_def, mul_pow]
  simp_rw [Multiset.sum_map_mul_left]
  rw [Multiset.sum_map_mul_right]
  congr 1
  rw [Multiset.powerSum, map_multiset_sum]
  simp only [Multiset.map_map, Function.comp_def, map_pow]

/-- Newton's recurrence determines the high coefficients of the conjugate product
from the squared moduli of the original Newton sums. -/
theorem conjugateProduct_coeff_newton (f : ℂ[X]) (k : ℕ) (hk : 0 < k)
    (hkd : k ≤ f.natDegree ^ 2) :
    (k : ℂ) * f.conjugateProduct.coeff (f.natDegree ^ 2 - k) =
      -(↑(‖f.roots.powerSum k‖ ^ 2) : ℂ) -
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          f.conjugateProduct.coeff (f.natDegree ^ 2 - a.1) *
            (↑(‖f.roots.powerSum a.2‖ ^ 2) : ℂ) := by
  have h := RealRooted.RootVieta.leadingCoeff_mul_roots_powerSum
    (IsAlgClosed.splits f.conjugateProduct) (monic_conjugateProduct f).ne_zero k hk
    (by simpa only [natDegree_conjugateProduct] using hkd)
  simp only [(monic_conjugateProduct f).leadingCoeff, one_mul,
    natDegree_conjugateProduct, powerSum_roots_conjugateProduct] at h
  linear_combination h

/-- Newton reconstruction recovers every high coefficient of the conjugate product. -/
theorem coefficientFromNewtonSums_conjugateProduct (f : ℂ[X]) (k : ℕ)
    (hk : k ≤ f.natDegree ^ 2) :
    coefficientFromNewtonSums (fun j => (↑(‖f.roots.powerSum j‖ ^ 2) : ℂ)) k =
      f.conjugateProduct.coeff (f.natDegree ^ 2 - k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst k
      rw [coefficientFromNewtonSums, ite_eq_left rfl, Nat.sub_zero,
        ← natDegree_conjugateProduct, coeff_natDegree, (monic_conjugateProduct f).leadingCoeff]
    · rw [coefficientFromNewtonSums, ite_eq_right hk0]
      have hsum :
          (∑ a ∈ ((Finset.HasAntidiagonal.antidiagonal k).filter
            (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k)).attach,
              coefficientFromNewtonSums
                (fun j => (↑(‖f.roots.powerSum j‖ ^ 2) : ℂ)) a.val.1 *
                  (↑(‖f.roots.powerSum a.val.2‖ ^ 2) : ℂ)) =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
            f.conjugateProduct.coeff (f.natDegree ^ 2 - a.1) *
              (↑(‖f.roots.powerSum a.2‖ ^ 2) : ℂ) := by
        calc
          _ = ∑ a ∈ ((Finset.HasAntidiagonal.antidiagonal k).filter
              (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k)).attach,
                f.conjugateProduct.coeff (f.natDegree ^ 2 - a.val.1) *
                  (↑(‖f.roots.powerSum a.val.2‖ ^ 2) : ℂ) := by
            apply Finset.sum_congr rfl
            intro a ha
            have halt := (Set.mem_Ioo.mp (Finset.mem_filter.mp a.property).2).2
            rw [ih a.val.1 halt (by lia)]
          _ = _ := Finset.sum_attach _ (fun a : ℕ × ℕ =>
            f.conjugateProduct.coeff (f.natDegree ^ 2 - a.1) *
              (↑(‖f.roots.powerSum a.2‖ ^ 2) : ℂ))
      rw [hsum]
      apply (div_eq_iff (Nat.cast_ne_zero.mpr hk0)).mpr
      have hrec := conjugateProduct_coeff_newton f k (by lia) hk
      linear_combination -hrec

/-- Executable Newton reconstruction equals the root-multiset conjugate product. -/
theorem polynomialFromNewtonSums_conjugateProduct (f : ℂ[X]) :
    polynomialFromNewtonSums (f.natDegree ^ 2)
      (fun j => (↑(‖f.roots.powerSum j‖ ^ 2) : ℂ)) = f.conjugateProduct := by
  rw [polynomialFromNewtonSums]
  conv_rhs => rw [f.conjugateProduct.as_sum_range]
  rw [natDegree_conjugateProduct]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ f.natDegree ^ 2 := by
    have := Finset.mem_range.mp hi
    lia
  rw [coefficientFromNewtonSums_conjugateProduct f _ (Nat.sub_le _ _),
    Nat.sub_sub_self hid]

end Polynomial
