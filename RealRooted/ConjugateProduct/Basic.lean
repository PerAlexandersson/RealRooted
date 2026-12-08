/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.ByContra

/-!
# Conjugate products of polynomial roots

The root-multiset construction in Section 1 of RealRooted issue #2708:
https://github.com/PerAlexandersson/RealRooted/issues/2708.
Roots and all ordered pairs retain algebraic multiplicity, including at zero.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Polynomial

/-- The ordered conjugate products of the roots, with algebraic multiplicity. -/
def conjugateProducts (f : ℂ[X]) : Multiset ℂ :=
  (f.roots ×ˢ f.roots).map fun p => p.1 * conj p.2

/-- The monic polynomial whose roots are all ordered conjugate products. -/
def conjugateProduct (f : ℂ[X]) : ℂ[X] :=
  ofMultiset f.conjugateProducts

/-- The maximum root modulus, with value zero for an empty root multiset. -/
def rootRadius (f : ℂ[X]) : ℝ :=
  ((f.roots.toFinset.sup (fun z => ‖z‖₊) : NNReal) : ℝ)

/-- The conjugate-product polynomial is monic, including for constant inputs. -/
theorem monic_conjugateProduct (f : ℂ[X]) : f.conjugateProduct.Monic :=
  monic_multisetProd_X_sub_C _

/-- The complex roots are exactly the ordered conjugate products. -/
theorem roots_conjugateProduct (f : ℂ[X]) :
    f.conjugateProduct.roots = f.conjugateProducts :=
  roots_ofMultiset _

/-- The degree of the conjugate-product polynomial is the square of the degree. -/
theorem natDegree_conjugateProduct (f : ℂ[X]) :
    f.conjugateProduct.natDegree = f.natDegree ^ 2 := by
  rw [conjugateProduct, ofMultiset_apply, natDegree_multiset_prod_X_sub_C_eq_card,
    conjugateProducts, Multiset.card_map, Multiset.card_product,
    ← (IsAlgClosed.splits f).natDegree_eq_card_roots, pow_two]

/-- Swapping the ordered pair conjugates its product. -/
theorem map_conj_conjugateProducts (f : ℂ[X]) :
    f.conjugateProducts.map (starRingEnd ℂ) = f.conjugateProducts := by
  have h := Multiset.map_swap_product f.roots f.roots
  have he := congrArg (Multiset.map fun p : ℂ × ℂ => p.1 * conj p.2) h
  simpa only [conjugateProducts, Multiset.map_map, Function.comp_def, map_mul,
    starRingEnd_apply, star_star, Prod.swap, mul_comm] using he

/-- Conjugation fixes the conjugate-product polynomial. -/
theorem map_conj_conjugateProduct (f : ℂ[X]) :
    f.conjugateProduct.map (starRingEnd ℂ) = f.conjugateProduct := by
  change ((f.conjugateProducts.map fun z => X - C z).prod).map (starRingEnd ℂ) = _
  simp only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.map_sub, map_X, map_C]
  have h := congrArg (fun s : Multiset ℂ => (s.map fun z => X - C z).prod)
    (map_conj_conjugateProducts f)
  simpa only [conjugateProduct, ofMultiset_apply, Multiset.map_map, Function.comp_def] using h

/-- Every coefficient of the conjugate-product polynomial is real. -/
theorem conjugateProduct_coeff_im (f : ℂ[X]) (n : ℕ) :
    (f.conjugateProduct.coeff n).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  exact (coeff_map (starRingEnd ℂ) n).symm.trans
    (congrArg (fun p : ℂ[X] => p.coeff n) (map_conj_conjugateProduct f))

/-- Root radii are nonnegative, also when the root multiset is empty. -/
theorem rootRadius_nonneg (f : ℂ[X]) : 0 ≤ f.rootRadius :=
  NNReal.coe_nonneg _

/-- Every root modulus is bounded by the root radius. -/
theorem norm_le_rootRadius {f : ℂ[X]} {z : ℂ} (hz : z ∈ f.roots) :
    ‖z‖ ≤ f.rootRadius :=
  Finset.le_sup (f := fun z : ℂ => ‖z‖₊) (Multiset.mem_toFinset.mpr hz)

/-- A nonconstant polynomial has a root attaining its root radius. -/
theorem exists_norm_eq_rootRadius {f : ℂ[X]} (hd : f.natDegree ≠ 0) :
    ∃ z ∈ f.roots, ‖z‖ = f.rootRadius := by
  have hs : f.roots.toFinset.Nonempty := by
    by_contra h
    have he : f.roots = 0 := by
      simpa only [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] using h
    apply hd
    rw [(IsAlgClosed.splits f).natDegree_eq_card_roots, he, Multiset.card_zero]
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup f.roots.toFinset hs (fun z => ‖z‖₊)
  exact ⟨z, Multiset.mem_toFinset.mp hz, congrArg (fun r : NNReal => (r : ℝ)) he.symm⟩

/-- Every conjugate-product root has modulus at most the squared root radius. -/
theorem norm_le_sq_rootRadius {f : ℂ[X]} {z : ℂ}
    (hz : f.conjugateProduct.IsRoot z) : ‖z‖ ≤ f.rootRadius ^ 2 := by
  have hm := (mem_roots (monic_conjugateProduct f).ne_zero).mpr hz
  rw [roots_conjugateProduct, conjugateProducts, Multiset.mem_map] at hm
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hm
  rw [Multiset.mem_product] at hab
  simp only [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_le_rootRadius hab.1) (norm_le_rootRadius hab.2)
    (norm_nonneg _) (rootRadius_nonneg _)).trans_eq (pow_two _).symm

/-- The squared root radius is the largest real root of the conjugate product. -/
theorem isGreatest_real_roots_conjugateProduct {f : ℂ[X]} (hd : f.natDegree ≠ 0) :
    IsGreatest {r : ℝ | f.conjugateProduct.IsRoot (r : ℂ)} (f.rootRadius ^ 2) := by
  obtain ⟨z, hz, he⟩ := exists_norm_eq_rootRadius hd
  constructor
  · apply (mem_roots (monic_conjugateProduct f).ne_zero).mp
    rw [roots_conjugateProduct, conjugateProducts, Multiset.mem_map]
    exact ⟨(z, z), Multiset.mem_product.mpr ⟨hz, hz⟩, by
      simpa only [Complex.ofReal_pow, he] using Complex.mul_conj' z⟩
  · intro r hr
    exact (le_abs_self r).trans (by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_le_sq_rootRadius hr)

end Polynomial
