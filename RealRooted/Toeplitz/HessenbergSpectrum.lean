/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.HessenbergTie
public import RealRooted.Toeplitz.HessenbergSeries
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.LinearAlgebra.Lagrange
import RealRooted.Toeplitz.HessenbergLimits
import RealRooted.Toeplitz.HessenbergCollisions
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# The Schmidt--Spitzer theorem for normalized Hessenberg symbols

For `Q(0) = 1` and `deg Q ≥ 2`, the liminf and limsup zero limits of the finite Toeplitz
characteristic polynomials coincide with the smallest-modulus tie locus of `Q(z) - t z`,
counting multiplicities. All root-collision parameters are included. This completes stage 1
of RealRooted issue #2529, using the BKW theorem and approximation by simple-root ties.
The target is the normalized Hessenberg case of P. Schmidt and F. Spitzer,
*The Toeplitz matrices of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960),
15–38, Theorem 1 (p. 20).

-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- The normalized Hessenberg Schmidt--Spitzer theorem at every parameter, including all
root collisions: the liminf zero-limit set is exactly the smallest-modulus tie locus. -/
theorem isLimitOfZeros_iff_hessenbergModulusTie (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) (t₀ : ℂ) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ ↔
      HessenbergModulusTie Q t₀ := by
  constructor
  · intro hlim
    by_contra htie
    obtain ⟨w, hw, hd, hmin⟩ := exists_hessenberg_isolated_root Q hQ hdeg htie
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_hessenbergSymbol_of_isolated_root Q hQ hdeg
      hw hd (fun z hz hzw => hmin z (by
        simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hz) hzw)
    obtain ⟨n, hn, t, ht, hzero⟩ := (he.and (hlim δ hδ)).exists
    exact hn t ht hzero
  · exact HessenbergModulusTie.isLimitOfZeros Q hQ hdeg

/-- The subsequential (limsup) zero-limit set of normalized Hessenberg sections is the
same smallest-modulus tie locus, with no exceptional parameters. -/
theorem frequently_isRoot_iff_hessenbergModulusTie (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) (t₀ : ℂ) :
    (∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
      (laurentSection (hessenbergSymbol Q) n).charpoly.eval t = 0) ↔
      HessenbergModulusTie Q t₀ := by
  constructor
  · intro hlim
    by_contra htie
    obtain ⟨w, hw, hd, hmin⟩ := exists_hessenberg_isolated_root Q hQ hdeg htie
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_hessenbergSymbol_of_isolated_root Q hQ hdeg
      hw hd (fun z hz hzw => hmin z (by
        simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hz) hzw)
    obtain ⟨n, ⟨t, ht, hzero⟩, hn⟩ := ((hlim δ hδ).and_eventually he).exists
    exact hn t ht hzero
  · intro htie δ hδ
    exact (HessenbergModulusTie.isLimitOfZeros Q hQ hdeg htie δ hδ).frequently

/-- Liminf and limsup zero limits agree globally for normalized Hessenberg symbols. -/
theorem isLimitOfZeros_iff_frequently_hessenbergSymbol (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) (t₀ : ℂ) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ ↔
      ∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
        (laurentSection (hessenbergSymbol Q) n).charpoly.eval t = 0 :=
  (isLimitOfZeros_iff_hessenbergModulusTie Q hQ hdeg t₀).trans
    (frequently_isRoot_iff_hessenbergModulusTie Q hQ hdeg t₀).symm

/-- The factorization lists all inverse roots, with repetitions retained. -/
private theorem hessenberg_root_iff_mem_factorization {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (s : Finset ι) (w : ι → ℂ) {t a z : ℂ}
    (hf : Q - C t * X = C a * Lagrange.nodal s w) :
    Q.eval z = t * z ↔ ∃ i ∈ s, z = w i := by
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (fun p : ℂ[X] => p.coeff 0) hf
    simp [h, hQ] at he
  rw [← sub_eq_zero]
  have he : Q.eval z - t * z = (Q - C t * X).eval z := by
    simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [he, hf, eval_mul, eval_C, mul_eq_zero]
  simp only [ha, false_or, Lagrange.eval_nodal, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- The derivative vanishes at a listed inverse root precisely when another label repeats it. -/
private theorem hessenberg_derivative_eq_zero_iff {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (s : Finset ι) (w : ι → ℂ) {t a : ℂ}
    (hf : Q - C t * X = C a * Lagrange.nodal s w) {i : ι} (hi : i ∈ s) :
    (Q - C t * X).derivative.eval (w i) = 0 ↔
      ∃ j ∈ s, j ≠ i ∧ w i = w j := by
  classical
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (fun p : ℂ[X] => p.coeff 0) hf
    simp [h, hQ] at he
  rw [hf, derivative_C_mul, eval_mul, eval_C, mul_eq_zero]
  simp only [ha, false_or, Lagrange.eval_nodal_derivative_eval_node_eq hi,
    Lagrange.eval_nodal, Finset.prod_eq_zero_iff, Finset.mem_erase, sub_eq_zero]
  grind

/-- The multiplicity-sensitive predicate is exactly a tie between two labels in any
complete inverse-root factorization. Injectivity is not required. -/
theorem hessenbergModulusTie_iff_of_factorization {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (s : Finset ι) (w : ι → ℂ) {t a : ℂ}
    (hf : Q - C t * X = C a * Lagrange.nodal s w) :
    HessenbergModulusTie Q t ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ := by
  have hroot (z : ℂ) : Q.eval z = t * z ↔ ∃ i ∈ s, z = w i :=
    hessenberg_root_iff_mem_factorization Q hQ s w hf
  constructor
  · rintro ⟨z, hz, hmin, hztie⟩
    obtain ⟨i, hi, rfl⟩ := (hroot z).mp hz
    have hmini : ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ :=
      fun k hk => hmin (w k) ((hroot (w k)).mpr ⟨k, hk, rfl⟩)
    rcases hztie with hd | ⟨v, hv, hvi, hvnorm⟩
    · obtain ⟨j, hj, hji, hij⟩ := (hessenberg_derivative_eq_zero_iff Q hQ s w hf hi).mp hd
      exact ⟨i, hi, j, hj, hji.symm, congrArg norm hij, hmini⟩
    · obtain ⟨j, hj, rfl⟩ := (hroot v).mp hv
      exact ⟨i, hi, j, hj, fun he => hvi (congrArg w he.symm), hvnorm.symm, hmini⟩
  · rintro ⟨i, hi, j, hj, hij, heq, hmin⟩
    refine ⟨w i, (hroot (w i)).mpr ⟨i, hi, rfl⟩, ?_, ?_⟩
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := (hroot z).mp hz
      exact hmin k hk
    · by_cases hw : w i = w j
      · exact Or.inl ((hessenberg_derivative_eq_zero_iff Q hQ s w hf hi).mpr
          ⟨j, hj, hij.symm, hw⟩)
      · exact Or.inr ⟨w j, (hroot (w j)).mpr ⟨j, hj, rfl⟩, Ne.symm hw, heq.symm⟩

/-- The normalized Hessenberg Schmidt--Spitzer theorem stated using a complete list of
inverse roots, counted with multiplicity. There are no exceptional parameter hypotheses. -/
theorem isLimitOfZeros_hessenbergSymbol_iff_of_factorization {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ :=
  (isLimitOfZeros_iff_hessenbergModulusTie Q hQ hdeg t₀).trans
    (hessenbergModulusTie_iff_of_factorization Q hQ s w hf)

/-- A nonreal smallest-modulus tie for a real normalized Hessenberg symbol forces every
sufficiently late characteristic polynomial to fail to split over the reals. Root collisions
are included. -/
theorem eventually_not_splits_of_hessenbergModulusTie (Q : ℝ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ : ℂ}
    (htie : HessenbergModulusTie (Q.map Complex.ofRealHom) t₀) (him : t₀.im ≠ 0) :
    ∀ᶠ n in atTop, ¬(laurentSection (hessenbergSymbol Q) n).charpoly.Splits := by
  have hQ' : (Q.map Complex.ofRealHom).coeff 0 = 1 := by simp [hQ]
  have hdeg' : 2 ≤ (Q.map Complex.ofRealHom).natDegree := by
    simpa only [Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective] using hdeg
  have hlim := HessenbergModulusTie.isLimitOfZeros (Q.map Complex.ofRealHom) hQ' hdeg' htie
  have hmap (n : ℕ) :
      (laurentSection (hessenbergSymbol (Q.map Complex.ofRealHom)) n).charpoly =
        ((laurentSection (hessenbergSymbol Q) n).charpoly).map Complex.ofRealHom := by
    rw [laurentSection_hessenbergSymbol_map, Matrix.charpoly_map]
  simp_rw [hmap] at hlim
  exact RealRooted.eventually_not_splits_of_nonreal_limit him
    (Filter.Eventually.of_forall fun n => (Matrix.charpoly_monic _).ne_zero) hlim

end RealRooted.Toeplitz
