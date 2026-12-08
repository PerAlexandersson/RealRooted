/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.HessenbergSeries
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import RealRooted.Toeplitz.HessenbergSpectrum
import RealRooted.Toeplitz.HessenbergLimits
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Schmidt--Spitzer for arbitrary Hessenberg symbols

A geometric change of the Laurent variable normalizes every nonzero coefficient
of `z⁻¹` to one. Diagonal similarity preserves all finite-section characteristic
polynomials, and a common nonzero scale preserves the inverse-root modulus ties.
Consequently the normalized theorem gives both notions of zero limit, including
root collisions, for every Hessenberg symbol `Q(z) / z` with `Q(0) ≠ 0`.

This completes the Hessenberg stage of issue #2529 without a normalization
hypothesis. The general-band collision and nonprimitive cases remain separate.
The target is the `r = 1` case of P. Schmidt and F. Spitzer, *The Toeplitz
matrices of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). Their geometric diagonal similarity is on p. 19; here it
holds over any field by the existing Laurent-section API.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- A geometric change of the inverse variable preserves every Hessenberg
finite-section characteristic polynomial. -/
theorem charpoly_hessenbergSymbol_comp {K : Type*} [Field K] (Q : K[X])
    (a : K) (ha : a ≠ 0) (n : ℕ) :
    (laurentSection (hessenbergSymbol (C a⁻¹ * Q.comp (C a * X))) n).charpoly =
      (laurentSection (hessenbergSymbol Q) n).charpoly := by
  have he : hessenbergSymbol (C a⁻¹ * Q.comp (C a * X)) =
      fun k => a ^ k * hessenbergSymbol Q k := by
    funext k
    simp only [hessenbergSymbol, coeff_C_mul, comp_C_mul_X_coeff]
    split_ifs with hk
    · simp only [mul_zero]
    · have hkn : 0 ≤ k + 1 := by lia
      have hp : a ^ (k + 1).toNat = a ^ k * a := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hkn, zpow_add₀ ha, zpow_one]
      rw [hp]
      field_simp
  rw [he, charpoly_laurentSection_geometric _ _ a ha]

/-- Geometric normalization rescales every inverse root, retaining repeated
labels at collision parameters. -/
private theorem hessenberg_normalized_factorization {ι : Type*} (Q : ℂ[X])
    (s : Finset ι) (w : ι → ℂ) (t a c : ℂ) (hc : c ≠ 0)
    (hf : Q - C t * X = C a * Lagrange.nodal s w) :
    C c⁻¹ * Q.comp (C c * X) - C t * X =
      C (c⁻¹ * a * c ^ s.card) * Lagrange.nodal s (fun i => w i / c) := by
  have hlin (i : ι) : (C c * X - C (w i) : ℂ[X]) =
      C c * (X - C (w i / c)) := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hc]
  have he := congrArg (fun p : ℂ[X] => C c⁻¹ * p.comp (C c * X)) hf
  simp only [sub_comp, mul_comp, C_comp, X_comp, Lagrange.nodal, prod_comp] at he
  simp_rw [hlin] at he
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow] at he
  calc
    C c⁻¹ * Q.comp (C c * X) - C t * X =
        C c⁻¹ * (Q.comp (C c * X) - C t * (C c * X)) := by
      have hcancel : C c⁻¹ * (C t * (C c * X)) = (C t * X : ℂ[X]) := by
        calc
          _ = C (c⁻¹ * t * c) * X := by simp only [map_mul]; ring
          _ = _ := by congr 1; field_simp
      rw [mul_sub, hcancel]
    _ = _ := by
      rw [he]
      simp only [map_mul, mul_assoc, Lagrange.nodal]

/-- Normalizing the constant coefficient of `Q` preserves polynomial degree. -/
private theorem hessenberg_normalized_data (Q : ℂ[X]) (hQ : Q.coeff 0 ≠ 0) :
    let P := C (Q.coeff 0)⁻¹ * Q.comp (C (Q.coeff 0) * X)
    P.coeff 0 = 1 ∧ P.natDegree = Q.natDegree := by
  constructor
  · simp only [coeff_C_mul, comp_C_mul_X_coeff, pow_zero, mul_one]
    exact inv_mul_cancel₀ hQ
  · rw [natDegree_C_mul (inv_ne_zero hQ), natDegree_comp,
      natDegree_C_mul_X _ hQ, mul_one]

/-- The Hessenberg Schmidt--Spitzer theorem without normalization: both
inclusions hold at every parameter, including all inverse-root collisions.
The factorization retains multiplicities, and imposes no branch hypotheses. -/
theorem isLimitOfZeros_hessenbergSymbol_iff_of_ne_zero {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 ≠ 0) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ := by
  let c := Q.coeff 0
  let P := C c⁻¹ * Q.comp (C c * X)
  have hc : c ≠ 0 := hQ
  have hP : P.coeff 0 = 1 := (hessenberg_normalized_data Q hQ).1
  have hd : 2 ≤ P.natDegree := by
    rw [(hessenberg_normalized_data Q hQ).2]
    exact hdeg
  have hlim := isLimitOfZeros_hessenbergSymbol_iff_of_factorization P hP hd s
    (fun i => w i / c) t₀ (c⁻¹ * a * c ^ s.card)
    (hessenberg_normalized_factorization Q s w t₀ a c hc hf)
  simp only [P, charpoly_hessenbergSymbol_comp Q c hc] at hlim
  simpa only [norm_div, div_left_inj₀ (norm_ne_zero_iff.mpr hc),
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr hc)] using hlim

/-- For every Hessenberg symbol with a nonzero coefficient of `z⁻¹`, liminf
and subsequential limsup zero limits coincide globally. -/
theorem isLimitOfZeros_iff_frequently_hessenbergSymbol_of_ne_zero
    (Q : ℂ[X]) (hQ : Q.coeff 0 ≠ 0) (hdeg : 2 ≤ Q.natDegree) (t₀ : ℂ) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ ↔
      ∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
        (laurentSection (hessenbergSymbol Q) n).charpoly.eval t = 0 := by
  let c := Q.coeff 0
  let P := C c⁻¹ * Q.comp (C c * X)
  have hc : c ≠ 0 := hQ
  have hP : P.coeff 0 = 1 := (hessenberg_normalized_data Q hQ).1
  have hd : 2 ≤ P.natDegree := by
    rw [(hessenberg_normalized_data Q hQ).2]
    exact hdeg
  have he := isLimitOfZeros_iff_frequently_hessenbergSymbol P hP hd t₀
  simpa only [P, charpoly_hessenbergSymbol_comp Q c hc] using he

/-- The limsup characterization for arbitrary Hessenberg symbols retains all
multiplicities and includes collision parameters. -/
theorem frequently_isRoot_hessenbergSymbol_iff_of_ne_zero {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 ≠ 0) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w) :
    (∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
      (laurentSection (hessenbergSymbol Q) n).charpoly.eval t = 0) ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ := by
  exact (isLimitOfZeros_iff_frequently_hessenbergSymbol_of_ne_zero Q hQ hdeg t₀).symm.trans
    (isLimitOfZeros_hessenbergSymbol_iff_of_ne_zero Q hQ hdeg s w t₀ a hf)

/-- A nonreal smallest-modulus tie for an arbitrary real Hessenberg symbol
forces every sufficiently late characteristic polynomial to be nonsplit.
Repeated inverse roots are allowed. -/
theorem eventually_not_splits_hessenbergSymbol_of_ne_zero {ι : Type*}
    (Q : ℝ[X]) (hQ : Q.coeff 0 ≠ 0) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) {t₀ a : ℂ}
    (hf : Q.map Complex.ofRealHom - C t₀ * X = C a * Lagrange.nodal s w)
    (htie : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖)
    (him : t₀.im ≠ 0) :
    ∀ᶠ n in atTop, ¬(laurentSection (hessenbergSymbol Q) n).charpoly.Splits := by
  have hQ' : (Q.map Complex.ofRealHom).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero Complex.ofRealHom).mpr hQ
  have hd : 2 ≤ (Q.map Complex.ofRealHom).natDegree := by
    simpa only [natDegree_map_eq_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective] using hdeg
  have hlim := (isLimitOfZeros_hessenbergSymbol_iff_of_ne_zero
    (Q.map Complex.ofRealHom) hQ' hd s w t₀ a hf).mpr htie
  have hmap (n : ℕ) :
      (laurentSection (hessenbergSymbol (Q.map Complex.ofRealHom)) n).charpoly =
        ((laurentSection (hessenbergSymbol Q) n).charpoly).map Complex.ofRealHom := by
    rw [laurentSection_hessenbergSymbol_map, Matrix.charpoly_map]
  simp_rw [hmap] at hlim
  exact RealRooted.eventually_not_splits_of_nonreal_limit him
    (Filter.Eventually.of_forall fun n => (Matrix.charpoly_monic _).ne_zero) hlim

end RealRooted.Toeplitz
