/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Toeplitz.BandedLower
public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedLimits
import RealRooted.Toeplitz.BandedDominance
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Limiting spectra at simple-root parameters of primitive bands

The lower inclusion in `BandedLower` and the generic upper inclusion identify
the zero-limit set at simple-root parameters of symbols whose band exponents
have gcd one. A nonreal tie for a real symbol then forces every sufficiently
late characteristic polynomial to fail to split over the reals.
This is partial progress on the general-band extension in issue #2529:
root-collision parameters and nonprimitive symbols are not covered here.

The full spectral target is P. Schmidt and F. Spitzer, *The Toeplitz matrices
of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). The results here are preparatory or restricted as stated.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- Coefficient maps commute with finite sections of a general banded symbol. -/
theorem laurentSection_bandedSymbol_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (Q : R[X]) (r n : ℕ) :
    laurentSection (bandedSymbol (Q.map f) r) n =
      (laurentSection (bandedSymbol Q r) n).map f := by
  ext i j
  simp only [laurentSection, bandedSymbol, Matrix.map_apply, coeff_map]
  split_ifs
  · exact (map_zero f).symm
  · rfl

/-- A strict central gap excludes late zeros near a simple-root parameter of
any general band, independently of a common divisor in the band exponents. -/
theorem eventually_ne_zero_bandedSymbol_of_modulus_gap {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ) (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t ≠ 0 := by
  apply eventually_ne_zero_bandedSymbol_of_simple_roots Q hN hr (by lia) hQ t₀ w hinj hf
    (largestRootSubset r s) (card_largestRootSubset r s)
  intro i hi j hj
  rw [mem_largestRootSubset] at hi hj
  exact (hmono (show i ≤ (⟨r - 1, by lia⟩ : Fin (r + s)) by
    change i.val ≤ r - 1; lia)).trans_lt
    (hgap.trans_le (hmono (show (⟨r, by lia⟩ : Fin (r + s)) ≤ j by
      change r ≤ j.val; lia)))

/-- At every simple-root parameter of a primitive general band, the liminf
zero-limit condition is exactly the central modulus tie. -/
theorem isLimitOfZeros_bandedSymbol_iff_of_coprime {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id)) (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ ↔
      ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  constructor
  · intro hlim
    by_contra htie
    have hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖ :=
      lt_of_le_of_ne (hmono (by change r - 1 ≤ r; lia)) htie
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_bandedSymbol_of_modulus_gap Q hN hr hs
      hQ t₀ w hinj hf hmono hgap
    obtain ⟨n, hn, t, ht, hzero⟩ := (he.and (hlim δ hδ)).exists
    exact hn t ht hzero
  · exact isLimitOfZeros_bandedSymbol_of_modulus_tie Q hN hr hs hQ hprim t₀ w hinj hf hmono

/-- At simple-root parameters of primitive bands, subsequential zero limits
are exactly the same central modulus ties as liminf zero limits. -/
theorem frequently_isRoot_bandedSymbol_iff_of_coprime {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id)) (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    (∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t = 0) ↔
      ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  constructor
  · intro hlim
    by_contra htie
    have hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖ :=
      lt_of_le_of_ne (hmono (by change r - 1 ≤ r; lia)) htie
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_bandedSymbol_of_modulus_gap Q hN hr hs
      hQ t₀ w hinj hf hmono hgap
    obtain ⟨n, ⟨t, ht, hzero⟩, hn⟩ := ((hlim δ hδ).and_eventually he).exists
    exact hn t ht hzero
  · intro htie δ hδ
    exact (isLimitOfZeros_bandedSymbol_of_modulus_tie Q hN hr hs hQ hprim t₀ w hinj hf
      hmono htie δ hδ).frequently

/-- A nonreal central tie at a simple-root parameter of a real primitive band
forces all sufficiently late characteristic polynomials to be nonsplit. -/
theorem eventually_not_splits_bandedSymbol_of_coprime {r s : ℕ} (Q : ℝ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id)) {t₀ : ℂ} (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q.map Complex.ofRealHom - C t₀ * X ^ r =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖) (him : t₀.im ≠ 0) :
    ∀ᶠ n in atTop, ¬(laurentSection (bandedSymbol Q r) n).charpoly.Splits := by
  have hN' : (Q.map Complex.ofRealHom).natDegree = r + s := by
    rwa [natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hQ' : (Q.map Complex.ofRealHom).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero Complex.ofRealHom).mpr hQ
  have hprim' : Nat.Coprime r ((Q.map Complex.ofRealHom).support.gcd id) := by
    rwa [support_map_of_injective Q Complex.ofReal_injective]
  have hlim := isLimitOfZeros_bandedSymbol_of_modulus_tie (Q.map Complex.ofRealHom)
    hN' hr hs hQ' hprim' t₀ w hinj hf hmono htie
  have hmap (n : ℕ) :
      (laurentSection (bandedSymbol (Q.map Complex.ofRealHom) r) n).charpoly =
        ((laurentSection (bandedSymbol Q r) n).charpoly).map Complex.ofRealHom := by
    rw [laurentSection_bandedSymbol_map, Matrix.charpoly_map]
  simp_rw [hmap] at hlim
  exact RealRooted.eventually_not_splits_of_nonreal_limit him
    (Filter.Eventually.of_forall fun n => (Matrix.charpoly_monic _).ne_zero) hlim

end RealRooted.Toeplitz
