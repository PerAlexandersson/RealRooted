/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedCollisionGap
import RealRooted.Toeplitz.BandedCollisionTie
import RealRooted.Toeplitz.BandedSpectrum
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# The Schmidt–Spitzer theorem for general bands

For a general band `Q - t X ^ r` of degree `r + s` with `Q.coeff 0 ≠ 0`, sort the roots
`w` of `Q - t₀ X ^ r` by increasing modulus. Then `t₀` is a limit of zeros of the finite
Toeplitz sections exactly when the central moduli tie, `‖w (r - 1)‖ = ‖w r‖`, and liminf
and subsequential zero limits agree. Unlike `BandedSpectrum`, no simplicity hypothesis is
imposed at `t₀`: root collisions are handled in `BandedCollisionGap` (upper exclusion)
and `BandedCollisionTie` (lower inclusion).

This is P. Schmidt and F. Spitzer, *The Toeplitz matrices of an arbitrary Laurent
polynomial*, Math. Scand. 8 (1960), 15–38, Theorem 1 (p. 20), in the root-modulus form
of RealRooted issue #2529.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- **Schmidt–Spitzer** for general bands: a parameter is a limit of zeros of the finite
sections exactly at a central modulus tie of the sorted roots, including root collisions. -/
theorem isLimitOfZeros_bandedSymbol_iff {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ ↔
      ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  refine ⟨fun hlim => by_contra fun htie => ?_,
    isLimitOfZeros_bandedSymbol_of_central_tie Q hN hr hs hQ t₀ w hf hmono⟩
  obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_bandedSymbol_of_central_gap Q hN hr hs hQ t₀ w hf
    hmono (lt_of_le_of_ne (hmono (Fin.mk_le_mk.2 (Nat.sub_le r 1))) htie)
  exact (he.and (hlim δ hδ)).exists.elim fun n ⟨hn, t, ht, hz⟩ => hn t ht hz

/-- Subsequential zero limits of general banded sections are exactly the central modulus
ties, including root collisions. -/
theorem frequently_isRoot_bandedSymbol_iff {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    (∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t = 0) ↔
      ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  refine ⟨fun hlim => by_contra fun htie => ?_, fun htie δ hδ =>
    (isLimitOfZeros_bandedSymbol_of_central_tie Q hN hr hs hQ t₀ w hf hmono htie δ
      hδ).frequently⟩
  obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_bandedSymbol_of_central_gap Q hN hr hs hQ t₀ w hf
    hmono (lt_of_le_of_ne (hmono (Fin.mk_le_mk.2 (Nat.sub_le r 1))) htie)
  exact ((hlim δ hδ).and_eventually he).exists.elim fun n ⟨⟨t, ht, hz⟩, hn⟩ => hn t ht hz

/-- Liminf and subsequential zero limits of general banded sections agree at every
parameter. -/
theorem isLimitOfZeros_iff_frequently_bandedSymbol {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ ↔
      ∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
        (laurentSection (bandedSymbol Q r) n).charpoly.eval t = 0 :=
  (isLimitOfZeros_bandedSymbol_iff Q hN hr hs hQ t₀ w hf hmono).trans
    (frequently_isRoot_bandedSymbol_iff Q hN hr hs hQ t₀ w hf hmono).symm

/-- A nonreal central tie of a real band, at any parameter, forces all sufficiently late
characteristic polynomials of the finite sections to be nonsplit over `ℝ`. -/
theorem eventually_not_splits_bandedSymbol {r s : ℕ} (Q : ℝ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    {t₀ : ℂ} (w : Fin (r + s) → ℂ)
    (hf : Q.map Complex.ofRealHom - C t₀ * X ^ r =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖) (him : t₀.im ≠ 0) :
    ∀ᶠ n in atTop, ¬(laurentSection (bandedSymbol Q r) n).charpoly.Splits := by
  have hlim := isLimitOfZeros_bandedSymbol_of_central_tie (Q.map Complex.ofRealHom)
    (by simpa using hN) hr hs (by simpa using hQ) t₀ w hf hmono htie
  simp_rw [laurentSection_bandedSymbol_map, Matrix.charpoly_map] at hlim
  exact RealRooted.eventually_not_splits_of_nonreal_limit him
    (Filter.Eventually.of_forall fun n => (Matrix.charpoly_monic _).ne_zero) hlim

end RealRooted.Toeplitz
