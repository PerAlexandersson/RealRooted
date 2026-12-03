/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import RealRooted.ConjugateProduct.DegreeGapBounds
import RealRooted.ConjugateProduct.DegreeGapCircle
import RealRooted.ConjugateProduct.DegreeGapCriticalValues
import RealRooted.ConjugateProduct.DegreeGapUnbounded
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith

/-!
# The structural degree-gap theorem

If `deg A - deg B ≥ 2` and `deg φ ≥ 3`, the composed real pencil
`A(t) - φ(x) B(t)` has two distinct dominant values at nonreal parameters of
arbitrarily large modulus. Common factors are permitted, and both odd and even
gaps are included. The proof uses the code's quarter-tail and quotient bounds,
Rouché on the outer circle, the integer winding obstruction, and the explicit
critical-value bound. The common coefficient scale is retained throughout.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

/-- Erasing the leading monomial commutes with an injective coefficient map.
This retains the exact tail polynomial under real-to-complex specialization. -/
theorem eraseLead_map_of_injective {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) (p : R[X]) :
    (p.map f).eraseLead = p.eraseLead.map f := by
  ext j
  simp only [eraseLead_coeff, coeff_map, natDegree_map_eq_of_injective hf]
  split_ifs <;> simp only [map_zero]

/-- A real composed pencil with degree gap at least two has two distinct
dominant characteristic values at nonreal parameters of arbitrarily large modulus.
No parity, coprimality, monicity, or squarefreeness restriction is imposed. -/
theorem exists_nonreal_distinct_dominant_norm_gt_of_degree_gap
    {A B φ : ℝ[X]} (hB : B ≠ 0) (hgap : 2 ≤ A.natDegree - B.natDegree)
    (hφ : 3 ≤ φ.natDegree) (M : ℝ) :
    ∃ x : ℂ, M < ‖x‖ ∧ x.im ≠ 0 ∧
      ∃ z ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
      ∃ w ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
        z ≠ w ∧ ‖z‖ = ‖w‖ ∧
          ∀ v ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
            B.map Complex.ofRealHom).roots, ‖v‖ ≤ ‖z‖ := by
  have hA : A ≠ 0 := ne_zero_of_natDegree_gt (by lia : 0 < A.natDegree)
  obtain ⟨n, _, hn, hAtail, hBtail⟩ := exists_nat_quarter_tail_radius hA hB 1
  let s : ℝ := max ((φ.map Complex.ofRealHom).derivative.cauchyBound : ℝ) 2
  let Cφ := coefficientMagnitudeBound (φ.map Complex.ofRealHom) s
  let U := coefficientMagnitudeBound A n /
    (‖B.leadingCoeff‖ * (n : ℝ) ^ B.natDegree - coefficientMagnitudeBound B.eraseLead n)
  let R := max M 0 + 1
  let V := coefficientMagnitudeBound (φ.map Complex.ofRealHom) R
  let T := max U (max Cφ V) + 1
  have hU : U < T := by dsimp only [T]; linarith [le_max_left U (max Cφ V)]
  have hC : Cφ < T := by
    dsimp only [T]
    linarith [(le_max_left Cφ V).trans (le_max_right U (max Cφ V))]
  have hV : V < T := by
    dsimp only [T]
    linarith [(le_max_right Cφ V).trans (le_max_right U (max Cφ V))]
  have hR : 0 < R := by dsimp only [R]; linarith [le_max_right M 0]
  have hmaptail (p : ℝ[X]) :
      coefficientMagnitudeBound (p.map Complex.ofRealHom).eraseLead n =
        coefficientMagnitudeBound p.eraseLead n := by
    rw [eraseLead_map_of_injective Complex.ofRealHom Complex.ofRealHom.injective,
      coefficientMagnitudeBound_map_ofReal]
  have hmaplc (p : ℝ[X]) : ‖(p.map Complex.ofRealHom).leadingCoeff‖ = ‖p.leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective Complex.ofRealHom.injective,
      Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨y, hy, z, hz, w, hw, hne, hnorm, hmax⟩ :=
    exists_distinct_dominant_on_level_circle
      ((Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hA)
      ((Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hB)
      (by simpa only [natDegree_map_eq_of_injective Complex.ofRealHom.injective] using hgap)
      (zero_lt_one.trans hn)
      (by simpa only [hmaptail, hmaplc,
        natDegree_map_eq_of_injective Complex.ofRealHom.injective] using hAtail)
      (by simpa only [hmaptail, hmaplc,
        natDegree_map_eq_of_injective Complex.ofRealHom.injective] using hBtail)
      (by simpa only [coefficientMagnitudeBound_map_ofReal, hmaplc, hmaptail,
        natDegree_map_eq_of_injective Complex.ofRealHom.injective]
        using hU)
  obtain ⟨x, hx, hlevel⟩ := exists_nonreal_preimage_of_coefficientMagnitudeBound hφ
    (le_max_left _ _) (y := y) (by rwa [hy])
  have hxR : R < ‖x‖ := by
    by_contra! hle
    have hb := norm_eval_le_coefficientMagnitudeBound (φ.map Complex.ofRealHom) hle
    rw [hlevel, hy] at hb
    exact (not_lt_of_ge hb) hV
  refine ⟨x, (by dsimp only [R] at hxR; linarith [le_max_left M 0]), hx, ?_⟩
  rw [hlevel]
  exact ⟨z, hz, w, hw, hne, hnorm, hmax⟩

end Polynomial
