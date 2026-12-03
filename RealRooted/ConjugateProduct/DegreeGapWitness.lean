/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.DegreeGapBounds
public import RealRooted.ConjugateProduct.DegreeGapCriticalValues
public import RealRooted.ConjugateProduct.DegreeGapReplay
import RealRooted.ConjugateProduct.DegreeGapEven
import RealRooted.ConjugateProduct.DegreeGapRouche
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith

/-!
# The even-gap witness from the quantitative certificate

For the compiler's normal form `A(t) - φ(x) B(t)`, with `B` monic, we prove the
existence of a nonreal parameter with distinct dominant roots from exactly the
quarter-tail, circle quotient, and critical-value inequalities recorded by
`degree_gap_certificate`. The real level is `-T` if `lc(A) > 0`, and `T` otherwise,
which is the code's `-sign(lc(A)) sign(lc(B)) T` since `lc(B) = 1`.
Common factors are allowed. The radius is an ordinary modulus, unlike the
squared-radius variable in the Schur rows.

This proves the mathematical witness implication, independently of the search
for the least integer radius or the isolating-disk algorithm. Source:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

private theorem eraseLead_map_ofReal (p : ℝ[X]) :
    (p.map Complex.ofRealHom).eraseLead = p.eraseLead.map Complex.ofRealHom := by
  ext j
  simp only [eraseLead_coeff, coeff_map, natDegree_map]
  split_ifs <;> simp only [map_zero]

/-- The even-gap certificate gives a nonreal parameter and two distinct dominant
characteristic roots, using the code's exact level, scale, and coefficient bounds. -/
theorem exists_distinct_dominant_at_opposite_level_of_even_gap
    {A B φ : ℝ[X]} (hB : B.Monic) (hdeg : B.natDegree < A.natDegree)
    (hgap : Even (A.natDegree - B.natDegree)) (hφ : 3 ≤ φ.natDegree)
    {r s T : ℝ} (hr : 0 < r)
    (hAtail : 4 * coefficientMagnitudeBound A.eraseLead r <
      |A.leadingCoeff| * r ^ A.natDegree)
    (hBtail : 4 * coefficientMagnitudeBound B.eraseLead r < r ^ B.natDegree)
    (hT : coefficientMagnitudeBound A r /
      (r ^ B.natDegree - coefficientMagnitudeBound B.eraseLead r) < T)
    (hs : (((φ.map Complex.ofRealHom).derivative.cauchyBound : NNReal) : ℝ) ≤ s)
    (hcrit : coefficientMagnitudeBound (φ.map Complex.ofRealHom) s < T) :
    ∃ x : ℂ, x.im ≠ 0 ∧
      (φ.map Complex.ofRealHom).eval x =
        ((if 0 < A.leadingCoeff then -T else T : ℝ) : ℂ) ∧
      ∃ z ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
      ∃ w ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
        z ≠ w ∧ ‖z‖ = ‖w‖ ∧
          ∀ v ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
            B.map Complex.ofRealHom).roots, ‖v‖ ≤ ‖z‖ := by
  have hden : 0 < r ^ B.natDegree - coefficientMagnitudeBound B.eraseLead r := by
    linarith [coefficientMagnitudeBound_nonneg B.eraseLead hr.le]
  have hTpos : 0 < T := lt_of_le_of_lt
    (div_nonneg (coefficientMagnitudeBound_nonneg A hr.le) hden.le) hT
  let y : ℝ := if 0 < A.leadingCoeff then -T else T
  have hy : |y| = T := by
    dsimp only [y]
    split_ifs <;> simp only [abs_neg, abs_of_pos hTpos]
  have hAne : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt hdeg))
  have hsign : y * A.leadingCoeff < 0 := by
    dsimp only [y]
    split_ifs with hpos
    · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hTpos) hpos
    · exact mul_neg_of_pos_of_neg hTpos (lt_of_le_of_ne (le_of_not_gt hpos) hAne)
  have hyne : y ≠ 0 := by
    intro he
    rw [he, abs_zero] at hy
    linarith
  have hycomplex : ‖(y : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_eq_abs, hy]
  obtain ⟨x, hx, hlevel⟩ := exists_nonreal_preimage_of_coefficientMagnitudeBound hφ hs
    (y := (y : ℂ)) (by rwa [hycomplex])
  have hBcomplex : B.map Complex.ofRealHom ≠ 0 := (hB.map _).ne_zero
  have hcircle (z : ℂ) (hz : ‖z‖ = r) :
      ‖(A.map Complex.ofRealHom).eval z‖ < ‖(y : ℂ) * (B.map Complex.ofRealHom).eval z‖ := by
    apply norm_eval_lt_level_mul_of_quotient_bound hr.le ?_ ?_ hycomplex hz
    · simpa only [eraseLead_map_ofReal, coefficientMagnitudeBound_map_ofReal,
        leadingCoeff_map_of_injective Complex.ofRealHom.injective, Complex.ofRealHom_eq_coe,
        Complex.norm_real, Real.norm_eq_abs, hB.leadingCoeff, abs_one, one_mul, natDegree_map]
        using hBtail
    · simpa only [eraseLead_map_ofReal, coefficientMagnitudeBound_map_ofReal,
        leadingCoeff_map_of_injective Complex.ofRealHom.injective, Complex.ofRealHom_eq_coe,
        Complex.norm_real, Real.norm_eq_abs, hB.leadingCoeff, abs_one, one_mul, natDegree_map]
        using hT
  have hout := exists_root_norm_gt_sub_C_mul hBcomplex
    (by simpa only [natDegree_map] using hdeg)
    (y := (y : ℂ)) (Complex.ofReal_ne_zero.mpr hyne) hcircle
  have hout' : ∃ w ∈ ((A - C y * B).map Complex.ofRealHom).roots, r < ‖w‖ := by
    simpa only [Polynomial.map_sub, Polynomial.map_mul, map_C, Complex.ofRealHom_eq_coe]
      using hout
  refine ⟨x, hx, hlevel, ?_⟩
  rw [hlevel]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, map_C, Complex.ofRealHom_eq_coe] using
    exists_distinct_dominant_of_root_outside hout'
      (fun t ht => (abs_lt_of_isRoot_sub_C_mul_of_even_gap hB hdeg.le hgap hr hsign
        hAtail hBtail ht).le)

/-- The even-gap certificate gives a nonreal parameter and two distinct dominant
characteristic roots, using the code's exact level, scale, and coefficient bounds. -/
theorem exists_nonreal_distinct_dominant_of_even_gap
    {A B φ : ℝ[X]} (hB : B.Monic) (hdeg : B.natDegree < A.natDegree)
    (hgap : Even (A.natDegree - B.natDegree)) (hφ : 3 ≤ φ.natDegree)
    {r s T : ℝ} (hr : 0 < r)
    (hAtail : 4 * coefficientMagnitudeBound A.eraseLead r <
      |A.leadingCoeff| * r ^ A.natDegree)
    (hBtail : 4 * coefficientMagnitudeBound B.eraseLead r < r ^ B.natDegree)
    (hT : coefficientMagnitudeBound A r /
      (r ^ B.natDegree - coefficientMagnitudeBound B.eraseLead r) < T)
    (hs : (((φ.map Complex.ofRealHom).derivative.cauchyBound : NNReal) : ℝ) ≤ s)
    (hcrit : coefficientMagnitudeBound (φ.map Complex.ofRealHom) s < T) :
    ∃ x : ℂ, x.im ≠ 0 ∧
      ∃ z ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
      ∃ w ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
        z ≠ w ∧ ‖z‖ = ‖w‖ ∧
          ∀ v ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
            B.map Complex.ofRealHom).roots, ‖v‖ ≤ ‖z‖ := by
  obtain ⟨x, hx, _, hroots⟩ := exists_distinct_dominant_at_opposite_level_of_even_gap
    hB hdeg hgap hφ hr hAtail hBtail hT hs hcrit
  exact ⟨x, hx, hroots⟩

end Polynomial
