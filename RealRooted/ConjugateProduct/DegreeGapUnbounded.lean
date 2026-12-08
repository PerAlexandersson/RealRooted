/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.DegreeGapBounds
public import RealRooted.ConjugateProduct.DegreeGapWitness
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith

/-!
# Unbounded even-gap witnesses

The quarter-tail inequalities hold at all sufficiently large integer radii.
Increasing the level magnitude past both the code's quotient and critical-value
bounds produces the even-gap witness. Increasing it also past the coefficient
bound on any prescribed parameter disk puts the witness outside that disk.

This is the even-gap case of the structural degree-gap theorem in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
`B` is monic, as in the compiler; `A` and `B` may have common factors, and the
composition polynomial need not vanish at zero.
-/

public section

namespace Polynomial

/-- The two quarter-tail tests hold at an integer radius exceeding any prescribed
bound. In particular, adding the Wronskian's Cauchy bound does not obstruct the search. -/
theorem exists_nat_quarter_tail_radius {K : Type*} [NormedField K]
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (R₀ : ℝ) :
    ∃ n : ℕ, R₀ < (n : ℝ) ∧ 1 < (n : ℝ) ∧
      4 * coefficientMagnitudeBound A.eraseLead n < ‖A.leadingCoeff‖ * (n : ℝ) ^ A.natDegree ∧
      4 * coefficientMagnitudeBound B.eraseLead n < ‖B.leadingCoeff‖ * (n : ℝ) ^ B.natDegree := by
  let a := 4 * coefficientMagnitudeBound A.eraseLead 1 / ‖A.leadingCoeff‖
  let b := 4 * coefficientMagnitudeBound B.eraseLead 1 / ‖B.leadingCoeff‖
  obtain ⟨n, hn⟩ := exists_nat_gt (max R₀ (max 1 (max a b)))
  have hnR : R₀ < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn₁ : 1 < (n : ℝ) := (le_max_left 1 (max a b)).trans
    (le_max_right R₀ (max 1 (max a b))) |>.trans_lt hn
  have hna : a < (n : ℝ) := (le_max_left a b).trans (le_max_right 1 (max a b))
    |>.trans (le_max_right R₀ (max 1 (max a b))) |>.trans_lt hn
  have hnb : b < (n : ℝ) := (le_max_right a b).trans (le_max_right 1 (max a b))
    |>.trans (le_max_right R₀ (max 1 (max a b))) |>.trans_lt hn
  exact ⟨n, hnR, hn₁, quarter_tail_of_large_radius hA hn₁.le hna,
    quarter_tail_of_large_radius hB hn₁.le hnb⟩

/-- Even degree gaps give distinct dominant roots at nonreal parameters of
arbitrarily large modulus. There is no coprimality or squarefreeness assumption. -/
theorem exists_nonreal_distinct_dominant_norm_gt_of_even_gap
    {A B φ : ℝ[X]} (hB : B.Monic) (hdeg : B.natDegree < A.natDegree)
    (hgap : Even (A.natDegree - B.natDegree)) (hφ : 3 ≤ φ.natDegree) (M : ℝ) :
    ∃ x : ℂ, M < ‖x‖ ∧ x.im ≠ 0 ∧
      ∃ z ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
      ∃ w ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
        z ≠ w ∧ ‖z‖ = ‖w‖ ∧
          ∀ v ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
            B.map Complex.ofRealHom).roots, ‖v‖ ≤ ‖z‖ := by
  have hA : A ≠ 0 := ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt hdeg)
  obtain ⟨n, _, hn, hAtail, hBtail⟩ := exists_nat_quarter_tail_radius hA hB.ne_zero 1
  have hAtail' : 4 * coefficientMagnitudeBound A.eraseLead n <
      |A.leadingCoeff| * (n : ℝ) ^ A.natDegree := by
    simpa only [Real.norm_eq_abs] using hAtail
  have hBtail' : 4 * coefficientMagnitudeBound B.eraseLead n < (n : ℝ) ^ B.natDegree := by
    simpa only [hB.leadingCoeff, norm_one, one_mul] using hBtail
  let s : ℝ := max ((φ.map Complex.ofRealHom).derivative.cauchyBound : ℝ) 2
  let Cφ := coefficientMagnitudeBound (φ.map Complex.ofRealHom) s
  let U := coefficientMagnitudeBound A n /
    ((n : ℝ) ^ B.natDegree - coefficientMagnitudeBound B.eraseLead n)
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
  have hT : 0 < T := (coefficientMagnitudeBound_nonneg _ hR.le).trans_lt hV
  obtain ⟨x, hx, hlevel, hroots⟩ := exists_distinct_dominant_at_opposite_level_of_even_gap
    hB hdeg hgap hφ (zero_lt_one.trans hn) hAtail' hBtail' hU (le_max_left _ _) hC
  have hmod : ‖(φ.map Complex.ofRealHom).eval x‖ = T := by
    rw [hlevel]
    split_ifs <;> simp only [Complex.ofReal_neg, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT]
  have hxR : R < ‖x‖ := by
    by_contra! hle
    have hb := norm_eval_le_coefficientMagnitudeBound (φ.map Complex.ofRealHom) hle
    rw [hmod] at hb
    exact (not_lt_of_ge hb) hV
  exact ⟨x, (by dsimp only [R] at hxR; linarith [le_max_left M 0]), hx, hroots⟩

end Polynomial
