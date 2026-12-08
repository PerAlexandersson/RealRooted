/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.Multiplicity
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Root certificates for the even degree-gap witness

`dominance::degree_gap::EvenGapWitness::verify` checks that the real polynomial
`A - y B` has a root strictly outside the circle of radius `r`, and has no real
root on either closed outer ray. A maximum-modulus root is then nonreal, and
its conjugate is a different maximum-modulus root. Common factors and repeated
interior roots are allowed.

This file proves that implication, and transports it through the exact composed
pencil `A(t) - φ(x) B(t)`. It does not construct the outer root, the ray exclusions,
or the preimage from the degree-gap hypotheses. Source:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

open scoped ComplexConjugate

namespace Polynomial

/-- A real polynomial with a complex root beyond every real root has two
 distinct dominant values, even if some roots have multiplicity greater than one. -/
theorem exists_distinct_dominant_of_root_outside {p : ℝ[X]} {r : ℝ}
    (hout : ∃ w ∈ (p.map Complex.ofRealHom).roots, r < ‖w‖)
    (hreal : ∀ t : ℝ, p.IsRoot t → |t| ≤ r) :
    ∃ z ∈ (p.map Complex.ofRealHom).roots,
      ∃ w ∈ (p.map Complex.ofRealHom).roots,
        z ≠ w ∧ ‖z‖ = ‖w‖ ∧
          ∀ v ∈ (p.map Complex.ofRealHom).roots, ‖v‖ ≤ ‖z‖ := by
  obtain ⟨u, hu, hur⟩ := hout
  have hp := ne_zero_of_mem_roots hu
  have hd : (p.map Complex.ofRealHom).natDegree ≠ 0 := by
    have hcard := Multiset.card_pos_iff_exists_mem.mpr ⟨u, hu⟩
    rw [← (IsAlgClosed.splits (p.map Complex.ofRealHom)).natDegree_eq_card_roots] at hcard
    exact hcard.ne'
  obtain ⟨z, hz, hzn⟩ := exists_norm_eq_rootRadius hd
  have hzout : r < ‖z‖ := hur.trans_le (hzn ▸ norm_le_rootRadius hu)
  have hzim : z.im ≠ 0 := by
    intro hi
    have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    have hr : p.IsRoot z.re := by
      have hh := (isRoot_of_mem_roots hz).eq_zero
      rw [← he] at hh
      change (p.map Complex.ofRealHom).eval (Complex.ofRealHom z.re) = 0 at hh
      rw [eval_map_apply] at hh
      exact Complex.ofRealHom.injective hh
    have hbound := hreal z.re hr
    rw [← he, Complex.norm_real, Real.norm_eq_abs] at hzout
    exact (not_lt_of_ge hbound) hzout
  have hconj : conj z ∈ (p.map Complex.ofRealHom).roots := by
    apply (mem_roots hp).mpr
    have he : (p.map Complex.ofRealHom).eval (conj z) =
        conj ((p.map Complex.ofRealHom).eval z) := by
      change (p.map (algebraMap ℝ ℂ)).eval (conj z) =
        conj ((p.map (algebraMap ℝ ℂ)).eval z)
      simpa only [eval_map_algebraMap] using aeval_conj p z
    rw [IsRoot, he, (isRoot_of_mem_roots hz).eq_zero, map_zero]
  refine ⟨z, hz, conj z, hconj, ?_, (Complex.norm_conj z).symm, ?_⟩
  · intro he
    exact hzim (Complex.conj_eq_iff_im.mp he.symm)
  · intro v hv
    exact hzn ▸ norm_le_rootRadius hv

/-- The two outer conjugate roots refute unique simple dominance. -/
theorem not_hasUniqueSimpleDominantRoot_of_root_outside {p : ℝ[X]} {r : ℝ}
    (hout : ∃ w ∈ (p.map Complex.ofRealHom).roots, r < ‖w‖)
    (hreal : ∀ t : ℝ, p.IsRoot t → |t| ≤ r) :
    ¬(p.map Complex.ofRealHom).HasUniqueSimpleDominantRoot := by
  obtain ⟨z, hz, w, hw, hzw, hn, hmax⟩ :=
    exists_distinct_dominant_of_root_outside hout hreal
  rintro ⟨u, hu, _, huniq⟩
  by_cases hzu : z = u
  · have hwu : w ≠ u := by rwa [← hzu, ne_comm]
    have hlt := huniq w hw hwu
    rw [← hzu, ← hn] at hlt
    exact (lt_irrefl _ hlt)
  · exact (not_lt_of_ge (hmax u hu)) (huniq z hz hzu)

/-- Replay the even-gap witness at its chosen real level. The conclusion uses
exactly `A - φ(x) B`, with no change of sign, common scale, or root multiplicity. -/
theorem exists_nonreal_distinct_dominant_of_level_certificate
    (A B φ : ℝ[X]) {y r : ℝ} {x : ℂ} (hx : x.im ≠ 0)
    (hlevel : (φ.map Complex.ofRealHom).eval x = (y : ℂ))
    (hout : ∃ w ∈ ((A - C y * B).map Complex.ofRealHom).roots, r < ‖w‖)
    (hreal : ∀ t : ℝ, (A - C y * B).IsRoot t → |t| ≤ r) :
    ∃ x : ℂ, x.im ≠ 0 ∧
      ∃ z ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
      ∃ w ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
        B.map Complex.ofRealHom).roots,
        z ≠ w ∧ ‖z‖ = ‖w‖ ∧
          ∀ v ∈ (A.map Complex.ofRealHom - C ((φ.map Complex.ofRealHom).eval x) *
            B.map Complex.ofRealHom).roots, ‖v‖ ≤ ‖z‖ := by
  refine ⟨x, hx, ?_⟩
  rw [hlevel]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, map_C, Complex.ofRealHom_eq_coe] using
    exists_distinct_dominant_of_root_outside hout hreal

end Polynomial
