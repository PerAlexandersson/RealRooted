/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.ConjugateProduct.Reciprocal
public import RealRooted.ConjugateProduct.Multiplicity
public import RealRooted.ConjugateProduct.Universal
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Polynomial construction for reciprocal parameters

The exact coefficient reversal in Polytool's `reciprocal_parameter_transform`,
requested in https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
The outer variable is the characteristic variable; the inner variable is the parameter.
Coefficient `c_j` is reflected in degree `k(d-j)`, where
`k = max_{j<d} ceil(deg(c_j)/(d-j))`. Zero coefficients remain zero.
-/

@[expose] public noncomputable section

namespace Polynomial

open UniversalConjugateProduct

/-- The least integral common scaling used by the reciprocal-parameter construction. -/
def reciprocalParameterScaling (P : ℚ[X][X]) : ℕ :=
  (Finset.range P.natDegree).sup fun j =>
    (P.coeff j).natDegree ⌈/⌉ (P.natDegree - j)

/-- Reverse each parameter coefficient in degree `k(d-j)` without changing its
characteristic exponent. This is a polynomial over `ℚ` in both variables. -/
def reciprocalParameterPolynomial (P : ℚ[X][X]) (k : ℕ) : ℚ[X][X] :=
  ∑ j ∈ P.support, monomial j ((P.coeff j).reflect (k * (P.natDegree - j)))

/-- The chosen common scaling bounds every nonleading coefficient degree. -/
theorem coeff_natDegree_le_reciprocalParameterScaling (P : ℚ[X][X]) {j : ℕ}
    (hj : j < P.natDegree) :
    (P.coeff j).natDegree ≤ reciprocalParameterScaling P * (P.natDegree - j) := by
  have h := Finset.le_sup (f := fun j =>
    (P.coeff j).natDegree ⌈/⌉ (P.natDegree - j)) (Finset.mem_range.mpr hj)
  have he := (ceilDiv_le_iff_le_mul (by lia : 0 < P.natDegree - j)).mp h
  simpa only [reciprocalParameterScaling, mul_comm] using he

/-- The ceiling maximum is the least scaling that makes all reversed
nonleading coefficients polynomial. -/
theorem reciprocalParameterScaling_le_iff (P : ℚ[X][X]) (k : ℕ) :
    reciprocalParameterScaling P ≤ k ↔
      ∀ j < P.natDegree, (P.coeff j).natDegree ≤ k * (P.natDegree - j) := by
  constructor
  · intro h j hj
    exact (coeff_natDegree_le_reciprocalParameterScaling P hj).trans
      (Nat.mul_le_mul_right _ h)
  · intro h
    apply Finset.sup_le
    intro j hj
    rw [ceilDiv_le_iff_le_mul (by have := Finset.mem_range.mp hj; lia), mul_comm]
    exact h j (Finset.mem_range.mp hj)

/-- The coefficient reversal formula, including zero coefficient slots. -/
theorem coeff_reciprocalParameterPolynomial (P : ℚ[X][X]) (k j : ℕ) :
    (reciprocalParameterPolynomial P k).coeff j =
      (P.coeff j).reflect (k * (P.natDegree - j)) := by
  classical
  by_cases hj : j ∈ P.support
  · simp [reciprocalParameterPolynomial, Finsupp.single_apply, hj]
  · have hc : P.coeff j = 0 := by simpa only [mem_support_iff, not_not] using hj
    simp [reciprocalParameterPolynomial, Finsupp.single_apply, hj, hc]

/-- Coefficient reversal does not increase the characteristic degree. -/
theorem natDegree_reciprocalParameterPolynomial_le (P : ℚ[X][X]) (k : ℕ) :
    (reciprocalParameterPolynomial P k).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reciprocalParameterPolynomial, coeff_eq_zero_of_natDegree_lt hj]
  simp

/-- Monicity is preserved with exactly the code's common scale. -/
theorem monic_reciprocalParameterPolynomial {P : ℚ[X][X]} (hP : P.Monic) (k : ℕ) :
    (reciprocalParameterPolynomial P k).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one P.natDegree
    (natDegree_reciprocalParameterPolynomial_le P k)
  rw [coeff_reciprocalParameterPolynomial, hP.coeff_natDegree, Nat.sub_self, mul_zero]
  simp

/-- The transformed monic polynomial has exactly the original characteristic degree. -/
theorem natDegree_reciprocalParameterPolynomial {P : ℚ[X][X]} (hP : P.Monic) (k : ℕ) :
    (reciprocalParameterPolynomial P k).natDegree = P.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reciprocalParameterPolynomial_le P k)
  rw [coeff_reciprocalParameterPolynomial, hP.coeff_natDegree, Nat.sub_self, mul_zero]
  simp

/-- Reflection in degree `N` is `z^N c(1/z)` after evaluation, with no
normalization factor suppressed. -/
theorem eval₂_reflect_eq_pow_mul {c : ℚ[X]} {N : ℕ} (hc : c.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    (c.reflect N).eval₂ (algebraMap ℚ ℂ) z =
      z ^ N * c.eval₂ (algebraMap ℚ ℂ) z⁻¹ := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (algebraMap ℚ ℂ) z⁻¹ N c hc
  simp only [invOf_eq_inv, inv_inv] at he
  calc
    _ = ((c.reflect N).eval₂ (algebraMap ℚ ℂ) z * (z⁻¹) ^ N) * z ^ N := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]
    _ = c.eval₂ (algebraMap ℚ ℂ) z⁻¹ * z ^ N := by rw [he]
    _ = _ := mul_comm _ _

/-- The reversed coefficients realize uniform scaling by `z^k` after `x = 1/z`.
The degree bounds are precisely those enforced by the code's ceiling maximum. -/
theorem specialization_reciprocalParameterPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    {k : ℕ} (hk : ∀ j < P.natDegree, (P.coeff j).natDegree ≤ k * (P.natDegree - j))
    {z : ℂ} (hz : z ≠ 0) :
    specialization (reciprocalParameterPolynomial P k) z =
      (specialization P z⁻¹).scaleRoots (z ^ k) := by
  ext j
  simp only [specialization, coeff_map, coeff_reciprocalParameterPolynomial,
    coeff_scaleRoots, hP.natDegree_map]
  change ((P.coeff j).reflect (k * (P.natDegree - j))).eval₂ (algebraMap ℚ ℂ) z = _
  rw [← pow_mul]
  by_cases hj : j < P.natDegree
  · change ((P.coeff j).reflect (k * (P.natDegree - j))).eval₂ (algebraMap ℚ ℂ) z =
      (P.coeff j).eval₂ (algebraMap ℚ ℂ) z⁻¹ * z ^ (k * (P.natDegree - j))
    rw [eval₂_reflect_eq_pow_mul (hk j hj) hz, mul_comm]
  · have hj : P.natDegree ≤ j := le_of_not_gt hj
    rcases eq_or_lt_of_le hj with rfl | hj
    · rw [hP.coeff_natDegree, Nat.sub_self, mul_zero, pow_zero, mul_one]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt hj]
      simp

/-- The implementation's least scaling satisfies the exact transformation identity. -/
theorem specialization_reciprocalParameterScaling {P : ℚ[X][X]} (hP : P.Monic)
    {z : ℂ} (hz : z ≠ 0) :
    specialization (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z =
      (specialization P z⁻¹).scaleRoots (z ^ reciprocalParameterScaling P) := by
  exact specialization_reciprocalParameterPolynomial hP
    (fun _ hj => coeff_natDegree_le_reciprocalParameterScaling P hj) hz

/-- The evaluation identity `Q(z,s) = z^(kd) P(1/z,s/z^k)` used in Polytool. -/
theorem eval_specialization_reciprocalParameterPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    {k : ℕ} (hk : ∀ j < P.natDegree, (P.coeff j).natDegree ≤ k * (P.natDegree - j))
    {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    (specialization (reciprocalParameterPolynomial P k) z).eval s =
      z ^ (k * P.natDegree) * (specialization P z⁻¹).eval (s / z ^ k) := by
  rw [specialization_reciprocalParameterPolynomial hP hk hz]
  have hs : s = z ^ k * (s / z ^ k) := by field_simp
  conv_lhs => rw [hs]
  rw [scaleRoots_eval_mul]
  simp only [specialization, hP.natDegree_map, ← pow_mul]

/-- Failure of unique simple dominance corresponds exactly under reciprocal
parameters for the actual rational coefficient construction. -/
theorem not_hasUniqueSimpleDominantRoot_reciprocalParameterPolynomial
    {P : ℚ[X][X]} (hP : P.Monic) {z : ℂ} (hz : z ≠ 0) :
    ¬HasUniqueSimpleDominantRoot
      (specialization (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z) ↔
      ¬(specialization P z⁻¹).HasUniqueSimpleDominantRoot := by
  rw [specialization_reciprocalParameterScaling hP hz,
    hasUniqueSimpleDominantRoot_scaleRoots_iff _ (pow_ne_zero _ hz)]

/-- The full root multiset is multiplied by `z^k`, retaining every occurrence. -/
theorem roots_reciprocalParameterPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    {z : ℂ} (hz : z ≠ 0) :
    (specialization (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z).roots =
      (specialization P z⁻¹).roots.map (z ^ reciprocalParameterScaling P * ·) := by
  rw [specialization_reciprocalParameterScaling hP hz]
  exact roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz))

/-- The characteristic roots and their multiplicities are scaled by exactly `z^k`. -/
theorem rootMultiplicity_reciprocalParameterPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    (specialization
      (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z).rootMultiplicity
        (z ^ reciprocalParameterScaling P * t) =
      (specialization P z⁻¹).rootMultiplicity t := by
  rw [specialization_reciprocalParameterScaling hP hz]
  exact rootMultiplicity_scaleRoots _
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)).isRegular.left

/-- The entire nonreal failure set corresponds under the involution `x = 1/z`. -/
theorem exists_nonreal_failure_reciprocalParameterPolynomial_iff
    {P : ℚ[X][X]} (hP : P.Monic) :
    (∃ z : ℂ, z.im ≠ 0 ∧
      ¬HasUniqueSimpleDominantRoot
        (specialization (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z)) ↔
      ∃ x : ℂ, x.im ≠ 0 ∧ ¬(specialization P x).HasUniqueSimpleDominantRoot := by
  constructor
  · rintro ⟨z, hz, hf⟩
    refine ⟨z⁻¹, (inv_im_ne_zero_iff z).mpr hz, ?_⟩
    exact (not_hasUniqueSimpleDominantRoot_reciprocalParameterPolynomial hP
      (fun h : z = 0 => hz (h ▸ rfl))).mp hf
  · rintro ⟨x, hx, hf⟩
    refine ⟨x⁻¹, (inv_im_ne_zero_iff x).mpr hx, ?_⟩
    apply (not_hasUniqueSimpleDominantRoot_reciprocalParameterPolynomial hP
      (inv_ne_zero (fun h : x = 0 => hx (h ▸ rfl)))).mpr
    simpa only [inv_inv] using hf

/-- Apply any degree-gap distinct-dominant witness theorem to the transformed
family, then transfer its conclusion to the original rational family. -/
theorem exists_distinct_dominant_reciprocalParameterPolynomial
    {P : ℚ[X][X]} (hP : P.Monic)
    (h : ∃ z : ℂ, z.im ≠ 0 ∧
      ∃ u ∈ (specialization
        (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z).roots,
      ∃ v ∈ (specialization
        (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z).roots,
      u ≠ v ∧ ‖u‖ = ‖v‖ ∧ ∀ w ∈ (specialization
        (reciprocalParameterPolynomial P (reciprocalParameterScaling P)) z).roots, ‖w‖ ≤ ‖u‖) :
    ∃ x : ℂ, x.im ≠ 0 ∧ ∃ u ∈ (specialization P x).roots,
      ∃ v ∈ (specialization P x).roots,
      u ≠ v ∧ ‖u‖ = ‖v‖ ∧ ∀ w ∈ (specialization P x).roots, ‖w‖ ≤ ‖u‖ := by
  exact reciprocal_exists_distinct_dominant (specialization P)
    (specialization (reciprocalParameterPolynomial P (reciprocalParameterScaling P)))
    (reciprocalParameterScaling P) (fun _ hz => specialization_reciprocalParameterScaling hP hz) h

end Polynomial
