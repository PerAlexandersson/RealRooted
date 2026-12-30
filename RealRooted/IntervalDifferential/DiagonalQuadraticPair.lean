/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.EndpointWeight
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.IntervalDifferential.DiagonalSteps
import RealRooted.IntervalDifferential.DiagonalNecessity
import RealRooted.IntervalDifferential.LinearInsertion
import RealRooted.Linear
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.Wronskian.WeakForward
import Mathlib.Tactic

/-!
# The quadratic diagonal pair `((L - a)² + b², M²)`

Let `L = (X² - 1) ∂ + 4 X` and `M = (X² - 1) ∂ + 2 X` be the long-cycle and Eulerian interval
operators of RealRooted issue #2669. The issue states that the quadratic pair
`((L - a)² + b², M²)` is universally compatible, that is,
`F ≪ E ⇒ ((L - a)² + b²) F ≪ M² E` for all coprime successor-degree interlacing pairs with
positive leading coefficients and roots in `(-1, 1)`, only for `a = b = 0`. We prove this,
together with the sufficient direction at `a = b = 0`.

* `intervalOperator_sq_four_interlaces_two`: `L² F ≪ M² E`, by iterating the merged linear
  step `intervalOperator_four_interlaces_two`.
* `quadraticFactor_four_two_eq_zero_of_deg_one`: if every test pair of degrees `(1, 2)` gives
  outputs in (possibly weak) proper position, then `a = b = 0`.
* `intervalQuadraticFactor_four_interlaces_two_iff`: the resulting classification.

## The witnesses

The issue gives no proof of necessity. Write `P = ((L - a)² + b²) F` and `Q = M² E`. Since `a`
is a scalar, `P = L² F - 2 a L F + (a² + b²) F`, so for every `t` the oriented Wronskian is
`W(P, Q)(t) = A₀ - 2 a A₁ + (a² + b²) A₂` with `Aᵢ = W(L^(2-i) F, Q)(t)`.
For `a ≥ 0` we test near `-1` with `F = X - r`, `E = (X + 1)(X - r)`, `r = -1 + s` and
`t = -1 + 4 s / 9`. Then

`W(P, Q)(t) = 16 s² / 3 ^ 11 · (8 s p₀(s) - 24 a p₁(s) + 81 (a² + b²) p₂(s))`

with `p₀(s) = 160 s³ + 3000 s² - 20142 s + 37179`, `p₁(s) = 176 s³ + 2718 s² - 14094 s + 19683`
and `p₂(s) = 44 s² + 357 s - 1215`. For `0 < s ≤ 1/4` we have `p₁ > 0` and `p₂ < 0`, so the
value is negative once `4 s ≤ a² + b²`. For small `(a, b)` the ratio `t + 1 = 4 (r + 1) / 9`
is forced: at `a = b = 0` the leading term of the endpoint expansion is a multiple of
`(4 (r + 1) - 9 (t + 1))²`.

The pair `(X - r, (X + 1)(X - r))` lies on the boundary of the admissible cone. Replacing it by
`E = (X + 1 - δ)(X - r) - δ s / 2` gives a coprime pair with roots in `(-1, 1)`, and the Wronskian
value is affine in `δ`, so it stays negative for small `δ > 0`. For `a ≤ 0` we reflect the
witness to the endpoint `1`; the sign `σ = ±1` records the endpoint.
-/

public noncomputable section

open Polynomial

namespace RealRooted.IntervalDifferential

/-- Quadratic insertion with a positive endpoint weight preserves positive leading
coefficients. -/
theorem intervalQuadraticFactor_hasPosLeadingCoeff (c a b : ℝ) {F : ℝ[X]} (hc : 0 < c)
    (hF : HasPosLeadingCoeff F) : HasPosLeadingCoeff (intervalQuadraticFactor c a b F) := by
  have hG := intervalLinearFactor_hasPosLeadingCoeff c a hc hF
  have hGG := intervalLinearFactor_hasPosLeadingCoeff c a hc hG
  have hd := intervalLinearFactor_natDegree c a _ hc hG.ne_zero
  rw [intervalLinearFactor_natDegree c a F hc hF.ne_zero] at hd
  have hl : (C (b ^ 2) * F).natDegree <
      (intervalLinearFactor c a (intervalLinearFactor c a F)).natDegree := by
    rw [hd]
    exact (natDegree_C_mul_le _ _).trans_lt (by lia)
  change 0 < (intervalQuadraticFactor c a b F).leadingCoeff
  rw [intervalQuadraticFactor, leadingCoeff_add_of_degree_lt' (degree_lt_degree hl)]
  exact hGG

/-- At `a = b = 0` the quadratic insertion `(L - a)² + b²` is `L²`. -/
theorem intervalQuadraticFactor_four_zero_zero (F : ℝ[X]) :
    intervalQuadraticFactor 4 0 0 F = intervalOperator 4 (intervalOperator 4 F) := by
  simp [intervalQuadraticFactor, intervalLinearFactor]

/-- **Sufficiency at `a = b = 0`.** With `L = (X² - 1) ∂ + 4 X` and `M = (X² - 1) ∂ + 2 X`,
the pair `(L², M²)` transports coprime successor-degree interlacing of interval-rooted
polynomials with positive leading coefficients (RealRooted issue #2669). -/
theorem intervalOperator_sq_four_interlaces_two {F E : ℝ[X]}
    (hFE : Interlaces F E) (hcop : IsCoprime F E)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hEi : ∀ r ∈ E.roots, -1 < r ∧ r < 1) :
    Interlaces (intervalOperator 4 (intervalOperator 4 F))
        (intervalOperator 2 (intervalOperator 2 E)) ∧
      IsCoprime (intervalOperator 4 (intervalOperator 4 F))
        (intervalOperator 2 (intervalOperator 2 E)) ∧
      (∀ r ∈ (intervalOperator 4 (intervalOperator 4 F)).roots, -1 < r ∧ r < 1) ∧
      ∀ r ∈ (intervalOperator 2 (intervalOperator 2 E)).roots, -1 < r ∧ r < 1 := by
  obtain ⟨h₁, h₂, -, -, h₅, h₆⟩ := intervalLinearFactor_foldr_four_two_interlaces [0, 0]
    (by norm_num) hFE hcop hFpos hEpos hFi hEi
  simp only [List.foldr_cons, List.foldr_nil, intervalLinearFactor, map_zero, zero_mul,
    sub_zero] at h₁ h₂ h₅ h₆
  exact ⟨h₁, h₂, h₅, h₆⟩

/-- The oriented Wronskian `W(P, Q)(t)` of the witness outputs, where
`P = ((L - a)² + b²)(X - σ (s - 1))` and `Q = M² E` with
`E = (X - σ (δ - 1))(X - σ (s - 1)) - δ s / 2`. -/
private def witnessWronskian (a b σ s t δ : ℝ) : ℝ :=
  (wronskian (intervalQuadraticFactor 4 a b (X - C (σ * (s - 1))))
    (intervalOperator 2 (intervalOperator 2
      ((X - C (σ * (δ - 1))) * (X - C (σ * (s - 1))) - C (δ * s / 2))))).eval t

/-- The witness Wronskian is affine in the perturbation parameter `δ`. -/
private theorem witnessWronskian_affine (a b σ s t δ : ℝ) :
    witnessWronskian a b σ s t δ = witnessWronskian a b σ s t 0 +
      δ * (witnessWronskian a b σ s t 1 - witnessWronskian a b σ s t 0) := by
  simp [witnessWronskian, wronskian, intervalQuadraticFactor, intervalLinearFactor,
      derivative_pow]
  ring

/-- On the boundary `δ = 0` the witness Wronskian at `t = σ (4 s / 9 - 1)` is an explicit
polynomial in `s`, `σ a` and `a² + b²`. -/
private theorem witnessWronskian_zero (a b σ s : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    witnessWronskian a b σ s (σ * (4 / 9 * s - 1)) 0 =
      16 * s ^ 2 / 177147 * (8 * s * (160 * s ^ 3 + 3000 * s ^ 2 - 20142 * s + 37179) -
        24 * (σ * a) * (176 * s ^ 3 + 2718 * s ^ 2 - 14094 * s + 19683) +
        81 * (a ^ 2 + b ^ 2) * (44 * s ^ 2 + 357 * s - 1215)) := by
  rcases hσ with rfl | rfl <;>
    simp [witnessWronskian, wronskian, intervalQuadraticFactor, intervalLinearFactor,
      derivative_pow] <;>
    ring

/-- The boundary witness value is negative once `0 < s ≤ 1/4`, `4 s ≤ a² + b²` and
`σ a ≥ 0`. -/
private theorem witness_value_neg {s A K : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hs1 : s ≤ 1 / 4)
    (hsK : 4 * s ≤ K) :
    16 * s ^ 2 / 177147 * (8 * s * (160 * s ^ 3 + 3000 * s ^ 2 - 20142 * s + 37179) -
      24 * A * (176 * s ^ 3 + 2718 * s ^ 2 - 14094 * s + 19683) +
      81 * K * (44 * s ^ 2 + 357 * s - 1215)) < 0 := by
  have hs2 : s ^ 2 ≤ s / 4 := by nlinarith
  have hs3 : s ^ 3 ≤ s / 16 := by nlinarith [mul_le_mul_of_nonneg_left hs2 hs.le]
  have hp0 : 160 * s ^ 3 + 3000 * s ^ 2 - 20142 * s + 37179 ≤ 37179 := by nlinarith
  have hp1 : 0 ≤ 176 * s ^ 3 + 2718 * s ^ 2 - 14094 * s + 19683 := by
    nlinarith [pow_pos hs 3, pow_pos hs 2]
  have hp2 : 44 * s ^ 2 + 357 * s - 1215 ≤ -1123 := by nlinarith
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_left hp0 (show 0 ≤ 8 * s by linarith), mul_nonneg hA hp1,
    mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 81 * K by linarith)]

/-- A negative value stays negative after adding a small positive multiple of any `k`. -/
private theorem exists_small_affine_neg {w : ℝ} (k : ℝ) (hw : w < 0) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ w + δ * k < 0 := by
  by_cases hk : k ≤ 0
  · exact ⟨1, one_pos, le_rfl, by linarith⟩
  · push Not at hk
    have hq : 0 < -w / (2 * k) := div_pos (by linarith) (by linarith)
    have he : -w / (2 * k) * k = -w / 2 := by field_simp
    refine ⟨min 1 (-w / (2 * k)), lt_min one_pos hq, min_le_left _ _, ?_⟩
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (-w / (2 * k))) hk.le
    linarith

/-- The witness of degrees `(1, 2)` at the endpoint `-σ` contradicts universal compatibility
whenever `σ a ≥ 0` and `(a, b) ≠ (0, 0)`. -/
private theorem quadratic_witness_false (a b σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hσa : 0 ≤ σ * a) (hK : 0 < a ^ 2 + b ^ 2)
    (hall : ∀ F E : ℝ[X], F.natDegree = 1 → Interlaces F E → IsCoprime F E →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalQuadraticFactor 4 a b F)
        (intervalOperator 2 (intervalOperator 2 E))) : False := by
  obtain ⟨s, hs4⟩ : ∃ s, s * (4 * (1 + (a ^ 2 + b ^ 2))) = a ^ 2 + b ^ 2 :=
    ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hs : 0 < s := by nlinarith
  have hs1 : s ≤ 1 / 4 := by nlinarith
  have hsK : 4 * s ≤ a ^ 2 + b ^ 2 := by nlinarith [mul_pos hs hK]
  set t := σ * (4 / 9 * s - 1) with ht
  have hW0 : witnessWronskian a b σ s t 0 < 0 := by
    rw [ht, witnessWronskian_zero a b σ s hσ]
    exact witness_value_neg hσa hs hs1 hsK
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_small_affine_neg
    (witnessWronskian a b σ s t 1 - witnessWronskian a b σ s t 0) hW0
  rw [← witnessWronskian_affine] at hδ
  set r := σ * (s - 1) with hr
  set β := σ * (δ - 1) with hβ
  set μ := δ * s / 2 with hμ
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  set F : ℝ[X] := X - C r with hFdef
  set E : ℝ[X] := (X - C β) * (X - C r) - C μ with hEdef
  have hri : -1 < r ∧ r < 1 := by
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  -- The linear input.
  have hFmon : F.Monic := monic_X_sub_C r
  have hFdeg : F.natDegree = 1 := natDegree_X_sub_C r
  have hFpos : HasPosLeadingCoeff F := by
    change 0 < F.leadingCoeff
    rw [hFmon.leadingCoeff]
    exact one_pos
  have hFsplit : F.Splits := Splits.X_sub_C r
  have hFnd : F.roots.Nodup := by
    rw [hFdef, roots_X_sub_C]
    exact Multiset.nodup_singleton r
  have hFi : ∀ z ∈ F.roots, -1 < z ∧ z < 1 := by
    intro z hz
    rw [hFdef, roots_X_sub_C, Multiset.mem_singleton] at hz
    rw [hz]
    exact hri
  -- The quadratic input.
  have hprod : ((X - C β) * (X - C r)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero β) (X_sub_C_ne_zero r), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hlow : (C μ).natDegree < ((X - C β) * (X - C r)).natDegree := by
    rw [hprod, natDegree_C]
    norm_num
  have hEmon : E.Monic :=
    ((monic_X_sub_C β).mul (monic_X_sub_C r)).sub_of_left (degree_lt_degree hlow)
  have hEdeg : E.natDegree = 2 := by
    rw [hEdef, natDegree_sub_eq_left_of_natDegree_lt hlow, hprod]
  have hEpos : HasPosLeadingCoeff E := by
    change 0 < E.leadingCoeff
    rw [hEmon.leadingCoeff]
    exact one_pos
  have hEr : E.eval r = -μ := by simp [hEdef]
  have hFroot (z : ℝ) (hz : F.IsRoot z) : z = r := (root_X_sub_C.1 hz).symm
  have hleft : E.eval (-1) * F.eval (-1) < 0 := by
    simp only [hEdef, hFdef, hβ, hr, hμ, eval_sub, eval_mul, eval_X, eval_C]
    rcases hσ with rfl | rfl
    · nlinarith [mul_pos (mul_pos hδ0 hs) hs]
    · have hq : 0 < (2 - δ) * (2 - s) - δ * s / 2 := by nlinarith
      nlinarith [mul_pos hq (show 0 < 2 - s by linarith)]
  have hright : 0 < E.eval 1 * F.eval 1 := by
    simp only [hEdef, hFdef, hβ, hr, hμ, eval_sub, eval_mul, eval_X, eval_C]
    rcases hσ with rfl | rfl
    · have hq : 0 < (2 - δ) * (2 - s) - δ * s / 2 := by nlinarith
      nlinarith [mul_pos hq (show 0 < 2 - s by linarith)]
    · nlinarith [mul_pos (mul_pos hδ0 hs) hs]
  obtain ⟨-, -, hEi⟩ := splits_nodup_interval_of_root_derivative_signs hFsplit hFmon.ne_zero
    hFnd hFi (by lia) (fun z hz => by
      rw [hFroot z (isRoot_of_mem_roots hz), hEr, hFdef, derivative_X_sub_C, eval_one]
      linarith) hleft hright
  have hFE : StrictInterl F E := strictInterl_of_eval_mul_derivative_nonpos hFpos hFsplit hFnd
    hEpos (by lia) (by lia) fun z hz => by
      rw [hFroot z hz, hEr, hFdef, derivative_X_sub_C, eval_one]
      linarith
  have hcop : IsCoprime F E :=
    isCoprime_of_no_common_real_root_of_isRealRooted hFmon.ne_zero hFsplit fun z hz hEz => by
      have h := hEz.eq_zero
      rw [hFroot z hz, hEr] at h
      linarith
  have hout := hall F E hFdeg (hFE.toInterlaces (by lia)) hcop hFpos hEpos
    hFi hEi
  have h2 (G : ℝ[X]) : intervalOperator 2 G = intervalLinearFactor 2 0 G := by
    simp [intervalLinearFactor]
  have hQpos : HasPosLeadingCoeff (intervalOperator 2 (intervalOperator 2 E)) := by
    rw [h2, h2]
    exact intervalLinearFactor_hasPosLeadingCoeff 2 0 (by norm_num)
      (intervalLinearFactor_hasPosLeadingCoeff 2 0 (by norm_num) hEpos)
  have hW := wronskian_eval_nonneg_of_strictInterl hQpos
    (intervalQuadraticFactor_hasPosLeadingCoeff 4 a b (by norm_num) hFpos) hout t
  have hval : witnessWronskian a b σ s t δ =
      (wronskian (intervalQuadraticFactor 4 a b F)
        (intervalOperator 2 (intervalOperator 2 E))).eval t := rfl
  rw [hval] at hδ
  exact absurd hW (not_le.2 hδ)

/-- **Necessity of `a = b = 0`.** If the quadratic pair `((L - a)² + b², M²)`, with
`L = (X² - 1) ∂ + 4 X` and `M = (X² - 1) ∂ + 2 X`, maps every coprime interlacing pair of
degrees `(1, 2)` with positive leading coefficients and roots in `(-1, 1)` to a pair in
(possibly weak) proper position, then `a = b = 0` (RealRooted issue #2669, first comment).
The witnesses are described in the module docstring. -/
theorem quadraticFactor_four_two_eq_zero_of_deg_one (a b : ℝ)
    (hall : ∀ F E : ℝ[X], F.natDegree = 1 → Interlaces F E → IsCoprime F E →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalQuadraticFactor 4 a b F)
        (intervalOperator 2 (intervalOperator 2 E))) :
    a = 0 ∧ b = 0 := by
  by_contra hne
  have hK : 0 < a ^ 2 + b ^ 2 := by
    rcases not_and_or.1 hne with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  rcases le_total 0 a with ha | ha
  · exact quadratic_witness_false a b 1 (Or.inl rfl) (by linarith) hK hall
  · exact quadratic_witness_false a b (-1) (Or.inr rfl) (by linarith) hK hall

/-- **Classification of the quadratic pair.** The pair `((L - a)² + b², M²)`, with
`L = (X² - 1) ∂ + 4 X` and `M = (X² - 1) ∂ + 2 X`, transports coprime successor-degree
interlacing of interval-rooted polynomials with positive leading coefficients if and only if
`a = b = 0` (RealRooted issue #2669, first comment). -/
theorem intervalQuadraticFactor_four_interlaces_two_iff (a b : ℝ) :
    (∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → HasPosLeadingCoeff F →
      HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      Interlaces (intervalQuadraticFactor 4 a b F)
        (intervalOperator 2 (intervalOperator 2 E))) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact quadraticFactor_four_two_eq_zero_of_deg_one a b
      fun F E _ h₁ h₂ h₃ h₄ h₅ h₆ => (h F E h₁ h₂ h₃ h₄ h₅ h₆).toStrictInterl
  · rintro ⟨rfl, rfl⟩ F E h₁ h₂ h₃ h₄ h₅ h₆
    rw [intervalQuadraticFactor_four_zero_zero]
    exact (intervalOperator_sq_four_interlaces_two h₁ h₂ h₃ h₄ h₅ h₆).1

end RealRooted.IntervalDifferential
