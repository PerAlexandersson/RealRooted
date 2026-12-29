module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.RootCounting.SignChanges
import RealRooted.Wronskian.Algebra
import Mathlib.Tactic

/-!
# Diagonal tests fail on an interval of source values

This file checks the exact counterexample of issue #2371 (Proposition 5).  Take the associative
derivative product `⋆ = assocProduct 1 w` with weight `w = X ^ 2 - 20` (so `a = A = 1` and
`c k = 1 / k! ^ 2`), the polynomial `g = (X + 5) ^ 2` and the source interval `J = [3/4, 5/4]`.
Then `W = {x | w x ≤ 0} = [-√20, √20]` and

* `(g - s) ⋆ (g - t) = (g - s) * (g - t) + 5 * (X ^ 2 - 20) * (X + 4) ^ 2`
  (`assocProduct_shift_mixed`, equation (6));
* for every `r ∈ J` the self-product `K_r = (g - r) ⋆ (g - r)` is real-rooted with roots in `W`
  (`isRealRootedIn_assocProduct_shift_self`).  For `r ≠ 1` the signs at
  `-5, -17/4, -4, 0, 5` alternate; at the repeated-root point `r = 1` we use the factorization
  `K_1 = 2 * (X + 4) ^ 2 * (3 * X ^ 2 + 6 * X - 32)` (`assocProduct_shift_self_one`, (7));
* the mixed endpoint image `(g - 3/4) ⋆ (g - 5/4) = K_1 - 1/16`
  (`assocProduct_shift_mixed_endpoints`, (8)) is not real-rooted
  (`not_splits_assocProduct_shift_mixed`).  Instead of the root count of the issue we use
  Laguerre's inequality `p' ^ 2 - p * p'' ≥ 0` at `x = -4`, where the value is `-2`.

Consequently (`derivProductPowMap_shift_diagonal_not_mixed`), by the singleton-source criterion
of `RealRooted.DerivativeProduct.ProductPowerCriteria`, `S_g` sends every polynomial rooted in a
single point of `J` to a real-rooted polynomial, while `S_g ((X - 3/4) * (X - 5/4))` is not
real-rooted.  Testing source values one at a time therefore does not certify a source interval;
the mixed squarefree tests of `RealRooted.DerivativeProduct.ProductPowerGenerators` are needed.
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

/-! ### Sign tests -/

/-- A quadratic with the sign pattern `+, -, +` at three increasing points splits. -/
private theorem splits_of_three_signs {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree = 2)
    {x₀ x₁ x₂ : ℝ} (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) (s₀ : 0 < P.eval x₀) (s₁ : P.eval x₁ < 0)
    (s₂ : 0 < P.eval x₂) : P.Splits := by
  have hmono : StrictMono ![x₀, x₁, x₂] := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i
    · simpa using h₀₁
    · simpa using h₁₂
  refine splits_of_strict_sign_changes_fin hP hdeg _ (fun i j h ↦ hmono h) fun i ↦ ?_
  fin_cases i
  · simpa using mul_neg_of_pos_of_neg s₀ s₁
  · simpa using mul_neg_of_neg_of_pos s₁ s₂

/-- A quartic with the sign pattern `+, -, +, -, +` at five increasing points splits. -/
private theorem splits_of_five_signs {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree = 4)
    {x₀ x₁ x₂ x₃ x₄ : ℝ} (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) (h₃₄ : x₃ < x₄)
    (s₀ : 0 < P.eval x₀) (s₁ : P.eval x₁ < 0) (s₂ : 0 < P.eval x₂) (s₃ : P.eval x₃ < 0)
    (s₄ : 0 < P.eval x₄) : P.Splits := by
  have hmono : StrictMono ![x₀, x₁, x₂, x₃, x₄] := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i
    · simpa using h₀₁
    · simpa using h₁₂
    · simpa using h₂₃
    · simpa using h₃₄
  refine splits_of_strict_sign_changes_fin hP hdeg _ (fun i j h ↦ hmono h) fun i ↦ ?_
  fin_cases i
  · simpa using mul_neg_of_pos_of_neg s₀ s₁
  · simpa using mul_neg_of_neg_of_pos s₁ s₂
  · simpa using mul_neg_of_pos_of_neg s₂ s₃
  · simpa using mul_neg_of_neg_of_pos s₃ s₄

/-! ### The product formula -/

private theorem natDegree_intervalWeight : (X ^ 2 - C 20 : ℝ[X]).natDegree = 2 := by
  rw [natDegree_sub_C, natDegree_X_pow]

private theorem coeff_two_intervalWeight : (X ^ 2 - C 20 : ℝ[X]).coeff 2 = 1 := by
  simp [coeff_X_pow]

private theorem natDegree_intervalWeight_le : (X ^ 2 - C 20 : ℝ[X]).natDegree ≤ 2 :=
  natDegree_intervalWeight.le

private theorem coeff_two_intervalWeight_nonneg : 0 ≤ (X ^ 2 - C 20 : ℝ[X]).coeff 2 := by
  rw [coeff_two_intervalWeight]
  norm_num

private theorem natDegree_intervalLevel (s : ℝ) : ((X + C 5) ^ 2 - C s : ℝ[X]).natDegree = 2 := by
  rw [natDegree_sub_C, natDegree_pow, natDegree_X_add_C]

private theorem intervalLevel_ne_zero (s : ℝ) : ((X + C 5) ^ 2 - C s : ℝ[X]) ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_intervalLevel]; lia)

/-- **The product formula (6).**  For `⋆ = assocProduct 1 (X ^ 2 - 20)` and `g = (X + 5) ^ 2`,
`(g - s) ⋆ (g - t) = (g - s) * (g - t) + 5 * (X ^ 2 - 20) * (X + 4) ^ 2`. -/
theorem assocProduct_shift_mixed (s t : ℝ) :
    assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C s) ((X + C 5) ^ 2 - C t) =
      ((X + C 5) ^ 2 - C s) * ((X + C 5) ^ 2 - C t) +
        C 5 * (X ^ 2 - C 20) * (X + C 4) ^ 2 := by
  have hdeg : ((X + C 5) ^ 2 - C s : ℝ[X]).natDegree < 3 := by
    rw [natDegree_intervalLevel]
    lia
  rw [assocProduct, coeff_two_intervalWeight, derivProduct_eq_sum_range hdeg]
  refine Polynomial.funext fun x ↦ ?_
  simp [Finset.sum_range_succ, assocCoeff, Finset.prod_range_succ, Function.iterate_succ_apply',
    derivative_pow]
  ring

private theorem eval_assocProduct_shift_mixed (s t x : ℝ) :
    (assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C s) ((X + C 5) ^ 2 - C t)).eval x =
      ((x + 5) ^ 2 - s) * ((x + 5) ^ 2 - t) + 5 * (x ^ 2 - 20) * (x + 4) ^ 2 := by
  rw [assocProduct_shift_mixed]
  simp

/-- **The repeated-root point (7).**  For `r = 1` the self-product factors as
`2 * (X + 4) ^ 2 * (3 * X ^ 2 + 6 * X - 32)`. -/
theorem assocProduct_shift_self_one :
    assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C 1) ((X + C 5) ^ 2 - C 1) =
      C 2 * (X + C 4) ^ 2 * (C 3 * X ^ 2 + C 6 * X + C (-32)) := by
  rw [assocProduct_shift_mixed]
  refine Polynomial.funext fun x ↦ ?_
  simp
  ring

/-- **The mixed endpoint image (8).**  `(g - 3/4) ⋆ (g - 5/4) = (g - 1) ⋆ (g - 1) - 1/16`. -/
theorem assocProduct_shift_mixed_endpoints :
    assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C (3 / 4)) ((X + C 5) ^ 2 - C (5 / 4)) =
      assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C 1) ((X + C 5) ^ 2 - C 1) - C (1 / 16) := by
  rw [assocProduct_shift_mixed, assocProduct_shift_mixed]
  refine Polynomial.funext fun x ↦ ?_
  simp
  ring

/-! ### Real-rootedness of the self-products on the interval -/

private theorem splits_quadratic_factor : (C 3 * X ^ 2 + C 6 * X + C (-32) : ℝ[X]).Splits := by
  have hdeg : (C 3 * X ^ 2 + C 6 * X + C (-32) : ℝ[X]).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  refine splits_of_three_signs (ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; lia)) hdeg
    (x₀ := -5) (x₁ := -4) (x₂ := 5) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
    norm_num

/-- **Proposition 5, first part.**  For every `r ∈ [3/4, 5/4]` the self-product
`K_r = (g - r) ⋆ (g - r)` is real-rooted with all roots in `W = {x | x ^ 2 - 20 ≤ 0}`, including
the repeated-root case `r = 1`. -/
theorem isRealRootedIn_assocProduct_shift_self {r : ℝ} (hr : r ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    IsRealRootedIn {x | (X ^ 2 - C 20 : ℝ[X]).eval x ≤ 0}
      (assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C r) ((X + C 5) ^ 2 - C r)) := by
  have hw := natDegree_intervalWeight_le
  have hA := coeff_two_intervalWeight_nonneg
  refine isRealRootedIn_of_splits_assocProduct_self one_pos hw hA (intervalLevel_ne_zero r) ?_
  rcases eq_or_ne r 1 with rfl | hr1
  · rw [assocProduct_shift_self_one]
    exact ((Splits.C 2).mul ((Splits.X_add_C 4).pow 2)).mul splits_quadratic_factor
  · have hne : assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C r) ((X + C 5) ^ 2 - C r) ≠ 0 :=
      derivProduct_ne_zero hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg zero_le_one hA)
        (intervalLevel_ne_zero r) (intervalLevel_ne_zero r)
    have hdeg : (assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C r)
        ((X + C 5) ^ 2 - C r)).natDegree = 4 := by
      rw [assocProduct, natDegree_derivProduct hw hA (assocCoeff_zero _ _)
        (assocCoeff_nonneg zero_le_one hA) (intervalLevel_ne_zero r) (intervalLevel_ne_zero r),
        natDegree_intervalLevel]
    have hsq : 0 < (1 - r) ^ 2 :=
      (sq_nonneg _).lt_of_ne (pow_ne_zero 2 (sub_ne_zero.2 hr1.symm)).symm
    obtain ⟨hr₁, hr₂⟩ := hr
    refine splits_of_five_signs hne hdeg (x₀ := -5) (x₁ := -17 / 4) (x₂ := -4) (x₃ := 0)
      (x₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
    rw [eval_assocProduct_shift_mixed] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hr₁) (sub_nonneg.2 hr₂)]

/-! ### Failure of the mixed endpoint product -/

/-- **Proposition 5, second part.**  The mixed endpoint image `(g - 3/4) ⋆ (g - 5/4)` is not
real-rooted.  At `x = -4` it has value `-1/16`, derivative `0` and second derivative `-32`, so
Laguerre's inequality `p' ^ 2 - p * p'' ≥ 0` for real-rooted `p` fails there. -/
theorem not_splits_assocProduct_shift_mixed :
    ¬(assocProduct 1 (X ^ 2 - C 20) ((X + C 5) ^ 2 - C (3 / 4))
      ((X + C 5) ^ 2 - C (5 / 4))).Splits := by
  intro h
  have := laguerre_form_nonneg h (-4)
  rw [assocProduct_shift_mixed] at this
  simp [derivative_pow] at this
  norm_num at this

/-! ### Product-power maps -/

/-- **Diagonal tests do not suffice on an interval** (issue #2371).  For `g = (X + 5) ^ 2` and
`⋆ = assocProduct 1 (X ^ 2 - 20)`, the map `S_g` sends every polynomial rooted in a single point
`r ∈ [3/4, 5/4]` (in particular every `(X - r) ^ n`) to a real-rooted polynomial, but
`S_g ((X - 3/4) * (X - 5/4))` is not real-rooted. -/
theorem derivProductPowMap_shift_diagonal_not_mixed :
    (∀ r ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ p : ℝ[X], IsRealRootedIn {r} p →
      IsRealRootedIn univ (derivProductPowMap (X ^ 2 - C 20)
        (assocCoeff 1 ((X ^ 2 - C 20 : ℝ[X]).coeff 2)) ((X + C 5) ^ 2) p)) ∧
    ¬(derivProductPowMap (X ^ 2 - C 20) (assocCoeff 1 ((X ^ 2 - C 20 : ℝ[X]).coeff 2))
      ((X + C 5) ^ 2) ((X - C (3 / 4)) * (X - C (5 / 4)))).Splits := by
  refine ⟨fun r hr ↦ (forall_isRealRootedIn_derivProductPowMap_singleton_iff one_pos
    natDegree_intervalWeight_le coeff_two_intervalWeight_nonneg (intervalLevel_ne_zero r)).2
    ⟨?_, (isRealRootedIn_assocProduct_shift_self hr).splits⟩, ?_⟩
  · obtain ⟨hr₁, hr₂⟩ := hr
    refine splits_of_three_signs (intervalLevel_ne_zero r) (natDegree_intervalLevel r)
      (x₀ := -7) (x₁ := -5) (x₂ := -3) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
    norm_num <;>
    linarith
  · rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
      derivProductPowMap_X_sub_C (assocCoeff_zero _ _)]
    exact not_splits_assocProduct_shift_mixed

/-- Consequently `S_g` does not send all polynomials rooted in `[3/4, 5/4]` to real-rooted
polynomials, although it does so for the polynomials rooted in each single point. -/
theorem not_forall_isRealRootedIn_derivProductPowMap_Icc :
    ¬∀ p : ℝ[X], IsRealRootedIn (Icc (3 / 4 : ℝ) (5 / 4)) p →
      IsRealRootedIn univ (derivProductPowMap (X ^ 2 - C 20)
        (assocCoeff 1 ((X ^ 2 - C 20 : ℝ[X]).coeff 2)) ((X + C 5) ^ 2) p) := fun h ↦
  derivProductPowMap_shift_diagonal_not_mixed.2 (h _ ((IsRealRootedIn.X_sub_C
    (by norm_num)).mul (IsRealRootedIn.X_sub_C (by norm_num)))).splits

end RealRooted
