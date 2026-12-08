module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorRealRoots
public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorAffine
public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorLimit
public import RealRooted.ThreeTermRecurrence.ShiftedChebyshevFamily
import RealRooted.ThreeTermRecurrence.ShiftedChebyshevRootRegions
import RealRooted.ThreeTermRecurrence.QuadraticNumeratorPrefix
import RealRooted.ThreeTermRecurrence.QuadraticNumeratorNonrealPair

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Nonnegative integer coefficients for the prefix-obstruction family

We reuse the shifted Chebyshev coefficient formula to prove the integrality
and positivity assertion in issue #2687, Section 8. The trigonometric prefix
theorem supplies simple negative roots through the prescribed index.
-/

@[expose] public section

open Polynomial Filter

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- Translation of the unperturbed unit-lag family is the existing shifted Chebyshev family. -/
theorem comp_shift_two (n : ℕ) :
    (polynomial 1 0 0 n).comp (X + C 2) = constantLagFamily 1 2 0 n := by
  apply eq_constantLagFamily_of_recurrence 1 2 0
    (P := fun n => (polynomial 1 0 0 n).comp (X + C 2))
  · simp
  · simp
  · intro m
    have hrec : polynomial 1 0 0 (m + 2) =
        X * polynomial 1 0 0 (m + 1) - polynomial 1 0 0 m := by
      cases m with
      | zero => simp [polynomial_two]; ring
      | succ m => simp [polynomial_add_three]
    rw [hrec]
    simp

/-- The nonnegative integral coefficient formula for `H_n(x + 2)`. -/
theorem coeff_comp_shift_two (n k : ℕ) :
    ((polynomial 1 0 0 n).comp (X + C 2)).coeff k =
      (Nat.choose (n + k + 1) (2 * k + 1) : ℝ) := by
  rw [comp_shift_two]
  change (shiftedChebyshevFamily 0 n).coeff k = _
  rw [shiftedChebyshevFamily_coeff]
  simp only [add_zero, one_mul]
  norm_cast

/-- The positive integral shift of the explicit obstruction with epsilon `1 / N²`. -/
def positivePrefixPolynomial (N n : ℕ) : ℝ[X] :=
  C ((N : ℝ) ^ 2) *
    (polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n).comp (X + C 2)

/-- The nonnegative integral shift has the exact prescribed rational generating function. -/
theorem positivePrefixPolynomial_identity (N : ℕ) (hN : N ≠ 0) :
    affineDenominator 1 1 2 * PowerSeries.mk (positivePrefixPolynomial N) =
      PowerSeries.C (C ((N : ℝ) ^ 2)) +
        PowerSeries.C (C (2 * (N : ℝ) ^ 2)) * PowerSeries.X +
        PowerSeries.C (C ((N : ℝ) ^ 2 + 1)) * PowerSeries.X ^ 2 := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hm : PowerSeries.mk (positivePrefixPolynomial N) =
      PowerSeries.C (C ((N : ℝ) ^ 2)) *
        PowerSeries.mk (fun n =>
          (polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n).comp (X + C 2)) := by
    ext n
    simp only [positivePrefixPolynomial, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  have hident := affineDenominator_mul_mk 1 2 (1 + 1 / (N : ℝ) ^ 2) 1 2
  simp only [C_1, one_mul] at hident
  rw [hm, mul_left_comm, hident]
  have he : (N : ℝ) ^ 2 * (1 + 1 / (N : ℝ) ^ 2) = (N : ℝ) ^ 2 + 1 := by
    field_simp [hNreal]
  simp only [numerator, mul_add, mul_one, ← mul_assoc, ← map_mul, he]
  congr 2
  ring

/-- Every coefficient of the scaled and translated family is a nonnegative integer. -/
theorem positivePrefixPolynomial_coeff (N : ℕ) (hN : N ≠ 0) (n k : ℕ) :
    ∃ a : ℕ, (positivePrefixPolynomial N n).coeff k = a := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  cases n with
  | zero =>
    by_cases hk : k = 0
    · subst k
      exact ⟨N ^ 2, by
        simp only [positivePrefixPolynomial, polynomial_zero, one_comp, mul_one,
          coeff_C_zero, Nat.cast_pow]⟩
    · exact ⟨0, by
        simp only [positivePrefixPolynomial, polynomial_zero, one_comp, mul_one,
          coeff_C, ite_eq_right hk, Nat.cast_zero]⟩
  | succ n =>
    cases n with
    | zero =>
      have he : positivePrefixPolynomial N 1 = C ((N : ℝ) ^ 2) * (X + C 4) := by
        simp only [positivePrefixPolynomial, polynomial_one, add_comp, X_comp, C_comp]
        congr 1
        norm_num [← C_add, add_assoc]
      rw [he, coeff_C_mul]
      cases k with
      | zero => exact ⟨4 * N ^ 2, by simp; ring⟩
      | succ k =>
        cases k with
        | zero => exact ⟨N ^ 2, by simp⟩
        | succ k => exact ⟨0, by simp [coeff_X]⟩
    | succ n =>
      have hrec : polynomial 1 0 0 (n + 2) =
          X * polynomial 1 0 0 (n + 1) - polynomial 1 0 0 n := by
        cases n with
        | zero => simp [polynomial_two]; ring
        | succ n => simp [polynomial_add_three]
      have he : polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) (n + 2) =
          polynomial 1 0 0 (n + 2) + C 2 * polynomial 1 0 0 (n + 1) +
            C (1 + 1 / (N : ℝ) ^ 2) * polynomial 1 0 0 n := by
        rw [polynomial_eq_chebyshev, hrec]
        simp only [C_1, C_add, C_sub]
        ring
      refine ⟨N ^ 2 * (Nat.choose (n + 2 + k + 1) (2 * k + 1)) +
        2 * N ^ 2 * (Nat.choose (n + 1 + k + 1) (2 * k + 1)) +
        (N ^ 2 + 1) * (Nat.choose (n + k + 1) (2 * k + 1)), ?_⟩
      rw [positivePrefixPolynomial, he]
      simp only [add_comp, mul_comp, C_comp, coeff_C_mul, coeff_add,
        coeff_comp_shift_two]
      push_cast
      field_simp [hNreal]

/-- The positive integral family fails to split over `ℝ` in every sufficiently late row. -/
theorem positivePrefixPolynomial_eventually_not_splits (N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ n in atTop, ¬ (positivePrefixPolynomial N n).Splits := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hε : 0 < 1 / (N : ℝ) ^ 2 := by positivity
  have hlate := eventually_not_splits (s := 1) (u := 2)
    (v := 1 + 1 / (N : ℝ) ^ 2) (by norm_num) (by linarith) (by nlinarith)
  filter_upwards [hlate] with n hn hsplit
  apply hn
  have he := (splits_mul_iff_right
    (C_ne_zero.2 (pow_ne_zero 2 hNreal)) (Splits.C ((N : ℝ) ^ 2))).1 hsplit
  exact (splits_iff_comp_splits_of_natDegree_eq_one
    (f := polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n) (by simp)).2 he

/-- Every nonconstant row of the prescribed prefix has simple negative roots,
while all coefficients of the full family are nonnegative integers. -/
theorem positivePrefixPolynomial_simple_neg {N n : ℕ} (hN : 2 ≤ N)
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    IsSimpleRealRooted (positivePrefixPolynomial N n) ∧
      ∀ r ∈ (positivePrefixPolynomial N n).roots, r < 0 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by lia)
  have hp := isSimpleRealRooted_prefix hN hn hnN
  have hsimp := (hp.2.2.comp_C_mul_X_add_C (a := 1) (b := 2) one_ne_zero).C_mul
    (pow_ne_zero 2 hNne)
  simp only [C_1, one_mul] at hsimp
  refine ⟨⟨hsimp.ne_zero, (Splits.C ((N : ℝ) ^ 2)).mul
    (hp.2.1.comp_X_add_C 2), hsimp⟩, ?_⟩
  intro r hr
  have he := ((mem_roots hsimp.ne_zero).1 hr).eq_zero
  simp only [eval_mul, eval_C, eval_comp, eval_add,
    eval_X] at he
  have hrroot : (polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n).IsRoot (r + 2) :=
    (mul_eq_zero.1 he).resolve_left (pow_ne_zero 2 hNne)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · have heq : r + 2 + 2 = 0 := by
      simpa only [polynomial_one, Polynomial.IsRoot.def, eval_add, eval_X, eval_C] using hrroot
    linarith
  · have hloc := roots_prefix hN (by lia : 2 ≤ n) hnN (r + 2)
      ((mem_roots hp.1).2 hrroot)
    linarith [hloc.2]

/-- The nonnegative integral family eventually has exactly two nonreal roots,
counted with multiplicity. -/
theorem positivePrefixPolynomial_nonreal_card (N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ n in atTop,
      ((((positivePrefixPolynomial N n).map (algebraMap ℝ ℂ)).roots).filter
        (fun z => z.im ≠ 0)).card = 2 := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hNcomplex : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hε : 0 < 1 / (N : ℝ) ^ 2 := by positivity
  filter_upwards [eventually_nonreal_pair (s := 1) (u := 2)
    (v := 1 + 1 / (N : ℝ) ^ 2) (by norm_num) (by linarith) (by nlinarith)] with n hn
  obtain ⟨z, _, _, hpair⟩ := hn
  let p := (polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n).map (algebraMap ℝ ℂ)
  have he : (positivePrefixPolynomial N n).map (algebraMap ℝ ℂ) =
      C ((N : ℂ) ^ 2) * p.comp (X + C 2) := by
    simp [positivePrefixPolynomial, p, map_comp, Complex.coe_algebraMap]
  rw [he, roots_C_mul _ (pow_ne_zero 2 hNcomplex)]
  have hroots : (p.comp (X + C 2)).roots = p.roots.map (fun z => z - 2) := by
    simpa using roots_comp_C_mul_X_add_C p (1 : ℂ) 2 isUnit_one
  rw [hroots]
  have htwo : (2 : ℂ).im = 0 := by norm_num
  simp only [Multiset.filter_map, Function.comp_def, Complex.sub_im,
    htwo, sub_zero, Multiset.card_map]
  rw [hpair]
  simp

end RealRooted.QuadraticNumerator
