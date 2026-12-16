module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Nonvanishing from positive evaluations

The values of a polynomial sequence at one point satisfy a scalar recurrence.  Nonnegative
coefficients, or an invariant lower bound on consecutive ratios, keep these values positive,
so no row is zero.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, files
`ProofsOeis/Tactic/RowPositiveEvaluation.lean` and `ProofsOeis/Tactic/RowEvaluationCone.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.PositiveEvaluation

/-- Nonnegative recurrence coefficients and an initial window propagate nonnegativity. -/
theorem nonneg_of_recurrence {f : ℕ → ℝ} (order : ℕ) (a : ℕ → Fin order → ℝ)
    (hrec : ∀ n, f (n + order) = ∑ i : Fin order, a n i * f (n + i))
    (ha : ∀ n i, 0 ≤ a n i) (hseed : ∀ i < order, 0 ≤ f i) : ∀ n, 0 ≤ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < order
      · exact hseed n hn
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
        rw [Nat.add_comm order t, hrec]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (ha t i) (ih (t + i) (by have := i.isLt; lia))

/-- A positive earlier coefficient propagates a certified residue of the initial window. -/
theorem positive_residue_of_recurrence {f : ℕ → ℝ} (order start : ℕ)
    (pivot : Fin order) (hpivot : start ≤ pivot) (period residue : ℕ)
    (hstep : (pivot : ℕ) % period = order % period)
    (a : ℕ → Fin order → ℝ)
    (hrec : ∀ n, f (n + order) = ∑ i : Fin order, a n i * f (n + i))
    (ha : ∀ n i, 0 ≤ a n i)
    (hpositive : ∀ n, 0 < a n pivot)
    (hseed : ∀ i < order, 0 ≤ f i)
    (hstart : ∀ i < order, start ≤ i → i % period = residue → 0 < f i) :
    ∀ n, start ≤ n → n % period = residue → 0 < f n := by
  have hall := nonneg_of_recurrence order a hrec ha hseed
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn hresidue
      by_cases hlt : n < order
      · exact hstart n hlt hn hresidue
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
        rw [Nat.add_comm order t, hrec]
        apply Finset.sum_pos'
        · intro i _
          exact mul_nonneg (ha t i) (hall (t + i))
        · refine ⟨pivot, Finset.mem_univ _, ?_⟩
          apply mul_pos (hpositive t)
          apply ih (t + pivot) (by have := pivot.isLt; lia) (by lia)
          have hmod : (t + (pivot : ℕ)) % period = (t + order) % period := by
            calc
              (t + (pivot : ℕ)) % period =
                  (t % period + (pivot : ℕ) % period) % period := Nat.add_mod _ _ _
              _ = (t % period + order % period) % period := by rw [hstep]
              _ = (t + order) % period := (Nat.add_mod _ _ _).symm
          rw [hmod]
          simpa only [Nat.add_comm] using hresidue

/-- A nonzero evaluation certified through an earlier positive lag in the requested residue. -/
theorem ne_zero_of_evaluation_recurrence {P : ℕ → ℝ[X]} (x sign : ℝ)
    (order start : ℕ) (pivot : Fin order) (hpivot : start ≤ pivot) (period residue : ℕ)
    (hstep : (pivot : ℕ) % period = order % period)
    (a : ℕ → Fin order → ℝ)
    (hrec : ∀ n, sign * (P (n + order)).eval x =
      ∑ i : Fin order, a n i * (sign * (P (n + i)).eval x))
    (ha : ∀ n i, 0 ≤ a n i)
    (hpositive : ∀ n, 0 < a n pivot)
    (hseed : ∀ i < order, 0 ≤ sign * (P i).eval x)
    (hstart : ∀ i < order, start ≤ i → i % period = residue → 0 < sign * (P i).eval x)
    (n : ℕ) (hn : start ≤ n) (hresidue : n % period = residue) : P n ≠ 0 := by
  have hpos := positive_residue_of_recurrence order start pivot hpivot period residue hstep a
    hrec ha hpositive hseed hstart n hn hresidue
  intro hz
  simp only [hz, eval_zero, mul_zero, lt_self_iff_false] at hpos

/-- A positive latest-row multiplier only needs positivity of the final seed. -/
theorem ne_zero_of_latest_evaluation_recurrence {P : ℕ → ℝ[X]} (x sign : ℝ)
    (order : ℕ) (horder : 0 < order) (a : ℕ → Fin order → ℝ)
    (hrec : ∀ n, sign * (P (n + order)).eval x =
      ∑ i : Fin order, a n i * (sign * (P (n + i)).eval x))
    (ha : ∀ n i, 0 ≤ a n i)
    (hlast : ∀ n, 0 < a n ⟨order - 1, by lia⟩)
    (hseed : ∀ i < order, 0 ≤ sign * (P i).eval x)
    (hstart : 0 < sign * (P (order - 1)).eval x)
    (n : ℕ) (hn : order - 1 ≤ n) : P n ≠ 0 := by
  refine ne_zero_of_evaluation_recurrence (P := P) x sign order (order - 1)
    ⟨order - 1, by lia⟩ (by exact Nat.le_refl (order - 1)) 1 0
    (by simp only [Nat.mod_one]) a hrec ha hlast hseed ?_ n hn (Nat.mod_one n)
  intro i hi hlo _
  have : i = order - 1 := by lia
  subst i
  exact hstart

/-- A positive lower bound on consecutive ratios allows a negative older-row coefficient. -/
theorem positive_and_ratio_of_recurrence (f a b : ℕ → ℝ) (c : ℝ)
    (hc : 0 < c) (h0 : 0 < f 0) (h1 : c * f 0 ≤ f 1)
    (step : ∀ n, f (n + 2) = a n * f (n + 1) + b n * f n)
    (ha : ∀ n, c ≤ a n) (hab : ∀ n, 0 ≤ c * (a n - c) + b n) :
    ∀ n, 0 < f n ∧ c * f n ≤ f (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    have hp : 0 < f (n + 1) := lt_of_lt_of_le (mul_pos hc ih.1) ih.2
    refine ⟨hp, ?_⟩
    rw [step n]
    have hm := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr (ha n))
    have hr := mul_nonneg (hab n) (le_of_lt ih.1)
    nlinarith only [hm, hr]

/-- A separate positive prefix permits a recurrence beginning at a later initial window. -/
theorem positive_of_shifted_recurrence (f a b : ℕ → ℝ) (start : ℕ) (c : ℝ)
    (hc : 0 < c) (hprefix : ∀ i < start, 0 < f i)
    (h0 : 0 < f start) (h1 : c * f start ≤ f (start + 1))
    (step : ∀ n, f (start + n + 2) =
      a n * f (start + n + 1) + b n * f (start + n))
    (ha : ∀ n, c ≤ a n) (hab : ∀ n, 0 ≤ c * (a n - c) + b n) :
    ∀ n, 0 < f n := by
  have tail := positive_and_ratio_of_recurrence (fun n => f (start + n)) a b c hc
    (by simpa using h0) (by simpa using h1)
    (by intro n; simpa only [Nat.add_assoc] using step n) ha hab
  intro n
  by_cases hn : n < start
  · exact hprefix n hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    exact (tail k).1

/-- A positive evaluation cone certifies nonzeroness independently of coefficient signs. -/
theorem ne_zero_of_evaluation_cone {P : ℕ → ℝ[X]} (x sign : ℝ)
    (a b : ℕ → ℝ) (start : ℕ) (c : ℝ)
    (hc : 0 < c) (hprefix : ∀ i < start, 0 < sign * (P i).eval x)
    (h0 : 0 < sign * (P start).eval x)
    (h1 : c * (sign * (P start).eval x) ≤ sign * (P (start + 1)).eval x)
    (step : ∀ n, sign * (P (start + n + 2)).eval x =
      a n * (sign * (P (start + n + 1)).eval x) +
      b n * (sign * (P (start + n)).eval x))
    (ha : ∀ n, c ≤ a n) (hab : ∀ n, 0 ≤ c * (a n - c) + b n) :
    ∀ n, P n ≠ 0 := by
  have hp := positive_of_shifted_recurrence (fun n => sign * (P n).eval x)
    a b start c hc hprefix h0 h1 step ha hab
  intro n hz
  have := hp n
  simp only [hz, eval_zero, mul_zero, lt_self_iff_false] at this

end RealRooted.PositiveEvaluation
