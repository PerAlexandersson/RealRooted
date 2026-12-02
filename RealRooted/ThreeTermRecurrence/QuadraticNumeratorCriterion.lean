module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorInterlacing
public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorLimit
public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorSeries

import Mathlib.Tactic.NormNum

/-!
# The sharp quadratic-numerator criterion

For `s > 0`, issue #2687 distinguishes all-row splitting, consecutive weak
interlacing, and genuine strict interlacing. The rational identity gate
retains the numerator rather than fitting a finite prefix.
-/

public section

open Polynomial Filter

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The sharp all-row real-rootedness criterion for positive lag. -/
theorem forall_splits_iff {s u v : ℝ} (hs : 0 < s) :
    (∀ n, (polynomial s u v n).Splits) ↔ v ≤ s ∨ 4 * v ≤ u ^ 2 := by
  constructor
  · intro h
    by_contra hregion
    push Not at hregion
    obtain ⟨n, hn⟩ := (eventually_not_splits hs hregion.1 hregion.2).exists
    exact hn (h n)
  · rintro (hv | hD) n
    · exact splits_of_le hs hv u n
    · exact splits_of_discriminant hs hD n

/-- Weak interlacing in the successor-degree convention has the sharp half-plane criterion. -/
theorem forall_interlaces_iff {s u v : ℝ} (hs : 0 < s) :
    (∀ n, Interlaces (polynomial s u v n) (polynomial s u v (n + 1))) ↔ v ≤ s := by
  constructor
  · intro h
    exact le_of_strictInterl (h 1).toStrictInterl
  · intro hv n
    exact (strictInterl_of_le hs hv u n).toInterlaces (by
      rw [(isMonicOfDegree s u v n).natDegree_eq,
        (isMonicOfDegree s u v (n + 1)).natDegree_eq])

/-- Every row has simple real roots and consecutive rows genuinely strictly interlace
exactly when `v < s`. The common-root clause makes the strictness explicit. -/
theorem forall_simple_strict_interlacing_iff {s u v : ℝ} (hs : 0 < s) :
    (∀ n, IsSimpleRealRooted (polynomial s u v n) ∧
      Interlaces (polynomial s u v n) (polynomial s u v (n + 1)) ∧
      ∀ r, ¬ ((polynomial s u v n).IsRoot r ∧
        (polynomial s u v (n + 1)).IsRoot r)) ↔ v < s := by
  constructor
  · intro h
    exact (forall_strictInterl_no_common_root_iff hs).1 fun n =>
      ⟨(h n).2.1.toStrictInterl, (h n).2.2⟩
  · intro hv n
    refine ⟨isSimpleRealRooted_of_lt hs hv u n, ?_, no_common_root_of_lt hs hv u n⟩
    exact (strictInterl_of_lt hs hv u n).toInterlaces (by
      rw [(isMonicOfDegree s u v n).natDegree_eq,
        (isMonicOfDegree s u v (n + 1)).natDegree_eq])

/-- An exact denominator-cleared identity gives the same sharp all-row criterion. -/
theorem forall_splits_iff_of_identity {P : ℕ → ℝ[X]} {s u v : ℝ} (hs : 0 < s)
    (h : denominator s * PowerSeries.mk P = numerator u v) :
    (∀ n, (P n).Splits) ↔ v ≤ s ∨ 4 * v ≤ u ^ 2 := by
  have he : P = polynomial s u v := funext (eq_polynomial_of_identity h)
  rw [he]
  exact forall_splits_iff hs

/-- A nonzero real affine change of variable preserves the sharp all-row criterion. -/
theorem forall_splits_comp_affine_iff {s u v a b : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (∀ n, ((polynomial s u v n).comp (C a * X + C b)).Splits) ↔
      v ≤ s ∨ 4 * v ≤ u ^ 2 := by
  rw [← forall_splits_iff hs]
  apply forall_congr'
  intro n
  exact (splits_iff_comp_splits_of_natDegree_eq_one
    (f := polynomial s u v n) (natDegree_linear ha)).symm

/-- The constant-`B` two-factor denominator in #2526 is the positive-lag criterion
under its invertible affine substitution. -/
theorem forall_splits_two_factor_iff {p q u v β : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hβ : β ≠ 0) :
    (∀ n, ((polynomial (p * q) u v n).comp (C β * X + C (p + q))).Splits) ↔
      v ≤ p * q ∨ 4 * v ≤ u ^ 2 :=
  forall_splits_comp_affine_iff (mul_pos hp hq) hβ

end RealRooted.QuadraticNumerator
