module

public import RealRooted.ThreeTermRecurrence.QuadraticNumerator
public import RealRooted.SimpleRoots
import RealRooted.Favard
import RealRooted.Interlacing.Euclid
import RealRooted.Interlacing.OuterDifference
import RealRooted.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Converse

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Positive regions for quadratic-numerator rows

We prove the Favard region and the real-factor region from issue #2687.
Weak proper position is distinguished from the no-common-root condition needed
for genuine strict interlacing.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

private theorem positive_lags {s v : ℝ} (hs : 0 < s) (hv : v < s) (n : ℕ) :
    0 < (if n + 1 = 1 then s - v else s) := by
  split_ifs
  · linarith
  · exact hs

/-- In the strict Favard region, consecutive rows interlace. -/
theorem strictInterl_of_lt {s v : ℝ} (hs : 0 < s) (hv : v < s) (u : ℝ) (n : ℕ) :
    StrictInterl (polynomial s u v n) (polynomial s u v (n + 1)) :=
  favardInterlacing (satisfiesFavardRecurrence s u v) (positive_lags hs hv) n

/-- Every row has simple real roots in the strict Favard region. -/
theorem isSimpleRealRooted_of_lt {s v : ℝ} (hs : 0 < s) (hv : v < s) (u : ℝ) (n : ℕ) :
    IsSimpleRealRooted (polynomial s u v n) := by
  refine ⟨(isMonicOfDegree s u v n).monic.ne_zero,
    (strictInterl_of_lt hs hv u n).1.2, ?_⟩
  intro r hr
  exact rootMultiplicity_eq_one_of_favard (satisfiesFavardRecurrence s u v)
    (positive_lags hs hv) n hr

/-- Consecutive rows have no common real root in the strict Favard region. -/
theorem no_common_root_of_lt {s v : ℝ} (hs : 0 < s) (hv : v < s) (u : ℝ)
    (n : ℕ) (r : ℝ) :
    ¬ ((polynomial s u v n).IsRoot r ∧ (polynomial s u v (n + 1)).IsRoot r) := by
  rintro ⟨h, hnext⟩
  exact noCommonRoot_succ_of_favard (satisfiesFavardRecurrence s u v)
    (positive_lags hs hv) n r h hnext

/-- Nonnegative lags give weak interlacing, including zero lag and the boundary. -/
theorem strictInterl_of_nonneg {s v : ℝ} (hs : 0 ≤ s) (hv : v ≤ s)
    (u : ℝ) (n : ℕ) :
    StrictInterl (polynomial s u v n) (polynomial s u v (n + 1)) := by
  apply Interlaces.toStrictInterl
  apply threeTerm_interlaces_of_eval_nonpos
    (P := polynomial s u v) (D₀ := 0)
    (a := fun _ => X) (b := fun n => -C (if n = 0 then s - v else s))
  · intro n
    rw [polynomial]
    ring
  · intro n
    simpa using (isMonicOfDegree s u v n).natDegree_eq
  · intro n
    rw [(isMonicOfDegree s u v n).monic.leadingCoeff]
    norm_num
  · intro n r
    simp only [eval_neg, eval_C]
    split_ifs
    · linarith
    · linarith
  · exact interlaces_one_linear (by simp)

/-- Weak interlacing includes the shared-factor boundary `v = s`. -/
theorem strictInterl_of_le {s v : ℝ} (hs : 0 < s) (hv : v ≤ s) (u : ℝ) (n : ℕ) :
    StrictInterl (polynomial s u v n) (polynomial s u v (n + 1)) := by
  rcases hv.lt_or_eq with hv | rfl
  · exact strictInterl_of_lt hs hv u n
  · cases n with
    | zero =>
      exact (interlaces_one_linear (by simp)).toStrictInterl
    | succ n =>
      rw [polynomial_boundary, polynomial_boundary]
      exact (strictInterl_of_lt hs hs 0 n).mul_both_of_splits
        (Splits.of_natDegree_le_one (by simp)) (X_add_C_ne_zero u)

/-- The Favard region, including its boundary, gives splitting of every row. -/
theorem splits_of_le {s v : ℝ} (hs : 0 < s) (hv : v ≤ s) (u : ℝ) (n : ℕ) :
    (polynomial s u v n).Splits :=
  (strictInterl_of_le hs hv u n).1.2

/-- The first pair forces the sharp weak-interlacing inequality. -/
theorem le_of_strictInterl {s u v : ℝ}
    (h : StrictInterl (polynomial s u v 1) (polynomial s u v 2)) : v ≤ s := by
  have hf : HasPosLeadingCoeff (polynomial s u v 1) := by
    rw [HasPosLeadingCoeff, (isMonicOfDegree s u v 1).monic.leadingCoeff]
    norm_num
  have hg : HasPosLeadingCoeff (polynomial s u v 2) := by
    rw [HasPosLeadingCoeff, (isMonicOfDegree s u v 2).monic.leadingCoeff]
    norm_num
  have he := h.eval_mul_derivative_nonpos_of_left_root hf hg
    (show (polynomial s u v 1).IsRoot (-u) from by simp)
  simpa [polynomial, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C] using he

/-- All consecutive pairs weakly interlace exactly in the Favard half-plane. -/
theorem forall_strictInterl_iff {s u v : ℝ} (hs : 0 < s) :
    (∀ n, StrictInterl (polynomial s u v n) (polynomial s u v (n + 1))) ↔ v ≤ s := by
  exact ⟨fun h => le_of_strictInterl (h 1), fun hv n => strictInterl_of_le hs hv u n⟩

/-- Genuine strict interlacing is weak interlacing with no shared real root. -/
theorem forall_strictInterl_no_common_root_iff {s u v : ℝ} (hs : 0 < s) :
    (∀ n, StrictInterl (polynomial s u v n) (polynomial s u v (n + 1)) ∧
      ∀ r, ¬ ((polynomial s u v n).IsRoot r ∧
        (polynomial s u v (n + 1)).IsRoot r)) ↔ v < s := by
  constructor
  · intro h
    have hv := le_of_strictInterl (h 1).1
    have hne : v ≠ s := by
      intro heq
      apply (h 1).2 (-u)
      constructor
      · simp
      · rw [Polynomial.IsRoot.def, polynomial_two_eval_neg, heq, sub_self]
    exact lt_of_le_of_ne hv hne
  · intro hv n
    exact ⟨strictInterl_of_lt hs hv u n, no_common_root_of_lt hs hv u n⟩

/-- Factoring the numerator expresses the rows as a pencil of a positive Favard family. -/
theorem polynomial_eq_pencil (s a b : ℝ) (n : ℕ) :
    polynomial s (a + b) (a * b) (n + 1) =
      polynomial s a 0 (n + 1) + C b * polynomial s a 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [C_add]; ring
  | one => simp [polynomial_two, C_add, C_sub, C_mul]; ring
  | more n hprev hnext =>
    have hrec : polynomial s a 0 (n + 2) =
        X * polynomial s a 0 (n + 1) - C s * polynomial s a 0 n := by
      cases n with
      | zero => simp [polynomial_two]; ring
      | succ n => exact polynomial_add_three s a 0 n
    rw [polynomial_add_three, hprev, hnext, polynomial_add_three, hrec]
    ring

/-- Every row splits when the quadratic numerator has two real factors. -/
theorem splits_of_factors {s : ℝ} (hs : 0 < s) (a b : ℝ) (n : ℕ) :
    (polynomial s (a + b) (a * b) n).Splits := by
  cases n with
  | zero => simp
  | succ n =>
    rw [polynomial_eq_pencil]
    have h := allComboRealRooted_of_strictInterl (strictInterl_of_lt hs hs a n) b 1
    simpa [add_comm] using h

/-- Rows in the real-factor region have simple roots, even when adjacent rows
of the original family do not interlace. -/
theorem isSimpleRealRooted_of_factors {s : ℝ} (hs : 0 < s) (a b : ℝ) (n : ℕ) :
    IsSimpleRealRooted (polynomial s (a + b) (a * b) n) := by
  refine ⟨(isMonicOfDegree s (a + b) (a * b) n).monic.ne_zero,
    splits_of_factors hs a b n, ?_⟩
  cases n with
  | zero => exact hasSimpleRoots_of_natDegree_le_one one_ne_zero (by simp)
  | succ n =>
    have hp := strictInterl_of_lt hs hs a n
    have hall := (allComboRealRooted_of_strictInterl hp).linear_recombination
      (p := polynomial s a 0 n)
      (q := polynomial s (a + b) (a * b) (n + 1))
      (a := 1) (b := 0) (c := b) (d := 1)
      (by simp) (by rw [polynomial_eq_pencil]; simp [add_comm])
    have hdeg : (polynomial s (a + b) (a * b) (n + 1)).natDegree =
        (polynomial s a 0 n).natDegree + 1 := by
      rw [(isMonicOfDegree s (a + b) (a * b) (n + 1)).natDegree_eq,
        (isMonicOfDegree s a 0 n).natDegree_eq]
    have hint := StrictInterl.forward_of_orientation_of_succDegree hdeg
      (strictInterl_of_allComboRealRooted hp.1.1 hp.1.2
        (isMonicOfDegree s (a + b) (a * b) (n + 1)).monic.ne_zero
        hall.right_splits hall (Or.inl hdeg.symm))
    exact (hint.hasSimpleRoots_of_no_common_root (by
      intro r hr
      have he := hr.2
      rw [Polynomial.IsRoot.def, polynomial_eq_pencil, eval_add, eval_mul,
        (show (polynomial s a 0 n).eval r = 0 from hr.1), mul_zero, add_zero] at he
      exact no_common_root_of_lt hs hs a n r ⟨hr.1, he⟩)).2

/-- The second positive region also retains the simple-root conclusion. -/
theorem isSimpleRealRooted_of_discriminant {s u v : ℝ} (hs : 0 < s)
    (hD : 4 * v ≤ u ^ 2) (n : ℕ) : IsSimpleRealRooted (polynomial s u v n) := by
  let a := (u + Real.sqrt (u ^ 2 - 4 * v)) / 2
  let b := (u - Real.sqrt (u ^ 2 - 4 * v)) / 2
  have hsum : a + b = u := by dsimp [a, b]; ring
  have hprod : a * b = v := by
    dsimp [a, b]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u ^ 2 - 4 * v)]
  rw [← hsum, ← hprod]
  exact isSimpleRealRooted_of_factors hs a b n

/-- The discriminant criterion gives the second positive region. -/
theorem splits_of_discriminant {s u v : ℝ} (hs : 0 < s) (hD : 4 * v ≤ u ^ 2)
    (n : ℕ) : (polynomial s u v n).Splits :=
  (isSimpleRealRooted_of_discriminant hs hD n).2.1

end RealRooted.QuadraticNumerator
