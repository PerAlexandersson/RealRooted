module

public import RealRooted.GammaTransform.Preservation
public import RealRooted.ThreeTermRecurrence.ShiftedChebyshevRootRegions
import Mathlib.Tactic

/-!
# Gamma transforms of reflected Chebyshev families

The gamma transform of a reflected shifted Chebyshev family satisfies an order-two recurrence
and splits over the reals.  Affine substitutions and scalar multiples are included.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/RowGammaChebyshev.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.GammaChebyshev

/-- The reflected shifted Chebyshev family with rescaled variable. -/
def gammaSource (c t : ℝ) (n : ℕ) : ℝ[X] :=
  (reflectedShiftedChebyshevFamily c n).comp (C t * X)

theorem reflected_degree_le (c : ℝ) (n : ℕ) :
    (reflectedShiftedChebyshevFamily c n).natDegree ≤ n := by
  rw [reflectedShiftedChebyshevFamily_eq_reflect]
  have h := (constantLagFamily_isMonicOfDegree 1 2 c n).natDegree_eq
  simpa only [shiftedChebyshevFamily, h, max_self] using
    (natDegree_reflect_le (N := n) (p := shiftedChebyshevFamily c n))

/-- The reflected companion family has nonnegative coefficients in its full parameter range. -/
theorem reflected_pf (c : ℝ) (hc : -1 ≤ c) (n : ℕ) :
    IsPFPolynomial (reflectedShiftedChebyshevFamily c n) := by
  have hnn : HasNonnegCoeffs (reflectedShiftedChebyshevFamily c n) := by
    intro k
    by_cases hk0 : k = 0
    · subst k
      rw [reflectedShiftedChebyshevFamily_coeff_zero]
      norm_num
    by_cases hkn : k ≤ n
    · rw [reflectedShiftedChebyshevFamily_coeff c n k (by lia) hkn]
      have h : 0 ≤ 1 + c := by linarith
      positivity
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reflected_degree_le c n) (by lia))]
  exact ⟨hnn, Or.inr (reflectedShiftedChebyshevFamily_splits c n),
    roots_nonpos_of_hasNonnegCoeffs hnn⟩

theorem gammaSource_pf (c t : ℝ) (hc : -1 ≤ c) (ht : 0 < t) (n : ℕ) :
    IsPFPolynomial (gammaSource c t n) := by
  simpa only [gammaSource, map_zero, add_zero] using
    IsPFPolynomial.comp_C_mul_X_add_C (a := t) (d := 0) ht le_rfl (reflected_pf c hc n)

theorem gammaSource_degree_le (c t : ℝ) (ht : 0 < t) (n : ℕ) :
    (gammaSource c t n).natDegree ≤ n := by
  rw [gammaSource, natDegree_comp, natDegree_C_mul_X t (ne_of_gt ht), mul_one]
  exact reflected_degree_le c n

theorem gammaSource_coeff_zero (c t : ℝ) (n : ℕ) : (gammaSource c t n).coeff 0 = 1 := by
  rw [gammaSource, coeff_zero_eq_eval_zero, eval_comp]
  simpa only [eval_mul, eval_C, eval_X, mul_zero, ← coeff_zero_eq_eval_zero] using
    reflectedShiftedChebyshevFamily_coeff_zero c n

theorem gammaSource_step (c t : ℝ) (n : ℕ) :
    gammaSource c t (n + 2) = gammaSource c t (n + 1) +
      C (2 * t) * (X * gammaSource c t (n + 1)) +
      C (-(t ^ 2)) * (X * (X * gammaSource c t n)) := by
  simp only [gammaSource, reflectedShiftedChebyshevFamily, add_comp, sub_comp,
    mul_comp, pow_comp, X_comp, C_comp, one_comp]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one]
  ring

/-- The gamma transform of the rescaled reflected Chebyshev family. -/
def gammaLift (c t : ℝ) (n : ℕ) : ℝ[X] :=
  gammaTransform (2 * n) (gammaSource c t n)

theorem gammaLift_zero (c t : ℝ) : gammaLift c t 0 = 1 := by
  simp [gammaLift, gammaSource, reflectedShiftedChebyshevFamily, gammaTransform,
    gammaBasisTerm]

lemma gammaSource_one (c t : ℝ) :
    gammaSource c t 1 = 1 + C ((2 + c) * t) * X := by
  simp only [gammaSource, reflectedShiftedChebyshevFamily, add_comp, mul_comp,
    C_comp, X_comp, one_comp]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  ring

theorem gammaLift_one (c t : ℝ) :
    gammaLift c t 1 = (X + 1) ^ 2 + C ((2 + c) * t) * X := by
  change gammaTransform 2 (gammaSource c t 1) = _
  rw [gammaSource_one]
  norm_num [gammaTransform, gammaBasisTerm, Finset.sum_range_succ, Polynomial.coeff_one]

/-- The gamma transform transports the complete reflected recurrence. -/
theorem gammaLift_step (c t : ℝ) (ht : 0 < t) (n : ℕ) :
    gammaLift c t (n + 2) = ((X + 1) ^ 2 + C (2 * t) * X) * gammaLift c t (n + 1) -
      C (t ^ 2) * X ^ 2 * gammaLift c t n := by
  have hdeg : (gammaSource c t (n + 1)).natDegree ≤ (2 * (n + 1)) / 2 := by
    have := gammaSource_degree_le c t ht (n + 1)
    lia
  dsimp only [gammaLift]
  rw [gammaSource_step, gammaTransform_add, gammaTransform_add,
    gammaTransform_C_mul, gammaTransform_C_mul,
    show 2 * (n + 2) = 2 * (n + 1) + 2 by lia,
    gammaTransform_pad_two hdeg, gammaTransform_X_mul_two (2 * (n + 1)),
    show 2 * (n + 1) = 2 * n + 2 by lia,
    gammaTransform_X_mul_two (2 * n + 2), gammaTransform_X_mul_two (2 * n)]
  rw [map_neg]
  ring

theorem gammaLift_splits (c t : ℝ) (hc : -1 ≤ c) (ht : 0 < t) (n : ℕ) :
    (gammaLift c t n).Splits := by
  have hpf := gammaSource_pf c t hc ht n
  apply (isRealRooted_gammaTransform_of_isRealRooted_of_hasNonnegCoeffs
    (γ := gammaSource c t n) (d := 2 * n) ?_ ?_ hpf.splits hpf.hasNonnegCoeffs).2
  · have := gammaSource_degree_le c t ht n
    lia
  · intro hz
    have := gammaSource_coeff_zero c t n
    simp only [hz, coeff_zero] at this
    norm_num at this

/-- Affine copies and arbitrary scalar multiples are certified by both seeds and all ranks. -/
theorem splits_of_gamma_recurrence {P : ℕ → ℝ[X]} (c t scale : ℝ) (z : ℝ[X])
    (hc : -1 ≤ c) (ht : 0 < t) (hz : z.natDegree ≤ 1)
    (hp0 : P 0 = C scale)
    (hp1 : P 1 = C scale * ((z + 1) ^ 2 + C ((2 + c) * t) * z))
    (hrec : ∀ n, P (n + 2) = ((z + 1) ^ 2 + C (2 * t) * z) * P (n + 1) -
      C (t ^ 2) * z ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  let M := fun n => C scale * (gammaLift c t n).comp z
  have hM : ∀ n, M (n + 2) = ((z + 1) ^ 2 + C (2 * t) * z) * M (n + 1) -
      C (t ^ 2) * z ^ 2 * M n := by
    intro n
    dsimp only [M]
    rw [gammaLift_step c t ht]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp]
    ring
  have hlink : ∀ n, P n = M n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [M, gammaLift_zero] using hp0
    | one =>
        simpa only [M, gammaLift_one, add_comp, mul_comp, pow_comp, X_comp, C_comp,
          one_comp] using hp1
    | more n h0 h1 => rw [hrec, hM, h0, h1]
  rw [hlink]
  exact ((gammaLift_splits c t hc ht n).comp_of_natDegree_le_one hz).C_mul scale

end RealRooted.GammaChebyshev
