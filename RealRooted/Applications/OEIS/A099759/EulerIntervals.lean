module

public import RealRooted.Applications.OEIS.A099759.EulerCoefficients
public import RealRooted.Interlacing.EulerPolynomialForcing
import RealRooted.PFPolynomial.LowCoefficients
import RealRooted.DegreeDropReversal
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

import RealRooted.Applications.OEIS.A099759.EulerRows

/-!
# Moving amplitude intervals for A099759

The product estimate and interval extension in the unpublished A099759
short proof. The proof uses the library's positive-factor evaluation bound
and the uniform coefficient invariant, rather than root sampling.
-/

@[expose] public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The negative-root magnitudes on which the amplitude invariant is stored. -/
noncomputable def amplitudeDomain (n : ℕ) : Set ℝ :=
  Set.Icc (2 / (interiorRow n).coeff 0) 1

/-- The point-dependent budget, including the margin needed to restore endpoints. -/
noncomputable def amplitudeBudget (n : ℕ) (t : ℝ) : ℝ := 4 * (n : ℝ) + 5 + t⁻¹

/-- The product lower bound in scaled root-magnitude coordinates. -/
theorem interiorRow_mul_eval_neg_ge {n : ℕ} (hn : 8 ≤ n)
    (hs : (interiorRow n).Splits) {t : ℝ} (ht : 0 ≤ t)
    (hw : t * (interiorRow n).coeff 0 ≤ 21 / 5) :
    (t * (interiorRow n).coeff 0) *
        (1 - (4 / 25 : ℝ) * (t * (interiorRow n).coeff 0)) ≤
      t * (interiorRow n).eval (-t) := by
  obtain ⟨ha, hb, -, -⟩ := interiorRow_coefficient_bounds hn
  have hp : IsPFPolynomial (interiorRow n) :=
    IsPFPolynomial.of_realRooted_nonneg (interiorRow_hasNonnegCoeffs n) hs
  have htb := mul_le_mul_of_nonneg_left hb ht
  have hsmall : t * (interiorRow n).coeff 1 ≤ (interiorRow n).coeff 0 := by
    have hgap : 0 ≤ 1 - (4 / 25 : ℝ) * (t * (interiorRow n).coeff 0) := by linarith
    have hprod := mul_nonneg ha.le hgap
    nlinarith only [htb, hprod]
  have he := hp.coeff_zero_sub_mul_coeff_one_le_eval_neg ha ht hsmall
  have he' := mul_le_mul_of_nonneg_left he ht
  have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  nlinarith only [he', hb']

/-- The product estimate excludes a small root of the next row. -/
theorem interiorRow_next_eval_neg_pos {n : ℕ} (hn : 8 ≤ n)
    (hs : (interiorRow (n + 1)).Splits) {t : ℝ}
    (ht : 0 < t) (htbound : t ≤ 2 / (interiorRow n).coeff 0) :
    0 < (interiorRow (n + 1)).eval (-t) := by
  obtain ⟨ha, -, -, hratio⟩ := interiorRow_coefficient_bounds hn
  have ha' := (interiorRow_coefficient_bounds (n := n + 1) (by lia)).1
  have hta : t * (interiorRow n).coeff 0 ≤ 2 := (le_div_iff₀ ha).mp htbound
  have hprod := mul_le_mul_of_nonneg_left hratio ht.le
  have hw : t * (interiorRow (n + 1)).coeff 0 ≤ 21 / 5 := by nlinarith only [hta, hprod]
  have he := interiorRow_mul_eval_neg_ge (n := n + 1) (by lia) hs ht.le hw
  have hleft : 0 < t * (interiorRow (n + 1)).coeff 0 *
      (1 - (4 / 25 : ℝ) * (t * (interiorRow (n + 1)).coeff 0)) :=
    mul_pos (mul_pos ht ha') (by linarith)
  nlinarith only [he, hleft, ht]

/-- The new lower endpoint lies inside the old upper endpoint. -/
theorem amplitudeDomain_nonempty {n : ℕ} (hn : 8 ≤ n) :
    0 < 2 / (interiorRow n).coeff 0 ∧ 2 / (interiorRow n).coeff 0 ≤ 1 := by
  have ha := (interiorRow_coefficient_bounds hn).1
  have hb := (interiorRow_low_coefficient_invariant hn).1
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos (by norm_num) ha, (div_le_one ha).mpr (by linarith)⟩

/-- The forcing is bounded on the stored interval. -/
theorem amplitudeBudget_forcing {n : ℕ} (hn : 8 ≤ n) {t : ℝ}
    (ht : t ∈ amplitudeDomain n) :
    |(C (2 * ((n : ℝ) + 1)) * (1 + X ^ n)).eval (-t)| ≤ amplitudeBudget n t := by
  have ht0 : 0 < t := (amplitudeDomain_nonempty hn).1.trans_le ht.1
  have hpow : t ^ n ≤ 1 := pow_le_one₀ ht0.le ht.2
  have habs : |1 + (-t) ^ n| ≤ 2 := by
    have he := abs_add_le (1 : ℝ) ((-t) ^ n)
    rw [abs_one, abs_pow, abs_neg, abs_of_pos ht0] at he
    linarith
  simp only [eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  have hmul := mul_le_mul_of_nonneg_left habs
    (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
  dsimp only [amplitudeBudget]
  linarith [inv_pos.mpr ht0]

/-- The stored budget grows within the three-halves squared allowance. -/
theorem amplitudeBudget_growth {n : ℕ} (hn : 8 ≤ n) {t : ℝ}
    (ht : t ∈ amplitudeDomain n) :
    (amplitudeBudget (n + 1) t) ^ 2 ≤ (3 / 2 : ℝ) * (amplitudeBudget n t) ^ 2 := by
  have ht0 : 0 < t := (amplitudeDomain_nonempty hn).1.trans_le ht.1
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 37 ≤ amplitudeBudget n t := by
    dsimp only [amplitudeBudget]
    linarith [inv_pos.mpr ht0]
  have he : amplitudeBudget (n + 1) t = amplitudeBudget n t + 4 := by
    simp only [amplitudeBudget, Nat.cast_add, Nat.cast_one]
    ring
  rw [he]
  nlinarith [sq_nonneg (amplitudeBudget n t - 37)]

/-- The amplitude alternative extends across the newly admitted part of the interval. -/
theorem amplitudeBound_extend {n : ℕ} (hn : 8 ≤ n)
    (hs : (interiorRow (n + 1)).Splits)
    (hb : EulerAmplitudeBound (amplitudeDomain n) (1 / 2)
      (amplitudeBudget (n + 1)) (interiorRow (n + 1)) (interiorRow (n + 2))) :
    EulerAmplitudeBound (amplitudeDomain (n + 1)) (1 / 2)
      (amplitudeBudget (n + 1)) (interiorRow (n + 1)) (interiorRow (n + 2)) := by
  intro t ht
  by_cases hold : t ∈ amplitudeDomain n
  · exact hb t hold
  · left
    have ha := (interiorRow_coefficient_bounds hn).1
    have ha' := (interiorRow_coefficient_bounds (n := n + 1) (by lia)).1
    have hratio := (interiorRow_coefficient_bounds hn).2.2.2
    have ht0 : 0 < t := (amplitudeDomain_nonempty (n := n + 1) (by lia)).1.trans_le ht.1
    have htold : t ≤ 2 / (interiorRow n).coeff 0 := by
      by_contra! hcon
      exact hold ⟨hcon.le, ht.2⟩
    have hta : t * (interiorRow n).coeff 0 ≤ 2 := (le_div_iff₀ ha).mp htold
    have hwlo : 2 ≤ t * (interiorRow (n + 1)).coeff 0 := (div_le_iff₀ ha').mp ht.1
    have hwup : t * (interiorRow (n + 1)).coeff 0 ≤ 21 / 5 := by
      have he := mul_le_mul_of_nonneg_left hratio ht0.le
      nlinarith only [he, hta]
    have he := interiorRow_mul_eval_neg_ge (n := n + 1) (by lia) hs ht0.le hwup
    have hquad : (34 / 25 : ℝ) ≤
        (t * (interiorRow (n + 1)).coeff 0) *
          (1 - (4 / 25 : ℝ) * (t * (interiorRow (n + 1)).coeff 0)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwlo) (sub_nonneg.mpr hwup)]
    have hta' : t * (4 * (n : ℝ) + 9) < 9 / 25 := by
      have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
      have hlin := (interiorRow_low_coefficient_invariant hn).1
      have hmul := mul_le_mul_of_nonneg_right hta (by positivity : 0 ≤ 4 * (n : ℝ) + 9)
      have hgap : 0 < (9 / 25 : ℝ) * (interiorRow n).coeff 0 -
          2 * (4 * (n : ℝ) + 9) := by linarith
      nlinarith only [hmul, hgap, ha]
    have hD : t * amplitudeBudget (n + 1) t < 34 / 25 := by
      dsimp only [amplitudeBudget]
      push_cast
      rw [mul_add, mul_inv_cancel₀ ht0.ne']
      linarith
    have hepos : 0 < (interiorRow (n + 1)).eval (-t) :=
      interiorRow_next_eval_neg_pos hn hs ht0 htold
    have hmul : t * amplitudeBudget (n + 1) t <
        t * ((1 + t) * (interiorRow (n + 1)).eval (-t)) := by
      nlinarith only [he, hquad, hD, mul_pos ht0 (mul_pos ht0 hepos)]
    exact (mul_lt_mul_iff_right₀ ht0).mp hmul

end RealRooted.Applications.OEIS.A099759
