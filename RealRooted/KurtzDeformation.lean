module

public import RealRooted.Kurtz
import Mathlib.Tactic

/-!
# Quadratic exponent weights and the Kurtz criterion

Weights `q ^ (k * (d - k))` with `q ≥ 2` turn every positive, strictly log-concave coefficient
row into a real-rooted polynomial.  This applies to the rows of the binomial triangle.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/RowKurtzDeformation.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.KurtzDeformation

/-- Quadratic exponent weights amplify the log-concavity of a finite coefficient row. -/
def deformedRow (q : ℝ) (b : ℕ → ℝ) (d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), monomial k (b k * q ^ (k * (d - k)))

/-- The coefficients of the deformed row. -/
theorem coeff_deformedRow (q : ℝ) (b : ℕ → ℝ) (d k : ℕ) :
    (deformedRow q b d).coeff k = if k ≤ d then b k * q ^ (k * (d - k)) else 0 := by
  classical
  rw [deformedRow, finsetSum_coeff]
  by_cases hk : k ≤ d
  · simp [coeff_monomial, Finsupp.single_apply, hk]
  · simp [coeff_monomial, Finsupp.single_apply, hk]

/-- The deformed row has degree `d` when its last weight is nonzero. -/
theorem natDegree_deformedRow (q : ℝ) (b : ℕ → ℝ) (d : ℕ) (hb : b d ≠ 0) :
    (deformedRow q b d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_deformedRow, ite_eq_right (by lia)]
  · simpa [coeff_deformedRow] using hb

private lemma exponent_identity (d k : ℕ) (hk0 : 0 < k) (hkd : k < d) :
    2 + (k - 1) * (d - (k - 1)) + (k + 1) * (d - (k + 1)) =
      2 * (k * (d - k)) := by
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub (by lia : k - 1 ≤ d),
    Nat.cast_sub (by lia : k + 1 ≤ d), Nat.cast_sub (by lia : k ≤ d),
    Nat.cast_sub (by lia : 1 ≤ k)]
  ring

private lemma power_identity (q : ℝ) (d k : ℕ) (hk0 : 0 < k) (hkd : k < d) :
    q ^ 2 * q ^ ((k - 1) * (d - (k - 1))) * q ^ ((k + 1) * (d - (k + 1))) =
      (q ^ (k * (d - k))) ^ 2 := by
  rw [← pow_add, ← pow_add, exponent_identity d k hk0 hkd, mul_comm 2, pow_mul]

/-- A positive, strictly log-concave coefficient row becomes real-rooted under
quadratic exponent weights of base at least two. -/
theorem splits_deformedRow (q : ℝ) (b : ℕ → ℝ) (d : ℕ) (hq : 2 ≤ q)
    (hpos : ∀ k ≤ d, 0 < b k)
    (hstrict : ∀ k, 0 < k → k < d → b (k - 1) * b (k + 1) < (b k) ^ 2) :
    (deformedRow q b d).Splits := by
  have hqpos : 0 < q := by linarith
  have hd := natDegree_deformedRow q b d (ne_of_gt (hpos d le_rfl))
  by_cases hsmall : d ≤ 1
  · exact Polynomial.Splits.of_natDegree_le_one (hd.le.trans hsmall)
  apply RealRooted.Kurtz.coefficient_criterion
  · lia
  · intro k hk
    rw [hd] at hk
    rw [coeff_deformedRow, ite_eq_left hk]
    exact mul_pos (hpos k hk) (pow_pos hqpos _)
  · intro k hk0 hkd
    rw [hd] at hkd
    rw [coeff_deformedRow, ite_eq_left (by lia),
      coeff_deformedRow, ite_eq_left (by lia),
      coeff_deformedRow, ite_eq_left (by lia)]
    have hprevious := hpos (k - 1) (by lia)
    have hnext := hpos (k + 1) (by lia)
    have hfour : (4 : ℝ) ≤ q ^ 2 := by nlinarith
    have hpower := power_identity q d k hk0 hkd
    calc
      4 * (b (k - 1) * q ^ ((k - 1) * (d - (k - 1)))) *
          (b (k + 1) * q ^ ((k + 1) * (d - (k + 1)))) ≤
        q ^ 2 * (b (k - 1) * q ^ ((k - 1) * (d - (k - 1)))) *
          (b (k + 1) * q ^ ((k + 1) * (d - (k + 1)))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfour (mul_nonneg hprevious.le (pow_nonneg hqpos.le _)))
          (mul_nonneg hnext.le (pow_nonneg hqpos.le _))
      _ = (b (k - 1) * b (k + 1)) * (q ^ (k * (d - k))) ^ 2 := by
        rw [show q ^ 2 * (b (k - 1) * q ^ ((k - 1) * (d - (k - 1)))) *
            (b (k + 1) * q ^ ((k + 1) * (d - (k + 1)))) =
          (b (k - 1) * b (k + 1)) *
            (q ^ 2 * q ^ ((k - 1) * (d - (k - 1))) *
              q ^ ((k + 1) * (d - (k + 1)))) by ring, hpower]
      _ < (b k) ^ 2 * (q ^ (k * (d - k))) ^ 2 :=
        mul_lt_mul_of_pos_right (hstrict k hk0 hkd) (sq_pos_of_pos (pow_pos hqpos _))
      _ = (b k * q ^ (k * (d - k))) ^ 2 := by ring

/-- Binomial coefficients are strictly log-concave inside each row. -/
theorem choose_pred_mul_choose_succ_lt_sq (m k : ℕ)
    (hk0 : 0 < k) (hkm : k < m) :
    (Nat.choose m (k - 1) : ℝ) * (Nat.choose m (k + 1) : ℝ) <
      (Nat.choose m k : ℝ) ^ 2 := by
  have hk_le : k ≤ m := hkm.le
  have hprev_nat := Nat.choose_succ_right_eq m (k - 1)
  have hnext_nat := Nat.choose_succ_right_eq m k
  have hprev_nat' :
      Nat.choose m k * k = Nat.choose m (k - 1) * (m - k + 1) := by
    have hpred : k - 1 + 1 = k := by lia
    have hsub : m - (k - 1) = m - k + 1 := by lia
    simpa only [hpred, hsub] using hprev_nat
  have hnext_nat' :
      Nat.choose m (k + 1) * (k + 1) = Nat.choose m k * (m - k) :=
    hnext_nat
  have hprev_cast := congrArg (fun x : ℕ => (x : ℝ)) hprev_nat'
  have hnext_cast := congrArg (fun x : ℕ => (x : ℝ)) hnext_nat'
  have hprev :
      (Nat.choose m k : ℝ) * (k : ℝ) =
        (Nat.choose m (k - 1) : ℝ) * ((m : ℝ) - (k : ℝ) + 1) := by
    push_cast [Nat.cast_sub hk_le] at hprev_cast
    exact hprev_cast
  have hnext :
      (Nat.choose m (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (Nat.choose m k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
    push_cast [Nat.cast_sub hk_le] at hnext_cast
    exact hnext_cast
  have hb : 0 < (Nat.choose m k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have hkm1 : 0 < (m : ℝ) - (k : ℝ) + 1 := by
    exact_mod_cast (by lia : 0 < m - k + 1)
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hprev_eq :
      (Nat.choose m (k - 1) : ℝ) =
        (Nat.choose m k : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) + 1) := by
    field_simp
    nlinarith [hprev]
  have hnext_eq :
      (Nat.choose m (k + 1) : ℝ) =
        (Nat.choose m k : ℝ) * ((m : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) := by
    field_simp
    nlinarith [hnext]
  rw [hprev_eq, hnext_eq]
  have hgap :
      (k : ℝ) * ((m : ℝ) - (k : ℝ)) <
        ((m : ℝ) - (k : ℝ) + 1) * ((k : ℝ) + 1) := by
    nlinarith
  have hden : 0 < ((m : ℝ) - (k : ℝ) + 1) * ((k : ℝ) + 1) :=
    mul_pos hkm1 hk1
  field_simp
  nlinarith [hgap, sq_pos_of_pos hb]

/-- The binomial row with weights `q ^ (k * (d - k))` splits for every base `q ≥ 2`. -/
theorem deformedRow_choose_splits (q : ℝ) (d : ℕ) (hq : 2 ≤ q) :
    (deformedRow q (fun k => (Nat.choose d k : ℝ)) d).Splits := by
  apply splits_deformedRow q _ d hq
  · intro k hk
    exact Nat.cast_pos.mpr (Nat.choose_pos hk)
  · exact choose_pred_mul_choose_succ_lt_sq d

end RealRooted.KurtzDeformation
