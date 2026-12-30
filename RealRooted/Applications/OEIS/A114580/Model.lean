/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.BinaryRunTransformation.MultiplierMotzkin
public import RealRooted.BinaryRunTransformation.Coefficients
public import RealRooted.BinaryRunTransformation.WeightedFactorial
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.BinaryRunTransformation.Continuation
import RealRooted.MultiplierSequence.InvPochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# The binary-run coefficient model for A114580

The model is the inverse-factorial specialization of the library's weighted
Motzkin rows. We retain the coefficient interface used by the downstream
proofs repository. The coefficient identities are adapted from
`ProofsOeis/A114580Pointing.lean`; its recurrence telescope is not used here.
The Laurent identification is the unpublished short proof, RealRooted #2231.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.A114580

local notation "input" => motzkinWeightedInput (fun m ↦ (Nat.factorial (m + 1) : ℝ)⁻¹)

/-- Closed coefficient of the Motzkin up-step polynomial. -/
def motzkinCoefficient (n m : ℕ) : ℝ :=
  (Nat.choose n m : ℝ) * (Nat.choose (n - m) m : ℝ) / (m + 1)

/-- Factorial presentation of a Motzkin up-step coefficient. -/
def motzkinFactorialCoefficient (n m : ℕ) : ℝ :=
  (n.factorial : ℝ) /
    (m.factorial * (m + 1).factorial * (n - 2 * m).factorial)

/-- A Motzkin up-step coefficient vanishes outside its support. -/
theorem motzkinCoefficient_eq_zero_of_lt (n m : ℕ) (h : n < 2 * m) :
    motzkinCoefficient n m = 0 := by
  rw [motzkinCoefficient,
    Nat.choose_eq_zero_of_lt (by lia : n - m < m)]
  ring

/-- The binomial and factorial formulas for a supported input coefficient agree. -/
theorem motzkinCoefficient_eq_factorial (n m : ℕ) (h : 2 * m ≤ n) :
    motzkinCoefficient n m = motzkinFactorialCoefficient n m := by
  rw [motzkinCoefficient, motzkinFactorialCoefficient,
    Nat.cast_choose ℝ (by lia : m ≤ n),
    Nat.cast_choose ℝ (by lia : m ≤ n - m)]
  rw [show n - m - m = n - 2 * m by lia, Nat.factorial_succ]
  push_cast
  have hfac (a : ℕ) : (a.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hm1]

private theorem coeff_input_eq (n m : ℕ) :
    (input n).coeff m = motzkinCoefficient n m := by
  rw [coeff_motzkinWeightedInput]
  by_cases hm : 2 * m ≤ n
  · rw [motzkinCoefficient_eq_factorial n m hm, completeMatchingCount_of_le hm]
    unfold motzkinFactorialCoefficient
    field_simp
  · rw [motzkinCoefficient_eq_zero_of_lt n m (by lia), completeMatchingCount_eq_zero (by lia)]
    simp

private theorem input_natDegree (n : ℕ) : (input n).natDegree = n / 2 :=
  natDegree_motzkinWeightedInput (by intro m; positivity) n

private theorem input_isPFPolynomial (n : ℕ) : IsPFPolynomial (input n) := by
  apply motzkinWeightedInput_isPFPolynomial
  simpa only [ascPochhammer_eval_two] using
    (isPFMultiplierSequence_inv_ascPochhammer (α := 2) (by norm_num))

/-- One summand in coefficient `k` of the binary-run model. -/
def pointingTerm (n m k : ℕ) : ℝ :=
  if m = 0 then
    if k = 0 then 1 else 0
  else if k = 0 then 0
  else
    (Nat.choose (n - m) m : ℝ) *
      (Nat.choose (m - 1) (k - 1) : ℝ) *
      (Nat.choose (n + 1 - m) k : ℝ) / (m + 1)

/-- Closed finite sum for coefficient `k` of the binary-run model. -/
def pointingCoefficient (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), pointingTerm n m k

/-- The binary-run model for the `n`th Motzkin ascent row. -/
def pointingModel (n : ℕ) : ℝ[X] :=
  RealRooted.binaryRunTransform n (input n)

/-- The coefficient model agrees with the existing binary-run transformation. -/
theorem coeff_pointingModel_eq_pointingCoefficient (n k : ℕ) :
    (pointingModel n).coeff k = pointingCoefficient n k := by
  rw [pointingModel, coeff_binaryRunTransform_eq_sum_range
    ((input_natDegree n).trans_le (Nat.div_le_self n 2)), pointingCoefficient]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_input_eq]
  rcases m.eq_zero_or_pos with rfl | hmpos
  · simp [binaryRunPolynomial_zero, coeff_one, motzkinCoefficient, pointingTerm]
  rcases k.eq_zero_or_pos with rfl | hkpos
  · rw [coeff_zero_binaryRunPolynomial_of_pos n m hmpos]
    simp [pointingTerm, hmpos.ne']
  rw [coeff_binaryRunPolynomial_of_pos_formula n m k hmpos hkpos]
  simp only [motzkinCoefficient, pointingTerm, ite_eq_right hmpos.ne', ite_eq_right hkpos.ne']
  have hchoose : (n.choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by simpa using Finset.mem_range.mp hm)
  field_simp [hchoose]

/-- The binary-run model has only real zeros, all strictly negative. -/
theorem pointingModel_splits_and_roots_neg (n : ℕ) :
    (pointingModel n).Splits ∧ ∀ r ∈ (pointingModel n).roots, r < 0 := by
  apply binaryRunTransform_splits_and_roots_neg (input_isPFPolynomial n)
  · rw [input_natDegree]
    lia
  · rw [coeff_zero_motzkinWeightedInput]
    norm_num

/-- The model is real-rooted. -/
theorem pointingModel_splits (n : ℕ) : (pointingModel n).Splits :=
  (pointingModel_splits_and_roots_neg n).1

/-- The model has constant coefficient one. -/
theorem coeff_zero_pointingModel (n : ℕ) : (pointingModel n).coeff 0 = 1 := by
  rw [coeff_pointingModel_eq_pointingCoefficient, pointingCoefficient, Finset.sum_eq_single 0]
  · simp [pointingTerm]
  · intro m hm hm0
    simp [pointingTerm, hm0]
  · simp

/-- The constant coefficient excludes the zero polynomial. -/
theorem pointingModel_ne_zero (n : ℕ) : pointingModel n ≠ 0 := by
  intro h
  have he := coeff_zero_pointingModel n
  rw [h] at he
  norm_num at he

/-- Coefficients vanish above the degree bound `n/2`. -/
theorem pointingCoefficient_eq_zero_of_lt {n k : ℕ} (h : n < 2 * k) :
    pointingCoefficient n k = 0 := by
  have hk : k ≠ 0 := by lia
  rw [pointingCoefficient]
  apply Finset.sum_eq_zero
  intro m hm
  by_cases hm0 : m = 0
  · subst m
    simp [pointingTerm, hk]
  rw [pointingTerm, ite_eq_right hm0, ite_eq_right hk]
  by_cases hkm : k ≤ m
  · rw [Nat.choose_eq_zero_of_lt (by lia : n - m < m), Nat.cast_zero]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by lia : m - 1 < k - 1), Nat.cast_zero]
    ring

/-- The first Motzkin ascent row. -/
@[simp] theorem pointingModel_zero : pointingModel 0 = 1 := by
  ext k
  by_cases hk : k = 0
  · subst k
    rw [coeff_zero_pointingModel]
    simp
  · rw [coeff_pointingModel_eq_pointingCoefficient,
      pointingCoefficient_eq_zero_of_lt (by lia : 0 < 2 * k)]
    simp [coeff_one, hk]

/-- The second Motzkin ascent row. -/
@[simp] theorem pointingModel_one : pointingModel 1 = 1 := by
  ext k
  by_cases hk : k = 0
  · subst k
    rw [coeff_zero_pointingModel]
    simp
  · rw [coeff_pointingModel_eq_pointingCoefficient,
      pointingCoefficient_eq_zero_of_lt (by lia : 1 < 2 * k)]
    simp [coeff_one, hk]

/-- The third Motzkin ascent row. -/
@[simp] theorem pointingModel_two : pointingModel 2 = 1 + X := by
  ext k
  by_cases hk0 : k = 0
  · subst k
    rw [coeff_zero_pointingModel]
    simp
  by_cases hk1 : k = 1
  · subst k
    rw [coeff_pointingModel_eq_pointingCoefficient]
    norm_num [pointingCoefficient, pointingTerm, Finset.sum_range_succ,
      Nat.choose, coeff_one, coeff_X]
  rw [coeff_pointingModel_eq_pointingCoefficient,
    pointingCoefficient_eq_zero_of_lt (by lia : 2 < 2 * k)]
  simp [coeff_one, coeff_X, hk0, Ne.symm hk1]

/-- The binary-run model has degree exactly `n/2`. -/
theorem pointingModel_natDegree (n : ℕ) : (pointingModel n).natDegree = n / 2 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  have hd : 0 < n / 2 := by lia
  have hpos : 0 < ∑ m ∈ Finset.range (n + 1), pointingTerm n m (n / 2) := by
    refine Finset.sum_pos' (fun m _ => ?_) ⟨n / 2, Finset.mem_range.mpr (by lia), ?_⟩
    · unfold pointingTerm
      split_ifs <;> positivity
    · have := Nat.choose_pos (by lia : n / 2 ≤ n - n / 2)
      have := Nat.choose_pos (by lia : n / 2 ≤ n + 1 - n / 2)
      rw [pointingTerm, ite_eq_right hd.ne', ite_eq_right hd.ne', Nat.choose_self]
      positivity
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_) ?_ <;>
    rw [coeff_pointingModel_eq_pointingCoefficient]
  · exact pointingCoefficient_eq_zero_of_lt (by lia)
  · exact hpos.ne'

/-- The model has exactly `n/2` negative real roots, counted with multiplicity. -/
theorem pointingModel_roots_card (n : ℕ) : (pointingModel n).roots.card = n / 2 := by
  rw [← (pointingModel_splits n).natDegree_eq_card_roots, pointingModel_natDegree]

/-- The model is the case `b = w = 1` of the weighted binary-run family. -/
theorem pointingModel_eq_row (n : ℕ) : pointingModel n = WeightedBinaryRun.row 1 1 n := by
  rw [pointingModel, WeightedBinaryRun.row, WeightedBinaryRun.input_one_one_eq_motzkin]

end RealRooted.A114580
