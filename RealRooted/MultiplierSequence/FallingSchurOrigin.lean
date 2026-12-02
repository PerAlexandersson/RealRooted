module

public import RealRooted.ArrayPolynomialSchur
public import RealRooted.GarloffWagner.SchurProductOrigin
public import RealRooted.MultiplierSequence.FallingFactorial
import RealRooted.MultiplierSequence.PolyaSchur.SchurSimple
import Mathlib.Tactic

/-!
# Falling Schur transforms at the origin

A power of `X` passes through a falling Schur transform with the exact
falling-factorial scalar. Below that power the output vanishes; otherwise
its origin multiplicity is preserved and every other root is simple.
Nonzero constant input gives the all-cap simple-real-rootedness equivalence,
including the existing normalized big-block reduction without asserting the
open scalar splitting conjecture.

Source: unpublished manuscript, RealRooted issue #2685,
https://github.com/PerAlexandersson/RealRooted/issues/2685.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Exact power-shift identity for every cap, including caps below the
extracted origin power, where the falling-factorial scalar is zero. -/
theorem fallingSchur_X_pow_mul (f : ℝ[X]) (n m : ℕ) :
    fallingSchur n (X ^ m * f) =
      C (n.descFactorial m : ℝ) * (X ^ m * fallingSchur (n - m) f) := by
  ext k
  rw [coeff_fallingSchur_eq_descFactorial, coeff_C_mul]
  simp only [coeff_X_pow_mul']
  by_cases hk : m ≤ k
  · rw [ite_eq_left hk, ite_eq_left hk, coeff_fallingSchur_eq_descFactorial]
    have hmul : ((n - m).descFactorial (k - m) : ℝ) * n.descFactorial m =
        n.descFactorial k := by exact_mod_cast Nat.descFactorial_mul_descFactorial hk
    rw [← hmul]
    ring
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, mul_zero]

/-- A nonzero input is killed exactly by caps below its origin multiplicity. -/
theorem fallingSchur_eq_zero_iff {f : ℝ[X]} (hf : f ≠ 0) (n : ℕ) :
    fallingSchur n f = 0 ↔ n < f.rootMultiplicity 0 := by
  have h := (isPFPolynomial_X_add_one_pow n).factorialHadamardProduct_eq_zero_iff_of_coeff_zero_pos
    (f := f)
      (by simp [coeff_X_add_one_pow]) hf
  simpa only [fallingSchur, natDegree_pow, natDegree_add_one, natDegree_X, mul_one,
    rootMultiplicity_eq_natTrailingDegree'] using h

/-- Above the origin multiplicity, the output has exactly the same origin
multiplicity as the input. This coefficient fact does not require splitting. -/
theorem rootMultiplicity_fallingSchur_zero {f : ℝ[X]} (hf : f ≠ 0)
    {n : ℕ} (hn : f.rootMultiplicity 0 ≤ n) :
    (fallingSchur n f).rootMultiplicity 0 = f.rootMultiplicity 0 := by
  have hne : fallingSchur n f ≠ 0 := (fallingSchur_eq_zero_iff hf n).not.mpr (not_lt.mpr hn)
  exact (isPFPolynomial_X_add_one_pow n).rootMultiplicity_factorialHadamardProduct_zero_of_pos
      (by simp [coeff_X_add_one_pow]) hne

/-- Every surviving falling Schur transform of a split polynomial is split
and has simple roots away from the origin. -/
theorem hasSimpleRootsExcept_fallingSchur {f : ℝ[X]} (hf : f.Splits)
    {n : ℕ} (hne : fallingSchur n f ≠ 0) :
    (fallingSchur n f).Splits ∧ HasSimpleRootsExcept (fallingSchur n f) 0 := by
  exact ⟨splits_fallingSchur hf n,
    (isPFPolynomial_X_add_one_pow n).hasSimpleRootsExcept_factorialHadamardProduct hf hne⟩

/-- With nonzero constant coefficient, all falling Schur caps are simple
real-rooted exactly when the original polynomial splits. -/
theorem forall_isSimpleRealRooted_fallingSchur_iff {f : ℝ[X]} (hf0 : f.coeff 0 ≠ 0) :
    (∀ n : ℕ, IsSimpleRealRooted (fallingSchur n f)) ↔ f.Splits := by
  exact ⟨fun h => splits_of_forall_fallingSchur (fun n => (h n).2.1),
    fun hf n => isSimpleRealRooted_fallingSchur hf hf0 n⟩

/-- With only unmarked singleton blocks, the constant coefficient of every
weighted Bell row is one. Marked weights are arbitrary. -/
private theorem coeff_zero_weightedBell_singleton (β : ℕ → ℝ) (n : ℕ) :
    (weightedBell (fun r => if r = 1 then 1 else 0) β n).coeff 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [weightedBell_zero, coeff_one, ite_true]
    | succ n =>
      rw [weightedBell_succ, finsetSum_coeff]
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_add, eval_C, eval_X,
        mul_zero, add_zero]
      rw [Finset.sum_eq_single 0]
      · simpa only [Nat.choose_zero_right, Nat.cast_one, zero_add, Nat.reduceEqDiff, ite_true,
          one_mul, Nat.sub_zero, ← coeff_zero_eq_eval_zero] using ih n (Nat.lt_succ_self n)
      · intro a _ ha
        rw [ite_eq_right (by lia : a + 1 ≠ 1), mul_zero, zero_mul]
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- The scalar polynomial in the big-block reduction always has constant
coefficient one; its splitting remains a separate hypothesis. -/
@[simp] theorem coeff_zero_bigBlockScalar (m : ℕ) : (bigBlockScalar m).coeff 0 = 1 := by
  exact coeff_zero_weightedBell_singleton _ m

/-- The big-block scalar splits exactly when all its normalized falling
Schur transforms are simple real-rooted. This strengthens the existing
splitting equivalence but does not prove the scalar splitting conjecture. -/
theorem forall_isSimpleRealRooted_normalizedBigBlock_iff (m : ℕ) :
    (∀ n : ℕ, IsSimpleRealRooted (normalizedBigBlock m n)) ↔ (bigBlockScalar m).Splits := by
  exact forall_isSimpleRealRooted_fallingSchur_iff (by simp)

end RealRooted
