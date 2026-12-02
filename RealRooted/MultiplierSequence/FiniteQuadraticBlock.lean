module

public import RealRooted.MultiplierSequence.FiniteQuadraticCaps
public import RealRooted.OperatorMatrix.Bounded
import RealRooted.MultiplierSequence.ProperPositionPF
import RealRooted.FiniteFreeAdditive.FiniteDegreeCompanions
import RealRooted.OperatorMatrix.Directed
import RealRooted.OperatorMatrix.Composition

/-!
# Dense two-coordinate quadratic cap obstructions

The full block `[[2 T, T], [T, 2 T]]` first applies a common finite PF multiplier,
then the positive constant matrix `[[2, 1], [1, 2]]`. Its determinant is positive,
but its exact preservation cap is still the scalar cap. Equal ordered inputs at
the next degree give two identical non-PF outputs.

Source: the unpublished manuscript “Quadratic Jensen caps and the successor
no-cutoff theorem”, section 4, and RealRooted issue #1938:
<https://github.com/PerAlexandersson/RealRooted/issues/1938>.
-/

@[expose] public section

open Polynomial
open RealRooted.OperatorMatrix

noncomputable section

namespace RealRooted.QuadraticMultiplier

/-- The dense operator block with the common quadratic diagonal multiplier. -/
def lateBlock (m : ℕ) : Fin 2 → Fin 2 → ℝ[X] →ₗ[ℝ] ℝ[X] :=
  let T := diagonalLinearMap (fun k => (lateWeight m k : ℝ))
  ![![(2 : ℝ) • T, T], ![T, (2 : ℝ) • T]]

/-- Every entry of the dense block is a nonzero operator. -/
theorem lateBlock_apply_ne_zero (m : ℕ) (i j : Fin 2) : lateBlock m i j ≠ 0 := by
  intro hz
  have hc := congrArg (fun T : ℝ[X] →ₗ[ℝ] ℝ[X] => (T 1).coeff 0) hz
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  fin_cases i <;> fin_cases j <;>
    simp [lateBlock, lateWeight, Polynomial.smul_eq_C_mul] at hc <;> nlinarith

/-- Common finite PF multiplication followed by positive-determinant constant mixing
preserves ordered PF pairs, including zero inputs and repeated roots. -/
theorem lateBlock_preservesOrderedPFUpTo {m N : ℕ} (hm : 1 ≤ m) (hN : N ≤ m) :
    OperatorMatrix.PreservesOrderedPFUpTo N (lateBlock m) := by
  rw [OperatorMatrix.PreservesOrderedPFUpTo.two_two_iff]
  intro f g hf hg hfg hfdeg hgdeg
  have hT : IsFinitePFMultiplierSequence N (fun k => (lateWeight m k : ℝ)) :=
    (lateWeight_isFinitePFMultiplierSequence_iff hm N).mpr hN
  have hF := hT hf hfdeg
  have hG := hT hg hgdeg
  have hFG := hT.interl_diagonalOperator hf hg hfg hfdeg hgdeg
  change IsPFPolynomial ((2 : ℝ) • diagonalOperator (fun k => (lateWeight m k : ℝ)) f +
      diagonalOperator (fun k => (lateWeight m k : ℝ)) g) ∧
    IsPFPolynomial (diagonalOperator (fun k => (lateWeight m k : ℝ)) f +
      (2 : ℝ) • diagonalOperator (fun k => (lateWeight m k : ℝ)) g) ∧
    Interl ((2 : ℝ) • diagonalOperator (fun k => (lateWeight m k : ℝ)) f +
      diagonalOperator (fun k => (lateWeight m k : ℝ)) g)
      (diagonalOperator (fun k => (lateWeight m k : ℝ)) f +
        (2 : ℝ) • diagonalOperator (fun k => (lateWeight m k : ℝ)) g)
  simp only [Polynomial.smul_eq_C_mul]
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hleft := (hF.const_mul htwo).add_of_interl hG
    (hFG.C_mul_left_of_nonneg htwo.le)
  have hright := hF.add_of_interl (hG.const_mul htwo)
    (hFG.C_mul_right_of_nonneg htwo.le)
  refine ⟨hleft, hright, ?_⟩
  simpa only [map_one, one_mul] using
    interl_nonneg_combos_of_cross hF hG hFG
      (a := 1) (b := 2) (c := 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- On equal inputs, both block outputs are exactly three times the scalar image. -/
theorem lateBlock_apply_self (m : ℕ) (p : ℝ[X]) :
    OperatorMatrix.apply (lateBlock m) ![p, p] =
      fun _ => C 3 * diagonalOperator (fun k => (lateWeight m k : ℝ)) p := by
  funext i
  simp only [OperatorMatrix.apply, Fin.sum_univ_two]
  fin_cases i
  · change (2 : ℝ) • diagonalOperator (fun k => (lateWeight m k : ℝ)) p +
      diagonalOperator (fun k => (lateWeight m k : ℝ)) p = _
    simp only [Polynomial.smul_eq_C_mul, map_ofNat]
    ring
  · change diagonalOperator (fun k => (lateWeight m k : ℝ)) p +
      (2 : ℝ) • diagonalOperator (fun k => (lateWeight m k : ℝ)) p = _
    simp only [Polynomial.smul_eq_C_mul, map_ofNat]
    ring

/-- The equal ordered input at the next cap has two non-PF block outputs. -/
theorem lateBlock_first_failure {m : ℕ} (hm : 1 ≤ m) :
    OperatorMatrix.IsOrderedPF ![(X + 1 : ℝ[X]) ^ (m + 1), (X + 1) ^ (m + 1)] ∧
      ∀ i : Fin 2, ¬ IsPFPolynomial
        (OperatorMatrix.apply (lateBlock m) ![(X + 1) ^ (m + 1), (X + 1) ^ (m + 1)] i) := by
  have hinput := (lateWeight_first_failure hm).1
  refine ⟨(OperatorMatrix.isOrderedPF_pair_iff _ _).mpr
    ⟨hinput, hinput, hinput.interl_self⟩, ?_⟩
  intro i hp
  rw [lateBlock_apply_self] at hp
  exact (lateWeight_first_failure hm).2
    ((IsPFPolynomial.const_mul_iff (by norm_num : (0 : ℝ) < 3)).mp hp)

/-- The dense full block has exactly the same caps as the scalar multiplier. -/
theorem lateBlock_preservesOrderedPFUpTo_iff {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    OperatorMatrix.PreservesOrderedPFUpTo N (lateBlock m) ↔ N ≤ m := by
  refine ⟨fun hpres => ?_, lateBlock_preservesOrderedPFUpTo hm⟩
  by_contra hN
  have hdeg : (((X : ℝ[X]) + 1) ^ (m + 1)).natDegree ≤ N :=
    (natDegree_X_add_one_pow_le _).trans (by lia)
  have hout := hpres _ (lateBlock_first_failure hm).1
    (by intro j; fin_cases j <;> exact hdeg)
  exact (lateBlock_first_failure hm).2 0 (hout.1 0)

/-- Full support and positive constant mixing provide no universal cap: a dense block
can preserve every ordered PF input through any proposed cap and fail at the next one. -/
theorem lateBlock_no_uniform_cap (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ∧
      (∀ i j, lateBlock m i j ≠ 0) ∧
      OperatorMatrix.PreservesOrderedPFUpTo n (lateBlock m) ∧
      ¬ OperatorMatrix.PreservesOrderedPFUpTo (m + 1) (lateBlock m) := by
  let m := n + 1
  have hm : 1 ≤ m := by dsimp only [m]; lia
  have hnm : n ≤ m := by dsimp only [m]; lia
  refine ⟨m, hm, hnm, lateBlock_apply_ne_zero m,
    lateBlock_preservesOrderedPFUpTo hm hnm, ?_⟩
  rw [lateBlock_preservesOrderedPFUpTo_iff hm]
  exact Nat.not_succ_le_self m

end RealRooted.QuadraticMultiplier
