module

public import RealRooted.Tactic.Examples.TransformReplayGenerated
public import RealRooted.PFPolynomial
import RealRooted.CombinatorialExamples.CyclePartitionReverseHermite
import RealRooted.Transforms.ReverseHermiteTransport
import RealRooted.Transforms.ReverseHermite.Preservation
import RealRooted.QuadraticRoot
import RealRooted.Tactic.Row.Frontend

/-!
# Recurrence transform replay regressions

The generated source and target have independent recurrence definitions.
Recurrence uniqueness identifies the source with the cycle-partition formula;
its PF theorem then supplies the invariant required by the exported transform
identity. The row-model test separately checks the native target recurrence.

The remaining examples cover zero rows, constants, repeated roots, a rejected
target seed, and a shifted certificate whose exceptional prefix does not match.
-/

@[expose] public section

open Polynomial RealRooted

noncomputable section

namespace RealRooted.Tactic.Examples.TransformReplay

open TransformReplayGenerated

private theorem source_recurrence (n : ℕ) :
    source (n + 3) =
      ((X - C 2) * source (n + 2) + X * (source (n + 2)).derivative) +
        ((X - C 1) * source (n + 1) + X * (source (n + 1)).derivative) := by
  change
    ((C (1 : ℝ) * X + C (-2 : ℝ)) * source (n + 2) +
        C (1 : ℝ) * X * (source (n + 2)).derivative) +
      ((C (1 : ℝ) * X + C (-1 : ℝ)) * source (n + 1) +
        C (1 : ℝ) * X * (source (n + 1)).derivative) = _
  simp only [map_one, one_mul, map_neg, sub_eq_add_neg]

private theorem source_eq_row (n : ℕ) : source n = CyclePartition.row n := by
  refine sequence_eq_of_same_lag_three_recurrence
    (fun (_ : ℕ) (p q : ℝ[X]) (_ : ℝ[X]) =>
      ((X - C 2) * p + X * p.derivative) +
        ((X - C 1) * q + X * q.derivative))
    ?_ ?_ ?_ source_recurrence CyclePartition.row_succ_succ_succ n
  · simp only [source, CyclePartition.row_zero, map_one]
  · rw [CyclePartition.row_one]
    rfl
  · simp only [source, CyclePartition.row_two, map_one, one_mul]

/-- The exported source inherits the independently proved cycle PF theorem. -/
theorem isPFPolynomial_source (n : ℕ) : IsPFPolynomial (source n) := by
  rw [source_eq_row]
  exact CyclePartition.isPFPolynomial_row n

/-- The generated recurrence identity replays to unconditional target PF. -/
theorem isPFPolynomial_target (n : ℕ) : IsPFPolynomial (target n) := by
  rw [target_eq_transform]
  exact (isPFPolynomial_source n).reverseHermiteTransform

example (n : ℕ) : (target n).Splits := by
  rr_row_splits (via := rowModel)

/--
info: Try these:
  [apply] rr_row_splits (via := rowModel)
-/
#guard_msgs in
example (n : ℕ) : (target n).Splits := by
  rr_row_splits? (via := rowModel)

example : target 0 = 1 := by simp only [target, map_one]

example : target 1 = 0 := rfl

example : (target 1).Splits := (isPFPolynomial_target 1).splits

example : source 2 = X ^ 2 := by simp only [source, map_one, one_mul]

example : IsPFPolynomial (reverseHermiteTransform (X ^ 2 : ℝ[X])) :=
  (isPFPolynomial_X_pow 2).reverseHermiteTransform

example : reverseHermiteTransform (C (3 : ℝ)) = C 3 :=
  reverseHermiteTransform_C 3

example : reverseHermiteTransform (0 : ℝ[X]) = 0 := reverseHermiteTransform_zero

private theorem reverseHermiteTransform_quadratic (b c : ℝ) :
    reverseHermiteTransform (X ^ 2 + C b * X + C c) =
      X ^ 2 + C (b + 1) * X + C c := by
  simp only [reverseHermiteTransform_add, reverseHermiteTransform_X_pow,
    reverseHermiteTransform_C_mul, reverseHermiteTransform_X,
    reverseHermiteTransform_C, reverseHermiteBasis, Nat.cast_zero,
    zero_add, map_one, one_mul, map_add]
  ring

example : ((X - C (1 : ℝ)) ^ 2).Splits ∧
    ¬ (reverseHermiteTransform ((X - C (1 : ℝ)) ^ 2)).Splits := by
  constructor
  · exact (Splits.X_sub_C 1).pow 2
  · have hform : (X - C (1 : ℝ)) ^ 2 = X ^ 2 + C (-2 : ℝ) * X + C 1 := by
      norm_num [map_ofNat]
      ring
    rw [hform, reverseHermiteTransform_quadratic]
    apply monicQuadraticPoly_not_splits_iff_discrim_neg.mpr
    norm_num

example : ¬ IsPFPolynomial (X ^ 2 + C (-1 : ℝ) * X) ∧
    IsPFPolynomial (reverseHermiteTransform (X ^ 2 + C (-1 : ℝ) * X)) := by
  constructor
  · intro hp
    have hcoeff := hp.hasNonnegCoeffs 1
    norm_num at hcoeff
  · have hform : reverseHermiteTransform (X ^ 2 + C (-1 : ℝ) * X) = X ^ 2 := by
      simpa using reverseHermiteTransform_quadratic (-1) 0
    rw [hform]
    exact isPFPolynomial_X_pow 2

/-- The native target recurrence with an incompatible second seed. -/
def badSeedRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 0
  | 2 => X ^ 2
  | n + 3 =>
      ((X - C 2) * badSeedRows (n + 2) +
        C 2 * X * (badSeedRows (n + 2)).derivative) +
      ((X - C 1) * badSeedRows (n + 1) +
        C 2 * X * (badSeedRows (n + 1)).derivative)

example : badSeedRows 2 ≠ reverseHermiteTransform (source 2) := by
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
  norm_num [badSeedRows, source, reverseHermiteTransform_C_mul,
    reverseHermiteTransform_X_pow, reverseHermiteBasis, coeff_mul] at hcoeff

example : True := by
  fail_if_success
    have : ∀ n : ℕ, (badSeedRows n).Splits := by
      intro n
      rr_row_splits (via := rowModel)
  trivial

private def shiftedSource : ℕ → ℝ[X]
  | 0 => X
  | _ + 1 => 1

private def shiftedTarget : ℕ → ℝ[X]
  | 0 => 0
  | _ + 1 => 1

private theorem shifted_certificate :
    RecurrenceTransformCertificate reverseHermiteTransform shiftedSource shiftedTarget 1 1
      (fun _ w => w 0) (fun _ w => w 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SatisfiesFiniteRecurrence, shiftedSource, Nat.add_comm]
  · simp [SatisfiesFiniteRecurrence, shiftedTarget, Nat.add_comm]
  · intro i hi
    have hi0 : i = 0 := by lia
    subst i
    simp [shiftedSource, shiftedTarget]
  · intro n w
    rfl

example (n : ℕ) : shiftedTarget (1 + n) =
    reverseHermiteTransform (shiftedSource (1 + n)) :=
  shifted_certificate.eq_transform n

example (n : ℕ) : IsPFPolynomial (shiftedTarget (1 + n)) := by
  apply shifted_certificate.isPFPolynomial_of_reverseHermiteTransform ?_ n
  intro m
  rw [Nat.add_comm]
  change IsPFPolynomial (1 : ℝ[X])
  exact IsPFPolynomial.one

example : shiftedTarget 0 ≠ reverseHermiteTransform (shiftedSource 0) := by
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
  norm_num [shiftedSource, shiftedTarget] at hcoeff

end RealRooted.Tactic.Examples.TransformReplay
