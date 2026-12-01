module

public import RealRooted.Transforms.ReverseHermite.Basic
import RealRooted.Transforms.ReverseHermiteTransport

/-! Generated recurrence identity; Lean replay has not been attempted by polytool.
Both sequences are defined by their own exact recurrence and seeds.
No real-rootedness or external-family identification is asserted here. -/

@[expose] public section
noncomputable section
open Polynomial RealRooted
namespace RealRooted.Tactic.Examples.TransformReplayGenerated

/-- Multiplication coefficient at lag one, evaluated at the absolute target index. -/
def lagOneMultiplication : ℕ → ℝ := fun _ => (1 : ℝ)

/-- Constant coefficient at lag one, evaluated at the absolute target index. -/
def lagOneConstant : ℕ → ℝ := fun _ => (-2 : ℝ)

/-- Multiplication coefficient at lag two, evaluated at the absolute target index. -/
def lagTwoMultiplication : ℕ → ℝ := fun _ => (1 : ℝ)

/-- Constant coefficient at lag two, evaluated at the absolute target index. -/
def lagTwoConstant : ℕ → ℝ := fun _ => (-1 : ℝ)

/-- The source sequence, defined by its exported recurrence and seeds. -/
def source : ℕ → ℝ[X]
  | 0 => C ((1 : ℝ))
  | 1 => 0
  | 2 => C ((1 : ℝ)) * X ^ 2
  | n + 3 =>
      ((C (lagOneMultiplication (n + 3)) * X +
          C (lagOneConstant (n + 3))) * source (n + 2) +
        C (lagOneMultiplication (n + 3)) * X * (source (n + 2)).derivative) +
      ((C (lagTwoMultiplication (n + 3)) * X +
          C (lagTwoConstant (n + 3))) * source (n + 1) +
        C (lagTwoMultiplication (n + 3)) * X * (source (n + 1)).derivative)

/-- The target sequence, defined by its exported recurrence and seeds. -/
def target : ℕ → ℝ[X]
  | 0 => C ((1 : ℝ))
  | 1 => 0
  | 2 => C ((1 : ℝ)) * X + C ((1 : ℝ)) * X ^ 2
  | n + 3 =>
      ((C (lagOneMultiplication (n + 3)) * X +
          C (lagOneConstant (n + 3))) * target (n + 2) +
        C (2 * lagOneMultiplication (n + 3)) * X * (target (n + 2)).derivative) +
      ((C (lagTwoMultiplication (n + 3)) * X +
          C (lagTwoConstant (n + 3))) * target (n + 1) +
        C (2 * lagTwoMultiplication (n + 3)) * X * (target (n + 1)).derivative)

/-- The two independently defined sequences agree under the reverse-Hermite transform. -/
theorem target_eq_transform (n : ℕ) :
    target n = reverseHermiteTransform (source n) := by
  refine eq_reverseHermiteTransform_of_lag_two (P := source) (Q := target)
    1 (fun n => lagOneMultiplication (n + 3))
    (fun n => lagOneConstant (n + 3))
    (fun n => lagTwoMultiplication (n + 3))
    (fun n => lagTwoConstant (n + 3))
    ?_ (fun _ => rfl) (fun _ => rfl) n
  intro i hi
  interval_cases i <;>
    norm_num [source, target, reverseHermiteTransform_add,
      reverseHermiteTransform_C_mul, reverseHermiteBasis] <;> ring

end RealRooted.Tactic.Examples.TransformReplayGenerated
end
