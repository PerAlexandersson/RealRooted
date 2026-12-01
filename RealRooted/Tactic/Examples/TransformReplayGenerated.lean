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

private def a : ℕ → ℝ := fun _ => (1 : ℝ)
private def b : ℕ → ℝ := fun _ => (-2 : ℝ)
private def c : ℕ → ℝ := fun _ => (1 : ℝ)
private def d : ℕ → ℝ := fun _ => (-1 : ℝ)

/-- The source sequence, defined by its exported recurrence and seeds. -/
def source : ℕ → ℝ[X]
  | 0 => C ((1 : ℝ))
  | 1 => 0
  | 2 => C ((1 : ℝ)) * X ^ 2
  | n + 3 =>
      ((C (a (n + 3)) * X + C (b (n + 3))) * source (n + 2) +
        C (a (n + 3)) * X * (source (n + 2)).derivative) +
      ((C (c (n + 3)) * X + C (d (n + 3))) * source (n + 1) +
        C (c (n + 3)) * X * (source (n + 1)).derivative)

/-- The target sequence, defined by its exported recurrence and seeds. -/
def target : ℕ → ℝ[X]
  | 0 => C ((1 : ℝ))
  | 1 => 0
  | 2 => C ((1 : ℝ)) * X + C ((1 : ℝ)) * X ^ 2
  | n + 3 =>
      ((C (a (n + 3)) * X + C (b (n + 3))) * target (n + 2) +
        C (2 * a (n + 3)) * X * (target (n + 2)).derivative) +
      ((C (c (n + 3)) * X + C (d (n + 3))) * target (n + 1) +
        C (2 * c (n + 3)) * X * (target (n + 1)).derivative)

/-- The two independently defined sequences agree under the reverse-Hermite transform. -/
theorem target_eq_transform (n : ℕ) :
    target n = reverseHermiteTransform (source n) := by
  refine eq_reverseHermiteTransform_of_lag_two (P := source) (Q := target)
    1 (fun n => a (n + 3)) (fun n => b (n + 3))
    (fun n => c (n + 3)) (fun n => d (n + 3))
    ?_ (fun _ => rfl) (fun _ => rfl) n
  intro i hi
  interval_cases i <;>
    norm_num [source, target, reverseHermiteTransform_add,
      reverseHermiteTransform_C_mul, reverseHermiteBasis] <;> ring

end RealRooted.Tactic.Examples.TransformReplayGenerated
end
