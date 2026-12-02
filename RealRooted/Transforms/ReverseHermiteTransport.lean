module

public import RealRooted.Recurrence.Transform
public import RealRooted.Transforms.ReverseHermite.Basic
import RealRooted.Transforms.ReverseHermite.Derivative
import RealRooted.Transforms.ReverseHermite.Preservation

/-!
# Reverse-Hermite recurrence transport

The reverse-Hermite transform intertwines `(a X + b) p + a X p'`
with `(a X + b) p + 2 a X p'`. This supplies an exact recurrence
certificate for the first transform-replay examples.

The lag-two identification theorem includes every initial row before the
first recurrence output. In particular, a recurrence starting with rows
one and two must still certify the exceptional row zero.
-/

public section

open Polynomial

namespace RealRooted

/-- Reverse-Hermite transport doubles the derivative coefficient of the
affine operator `(a X + b) + a X D`. -/
theorem reverseHermiteTransform_affine_derivative
    {R : Type*} [CommSemiring R] (a b : R) (p : R[X]) :
    reverseHermiteTransform ((C a * X + C b) * p + C a * X * p.derivative) =
      (C a * X + C b) * reverseHermiteTransform p +
        C (2 * a) * X * (reverseHermiteTransform p).derivative := by
  have hform :
      (C a * X + C b) * p + C a * X * p.derivative =
        C a * (X * p + X * p.derivative) + C b * p := by ring
  calc
    reverseHermiteTransform ((C a * X + C b) * p + C a * X * p.derivative) =
        (C a * X + C b) * reverseHermiteTransform p +
          C a * X * (C 2 * reverseHermiteTransform p.derivative +
            reverseHermiteTransform p.derivative.derivative) := by
      rw [hform, reverseHermiteTransform_add, reverseHermiteTransform_C_mul,
        reverseHermiteTransform_C_mul, reverseHermiteTransform_add,
        reverseHermiteTransform_X_mul, reverseHermiteTransform_X_mul]
      simp only [map_ofNat]
      ring
    _ = (C a * X + C b) * reverseHermiteTransform p +
        C a * X * (C 2 * (reverseHermiteTransform p).derivative) := by
      rw [reverseHermiteTransform_derivative_cleared]
    _ = (C a * X + C b) * reverseHermiteTransform p +
        C (2 * a) * X * (reverseHermiteTransform p).derivative := by
      rw [map_mul]
      ring

/-- Identify a shifted lag-two family under the reverse-Hermite transform.
The `start + 2` seeds include the two recurrence seeds and every exceptional
row preceding the recurrence tail. Coefficient functions use the displayed
relative recurrence index `n`. -/
theorem eq_reverseHermiteTransform_of_lag_two
    {P Q : ℕ → ℝ[X]} (start : ℕ) (a b c d : ℕ → ℝ)
    (hinit : ∀ i < start + 2, Q i = reverseHermiteTransform (P i))
    (hsource : ∀ n,
      P (n + start + 2) =
        ((C (a n) * X + C (b n)) * P (n + start + 1) +
          C (a n) * X * (P (n + start + 1)).derivative) +
        ((C (c n) * X + C (d n)) * P (n + start) +
          C (c n) * X * (P (n + start)).derivative))
    (htarget : ∀ n,
      Q (n + start + 2) =
        ((C (a n) * X + C (b n)) * Q (n + start + 1) +
          C (2 * a n) * X * (Q (n + start + 1)).derivative) +
        ((C (c n) * X + C (d n)) * Q (n + start) +
          C (2 * c n) * X * (Q (n + start)).derivative))
    (n : ℕ) : Q n = reverseHermiteTransform (P n) := by
  let source : ℕ → (Fin 2 → ℝ[X]) → ℝ[X] := fun m w =>
    ((C (a m) * X + C (b m)) * w 1 + C (a m) * X * (w 1).derivative) +
      ((C (c m) * X + C (d m)) * w 0 + C (c m) * X * (w 0).derivative)
  let target : ℕ → (Fin 2 → ℝ[X]) → ℝ[X] := fun m w =>
    ((C (a m) * X + C (b m)) * w 1 + C (2 * a m) * X * (w 1).derivative) +
      ((C (c m) * X + C (d m)) * w 0 + C (2 * c m) * X * (w 0).derivative)
  have hcert :
      RecurrenceTransformCertificate reverseHermiteTransform P Q start 2 source target := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      simpa [source, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsource m
    · intro m
      simpa [target, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htarget m
    · intro i hi
      exact hinit (start + i) (by lia)
    · intro m w
      dsimp [source, target]
      rw [reverseHermiteTransform_add, reverseHermiteTransform_affine_derivative,
        reverseHermiteTransform_affine_derivative]
  exact hcert.eq_transform_of_prefix (fun i hi => hinit i (by lia)) n

namespace RecurrenceTransformCertificate

variable {P Q : ℕ → ℝ[X]} {start order : ℕ}
variable {source target : ℕ → (Fin order → ℝ[X]) → ℝ[X]}

/-- Replay a reverse-Hermite recurrence certificate with an explicit PF proof
for the source tail. -/
theorem isPFPolynomial_of_reverseHermiteTransform
    (c : RecurrenceTransformCertificate reverseHermiteTransform P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n))) (n : ℕ) :
    IsPFPolynomial (Q (start + n)) :=
  c.isPFPolynomial hsource (fun _ hp => hp.reverseHermiteTransform) n

/-- Reverse-Hermite recurrence replay gives zero-aware splitting. -/
theorem eq_zero_or_splits_of_reverseHermiteTransform
    (c : RecurrenceTransformCertificate reverseHermiteTransform P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n))) (n : ℕ) :
    Q (start + n) = 0 ∨ (Q (start + n)).Splits :=
  (c.isPFPolynomial_of_reverseHermiteTransform hsource n).eq_zero_or_splits

/-- Directed weak interlacing uses the separate reverse-Hermite interlacing
theorem, as well as a source interlacing witness. -/
theorem interl_of_reverseHermiteTransform
    (c : RecurrenceTransformCertificate reverseHermiteTransform P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n)))
    (m n : ℕ) (hmn : Interl (P (start + m)) (P (start + n))) :
    Interl (Q (start + m)) (Q (start + n)) :=
  c.interl hsource (fun _ _ hp hq hpq => Interl.reverseHermiteTransform hp hq hpq) m n hmn

end RecurrenceTransformCertificate

end RealRooted
