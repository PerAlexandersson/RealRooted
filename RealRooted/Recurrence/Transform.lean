module

public import RealRooted.Recurrence.Uniqueness
public import RealRooted.PFPolynomial

/-!
# Recurrence certificates for transformed sequences

A certificate records two explicit finite-order recurrences, all seeds in the
initial window, and an operator intertwining identity. Recurrence uniqueness
then proves the transform identity for every row in the certified tail.
Rows before the start index remain separate obligations.

The recurrence must already solve for its next row. An implicit differential
recurrence or a nonunit leading coefficient therefore needs its own
reconstruction or nonvanishing proof before it can supply a certificate.

PF and splitting transfer require a source PF proof and a preservation
theorem. Interlacing transfer requires its own preservation theorem as well;
PF preservation alone supplies no interlacing or nonzero conclusion.
-/

@[expose] public section

open Polynomial

namespace RealRooted

/-- Finite data and an operator identity identifying the tail of `Q` as the
image of the tail of `P` under `T`. The recurrence windows use increasing
indices, as in `SatisfiesFiniteRecurrence`. -/
structure RecurrenceTransformCertificate {α β : Sort*}
    (T : α → β) (P : ℕ → α) (Q : ℕ → β) (start order : ℕ)
    (source : ℕ → (Fin order → α) → α)
    (target : ℕ → (Fin order → β) → β) : Prop where
  /-- The source recurrence on the tail beginning at `start`. -/
  source_recurrence :
    SatisfiesFiniteRecurrence order source (fun n => P (start + n))
  /-- The target recurrence on the same indexed tail. -/
  target_recurrence :
    SatisfiesFiniteRecurrence order target (fun n => Q (start + n))
  /-- Every row of the initial recurrence window has the claimed image. -/
  seeds : ∀ i < order, Q (start + i) = T (P (start + i))
  /-- Transforming a source update agrees with updating the transformed window. -/
  intertwines : ∀ n w, T (source n w) = target n (fun i => T (w i))

namespace RecurrenceTransformCertificate

section Identification

variable {α β : Sort*} {T : α → β} {P : ℕ → α} {Q : ℕ → β}
variable {start order : ℕ}
variable {source : ℕ → (Fin order → α) → α}
variable {target : ℕ → (Fin order → β) → β}

/-- The finite seeds and operator intertwining identify every row of the
certified tail, by recurrence uniqueness. -/
theorem eq_transform
    (c : RecurrenceTransformCertificate T P Q start order source target)
    (n : ℕ) : Q (start + n) = T (P (start + n)) := by
  apply sequence_eq_of_same_finite_recurrence c.seeds c.target_recurrence
    (P := fun n => Q (start + n)) (Q := fun n => T (P (start + n)))
  intro m
  change T (P (start + (m + order))) =
    target m (fun i => T (P (start + (m + i))))
  have hsource : P (start + (m + order)) =
      source m (fun i => P (start + (m + i))) := c.source_recurrence m
  rw [hsource]
  exact c.intertwines m _

/-- Identify an absolute row index lying in the certified tail. -/
theorem eq_transform_of_le
    (c : RecurrenceTransformCertificate T P Q start order source target)
    {n : ℕ} (hn : start ≤ n) : Q n = T (P n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = start + m := ⟨n - start, by lia⟩
  exact c.eq_transform m

/-- A separately checked prefix completes the tail certificate to an identity
at every natural index. -/
theorem eq_transform_of_prefix
    (c : RecurrenceTransformCertificate T P Q start order source target)
    (hprefix : ∀ i < start, Q i = T (P i)) (n : ℕ) :
    Q n = T (P n) := by
  by_cases hn : n < start
  · exact hprefix n hn
  · exact c.eq_transform_of_le (by lia)

end Identification

section Polynomial

variable {T : ℝ[X] → ℝ[X]} {P Q : ℕ → ℝ[X]}
variable {start order : ℕ}
variable {source target : ℕ → (Fin order → ℝ[X]) → ℝ[X]}

/-- A recurrence certificate transfers PF from its source rows when the fixed
transform has a checked PF-preservation theorem. -/
theorem isPFPolynomial
    (c : RecurrenceTransformCertificate T P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n)))
    (hpreserves : ∀ p, IsPFPolynomial p → IsPFPolynomial (T p))
    (n : ℕ) : IsPFPolynomial (Q (start + n)) := by
  rw [c.eq_transform n]
  exact hpreserves _ (hsource n)

/-- Zero-aware splitting follows from PF transport without a nonzero
assumption on either sequence. -/
theorem eq_zero_or_splits
    (c : RecurrenceTransformCertificate T P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n)))
    (hpreserves : ∀ p, IsPFPolynomial p → IsPFPolynomial (T p))
    (n : ℕ) : Q (start + n) = 0 ∨ (Q (start + n)).Splits :=
  (c.isPFPolynomial hsource hpreserves n).eq_zero_or_splits

/-- Splitting transfer for row tactics; the zero polynomial splits as well. -/
theorem splits
    (c : RecurrenceTransformCertificate T P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n)))
    (hpreserves : ∀ p, IsPFPolynomial p → IsPFPolynomial (T p))
    (n : ℕ) : (Q (start + n)).Splits :=
  (c.isPFPolynomial hsource hpreserves n).splits

/-- Directed weak interlacing transfers only with a separate interlacing
preservation witness and an interlacing proof for the source pair. -/
theorem interl
    (c : RecurrenceTransformCertificate T P Q start order source target)
    (hsource : ∀ n, IsPFPolynomial (P (start + n)))
    (hpreserves : ∀ p q, IsPFPolynomial p → IsPFPolynomial q →
      Interl p q → Interl (T p) (T q))
    (m n : ℕ) (hmn : Interl (P (start + m)) (P (start + n))) :
    Interl (Q (start + m)) (Q (start + n)) := by
  rw [c.eq_transform m, c.eq_transform n]
  exact hpreserves _ _ (hsource m) (hsource n) hmn

end Polynomial

end RecurrenceTransformCertificate

end RealRooted
