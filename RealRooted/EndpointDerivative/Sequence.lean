module

import RealRooted.EndpointDerivative.Basic
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

public section

open Polynomial Set

namespace RealRooted

/-- Chain lemma: a one-step interlacing/root-interval invariant yields the whole chain. -/
private theorem strictInterl_sequence_of_step {P : ℕ → ℝ[X]} {a b : ℝ}
    (hbase_splits : (P 0).Splits) (hbase_roots : ∀ r ∈ (P 0).roots, r ∈ Icc a b)
    (hpos : ∀ n, HasPosLeadingCoeff (P n))
    (hstep : ∀ n, (P n).Splits → (∀ r, (P n).IsRoot r → r ∈ Icc a b) →
      StrictInterl (P n) (P (n + 1)) ∧ ∀ r ∈ (P (n + 1)).roots, r ∈ Icc a b) :
    ∀ n, StrictInterl (P n) (P (n + 1)) := by
  have hinv : ∀ n, (P n).Splits ∧ ∀ r, (P n).IsRoot r → r ∈ Icc a b := fun n ↦ n.rec
    ⟨hbase_splits, by simpa [mem_roots (hpos 0).ne_zero] using hbase_roots⟩
    fun n ih ↦ ⟨(ih.elim (hstep n)).1.2.1.2,
      by simpa [mem_roots (hpos _).ne_zero] using (ih.elim (hstep n)).2⟩
  exact fun n ↦ (hstep n (hinv n).1 (hinv n).2).1

/-- Iterating `(X-a)(X-b)f'` preserves the root interval and gives a `StrictInterl`
chain. -/
theorem strictInterl_endpointDerivative_sequence
    {P : ℕ → ℝ[X]} {a b : ℝ}
    (hab : a ≤ b)
    (hbase_splits : (P 0).Splits)
    (hbase_roots : ∀ r ∈ (P 0).roots, r ∈ Icc a b)
    (hpos : ∀ n, HasPosLeadingCoeff (P n))
    (hdeg : ∀ n, 1 ≤ (P n).natDegree)
    (hrec : ∀ n,
      P (n + 1) = ((X - C a) * (X - C b)) * (P n).derivative) :
    ∀ n, StrictInterl (P n) (P (n + 1)) := by
  refine strictInterl_sequence_of_step hbase_splits hbase_roots hpos fun n hs hr => ?_
  rw [hrec n]
  exact ⟨strictInterl_endpointDerivative hs (hdeg n) (hpos n) hr,
    roots_endpointDerivative_mem_Icc hab hs (hdeg n) (hpos n) hr⟩

/-- Iterating `((X-a)(X-b)f)'` preserves the root interval and gives a `StrictInterl`
chain. -/
theorem strictInterl_derivative_endpointProduct_sequence
    {P : ℕ → ℝ[X]} {a b : ℝ}
    (hab : a ≤ b)
    (hbase_splits : (P 0).Splits)
    (hbase_roots : ∀ r ∈ (P 0).roots, r ∈ Icc a b)
    (hpos : ∀ n, HasPosLeadingCoeff (P n))
    (hdeg : ∀ n, 1 ≤ (P n).natDegree)
    (hrec : ∀ n,
      P (n + 1) = (((X - C a) * (X - C b)) * P n).derivative) :
    ∀ n, StrictInterl (P n) (P (n + 1)) := by
  refine strictInterl_sequence_of_step hbase_splits hbase_roots hpos fun n hs hr => ?_
  rw [hrec n]
  exact ⟨strictInterl_derivative_endpointProduct hs (hdeg n) (hpos n) hr,
    roots_derivative_endpointProduct_mem_Icc hab hs (hpos n) hr⟩

end RealRooted
