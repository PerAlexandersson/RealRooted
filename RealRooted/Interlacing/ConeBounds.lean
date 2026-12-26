module

public import RealRooted.GarloffWagner
import RealRooted.PosCombo
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

public section

open Polynomial

noncomputable section

namespace RealRooted

/-!
# Cone bounds for nonnegative combinations of an interlacing sequence

Branden--Saud Leite, *Totally nonnegative matrices, chain enumeration and zeros
of polynomials* (arXiv:2412.06595), Lemma 3.1(1): if `f 0 ≺ f 1 ≺ … ≺ f n` is
an interlacing sequence with nonnegative coefficients and the weights `lam i`
are nonnegative, then

```text
f 0  ≺  ∑ i, lam i * f i  ≺  f n.
```

The two halves are the Finset cone lemmas `Interl.finsetSum_left_of_nonneg` and
`Interl.finsetSum_right_of_nonneg`, combined with the existing scaling lemmas
`Interl.C_mul_left_of_nonneg` and `Interl.C_mul_right_of_nonneg`.  `Interl` rather
than `StrictInterl` is the right relation here: a vanishing weight kills a summand, and
the zero-aware convention absorbs it, so no positivity of the weights is
needed.

Note that the endpoints must be compared with themselves, so the statement also
consumes reflexivity of `StrictInterl` on the real-rooted members.
-/

/-- **Branden--Saud Leite Lemma 3.1(1).**  A nonnegative combination of an
interlacing sequence is caught between its first and last members. -/
theorem interl_weightedSum_cone {n : ℕ} (f : ℕ → ℝ[X]) (lam : ℕ → ℝ)
    (hstrictInterl : ∀ i j, i < j → j ≤ n → StrictInterl (f i) (f j))
    (hrr : ∀ i, i ≤ n → f i ≠ 0 ∧ (f i).Splits)
    (hnn : ∀ i, i ≤ n → HasNonnegCoeffs (f i))
    (hlam : ∀ i, 0 ≤ lam i) :
    Interl (f 0) (∑ i ∈ Finset.range (n + 1), C (lam i) * f i) ∧
      Interl (∑ i ∈ Finset.range (n + 1), C (lam i) * f i) (f n) := by
  have hmem : ∀ i ∈ Finset.range (n + 1), i ≤ n := fun i hi =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hle : ∀ i j, i ≤ j → j ≤ n → Interl (f i) (f j) := by
    intro i j hij hj
    rcases hij.eq_or_lt with rfl | hlt
    · exact Interl.refl fun _ => (hrr i hj).2
    · exact (hstrictInterl i j hlt hj).toInterl
  have hnn' : ∀ i ∈ Finset.range (n + 1), HasNonnegCoeffs (C (lam i) * f i) :=
    fun i hi => hasNonnegCoeffs_C_mul (hlam i) (hnn i (hmem i hi))
  exact ⟨Interl.finsetSum_left_of_nonneg _ _ _ (fun i hi =>
      Interl.C_mul_right_of_nonneg (hle 0 i (Nat.zero_le i) (hmem i hi)) (hlam i)) hnn',
    Interl.finsetSum_right_of_nonneg _ _ _ (fun i hi =>
      Interl.C_mul_left_of_nonneg (hle i n (hmem i hi) le_rfl) (hlam i)) hnn'⟩

end RealRooted
