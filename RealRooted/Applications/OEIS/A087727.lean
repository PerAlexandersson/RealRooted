module

public import RealRooted.Hypergeometric.Hypergeometric3F2

/-!
# OEIS A087727

The native differential recurrence is the specialization `(a,b) = (2,3)`
of Theorem 1 in the unpublished short proof of A087727. The coefficient
formula is `choose n k * (n + 4)_(2k) / ((2)_k (3)_k)`.
The recurrence interface lets downstream definitions use the theorem directly.
-/

@[expose] public section

noncomputable section

open Polynomial
open RealRooted.Hypergeometric

namespace RealRooted.A087727

/-- The native differential update at output degree `n + 2`. -/
def nextRow (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  C (1 / (2 * ((n : ℝ) + 4) * (n + 5))) *
    ((C ((n : ℝ) ^ 2 + 17 * n + 40) +
        C (2 * (9 * (n : ℝ) + 24) * (n + 5)) * X) * f +
      (C (9 * (n : ℝ) + 24) * X + C (4 * (9 * (n : ℝ) + 24)) * X ^ 2) *
        f.derivative + C ((n : ℝ) * (n + 1)) * g)

/-- The A087727 row polynomials, with the native seeds and differential recurrence. -/
def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 5 * X
  | n + 2 => nextRow n (polynomial (n + 1)) (polynomial n)

private lemma nextRow_normalization (n : ℕ) (f g : ℝ[X]) :
    C (doublePochhammerD 2 3 n) * nextRow n f g = doublePochhammerStep 2 3 n f g := by
  apply Polynomial.funext
  intro x
  simp only [nextRow, doublePochhammerStep, doublePochhammerD, doublePochhammerE,
    doublePochhammerB, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring_nf
  field_simp (disch := positivity)
  ring

/-- Any family with the native A087727 update is the double-step Pochhammer model. -/
theorem eq_doublePochhammer_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1) (hone : P 1 = 1 + 5 * X)
    (hrec : ∀ n, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) :
    P n = doublePochhammer 2 3 n := by
  apply Hypergeometric.eq_doublePochhammer_of_recurrence (by norm_num) (by norm_num)
    hzero (by norm_num; exact hone) _ n
  intro m
  rw [hrec, nextRow_normalization]

/-- The native rows have exactly `n` simple negative roots and strictly interlace. -/
theorem roots_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1) (hone : P 1 = 1 + 5 * X)
    (hrec : ∀ n, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) :
    (P n).natDegree = n ∧ (P n).roots.card = n ∧ HasSimpleRoots (P n) ∧
      (∀ x ∈ (P n).roots, x < 0) ∧ Interlaces (P n) (P (n + 1)) ∧
      IsCoprime (P n) (P (n + 1)) := by
  apply roots_of_doublePochhammer_recurrence (a := 2) (b := 3)
    (by norm_num) (by norm_num) (by norm_num)
    hzero (by norm_num; exact hone) _ n
  intro m
  rw [hrec, nextRow_normalization]

/-- A direct splitting endpoint for downstream native recurrence definitions. -/
theorem splits_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1) (hone : P 1 = 1 + 5 * X)
    (hrec : ∀ n, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) :
    (P n).Splits :=
  (roots_of_recurrence hzero hone hrec n).2.2.2.2.1.2.1.2

/-- The recurrence model equals the uniform hypergeometric coefficient model. -/
theorem polynomial_eq_doublePochhammer (n : ℕ) : polynomial n = doublePochhammer 2 3 n :=
  eq_doublePochhammer_of_recurrence rfl rfl (fun _ => rfl) n

/-- Every A087727 row is real-rooted. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits :=
  splits_of_recurrence rfl rfl (fun _ => rfl) n

/-- Every A087727 row has simple roots. -/
theorem polynomial_hasSimpleRoots (n : ℕ) : HasSimpleRoots (polynomial n) :=
  (roots_of_recurrence rfl rfl (fun _ => rfl) n).2.2.1

/-- Consecutive native A087727 rows interlace. -/
theorem polynomial_interlaces (n : ℕ) : Interlaces (polynomial n) (polynomial (n + 1)) :=
  (roots_of_recurrence rfl rfl (fun _ => rfl) n).2.2.2.2.1

/-- Consecutive native A087727 rows have no common root. -/
theorem polynomial_isCoprime (n : ℕ) : IsCoprime (polynomial n) (polynomial (n + 1)) :=
  (roots_of_recurrence rfl rfl (fun _ => rfl) n).2.2.2.2.2

end RealRooted.A087727
