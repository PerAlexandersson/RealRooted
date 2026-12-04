module

public import RealRooted.Hypergeometric.Hypergeometric3F2Reversal
import RealRooted.Recurrence.Uniqueness
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# OEIS A318107

The native rows are reversals of the double-step Pochhammer family at
`(a,b) = (1,1)`. We prove their differential recurrence by reflection,
so a downstream recurrence definition needs no factorial-model induction.
This is the second application in the unpublished short proof of A087727.
-/

@[expose] public section

noncomputable section

open Polynomial
open RealRooted.Hypergeometric

namespace RealRooted.A318107

/-- The native A318107 differential update at output degree `n + 2`. -/
def nextRow (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  C (1 / (((n : ℝ) + 2) ^ 2)) *
    (-(C (18 * (n : ℝ) + 30) * X + C ((9 * (n : ℝ) + 15) / 2) * X ^ 2) *
        f.derivative +
      (C (27 * (n : ℝ) ^ 2 + 81 * n + 60) +
        C (5 * (n : ℝ) ^ 2 + 15 * n + 11) * X) * f +
      C ((((n : ℝ) + 1) ^ 2) / 2) * X ^ 2 * g)

/-- The A318107 rows as degree-normalized reversals of the hypergeometric model. -/
def polynomial (n : ℕ) : ℝ[X] := reflect n (doublePochhammer 1 1 n)

/-- Reflection is reversal because the hypergeometric row has degree `n`. -/
theorem polynomial_eq_reverse (n : ℕ) :
    polynomial n = (doublePochhammer 1 1 n).reverse := by
  simp only [polynomial, reverse, natDegree_doublePochhammer (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)]

/-- The native constant seed. -/
@[simp] theorem polynomial_zero : polynomial 0 = 1 := by
  simp [polynomial]

/-- The native linear seed. -/
theorem polynomial_one : polynomial 1 = 6 + X := by
  rw [polynomial, doublePochhammer_one]
  norm_num
  simp only [map_ofNat]
  ring

private lemma nextRow_reflect (n : ℕ) {f g : ℝ[X]}
    (hf : f.natDegree ≤ n + 1) (hg : g.natDegree ≤ n) :
    C (doublePochhammerD 1 1 n) * nextRow n (reflect (n + 1) f) (reflect n g) =
      reflect (n + 2) (doublePochhammerStep 1 1 n f g) := by
  rw [reflect_doublePochhammerStep 1 1 n hf hg]
  apply Polynomial.funext
  intro x
  simp only [nextRow, doublePochhammerD, doublePochhammerE, doublePochhammerB,
    eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_X, eval_pow]
  ring_nf
  field_simp (disch := positivity)
  ring

/-- Reversal converts the general hypergeometric recurrence to the native update. -/
theorem polynomial_recurrence (n : ℕ) :
    polynomial (n + 2) = nextRow n (polynomial (n + 1)) (polynomial n) := by
  have h := congrArg (reflect (n + 2))
    (doublePochhammer_recurrence (by norm_num : (1 : ℝ) ≤ 1) le_rfl n)
  rw [reflect_C_mul, ← nextRow_reflect n
    (le_of_eq (natDegree_doublePochhammer (by norm_num) (by norm_num) (n + 1)))
    (le_of_eq (natDegree_doublePochhammer (by norm_num) (by norm_num) n))] at h
  exact mul_left_cancel₀
    (C_ne_zero.mpr (doublePochhammerD_pos (by norm_num) (by norm_num) n).ne') h

/-- A family with the native seeds and update equals the reflected model. -/
theorem eq_polynomial_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1) (hone : P 1 = 6 + X)
    (hrec : ∀ n, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) :
    P n = polynomial n :=
  sequence_eq_of_same_lag_two_recurrence nextRow
    (hzero.trans polynomial_zero.symm) (hone.trans polynomial_one.symm)
    hrec polynomial_recurrence n

/-- Native A318107 rows split over the reals. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits := by
  rw [polynomial_eq_reverse]
  exact (doublePochhammer_interlaces_and_isCoprime
    (by norm_num : (1 : ℝ) ≤ 1) le_rfl (by norm_num) n).1.2.1.2.reverse

/-- Native A318107 rows have exact degree `n`. -/
theorem natDegree_polynomial (n : ℕ) : (polynomial n).natDegree = n := by
  rw [polynomial_eq_reverse, reverse_natDegree,
    (natTrailingDegree_eq_zero.mpr (Or.inr (by simp))), Nat.sub_zero]
  exact natDegree_doublePochhammer (by norm_num) (by norm_num) n

/-- Every A318107 row has exactly `n` real roots, counting multiplicity. -/
theorem roots_card_polynomial (n : ℕ) : (polynomial n).roots.card = n := by
  exact (splits_iff_card_roots.mp (polynomial_splits n)).trans (natDegree_polynomial n)

/-- Native A318107 rows have simple roots. -/
theorem polynomial_hasSimpleRoots (n : ℕ) : HasSimpleRoots (polynomial n) := by
  rw [polynomial_eq_reverse]
  exact (doublePochhammer_reverse_interlaces_and_isCoprime
    (by norm_num : (1 : ℝ) ≤ 1) le_rfl (by norm_num) n).2.2.1

/-- Consecutive native A318107 rows interlace. -/
theorem polynomial_interlaces (n : ℕ) : Interlaces (polynomial n) (polynomial (n + 1)) := by
  simp only [polynomial_eq_reverse]
  exact (doublePochhammer_reverse_interlaces_and_isCoprime
    (by norm_num : (1 : ℝ) ≤ 1) le_rfl (by norm_num) n).1

/-- Consecutive native A318107 rows are coprime. -/
theorem polynomial_isCoprime (n : ℕ) : IsCoprime (polynomial n) (polynomial (n + 1)) := by
  simp only [polynomial_eq_reverse]
  exact (doublePochhammer_reverse_interlaces_and_isCoprime
    (by norm_num : (1 : ℝ) ≤ 1) le_rfl (by norm_num) n).2.1

/-- Every real zero of a native A318107 row is strictly negative. -/
theorem isRoot_polynomial_neg (n : ℕ) {x : ℝ} (hx : (polynomial n).IsRoot x) : x < 0 := by
  have hr : x ∈ (polynomial n).roots :=
    (mem_roots (polynomial_hasSimpleRoots n).ne_zero).2 hx
  rw [polynomial_eq_reverse, roots_reverse_eq_map_inv
    (doublePochhammer_interlaces_and_isCoprime
      (by norm_num : (1 : ℝ) ≤ 1) le_rfl (by norm_num) n).1.2.1.2 (by simp)] at hr
  obtain ⟨r, hy, rfl⟩ := Multiset.mem_map.mp hr
  exact inv_neg''.mpr (isRoot_doublePochhammer_neg (by norm_num) (by norm_num) n
    (isRoot_of_mem_roots hy))

/-- Splitting endpoint for a downstream definition with the native A318107 recurrence. -/
theorem splits_of_recurrence {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1) (hone : P 1 = 6 + X)
    (hrec : ∀ n, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) : (P n).Splits := by
  rw [eq_polynomial_of_recurrence hzero hone hrec]
  exact polynomial_splits n

end RealRooted.A318107
