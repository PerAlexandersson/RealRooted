module

public import RealRooted.ExponentialRows.SubproductEuler
public import RealRooted.BasisTransform.NewtonBasisPreservers
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Newton-basis deletion and inverse Euler cones

We prove the explicit single-factor deletion expansion in the prefix Newton basis.
For nondecreasing nonnegative root parameters its coefficients are nonnegative,
and the inverse of `a + b X D`, `a > 0`, `b ≥ 0`, preserves each finite prefix cone.

Source: the finite algebra in RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
-/

public section

open Polynomial Finset

namespace RealRooted

/-- The Newton polynomial is the product of its first `n` linear factors. -/
theorem newtonBasisPolynomial_eq_prod (r : ℕ → ℝ) (n : ℕ) :
    newtonBasisPolynomial r n = ∏ j ∈ range n, (X + C (r j)) := by
  induction n with
  | zero => simp only [newtonBasisPolynomial_zero, range_zero, prod_empty]
  | succ n ih =>
    rw [newtonBasisPolynomial_succ, ih, prod_range_succ]
    ring

/-- Deleting factor `i` from a Newton product has the explicit telescoping
expansion in its prefixes. The identity itself needs no sign or ordering assumptions. -/
theorem prod_erase_eq_sum_newtonBasisPolynomial (r : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    (∏ j ∈ (range n).erase i, (X + C (r j))) =
      ∑ j ∈ Ico i n, C (∏ k ∈ Ico (j + 1) n, (r k - r i)) * newtonBasisPolynomial r j := by
  induction n with
  | zero => lia
  | succ n ih =>
    by_cases hin : i = n
    · subst i
      rw [range_add_one, Finset.erase_insert (Finset.notMem_range_self)]
      simp only [Nat.Ico_succ_singleton, sum_singleton, Ico_self, prod_empty, map_one, one_mul]
      rw [newtonBasisPolynomial_eq_prod]
    have hi' : i < n := by lia
    have hmul : (X + C (r i)) * (∏ j ∈ (range n).erase i, (X + C (r j))) =
        newtonBasisPolynomial r n := by
      rw [newtonBasisPolynomial_eq_prod]
      exact Finset.mul_prod_erase (range n) (fun j => X + C (r j)) (mem_range.mpr hi')
    have hmul' : (X + C (r i)) * (∏ j ∈ (range (n + 1)).erase i, (X + C (r j))) =
        newtonBasisPolynomial r (n + 1) := by
      rw [newtonBasisPolynomial_eq_prod]
      exact Finset.mul_prod_erase (range (n + 1)) (fun j => X + C (r j)) (mem_range.mpr hi)
    have hrec : (∏ j ∈ (range (n + 1)).erase i, (X + C (r j))) =
        newtonBasisPolynomial r n + C (r n - r i) *
          (∏ j ∈ (range n).erase i, (X + C (r j))) := by
      apply mul_left_cancel₀ (X_add_C_ne_zero (r i))
      rw [hmul', newtonBasisPolynomial_succ, map_sub]
      linear_combination -(X + C (r n) - (X + C (r i))) * hmul
    rw [hrec, ih hi', sum_Ico_succ_top (by lia)]
    simp only [Ico_self, prod_empty, map_one, one_mul]
    rw [add_comm]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [prod_Ico_succ_top (by have := mem_Ico.mp hj; lia), map_mul]
    ring

/-- For nondecreasing root parameters, every coefficient in the deletion expansion
is nonnegative, including when parameters repeat. -/
theorem prod_sub_nonneg_of_monotoneOn {r : ℕ → ℝ} {m : ℕ}
    (hr : MonotoneOn r (Set.Iio m)) {i j n : ℕ} (hij : i ≤ j) (hn : n ≤ m) :
    0 ≤ ∏ k ∈ Ico (j + 1) n, (r k - r i) := by
  apply prod_nonneg
  intro k hk
  have hk' := mem_Ico.mp hk
  exact sub_nonneg.mpr (hr (by change i < m; lia) (by change k < m; lia) (by lia))

/-- Inverse positive shifted Euler operators preserve the cone of nonnegative
linear combinations of `N₀, ..., Nₘ` for nondecreasing nonnegative parameters. -/
theorem inverseEuler_mem_of_newtonBasisPolynomial {r : ℕ → ℝ} {m : ℕ}
    (hr : MonotoneOn r (Set.Iio m)) (hr0 : ∀ i < m, 0 ≤ r i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (S : ℝ[X] → Prop) (hzero : S 0)
    (hadd : ∀ {p q}, S p → S q → S (p + q))
    (hscale : ∀ {c : ℝ} {p}, 0 ≤ c → S p → S (C c * p))
    (hN : ∀ j ≤ m, S (newtonBasisPolynomial r j)) :
    ∀ j ≤ m, S (inverseEuler a b (newtonBasisPolynomial r j)) := by
  have hsum (s : Finset ℕ) (f : ℕ → ℝ[X]) (hf : ∀ i ∈ s, S (f i)) :
      S (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using hzero
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact hadd (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hc : 0 < a + b * j := by positivity
    have hrec := C_mul_inverseEuler_prod_X_add_C ha hb r (range j)
    rw [card_range, ← newtonBasisPolynomial_eq_prod] at hrec
    have heq : inverseEuler a b (newtonBasisPolynomial r j) = C (a + b * j)⁻¹ *
        (newtonBasisPolynomial r j + C b *
          ∑ i ∈ range j, C (r i) * inverseEuler a b
            (∏ k ∈ (range j).erase i, (X + C (r k)))) := by
      rw [← hrec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc.ne', map_one, one_mul]
    rw [heq]
    apply hscale (inv_nonneg.mpr hc.le)
    apply hadd (hN j hj)
    apply hscale hb
    apply hsum
    intro i hi
    apply hscale (hr0 i (by have := mem_range.mp hi; lia))
    rw [prod_erase_eq_sum_newtonBasisPolynomial r (mem_range.mp hi), map_sum]
    simp_rw [Polynomial.linearMap_C_mul]
    apply hsum
    intro k hk
    have hk' := mem_Ico.mp hk
    exact hscale (prod_sub_nonneg_of_monotoneOn hr hk'.1 hj) (ih k hk'.2 (by lia))

end RealRooted
