module

public import RealRooted.Mathlib.Combinatorics.Enumerative.SeparableCubic
import RealRooted.SeparablePermutations.Cubic
import RealRooted.SeparablePermutations.GammaCubic
public import RealRooted.SeparablePermutations.Enumerator
import RealRooted.SeparablePermutations.Interlacing
public import RealRooted.SeparablePermutations.Gamma

public section

open scoped BigOperators Polynomial
open Polynomial

noncomputable section

namespace RealRooted.SeparablePermutations

/-- The canonical enumerator agrees with the shifted separable enumerator. -/
theorem descentEnumerator_eq_shiftedSeparableEnumerator (n : ℕ) :
    descentEnumerator n = Equiv.Perm.shiftedSeparableEnumerator ℝ (n + 1) := by
  rw [Equiv.Perm.shiftedSeparableEnumerator_of_pos ℝ (by lia)]
  rfl

/-- Two zero-based cubic families with the same first value are equal. -/
theorem cubic_recursion_unique
    (S T : ℕ → ℝ[X])
    (hS0 : S 0 = 0) (hT0 : T 0 = 0) (h1 : S 1 = T 1)
    (hS : ∀ {n : ℕ}, 2 ≤ n →
      S n = S (n - 1) + X * S (n - 1) +
        X * (∑ i ∈ Finset.range n, S i * S (n - 1 - i)) +
        X * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
          S i * S j * S (n - i - j)))
    (hT : ∀ {n : ℕ}, 2 ≤ n →
      T n = T (n - 1) + X * T (n - 1) +
        X * (∑ i ∈ Finset.range n, T i * T (n - 1 - i)) +
        X * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
          T i * T j * T (n - i - j))) :
    ∀ n, S n = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn2
    · interval_cases n
      exacts [hS0.trans hT0.symm, h1]
    · rw [hS hn2, hT hn2, ih (n - 1) (by lia)]
      congr 2
      · exact congrArg _ (Finset.sum_congr rfl fun i hi => by
          rw [ih i (by simpa using hi), ih (n - 1 - i) (by lia)])
      · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [hS0, hT0]
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [hS0, hT0]
        simp only [Finset.mem_range] at hi hj
        rw [ih i (by lia), ih j (by lia), ih (n - i - j) (by lia)]

private theorem shiftedSeparableEnumerator_zero :
    Equiv.Perm.shiftedSeparableEnumerator ℝ 0 = 0 := by
  simp [Equiv.Perm.shiftedSeparableEnumerator]

private theorem shiftedSeparableEnumerator_one :
    Equiv.Perm.shiftedSeparableEnumerator ℝ 1 = 1 := by
  rw [Equiv.Perm.shiftedSeparableEnumerator_of_pos ℝ one_pos,
    Equiv.Perm.separableDescentEnumerator_one]

private theorem descentPolynomial_zero : descentPolynomial 0 = 0 := by
  simp [descentPolynomial, gammaPolynomial_zero, RealRooted.gammaTransform]

/-- **Fu–Lin–Zeng / Zhang identification.**  The descent enumerator of separable permutations
of `n + 1` letters equals Zhang's descent polynomial `descentPolynomial (n + 1)`, defined
through the compression representation of the gamma-polynomials.  Both families satisfy the same
cubic recurrence: the enumerator by the direct/skew-sum decomposition
(`Equiv.Perm.shiftedSeparableEnumerator_cubic_recurrence`), and Zhang's family by the gamma
substitution (`descentPolynomial_cubic_of_gammaPolynomial_cubic`) applied to Fu–Lin–Zeng's cubic
for the gamma-polynomials (`gammaPolynomial_cubic`, proved via Lagrange inversion); the cubic
determines a sequence from its first term (`cubic_recursion_unique`). -/
theorem descentEnumerator_eq_descentPolynomial (n : ℕ) :
    descentEnumerator n = descentPolynomial (n + 1) := by
  have hshift : ∀ n, Equiv.Perm.shiftedSeparableEnumerator ℝ n =
      descentPolynomial n := by
    exact cubic_recursion_unique
      (Equiv.Perm.shiftedSeparableEnumerator ℝ) descentPolynomial
      shiftedSeparableEnumerator_zero descentPolynomial_zero
      (by rw [shiftedSeparableEnumerator_one, descentPolynomial_one])
      (fun hn => Equiv.Perm.shiftedSeparableEnumerator_cubic_recurrence ℝ hn)
      (fun hn => descentPolynomial_cubic_of_gammaPolynomial_cubic
        (fun hm => gammaPolynomial_cubic hm) hn)
  rw [descentEnumerator_eq_shiftedSeparableEnumerator]
  exact hshift (n + 1)

/-- **Zhang's theorem, unconditional.**  The descent polynomials of separable permutations of
`n` and `n + 1` letters strictly interlace and have no common zero. -/
theorem strictInterl_descentEnumerator {n : ℕ} (hn : 1 ≤ n) :
    RealRooted.StrictInterl (descentEnumerator n) (descentEnumerator (n + 1)) ∧
      ∀ r : ℝ, ¬ ((descentEnumerator n).IsRoot r ∧
        (descentEnumerator (n + 1)).IsRoot r) := by
  rw [descentEnumerator_eq_descentPolynomial, descentEnumerator_eq_descentPolynomial]
  exact strictInterl_descentPolynomial (n := n + 1) (by lia)

end RealRooted.SeparablePermutations
