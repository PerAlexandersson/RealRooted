/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
public import RealRooted.CombinatorialExamples.StirlingPermutations

/-!
# Binomial transforms of second-order Eulerian polynomials

We port Ximing Wang's proofs from `vexpaer/justsomepaper`, release
`oeis-a395454-v1.0.0`, `papers/oeis-a395454/395454.lean` (Apache 2.0).
The integer coefficient definition uses the indexing of OEIS A201637. Existing
`RealRooted.stirlingPermutations` uses real coefficients and the unreversed,
shifted polynomial; it does not provide this integer triangle API. The theorem
`coeff_stirlingPermutations_eq_eulerianNumber` identifies its coefficients with
our numbers, reusing its existing coefficient recurrence.

The master recurrence specializes to OEIS A395454 at `lam = -1` and A395452
at `lam = 1`. The OEIS A395454 formula requires a one-row shift:
`alexanderssonRow n = a395454Row (n - 1)`. Its published examples are 0-based;
the literal formula with those row labels has an indexing error.

Related Lean: `StirlingPermutations.lean`, `stirlingPermutations_succ`;
`JacobiStirling/Descent/Families.lean`, `descentPoly_Icc_succ`.
-/

@[expose] public section

namespace RealRooted.SecondOrderEulerian

open Finset Polynomial

/-! ### Section 1: Second-Order Eulerian Numbers `A201637` and Reversed Polynomials -/

/-- Second-order Eulerian numbers `eulerianNumber(n, k)` ([OEIS A201637](https://oeis.org/A201637),
Graham–Knuth–Patashnik indexing). -/
def eulerianNumber : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
    ((k + 2 : ℕ) : ℤ) * eulerianNumber n (k + 1) + (2 * ((n + 1 : ℕ) : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) *
      eulerianNumber n k

@[simp] lemma eulerianNumber_zero_zero : eulerianNumber 0 0 = 1 := rfl
@[simp] lemma eulerianNumber_zero_succ (k : ℕ) : eulerianNumber 0 (k + 1) = 0 := rfl
@[simp] lemma eulerianNumber_succ_zero (n : ℕ) : eulerianNumber (n + 1) 0 = 1 := rfl

lemma eulerianNumber_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) : eulerianNumber n k = 0 :=
  by
  induction n generalizing k with
  | zero => lia
  | succ n ih =>
    cases k with
    | zero => lia
    | succ k =>
      rw [eulerianNumber]
      cases n with
      | zero =>
        cases k with
        | zero => norm_num [eulerianNumber]
        | succ k' => simp [eulerianNumber]
      | succ m =>
        have h1 : eulerianNumber (m + 1) (k + 1) = 0 := ih (by lia) (by lia)
        have h2 : eulerianNumber (m + 1) k = 0 := ih (by lia) (by lia)
        rw [h1, h2]
        ring

lemma eulerianNumber_eq_zero_of_gt {n k : ℕ} (hk : n < k) : eulerianNumber n k = 0 := by
  cases n with
  | zero =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
    exact eulerianNumber_zero_succ k'
  | succ m =>
    exact eulerianNumber_eq_zero_of_ge (Nat.succ_pos m) (by lia)

/-- Reversed second-order Eulerian polynomial `reversedPolynomial j = ∑_{m=0}^j eulerianNumber(j, m)
  X^{j - m}`. -/
noncomputable def reversedPolynomial (j : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (j + 1), C (eulerianNumber j m) * X ^ (j - m)

@[simp]
lemma reversedPolynomial_zero : reversedPolynomial 0 = 1 := by
  simp [reversedPolynomial]

lemma coeff_reversedPolynomial (j k : ℕ) :
    (reversedPolynomial j).coeff k = if k ≤ j then eulerianNumber j (j - k) else 0 := by
  unfold reversedPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with hle
  · rw [Finset.sum_eq_single (j - k)]
    · have : j - (j - k) = k := by lia
      simp [this]
    · intro m hm hne
      rw [Finset.mem_range] at hm
      have : k ≠ j - m := by lia
      simp [this]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]; lia
  · apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have : k ≠ j - m := by lia
    simp [this]

/-- Helper for coefficients of `(X - X^2) * derivative p`. -/
lemma coeff_eulerian_deriv (p : Polynomial ℤ) (k : ℕ) :
    ((X - X ^ 2) * derivative p).coeff k =
      (k : ℤ) * p.coeff k - (if 1 ≤ k then ((k - 1 : ℕ) : ℤ) * p.coeff (k - 1) else 0) := by
  rw [sub_mul, coeff_sub]
  have h1 : (X * derivative p).coeff k = (k : ℤ) * p.coeff k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast; ring
  have h2 : (X ^ 2 * derivative p).coeff k =
      if 1 ≤ k then ((k - 1 : ℕ) : ℤ) * p.coeff (k - 1) else 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h2le h1le
    · rw [coeff_derivative]
      have hsub : k - 2 + 1 = k - 1 := by lia
      have hc : ((k - 2 : ℕ) : ℤ) + 1 = ((k - 1 : ℕ) : ℤ) := by lia
      rw [hsub, ← hc]
      ring
    · lia
    · have hk1 : k = 1 := by lia
      subst hk1
      simp
    · rfl
  rw [h1, h2]

/-- **1-step differential recurrence** for the reversed second-order Eulerian polynomials
  `reversedPolynomial`. -/
theorem reversedPolynomial_succ (j : ℕ) :
    reversedPolynomial (j + 1) =
      (C (j : ℤ) + C ((j + 1 : ℕ) : ℤ) * X) * reversedPolynomial j
        + (X - X ^ 2) * derivative (reversedPolynomial j) := by
  ext k
  rw [coeff_add, coeff_eulerian_deriv, add_mul, coeff_add,
    coeff_C_mul, mul_assoc, coeff_C_mul]
  have hX : (X * reversedPolynomial j).coeff k = if 1 ≤ k then (reversedPolynomial j).coeff (k - 1)
    else 0 := by
    cases k with
    | zero => simp
    | succ k => simp
  rw [hX, coeff_reversedPolynomial, coeff_reversedPolynomial, coeff_reversedPolynomial]
  cases k with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show ¬ (1 ≤ 0) by lia,
      mul_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    rw [eulerianNumber_eq_zero_of_ge (Nat.succ_pos j) (le_refl _)]
    cases j with
    | zero => simp [eulerianNumber]
    | succ m =>
      rw [eulerianNumber_eq_zero_of_ge (Nat.succ_pos m) (le_refl _)]
      ring
  | succ k =>
    simp only [show 1 ≤ k + 1 by lia, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk : k ≤ j
    · by_cases hkj : k + 1 ≤ j
      · simp only [show k + 1 ≤ j + 1 by lia, hkj, hk, ↓reduceIte]
        have hm : j + 1 - (k + 1) = (j - (k + 1)) + 1 := by lia
        have hm2 : j - k = (j - (k + 1)) + 1 := by lia
        rw [hm, eulerianNumber]
        have hcast1 : (((j - (k + 1)) + 2 : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) + 1 := by lia
        have hcast2 : (2 * ((j + 1 : ℕ) : ℤ) - 1 - (((j - (k + 1)) + 1 : ℕ) : ℤ)) = (j : ℤ) + (k :
          ℤ) + 1 := by lia
        rw [hcast1, hcast2, ← hm2]
        push_cast
        ring
      · have hkeq : k = j := by lia
        subst hkeq
        simp only [show k + 1 ≤ k + 1 by lia, show ¬ k + 1 ≤ k by lia, le_refl,
          ↓reduceIte, Nat.sub_self, eulerianNumber_succ_zero]
        cases k with
        | zero => simp [eulerianNumber]
        | succ m =>
          rw [eulerianNumber_succ_zero]
          push_cast; ring
    · simp only [show ¬ k + 1 ≤ j + 1 by lia, show ¬ k + 1 ≤ j by lia, hk, ↓reduceIte]
      ring

/-! ### Section 2: Parametric Triangle `triangle` and Master 2-Step Differential Recurrence -/

/-- Parametric triangle `triangle λ n k = ∑_{j=0}^n λ^{n-j} C(n, j) eulerianNumber(j, n - k)` for `k
  ≤ n`
(and `0` for `k > n`).
* `λ = -1` gives [OEIS A395454](https://oeis.org/A395454).
* `λ = +1` gives [OEIS A395452](https://oeis.org/A395452).
* `λ = 0` gives reversed [OEIS A201637](https://oeis.org/A201637). -/
def triangle (lam : ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n then
    ∑ j ∈ Finset.range (n + 1), lam ^ (n - j) * (Nat.choose n j : ℤ) * eulerianNumber j (n - k)
  else 0

/-- Row generating polynomial `rowPolynomial λ n = ∑_{k=0}^n triangle λ n k * X^k`. -/
noncomputable def rowPolynomial (lam : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (triangle lam n k) * X ^ k

lemma coeff_rowPolynomial (lam : ℤ) (n k : ℕ) :
    (rowPolynomial lam n).coeff k = triangle lam n k := by
  unfold rowPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hle : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; lia
  · rw [triangle, ite_eq_right hle]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have : k ≠ m := by lia
    simp [this]

/-- Binomial-shift representation of `rowPolynomial lam n` in terms of `reversedPolynomial`. -/
theorem rowPolynomial_eq_binom_sum (lam : ℤ) (n : ℕ) :
    rowPolynomial lam n =
      ∑ j ∈ Finset.range (n + 1),
        C (Nat.choose n j : ℤ) * (C lam * X) ^ (n - j) * reversedPolynomial j := by
  ext k
  rw [coeff_rowPolynomial, finsetSum_coeff]
  have hrhs : ∀ j ∈ Finset.range (n + 1),
      (C (Nat.choose n j : ℤ) * (C lam * X) ^ (n - j) * reversedPolynomial j).coeff k =
        if n - j ≤ k ∧ k ≤ n then lam ^ (n - j) * (Nat.choose n j : ℤ) * eulerianNumber j (n - k)
          else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_pow, ← C_pow, ← mul_assoc (C (Nat.choose n j : ℤ)),
      ← map_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_reversedPolynomial]
    split_ifs with h1 h2 h3
    · have hsub : j - (k - (n - j)) = n - k := by lia
      rw [hsub]; ring
    · lia
    · lia
    · simp
    · lia
    · simp
  rw [Finset.sum_congr rfl hrhs]
  unfold triangle
  split_ifs with hkn
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hcond
    · rfl
    · have hgt : j < n - k := by lia
      rw [eulerianNumber_eq_zero_of_gt hgt, mul_zero]
  · symm
    apply Finset.sum_eq_zero
    intro j _
    simp [hkn]

/-- Apply the reversed Eulerian recurrence and the product rule to one summand. -/
private theorem binomial_step (lam : ℤ) (m : ℕ) : ∀ j ∈ Finset.range (m + 2),
    (C ((m + 1 : ℕ) : ℤ) + C ((m + 2 : ℤ) + lam) * X) *
        (C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 1 - j) * reversedPolynomial j) +
      (X - X ^ 2) *
        derivative (C (Nat.choose (m + 1) j : ℤ) *
          (C lam * X) ^ (m + 1 - j) * reversedPolynomial j) =
    C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 1 - j) * reversedPolynomial (j + 1) +
      C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 2 - j) * reversedPolynomial j +
      C (2 * ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ)) *
        (C lam * X) ^ (m + 1 - j) * reversedPolynomial j := by
  intro j hj
  rw [Finset.mem_range] at hj
  have hpow_succ : (C lam * X) ^ (m + 2 - j) =
      C lam * X * (C lam * X) ^ (m + 1 - j) := by
    rw [show m + 2 - j = (m + 1 - j) + 1 by lia, pow_succ]
    ring
  have hderiv_pow : (X - X ^ 2) *
      derivative ((C lam * X) ^ (m + 1 - j)) =
      C ((m + 1 - j : ℕ) : ℤ) * (1 - X) *
        (C lam * X) ^ (m + 1 - j) := by
    generalize m + 1 - j = e
    cases e with
    | zero => simp
    | succ d =>
      rw [mul_pow, ← C_pow, derivative_C_mul, derivative_X_pow]
      have : (X : Polynomial ℤ) * X ^ d = X ^ (d + 1) := by
        rw [pow_succ]; ring
      calc (X - X ^ 2) * (C (lam ^ (d + 1)) * (C ((d + 1 : ℕ) : ℤ) * X ^ d))
          = C ((d + 1 : ℕ) : ℤ) * (1 - X) * C (lam ^ (d + 1)) * (X * X ^ d) := by
            ring
        _ = C ((d + 1 : ℕ) : ℤ) * (1 - X) * (C (lam ^ (d + 1)) * X ^ (d + 1)) := by
            rw [this]; ring
  rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [reversedPolynomial_succ j, hpow_succ]
  have h1 : (X - X ^ 2) *
      (C (Nat.choose (m + 1) j : ℤ) *
          derivative ((C lam * X) ^ (m + 1 - j)) * reversedPolynomial j +
        C (Nat.choose (m + 1) j : ℤ) *
          (C lam * X) ^ (m + 1 - j) * derivative (reversedPolynomial j)) =
      C (Nat.choose (m + 1) j : ℤ) *
          ((X - X ^ 2) *
            derivative ((C lam * X) ^ (m + 1 - j))) * reversedPolynomial j +
        C (Nat.choose (m + 1) j : ℤ) *
          (C lam * X) ^ (m + 1 - j) *
          ((X - X ^ 2) * derivative (reversedPolynomial j)) := by ring
  rw [h1, hderiv_pow]
  have hcoeff_eq :
      C ((m + 1 : ℕ) : ℤ) + C ((m + 2 : ℤ) + lam) * X +
        C ((m + 1 - j : ℕ) : ℤ) * (1 - X) =
      (C (j : ℤ) + C ((j + 1 : ℕ) : ℤ) * X) +
        C lam * X +
        C (2 * ((m + 1 - j : ℕ) : ℤ)) := by
    have hnat : ((m + 1 - j : ℕ) : ℤ) = (m : ℤ) + 1 - (j : ℤ) := by lia
    rw [hnat]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
    ring
  set c := C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 1 - j)
  have hmap : C (2 * ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ)) =
      C (2 * ((m + 1 - j : ℕ) : ℤ)) * C (Nat.choose (m + 1) j : ℤ) := by
    rw [map_mul]
  rw [hmap]
  calc (C ((m + 1 : ℕ) : ℤ) + C ((m + 2 : ℤ) + lam) * X) * (c * reversedPolynomial j) +
        (C (Nat.choose (m + 1) j : ℤ) *
            (C ((m + 1 - j : ℕ) : ℤ) * (1 - X) * (C lam * X) ^ (m + 1 - j)) * reversedPolynomial j +
          c * ((X - X ^ 2) * derivative (reversedPolynomial j)))
      = (C ((m + 1 : ℕ) : ℤ) + C ((m + 2 : ℤ) + lam) * X +
          C ((m + 1 - j : ℕ) : ℤ) * (1 - X)) * c * reversedPolynomial j +
        c * ((X - X ^ 2) * derivative (reversedPolynomial j)) := by ring
    _ = ((C (j : ℤ) + C ((j + 1 : ℕ) : ℤ) * X) +
          C lam * X + C (2 * ((m + 1 - j : ℕ) : ℤ))) * c * reversedPolynomial j +
        c * ((X - X ^ 2) * derivative (reversedPolynomial j)) := by rw [hcoeff_eq]
    _ = c * ((C (j : ℤ) + C ((j + 1 : ℕ) : ℤ) * X) * reversedPolynomial j +
          (X - X ^ 2) * derivative (reversedPolynomial j)) +
        C (Nat.choose (m + 1) j : ℤ) *
          (C lam * X * (C lam * X) ^ (m + 1 - j)) * reversedPolynomial j +
        C (2 * ((m + 1 - j : ℕ) : ℤ)) * C (Nat.choose (m + 1) j : ℤ) *
          (C lam * X) ^ (m + 1 - j) * reversedPolynomial j := by ring

/-- Combine the two shifted binomial sums using Pascal’s identity. -/
private theorem binomial_pascal (lam : ℤ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 2),
        C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 1 - j) * reversedPolynomial (j + 1)) +
      (∑ j ∈ Finset.range (m + 2),
        C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 2 - j) * reversedPolynomial j) =
    rowPolynomial lam (m + 2) := by
  rw [rowPolynomial_eq_binom_sum lam (m + 2)]
  have hS1 :
      ∑ j ∈ Finset.range (m + 2),
          C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 1 - j) * reversedPolynomial (j + 1) =
      (∑ k ∈ Finset.range (m + 1),
          C (Nat.choose (m + 1) k : ℤ) * (C lam * X) ^ (m + 1 - k) * reversedPolynomial (k + 1)) +
        reversedPolynomial (m + 2) := by
    rw [Finset.sum_range_succ]
    simp
  have hS2 :
      ∑ j ∈ Finset.range (m + 2),
          C (Nat.choose (m + 1) j : ℤ) * (C lam * X) ^ (m + 2 - j) * reversedPolynomial j =
      (∑ k ∈ Finset.range (m + 1),
          C (Nat.choose (m + 1) (k + 1) : ℤ) * (C lam * X) ^ (m + 2 - (k + 1)) * reversedPolynomial
            (k + 1)) +
        (C lam * X) ^ (m + 2) * reversedPolynomial 0 := by
    rw [Finset.sum_range_succ']
    simp
  have hRHS :
      ∑ j ∈ Finset.range (m + 3),
          C (Nat.choose (m + 2) j : ℤ) * (C lam * X) ^ (m + 2 - j) * reversedPolynomial j =
      (∑ k ∈ Finset.range (m + 1),
          C (Nat.choose (m + 2) (k + 1) : ℤ) * (C lam * X) ^ (m + 2 - (k + 1)) * reversedPolynomial
            (k + 1)) +
        reversedPolynomial (m + 2) + (C lam * X) ^ (m + 2) * reversedPolynomial 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp
  have hmid :
      (∑ k ∈ Finset.range (m + 1),
          C (Nat.choose (m + 1) k : ℤ) * (C lam * X) ^ (m + 1 - k) * reversedPolynomial (k + 1)) +
        (∑ k ∈ Finset.range (m + 1),
          C (Nat.choose (m + 1) (k + 1) : ℤ) * (C lam * X) ^ (m + 2 - (k + 1)) * reversedPolynomial
            (k + 1)) =
      ∑ k ∈ Finset.range (m + 1),
        C (Nat.choose (m + 2) (k + 1) : ℤ) * (C lam * X) ^ (m + 2 - (k + 1)) * reversedPolynomial (k
          + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hch : (Nat.choose (m + 2) (k + 1) : ℤ) =
        (Nat.choose (m + 1) k : ℤ) + (Nat.choose (m + 1) (k + 1) : ℤ) := by
      rw [Nat.choose_succ_succ]
      push_cast; ring
    have hsub : m + 2 - (k + 1) = m + 1 - k := by lia
    rw [hch, hsub, map_add]
    ring
  rw [hS1, hS2, hRHS, ← hmid]
  abel

/-- Absorb the weighted binomial sum into the preceding row. -/
private theorem binomial_absorb (lam : ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2),
      C (2 * ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ)) *
        (C lam * X) ^ (m + 1 - j) * reversedPolynomial j =
    C (2 * lam * ((m + 1 : ℕ) : ℤ)) * X * rowPolynomial lam m := by
  rw [Finset.sum_range_succ, Nat.sub_self]
  simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero]
  rw [rowPolynomial_eq_binom_sum lam m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hch : (m + 1 - j) * Nat.choose (m + 1) j = (m + 1) * Nat.choose m j := by
    have h1 : Nat.choose (m + 1) (m + 1 - j) * (m + 1 - j) = (m + 1) * Nat.choose m (m - j) := by
      have h2 := Nat.add_one_mul_choose_eq m (m - j)
      have hs1 : m - j + 1 = m + 1 - j := by lia
      rw [hs1] at h2
      linarith
    rw [Nat.choose_symm (by lia : j ≤ m + 1)] at h1
    rw [Nat.choose_symm (by lia : j ≤ m)] at h1
    linarith
  have hchZ : ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (Nat.choose m j : ℤ) := by
    exact_mod_cast hch
  have hpow : (C lam * X) ^ (m + 1 - j) =
      C lam * X * (C lam * X) ^ (m - j) := by
    rw [show m + 1 - j = (m - j) + 1 by lia, pow_succ]
    ring
  rw [mul_assoc (2 : ℤ), hchZ, hpow]
  simp only [map_mul]
  ring

/-- **Master Parametric Differential Recurrence** (for all `λ : ℤ` and `m : ℕ`). -/
theorem rowPolynomial_recurrence (lam : ℤ) (m : ℕ) :
    rowPolynomial lam (m + 2) =
      (C ((m + 1 : ℕ) : ℤ) + C ((m + 2 : ℤ) + lam) * X) *
          rowPolynomial lam (m + 1)
        + (X - X ^ 2) * derivative (rowPolynomial lam (m + 1))
        - C (2 * lam * ((m + 1 : ℕ) : ℤ)) * X * rowPolynomial lam m := by
  rw [rowPolynomial_eq_binom_sum lam (m + 1), Finset.mul_sum, map_sum, Finset.mul_sum, ←
    Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (binomial_step lam m),
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    binomial_pascal lam m, binomial_absorb lam m]
  ring

/-! ### Section 3: Resolution of Per W. Alexandersson's Conjecture in OEIS A395454 & Companion
  A395452 -/

/-- Entries of [OEIS A395454](https://oeis.org/A395454) (`λ = -1`). -/
def a395454Entry (n k : ℕ) : ℤ := triangle (-1) n k

/-- Row generating polynomials of [OEIS A395454](https://oeis.org/A395454),
with 0-based row index `n`. -/
noncomputable def a395454Row (n : ℕ) : Polynomial ℤ := rowPolynomial (-1) n

/-- 1-based row generating polynomials of OEIS A395454, matching the indexing of the
published formula: `alexanderssonRow 1 = 1`, `alexanderssonRow 2 = 0`,
`alexanderssonRow 3 = 2t`, `alexanderssonRow 4 = 6t + 2t^2`. -/
noncomputable def alexanderssonRow (n : ℕ) : Polynomial ℤ := a395454Row (n - 1)

/-- **Corrected 0-based recurrence for OEIS A395454**: for all `n ≥ 2`,
`P_n(t) = (n - 1)(1 + t) P_{n-1}(t) + (t - t^2) P'_{n-1}(t) + 2(n - 1)t P_{n-2}(t)`. -/
theorem a395454Row_recurrence {n : ℕ} (hn : 2 ≤ n) :
    a395454Row n =
      (C ((n - 1 : ℕ) : ℤ) + C ((n - 1 : ℕ) : ℤ) * X) *
          a395454Row (n - 1)
        + (X - X ^ 2) * derivative (a395454Row (n - 1))
        + C (2 * ((n - 1 : ℕ) : ℤ)) * X * a395454Row (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  unfold a395454Row
  rw [rowPolynomial_recurrence (-1) m]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by lia]
  have h1 : ((m + 2 : ℤ) + -1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (2 * (-1 : ℤ) * ((m + 1 : ℕ) : ℤ)) = -(2 * ((m + 1 : ℕ) : ℤ)) := by ring
  rw [h1, h2, map_neg]
  ring

/-- **Shifted interpretation of Alexandersson’s OEIS A395454 formula**
(1-based row indexing `alexanderssonRow n = a395454Row (n - 1)` for all `n ≥ 3`):
`P(n) = (n - 2t + nt - 2) P(n-1) + (t - t^2) P'(n-1) + t(2n - 4) P(n-2)`. -/
theorem alexandersson_recurrence {n : ℕ} (hn : 3 ≤ n) :
    alexanderssonRow n =
      (C (n : ℤ) - C 2 * X + C (n : ℤ) * X - C 2) *
          alexanderssonRow (n - 1)
        + (X - X ^ 2) * derivative (alexanderssonRow (n - 1))
        + X * C (2 * (n : ℤ) - 4) * alexanderssonRow (n - 2) := by
  unfold alexanderssonRow
  have h := a395454Row_recurrence (n := n - 1) (by lia)
  have hsub1 : n - 1 - 1 = n - 2 := by lia
  have hsub2 : n - 1 - 2 = n - 3 := by lia
  have hsub3 : n - 2 - 1 = n - 3 := by lia
  rw [h, hsub1, hsub2, hsub3]
  have hc1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by lia
  rw [hc1]
  simp only [map_sub, map_mul, map_ofNat]
  ring

/-- Companion row generating polynomials of [OEIS A395452](https://oeis.org/A395452) (`λ = 1`). -/
noncomputable def a395452Row (n : ℕ) : Polynomial ℤ := rowPolynomial 1 n

/-- **Companion 2-step differential recurrence for OEIS A395452** (`λ = 1`, all `n ≥ 2`). -/
theorem a395452Row_recurrence {n : ℕ} (hn : 2 ≤ n) :
    a395452Row n =
      (C ((n - 1 : ℕ) : ℤ) + C ((n + 1 : ℕ) : ℤ) * X) *
          a395452Row (n - 1)
        + (X - X ^ 2) * derivative (a395452Row (n - 1))
        - C (2 * ((n - 1 : ℕ) : ℤ)) * X * a395452Row (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  unfold a395452Row
  rw [rowPolynomial_recurrence 1 m]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by lia]
  have h1 : ((m + 2 : ℤ) + 1) = ((m + 2 + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (2 * (1 : ℤ) * ((m + 1 : ℕ) : ℤ)) = 2 * ((m + 1 : ℕ) : ℤ) := by ring
  rw [h1, h2]

/-! ### Section 4: 4-Term Coefficient Recurrence, Nonnegativity, Boundary Values & Row Sums
  (`a053871`) -/

/-- Exact 4-term recurrence for `a395454Entry n k` (holds for ALL `n ≥ 2` and ALL `k ≥ 1`). -/
theorem a395454Entry_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) :
    a395454Entry n k =
      ((n - 1 + k : ℕ) : ℤ) * a395454Entry (n - 1) k
        + ((n : ℤ) - (k : ℤ)) * a395454Entry (n - 1) (k - 1)
        + 2 * ((n - 1 : ℕ) : ℤ) * a395454Entry (n - 2) (k - 1) := by
  have hpoly := congrArg (fun p => p.coeff k) (a395454Row_recurrence hn)
  rw [coeff_add, coeff_add, add_mul, coeff_add,
    coeff_C_mul, mul_assoc, coeff_C_mul,
    coeff_eulerian_deriv, mul_assoc, coeff_C_mul] at hpoly
  have hX1 : (X * a395454Row (n - 1)).coeff k = (a395454Row (n - 1)).coeff (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
    simp
  have hX2 : (X * a395454Row (n - 2)).coeff k = (a395454Row (n - 2)).coeff (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
    simp
  rw [hX1, hX2, ite_eq_left hk1] at hpoly
  simp only [a395454Row, coeff_rowPolynomial] at hpoly
  change a395454Entry n k = _ at hpoly
  rw [hpoly]
  have hc1 : ((n - 1 + k : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) + (k : ℤ) := by push_cast; ring
  have hc2 : ((n - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by lia
  change _ = _
  unfold a395454Entry
  rw [hc1]
  linarith [show ((n - 1 : ℕ) : ℤ) * triangle (-1) (n - 1) (k - 1) -
      ((k - 1 : ℕ) : ℤ) * triangle (-1) (n - 1) (k - 1) =
      ((n : ℤ) - (k : ℤ)) * triangle (-1) (n - 1) (k - 1) by rw [← sub_mul, hc2]]

lemma a395454Entry_zero_zero : a395454Entry 0 0 = 1 := by
  simp [a395454Entry, triangle]

lemma a395454Entry_one (k : ℕ) : a395454Entry 1 k = 0 := by
  unfold a395454Entry triangle
  split_ifs with hk
  · interval_cases k <;> simp [Finset.sum_range_succ, eulerianNumber]
  · rfl

/-- Boundary vanishing: `a395454Entry n 0 = 0` for all `n ≥ 1`. -/
theorem a395454Entry_col0 {n : ℕ} (hn : 1 ≤ n) : a395454Entry n 0 = 0 := by
  unfold a395454Entry triangle
  rw [ite_eq_left (Nat.zero_le n), Nat.sub_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  have h0 : eulerianNumber j n = 0 := by
    by_cases hjn : j = n
    · subst hjn; exact eulerianNumber_eq_zero_of_ge hn (le_refl j)
    · exact eulerianNumber_eq_zero_of_gt (by lia)
  rw [h0, mul_zero]

/-- Diagonal vanishing: `a395454Entry n n = 0` for all `n ≥ 1`. -/
theorem a395454Entry_diag {n : ℕ} (hn : 1 ≤ n) : a395454Entry n n = 0 := by
  unfold a395454Entry triangle
  rw [ite_eq_left (le_refl n), Nat.sub_self]
  have hE : ∀ j ∈ Finset.range (n + 1), eulerianNumber j 0 = 1 := by
    intro j _
    cases j <;> simp [eulerianNumber]
  have hsum : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) * eulerianNumber
    j 0 =
      ∑ j ∈ Finset.range (n + 1), (1 : ℤ) ^ j * (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hE j hj]
    simp
  rw [hsum, ← add_pow (1 : ℤ) (-1 : ℤ) n]
  simp [show n ≠ 0 by lia]

/-- **Nonnegativity Theorem**: Every entry `a395454Entry n k` is nonnegative (despite its
  alternating
binomial sum definition). -/
theorem a395454Entry_nonneg (n k : ℕ) : 0 ≤ a395454Entry n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      cases k with
      | zero => rw [a395454Entry_zero_zero]; norm_num
      | succ k => simp [a395454Entry, triangle]
    | 1 => rw [a395454Entry_one]
    | n + 2 =>
      by_cases hk0 : k = 0
      · subst hk0; rw [a395454Entry_col0 (by lia)]
      · by_cases hkn : k ≤ n + 2
        · rw [a395454Entry_recurrence (by lia) (by lia)]
          have h1 : 0 ≤ a395454Entry (n + 1) k := ih (n + 1) (by lia) k
          have h2 : 0 ≤ a395454Entry (n + 1) (k - 1) := ih (n + 1) (by lia) (k - 1)
          have h3 : 0 ≤ a395454Entry n (k - 1) := ih n (by lia) (k - 1)
          have hc1 : (0 : ℤ) ≤ ((n + 2 - 1 + k : ℕ) : ℤ) := Nat.cast_nonneg _
          have hc2 : (0 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) - (k : ℤ) := by lia
          have hc3 : (0 : ℤ) ≤ 2 * ((n + 2 - 1 : ℕ) : ℤ) := by positivity
          have hs1 : n + 2 - 1 = n + 1 := by lia
          have hs2 : n + 2 - 2 = n := by lia
          rw [hs1, hs2]
          nlinarith
        · simp [a395454Entry, triangle, hkn]

/-- First column closed form: `a395454Entry n 1 = n!` for all `n ≥ 2`. -/
theorem a395454Entry_col1 {n : ℕ} (hn : 2 ≤ n) : a395454Entry n 1 = (Nat.factorial n : ℤ) := by
  induction n with
  | zero => lia
  | succ n ih =>
    cases n with
    | zero => lia
    | succ m =>
      cases m with
      | zero =>
        simp [a395454Entry, triangle, Finset.sum_range_succ, eulerianNumber, Nat.factorial]
      | succ m' =>
        rw [a395454Entry_recurrence (by lia) (le_refl 1)]
        simp only [Nat.add_sub_cancel, Nat.sub_self, show m' + 3 - 2 = m' + 1 by lia]
        rw [a395454Entry_col0 (by lia), a395454Entry_col0 (by lia), ih (by lia)]
        conv_rhs => rw [Nat.factorial_succ]
        push_cast
        ring

/-- Subdiagonal closed form: `a395454Entry n (n - 1) = 2` for all `n ≥ 2`. -/
theorem a395454Entry_subdiag {n : ℕ} (hn : 2 ≤ n) : a395454Entry n (n - 1) = 2 := by
  induction n with
  | zero => lia
  | succ n ih =>
    cases n with
    | zero => lia
    | succ m =>
      cases m with
      | zero =>
        simp [a395454Entry, triangle, Finset.sum_range_succ, eulerianNumber]
      | succ m' =>
        rw [a395454Entry_recurrence (by lia) (by lia)]
        have hs1 : m' + 3 - 1 = m' + 2 := by lia
        have hs2 : m' + 3 - 2 = m' + 1 := by lia
        have hs3 : m' + 2 - 1 = m' + 1 := by lia
        rw [hs1, hs2, hs3, a395454Entry_diag (by lia)]
        have hgt : a395454Entry (m' + 1) (m' + 1) = 0 := a395454Entry_diag (by lia)
        rw [hgt, ← hs3, ih (by lia)]
        push_cast
        ring

/-- [OEIS a053871](https://oeis.org/a053871): subfactorials of odd double factorials
(deranged matchings of `2n` elements). -/
def a053871 : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => 2 * ((n + 1 : ℕ) : ℤ) * (a053871 (n + 1) + a053871 n)

/-- Row sums of OEIS A395454 equal OEIS a053871 (`a395454Row n` evaluated at `t = 1`). -/
theorem sum_a395454Entry_eq_a053871 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a395454Entry n k = a053871 n := by
  have heval : ∀ m, eval 1 (a395454Row m) = ∑ k ∈ Finset.range (m + 1), a395454Entry m k := by
    intro m
    unfold a395454Row rowPolynomial
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    simp [a395454Entry]
  rw [← heval n]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [heval, a395454Entry_zero_zero, a053871]
    | 1 => simp [heval, a395454Entry_one, a053871]
    | m + 2 =>
      have hrec := congrArg (eval 1) (a395454Row_recurrence (n := m + 2) (by lia))
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by lia,
        eval_add, eval_mul, eval_sub,
        eval_C, eval_X, eval_pow, one_pow,
        sub_self, zero_mul, add_zero, mul_one] at hrec
      rw [hrec, ih (m + 1) (by lia), ih m (by lia), a053871]
      ring


/-- The undeformed binomial transform is the reversed second-order Eulerian polynomial. -/
theorem rowPolynomial_zero (n : ℕ) : rowPolynomial 0 n = reversedPolynomial n := by
  rw [rowPolynomial_eq_binom_sum, Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    have hjn : j < n := by
      have := Finset.mem_range.mp hj
      lia
    simp [Nat.sub_ne_zero_of_lt hjn]
  · simp

/-- The existing Stirling-permutation API has the A201637 coefficients,
with its extra factor of `X` and the exceptional initial row accounted for. -/
theorem coeff_stirlingPermutations_eq_eulerianNumber (n k : ℕ) :
    (stirlingPermutations (n + 1)).coeff (k + 1) = (eulerianNumber (n + 1) k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [stirlingPermutations_one, eulerianNumber]
    | succ k =>
      rw [eulerianNumber_eq_zero_of_ge (by lia) (by lia)]
      simp [stirlingPermutations_one, coeff_X]
  | succ n ih =>
    rw [coeff_stirlingPermutations_succ]
    cases k with
    | zero =>
      have hzero : (stirlingPermutations (n + 1)).coeff 0 = 0 := by
        simp [stirlingPermutations_succ, stirlingPermutationsCoeffA,
          stirlingPermutationsCoeffB, mul_sub, sub_mul]
      simp [hzero, ih, eulerianNumber]
    | succ k =>
      rw [ih, ih]
      conv_rhs => rw [eulerianNumber]
      push_cast
      ring

/-- The first row of A395454 is `1`. -/
@[simp] theorem a395454Row_zero : a395454Row 0 = 1 := by
  simp [a395454Row, rowPolynomial, triangle, eulerianNumber]

/-- The second row of A395454 vanishes. -/
@[simp] theorem a395454Row_one : a395454Row 1 = 0 := by
  norm_num [a395454Row, rowPolynomial, triangle, Finset.sum_range_succ, eulerianNumber]

/-- OEIS row 2 has coefficients `[0, 2, 0]`. -/
theorem a395454Row_two : a395454Row 2 = 2 * X := by
  norm_num [a395454Row, rowPolynomial, triangle, Finset.sum_range_succ, eulerianNumber]

/-- OEIS row 3 has coefficients `[0, 6, 2, 0]`. -/
theorem a395454Row_three : a395454Row 3 = 6 * X + 2 * X ^ 2 := by
  norm_num [a395454Row, rowPolynomial, triangle, Finset.sum_range_succ, eulerianNumber]

/-- The literal OEIS formula fails at row 3 with the OEIS examples' 0-based labels.
Its right side is `4 X`, while row 3 is `6 X + 2 X²`. -/
theorem a395454Row_ne_unshifted_formula :
    a395454Row 3 ≠
      (C (3 : ℤ) - C 2 * X + C (3 : ℤ) * X - C 2) * a395454Row 2 +
        (X - X ^ 2) * derivative (a395454Row 2) +
        X * C (2 * (3 : ℤ) - 4) * a395454Row 1 := by
  intro h
  rw [a395454Row_three, a395454Row_two, a395454Row_one] at h
  have hs : (C (3 : ℤ) - C 2 * X + C (3 : ℤ) * X - C 2) * (2 * X) +
      (X - X ^ 2) * derivative (2 * X : ℤ[X]) + X * C (2 * (3 : ℤ) - 4) * 0 =
      4 * X := by
    simp
    ring
  rw [hs] at h
  have hc := congrArg (fun p : ℤ[X] => p.coeff 2) h
  norm_num [coeff_X] at hc

/-- A395452 begins with row polynomial `2 X`. -/
theorem a395452Row_one : a395452Row 1 = 2 * X := by
  norm_num [a395452Row, rowPolynomial, triangle, Finset.sum_range_succ, eulerianNumber]

/-- The A395452 row-2 coefficients are `[0, 2, 4]`. -/
theorem a395452Row_two : a395452Row 2 = 2 * X + 4 * X ^ 2 := by
  norm_num [a395452Row, rowPolynomial, triangle, Finset.sum_range_succ, eulerianNumber]

end RealRooted.SecondOrderEulerian

