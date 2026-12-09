module

public import RealRooted.Basic.Coefficients
import RealRooted.Linear
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Recurrence-defined wheel and prism polynomials

We define the polynomials by the third-order recurrence in Shi-Mei Ma,
*Interlacing of genus polynomials for iterated 3-wheels and 3-prisms*,
arXiv:2612.06072. Their identification with embedding counts is in the paper
and is not formalized. The wheel result settles the GMTW conjecture;
the prism result settles the corresponding case of Stahl's Conjecture 6.9.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.GenusPolynomials

/-- The common third-order recurrence, with arbitrary initial polynomials. -/
def recurrence (f₀ f₁ f₂ : ℝ[X]) : ℕ → ℝ[X]
  | 0 => f₀
  | 1 => f₁
  | 2 => f₂
  | n + 3 => (1 + 144 * X) * recurrence f₀ f₁ f₂ (n + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * recurrence f₀ f₁ f₂ (n + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * recurrence f₀ f₁ f₂ n

/-- The normalized polynomials of iterated 3-wheels, defined by recurrence. -/
def wheel : ℕ → ℝ[X] := recurrence (C (1 / 27)) (1 + 7 * X)
  (1 + 139 * X + 1120 * X ^ 2 + 468 * X ^ 3)

/-- The normalized polynomials of iterated 3-prisms, defined by recurrence. -/
def prism : ℕ → ℝ[X] := recurrence (C (4 / 27)) (1 + 19 * X + 12 * X ^ 2)
  (1 + 175 * X + 2560 * X ^ 2 + 4176 * X ^ 3)

/-- The wheel recurrence in the original normalization. -/
theorem wheel_add_three (n : ℕ) :
    wheel (n + 3) = (1 + 144 * X) * wheel (n + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * wheel (n + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * wheel n := rfl

/-- The prism recurrence, Lemma 3.2 of the paper. -/
theorem prism_add_three (n : ℕ) :
    prism (n + 3) = (1 + 144 * X) * prism (n + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * prism (n + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * prism n := rfl

/-- A positive top coefficient supplies the exact degree and its leading sign together. -/
private theorem pos_natDegree_of_coeff_pos (p : ℝ[X]) (d : ℕ)
    (hd : p.natDegree ≤ d) (hc : 0 < p.coeff d) :
    HasPosLeadingCoeff p ∧ p.natDegree = d := by
  have he := natDegree_eq_of_le_of_coeff_ne_zero hd hc.ne'
  exact ⟨by simpa only [HasPosLeadingCoeff, leadingCoeff, he] using hc, he⟩

/-- Positive leading coefficients and exact degrees propagate together because
all three recurrence multipliers have positive leading coefficients. -/
theorem recurrence_pos_natDegree {F : ℕ → ℝ[X]} {e : ℕ}
    (hrec : ∀ n, F (n + 3) = (1 + 144 * X) * F (n + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * F (n + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * F n)
    (hbase : ∀ n < 3, HasPosLeadingCoeff (F n) ∧ (F n).natDegree = (3 * n + e) / 2)
    (n : ℕ) : HasPosLeadingCoeff (F n) ∧ (F n).natDegree = (3 * n + e) / 2 := by
  obtain ⟨hAp, hA⟩ := pos_natDegree_of_coeff_pos (1 + 144 * X) 1
    (by compute_degree!) (by norm_num [coeff_one])
  obtain ⟨hBp, hB⟩ := pos_natDegree_of_coeff_pos
    (54 * X * (2 - 29 * X + 306 * X ^ 2)) 3 (by compute_degree!)
    (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 16524) (by symm; compute_degree!))
  obtain ⟨hCp, hC⟩ := pos_natDegree_of_coeff_pos
    (5832 * X ^ 3 * (11 * X - 1)) 4 (by compute_degree!)
    (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 64152) (by symm; compute_degree!))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 3
    · exact hbase n hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by lia⟩
      obtain ⟨hp0, hd0⟩ := ih k (by lia)
      obtain ⟨hp1, hd1⟩ := ih (k + 1) (by lia)
      obtain ⟨hp2, hd2⟩ := ih (k + 2) (by lia)
      have hr : F (k + 3) = ((1 + 144 * X) * F (k + 2) +
          54 * X * (2 - 29 * X + 306 * X ^ 2) * F (k + 1)) +
          (5832 * X ^ 3 * (11 * X - 1)) * F k := by
        rw [hrec]
        ring
      have hs := (hAp.mul hp2).add_and_natDegree (hBp.mul hp1)
      have ht := hs.1.add_and_natDegree (hCp.mul hp0)
      rw [hr]
      refine ⟨ht.1, ?_⟩
      rw [ht.2, hs.2, natDegree_mul hAp.ne_zero hp2.ne_zero,
        natDegree_mul hBp.ne_zero hp1.ne_zero, natDegree_mul hCp.ne_zero hp0.ne_zero,
        hA, hB, hC, hd0, hd1, hd2]
      lia

/-- The wheel degree is `⌊3n/2⌋`, and its leading coefficient is positive. -/
theorem wheel_pos_natDegree (n : ℕ) :
    HasPosLeadingCoeff (wheel n) ∧ (wheel n).natDegree = 3 * n / 2 := by
  apply recurrence_pos_natDegree (e := 0) wheel_add_three
  intro k hk
  interval_cases k
  · norm_num [wheel, recurrence, HasPosLeadingCoeff]
  · exact pos_natDegree_of_coeff_pos (wheel 1) 1
      (by unfold wheel recurrence; compute_degree!)
      (by norm_num [wheel, recurrence, coeff_one, coeff_X])
  · exact pos_natDegree_of_coeff_pos (wheel 2) 3
      (by unfold wheel recurrence; compute_degree!)
      (by norm_num [wheel, recurrence, coeff_one, coeff_X])

/-- The prism degree is `⌊(3n+1)/2⌋`, and its leading coefficient is positive. -/
theorem prism_pos_natDegree (n : ℕ) :
    HasPosLeadingCoeff (prism n) ∧ (prism n).natDegree = (3 * n + 1) / 2 := by
  apply recurrence_pos_natDegree (e := 1) prism_add_three
  intro k hk
  interval_cases k
  · norm_num [prism, recurrence, HasPosLeadingCoeff]
  · exact pos_natDegree_of_coeff_pos (prism 1) 2
      (by unfold prism recurrence; compute_degree!)
      (by norm_num [prism, recurrence, coeff_one, coeff_X])
  · exact pos_natDegree_of_coeff_pos (prism 2) 3
      (by unfold prism recurrence; compute_degree!)
      (by norm_num [prism, recurrence, coeff_one, coeff_X])

/-- Every positive-index wheel polynomial has constant term one. -/
theorem wheel_eval_zero (n : ℕ) : (wheel (n + 1)).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [wheel, recurrence, coeff_one, coeff_X]
  | one => norm_num [wheel, recurrence, coeff_one, coeff_X]
  | more n _ ih =>
      rw [wheel_add_three]
      simpa using ih

/-- Every positive-index prism polynomial has constant term one. -/
theorem prism_eval_zero (n : ℕ) : (prism (n + 1)).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [prism, recurrence, coeff_one, coeff_X]
  | one => norm_num [prism, recurrence, coeff_one, coeff_X]
  | more n _ ih =>
      rw [prism_add_three]
      simpa using ih

end RealRooted.GenusPolynomials
