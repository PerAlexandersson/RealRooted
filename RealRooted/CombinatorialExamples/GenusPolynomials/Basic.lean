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

/-- Positive leading coefficients and exact degrees propagate together because
all three recurrence multipliers have positive leading coefficients. -/
theorem recurrence_pos_natDegree {F : ℕ → ℝ[X]} {e : ℕ}
    (hrec : ∀ n, F (n + 3) = (1 + 144 * X) * F (n + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * F (n + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * F n)
    (hbase : ∀ n < 3, HasPosLeadingCoeff (F n) ∧ (F n).natDegree = (3 * n + e) / 2)
    (n : ℕ) : HasPosLeadingCoeff (F n) ∧ (F n).natDegree = (3 * n + e) / 2 := by
  have hA : (1 + 144 * X : ℝ[X]).natDegree = 1 := by compute_degree!
  have hB : (54 * X * (2 - 29 * X + 306 * X ^ 2) : ℝ[X]).natDegree = 3 := by
    compute_degree!
  have hC : (5832 * X ^ 3 * (11 * X - 1) : ℝ[X]).natDegree = 4 := by
    compute_degree!
  have hAp : HasPosLeadingCoeff (1 + 144 * X : ℝ[X]) := by
    change 0 < (1 + 144 * X : ℝ[X]).coeff _
    rw [hA]
    norm_num [coeff_one]
  have hBp : HasPosLeadingCoeff (54 * X * (2 - 29 * X + 306 * X ^ 2) : ℝ[X]) := by
    change 0 < (54 * X * (2 - 29 * X + 306 * X ^ 2) : ℝ[X]).coeff _
    rw [hB]
    rw [show (54 * X * (2 - 29 * X + 306 * X ^ 2) : ℝ[X]) =
      108 * X - 1566 * X ^ 2 + 16524 * X ^ 3 by ring]
    norm_num [coeff_X]
  have hCp : HasPosLeadingCoeff (5832 * X ^ 3 * (11 * X - 1) : ℝ[X]) := by
    change 0 < (5832 * X ^ 3 * (11 * X - 1) : ℝ[X]).coeff _
    rw [hC]
    rw [show (5832 * X ^ 3 * (11 * X - 1) : ℝ[X]) =
      64152 * X ^ 4 - 5832 * X ^ 3 by ring]
    norm_num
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
  · have hd : (wheel 1).natDegree = 1 := by unfold wheel recurrence; compute_degree!
    refine ⟨?_, hd⟩
    change 0 < (wheel 1).coeff _
    rw [hd]
    norm_num [wheel, recurrence, coeff_one, coeff_X]
  · have hd : (wheel 2).natDegree = 3 := by unfold wheel recurrence; compute_degree!
    refine ⟨?_, hd⟩
    change 0 < (wheel 2).coeff _
    rw [hd]
    norm_num [wheel, recurrence, coeff_one, coeff_X]

/-- The prism degree is `⌊(3n+1)/2⌋`, and its leading coefficient is positive. -/
theorem prism_pos_natDegree (n : ℕ) :
    HasPosLeadingCoeff (prism n) ∧ (prism n).natDegree = (3 * n + 1) / 2 := by
  apply recurrence_pos_natDegree (e := 1) prism_add_three
  intro k hk
  interval_cases k
  · norm_num [prism, recurrence, HasPosLeadingCoeff]
  · have hd : (prism 1).natDegree = 2 := by unfold prism recurrence; compute_degree!
    refine ⟨?_, hd⟩
    change 0 < (prism 1).coeff _
    rw [hd]
    norm_num [prism, recurrence, coeff_one, coeff_X]
  · have hd : (prism 2).natDegree = 3 := by unfold prism recurrence; compute_degree!
    refine ⟨?_, hd⟩
    change 0 < (prism 2).coeff _
    rw [hd]
    norm_num [prism, recurrence, coeff_one, coeff_X]

/-- Every positive-index wheel polynomial has constant term one. -/
theorem wheel_eval_zero (n : ℕ) : (wheel (n + 1)).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · norm_num [wheel, recurrence, coeff_one, coeff_X]
    · norm_num [wheel, recurrence, coeff_one, coeff_X]
    · rw [wheel_add_three]
      simpa using ih (n + 1) (by lia)

/-- Every positive-index prism polynomial has constant term one. -/
theorem prism_eval_zero (n : ℕ) : (prism (n + 1)).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · norm_num [prism, recurrence, coeff_one, coeff_X]
    · norm_num [prism, recurrence, coeff_one, coeff_X]
    · rw [prism_add_three]
      simpa using ih (n + 1) (by lia)

end RealRooted.GenusPolynomials
