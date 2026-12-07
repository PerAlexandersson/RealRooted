module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
import RealRooted.CombinatorialExamples.GenusPolynomials.InitialSigns
import RealRooted.CombinatorialExamples.GenusPolynomials.ScalarSign
import Mathlib.Tactic

/-!
# Wheel signs at zeros and at the insertion point

We formalize the sign estimates in Shi-Mei Ma, *Interlacing of genus polynomials
for iterated 3-wheels and 3-prisms*, arXiv:2612.06072, Section 2.
The polynomials are defined by recurrence; their identification with embedding
counts is in the paper and is not formalized. These estimates prove the GMTW
conjecture and support the prism case of Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- The two neighboring wheels have opposite signs at a negative wheel zero. -/
theorem wheel_neighbor_sign {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s < 0)
    (hr : (wheel n).IsRoot s) : (wheel (n - 1)).eval s * (wheel (n + 1)).eval s < 0 := by
  apply eval_mul_eval_neg_of_recurrence wheel_add_three hs
    (by norm_num [wheel, recurrence]) (wheel_initial_size hs) hn hr

/-- The two neighboring prisms have opposite signs at a negative prism zero. -/
theorem prism_neighbor_sign {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s < 0)
    (hr : (prism n).IsRoot s) : (prism (n - 1)).eval s * (prism (n + 1)).eval s < 0 := by
  by_cases hn1 : n = 1
  · subst n
    exact prism_initial_root_sign hs hr
  · exact eval_mul_eval_neg_of_recurrence prism_add_three hs
      (by norm_num [prism, recurrence]) (prism_initial_size hs) (by lia) hr

/-- The ratio bound in the paper can be expressed without division as
strict growth of the signed evaluation sequence. -/
private theorem signed_growth {v : ℕ → ℝ}
    (hrec : ∀ n, v (n + 3) = (67 / 5) * v (n + 2) -
      (5373 / 125) * v (n + 1) - (15309 / 1250) * v n)
    (h0 : 0 < v 0) (h1 : 7 * v 0 < v 1) (h2 : 7 * v 1 < v 2) (n : ℕ) :
    0 < v n ∧ 7 * v n < v (n + 1) ∧ 7 * v (n + 1) < v (n + 2) := by
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ n ih =>
    have hp : 0 < v (n + 1) := by linarith [ih.1, ih.2.1]
    refine ⟨hp, ih.2.2, ?_⟩
    rw [hrec]
    nlinarith only [ih.1, ih.2.1, ih.2.2]

/-- The wheel values alternate strictly at `-1/10`, at every positive index. -/
theorem wheel_eval_mul_eval_neg (n : ℕ) :
    (wheel (n + 1)).eval (-1 / 10) * (wheel (n + 2)).eval (-1 / 10) < 0 := by
  let v : ℕ → ℝ := fun k => (-1) ^ k * (wheel (k + 1)).eval (-1 / 10)
  have hrec : ∀ k, v (k + 3) = (67 / 5) * v (k + 2) -
      (5373 / 125) * v (k + 1) - (15309 / 1250) * v k := by
    intro k
    have hr := congrArg (Polynomial.eval (-1 / 10 : ℝ)) (wheel_add_three (k + 1))
    norm_num only [eval_sub, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
      eval_X] at hr
    dsimp [v]
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_add, pow_one, neg_div] at hr ⊢
    linear_combination -(-1 : ℝ) ^ k * hr
  have h0 : 0 < v 0 := by norm_num [v, wheel, recurrence]
  have h1 : 7 * v 0 < v 1 := by norm_num [v, wheel, recurrence]
  have h2 : 7 * v 1 < v 2 := by norm_num [v, wheel, recurrence]
  have hn := (signed_growth hrec h0 h1 h2 n).1
  have hn1 := (signed_growth hrec h0 h1 h2 (n + 1)).1
  have hm := mul_pos hn hn1
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨n, by lia⟩
  dsimp [v] at hm
  have he : ((-1 : ℝ) ^ n * (wheel (n + 1)).eval (-1 / 10)) *
      ((-1 : ℝ) ^ (n + 1) * (wheel (n + 1 + 1)).eval (-1 / 10)) =
      -((wheel (n + 1)).eval (-1 / 10) * (wheel (n + 2)).eval (-1 / 10)) := by
    rw [show n + 1 + 1 = n + 2 by lia]
    calc
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)) *
          ((wheel (n + 1)).eval (-1 / 10) * (wheel (n + 2)).eval (-1 / 10)) := by ring
      _ = _ := by rw [hsign]; ring
  rw [he] at hm
  linarith

end RealRooted.GenusPolynomials
