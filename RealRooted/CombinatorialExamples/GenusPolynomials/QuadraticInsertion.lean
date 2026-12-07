module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
public import RealRooted.SimpleRoots
import RealRooted.Interlacing.InsertedRoot
import RealRooted.CombinatorialExamples.GenusPolynomials.CoupledRecurrences
import RealRooted.CombinatorialExamples.GenusPolynomials.InitialInterlacing
import RealRooted.CombinatorialExamples.GenusPolynomials.WheelSigns
import RealRooted.Wronskian.Successor.Signs
import Mathlib.Tactic

/-!
# The two quadratic insertion points

We formalize the insertion arguments of Shi-Mei Ma, *Interlacing of genus
polynomials for iterated 3-wheels and 3-prisms*, arXiv:2612.06072, Section 3.
The polynomials are defined by recurrence; their identification with embedding
counts is in the paper and is not formalized. The applications concern the
GMTW conjecture and the prism case of Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- The negative root of the prism elimination quadratic lies in the stated interval. -/
theorem exists_prism_insertion : ∃ c : ℝ, -11 / 100 < c ∧ c < -1 / 10 ∧
    324 * c ^ 2 - 3 * c - 4 = 0 := by
  obtain ⟨c, hl, hu, hc⟩ := exists_root_between_of_eval_pos_neg
    (g := (324 * X ^ 2 - 3 * X - 4 : ℝ[X])) (-11 / 100) (-1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨c, hl, hu, by simpa [Polynomial.IsRoot.def] using hc⟩

/-- The negative root of the wheel elimination quadratic lies in the same interval. -/
theorem exists_wheel_insertion : ∃ d : ℝ, -11 / 100 < d ∧ d < -1 / 10 ∧
    2028 * d ^ 2 - 173 * d - 40 = 0 := by
  obtain ⟨d, hl, hu, hd⟩ := exists_root_between_of_eval_pos_neg
    (g := (2028 * X ^ 2 - 173 * X - 40 : ℝ[X])) (-11 / 100) (-1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨d, hl, hu, by simpa [Polynomial.IsRoot.def] using hd⟩

/-- A second-order identity with these coefficient signs propagates strict
alternation without any division by sequence values. -/
private theorem alternating_of_second_order {f : ℕ → ℝ} {a b c : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hrec : ∀ n, a * f (n + 2) = b * f (n + 1) + c * f n)
    (hbase : f 0 * f 1 < 0) (n : ℕ) : f n * f (n + 1) < 0 := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    have hne : f (n + 1) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ih
      exact (lt_irrefl 0) ih
    have hs := mul_pos hb (sq_pos_of_ne_zero hne)
    have ht := mul_pos_of_neg_of_neg hc ih
    have he := congrArg (fun x => x * f (n + 1)) (hrec n)
    have hp : 0 < a * (f (n + 1) * f (n + 2)) := by
      nlinarith only [hs, ht, he]
    rcases mul_pos_iff.mp hp with h | h
    · linarith [h.1]
    · exact h.2

/-- Prism evaluations alternate strictly at the negative quadratic root. -/
theorem prism_eval_mul_eval_neg {c : ℝ} (hl : -11 / 100 < c) (hu : c < -1 / 10)
    (hc : 324 * c ^ 2 - 3 * c - 4 = 0) (n : ℕ) :
    (prism n).eval c * (prism (n + 1)).eval c < 0 := by
  have hneg : c < 0 := by linarith
  have ha : 111 * c + 5 < 0 := by linarith
  have hb : 0 < 54 * c ^ 2 * (72 * c + 11) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_neg hneg)) (by linarith)
  apply alternating_of_second_order (f := fun k => (prism k).eval c)
    (a := -1) (b := -(111 * c + 5))
    (c := -(54 * c ^ 2 * (72 * c + 11))) (by norm_num) (by linarith) (by linarith)
  · intro k
    have hr := congrArg (Polynomial.eval c) (prism_coupled k)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X] at hr
    rw [hc, zero_mul, zero_add] at hr
    linarith
  · have h0 : 0 < (prism 0).eval c := by norm_num [prism, recurrence]
    exact mul_neg_of_pos_of_neg h0 (prism_one_eval_neg hl hu)

/-- Wheel evaluations alternate strictly at the negative quadratic root. -/
theorem wheel_quadratic_eval_mul_eval_neg {d : ℝ}
    (hl : -11 / 100 < d) (hu : d < -1 / 10)
    (hd : 2028 * d ^ 2 - 173 * d - 40 = 0) (n : ℕ) :
    (wheel (n + 1)).eval d * (wheel (n + 2)).eval d < 0 := by
  have hneg : d < 0 := by linarith
  have ha : 4 * (13 * d - 2) < 0 := by linarith
  have hb : 0 < 2508 * d ^ 2 - 351 * d + 32 := by nlinarith [sq_nonneg d]
  have hc : 1188 * d ^ 2 * (11 * d - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_neg hneg)) (by linarith)
  apply alternating_of_second_order (f := fun k => (wheel (k + 1)).eval d) ha hb hc
  · intro k
    have hr := congrArg (Polynomial.eval d) (wheel_elimination k)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] at hr
    rw [hd, zero_mul] at hr
    simp only [Nat.add_assoc, Nat.reduceAdd] at hr ⊢
    linarith
  · have h0 : 0 < (wheel 1).eval d := by
      norm_num [wheel, recurrence]
      linarith
    exact mul_neg_of_pos_of_neg h0 (wheel_two_eval_neg hl hu.le)

/-- Inserting the prism quadratic root gives strict interlacing and negative
simple roots at every index, including the constant initial row. -/
theorem prism_inserted_root {c : ℝ} (hl : -11 / 100 < c) (hu : c < -1 / 10)
    (hc : 324 * c ^ 2 - 3 * c - 4 = 0) (n : ℕ) :
    (StrictInterl ((X - C c) * prism n) (prism (n + 1)) ∧
      ∀ r, ((X - C c) * prism n).IsRoot r → ¬(prism (n + 1)).IsRoot r) ∧
      HasSimpleRoots (prism (n + 1)) ∧ ∀ r, (prism (n + 1)).IsRoot r → r < 0 := by
  have hb := prism_inserted_initial hl hu
  apply strictInterl_insertedRoot_sequence (F := prism) (by linarith)
    (fun k => (prism_pos_natDegree k).1)
    (fun k => by
      cases k with
      | zero => norm_num [prism, recurrence]
      | succ k => rw [prism_eval_zero]; norm_num)
    (fun k => by rw [(prism_pos_natDegree _).2, (prism_pos_natDegree _).2]; lia)
    (fun k => by rw [(prism_pos_natDegree _).2, (prism_pos_natDegree _).2]; lia)
    hb.1.1 hb.1.2 hb.2
  · intro k r hr hroot
    have h := prism_neighbor_sign (n := k + 1) (by lia) hr hroot
    simpa only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd] using h
  · exact prism_eval_mul_eval_neg hl hu hc

/-- The second quadratic root can replace `-1/10` in the wheel induction. -/
theorem wheel_quadratic_inserted_root {d : ℝ}
    (hl : -11 / 100 < d) (hu : d < -1 / 10)
    (hd : 2028 * d ^ 2 - 173 * d - 40 = 0) (n : ℕ) :
    (StrictInterl ((X - C d) * wheel (n + 1)) (wheel (n + 2)) ∧
      ∀ r, ((X - C d) * wheel (n + 1)).IsRoot r → ¬(wheel (n + 2)).IsRoot r) ∧
      HasSimpleRoots (wheel (n + 2)) ∧ ∀ r, (wheel (n + 2)).IsRoot r → r < 0 := by
  have hb := wheel_inserted_initial hl hu.le
  apply strictInterl_insertedRoot_sequence (F := fun k => wheel (k + 1))
    (by linarith) (fun k => (wheel_pos_natDegree (k + 1)).1)
    (fun k => by rw [wheel_eval_zero]; norm_num)
    (fun k => by rw [(wheel_pos_natDegree _).2, (wheel_pos_natDegree _).2]; lia)
    (fun k => by rw [(wheel_pos_natDegree _).2, (wheel_pos_natDegree _).2]; lia)
    hb.1.1 hb.1.2 hb.2
  · intro k r hr hroot
    have h := wheel_neighbor_sign (n := k + 2) (by lia) hr hroot
    simpa only [show k + 2 - 1 = k + 1 by lia, Nat.add_assoc, Nat.reduceAdd] using h
  · exact wheel_quadratic_eval_mul_eval_neg hl hu hd

end RealRooted.GenusPolynomials
