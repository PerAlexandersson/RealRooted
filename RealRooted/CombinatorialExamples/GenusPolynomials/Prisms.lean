module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
public import RealRooted.SimpleRoots
import RealRooted.CombinatorialExamples.GenusPolynomials.Wheels
import RealRooted.CombinatorialExamples.GenusPolynomials.QuadraticInsertion
import RealRooted.CombinatorialExamples.GenusPolynomials.CoupledRecurrences
import RealRooted.CombinatorialExamples.GenusPolynomials.WheelSigns
import RealRooted.Interlacing.InsertedRoot
import RealRooted.Interlacing.QuadraticElimination
import RealRooted.Linear
import Mathlib.Tactic

/-!
# The wheel--prism strict interlacing chain

We prove Theorem 1.3 of Shi-Mei Ma, *Interlacing of genus polynomials for
iterated 3-wheels and 3-prisms*, arXiv:2612.06072. The polynomials are defined
by recurrence; their identification with embedding counts is in the paper
and is not formalized. Together with the GMTW wheel theorem, this settles
the prism case of Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- Every positive-index prism has only simple negative real roots. -/
theorem prism_roots {n : ℕ} (hn : 1 ≤ n) :
    (prism n).Splits ∧ HasSimpleRoots (prism n) ∧ ∀ r ∈ (prism n).roots, r < 0 := by
  obtain ⟨c, hl, hu, hc⟩ := exists_prism_insertion
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have h := prism_inserted_root hl hu hc k
  refine ⟨h.1.1.2.1.2, h.2.1, ?_⟩
  intro r hr
  exact h.2.2 r ((mem_roots (prism_pos_natDegree _).1.ne_zero).mp hr)

/-- The right half of the chain: each prism strictly precedes the next wheel. -/
theorem prism_strictInterl_wheel {n : ℕ} (hn : 1 ≤ n) :
    StrictInterl (prism n) (wheel (n + 1)) ∧
      ∀ r, (prism n).IsRoot r → ¬(wheel (n + 1)).IsRoot r := by
  obtain ⟨c, hl, hu, hc⟩ := exists_prism_insertion
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have hi := (prism_inserted_root hl hu hc k).1
  have hneg : ∀ r, (prism (k + 1)).IsRoot r → r < 0 :=
    (prism_inserted_root hl hu hc k).2.2
  apply strictInterl_of_quadratic_elimination
    (p := prism k) (h := prism (k + 2))
    (U := 33 * X - 4) (V := 108 * X * (117 * X ^ 2 - 20 * X + 1))
    (T := 5832 * X ^ 3 * (11 * X - 1))
    (A := 324) (B := -3) (K := 4)
    (prism_pos_natDegree k).1 (prism_pos_natDegree (k + 1)).1
    (wheel_pos_natDegree (k + 2)).1 hi.1 hi.2
    (by rw [(prism_pos_natDegree _).2]; lia)
    (by rw [(prism_pos_natDegree _).2, (wheel_pos_natDegree _).2]; lia)
    (by rw [(wheel_pos_natDegree _).2, (prism_pos_natDegree _).2]; lia)
    hneg (by norm_num) (by norm_num) (by linarith) (by linarith)
  · have hq : (C (324 : ℝ) * X ^ 2 + C (-3) * X - C 4) =
        (324 * X ^ 2 - 3 * X - 4 : ℝ[X]) := by
      simp only [map_ofNat, map_neg]
      ring
    rw [hq]
    exact prism_elimination k
  · intro r hr
    have hs := prism_neighbor_sign (n := k + 1) (by lia) (hneg r hr) hr
    simpa only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd] using hs
  · intro r hr
    have hs := hneg r hr
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    linarith
  · intro r hr
    have hs := hneg r hr
    have hcube : r ^ 3 < 0 := by
      nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_neg hs) hs]
    simp only [eval_mul, eval_pow, eval_sub, eval_ofNat, eval_X, eval_one]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hcube) (by linarith)

/-- The first wheel strictly precedes the first prism. -/
private theorem wheel_one_strictInterl_prism_one :
    StrictInterl (wheel 1) (prism 1) ∧
      ∀ r, (wheel 1).IsRoot r → ¬(prism 1).IsRoot r := by
  apply strictInterl_and_no_common_of_eval_mul_derivative_neg
    (wheel_roots (by norm_num : 1 ≤ 1)).1
    (wheel_pos_natDegree 1).1 (prism_pos_natDegree 1).1
    (by rw [(wheel_pos_natDegree 1).2]; norm_num)
    (by rw [(wheel_pos_natDegree 1).2, (prism_pos_natDegree 1).2]; norm_num)
    (by rw [(prism_pos_natDegree 1).2, (wheel_pos_natDegree 1).2])
  intro r hr
  have he : 1 + 7 * r = 0 := by
    simpa [wheel, recurrence, Polynomial.IsRoot.def] using hr
  have hrval : r = -1 / 7 := by linarith
  subst r
  norm_num [prism, wheel, recurrence]

/-- The left half of the chain: each wheel strictly precedes the prism of the same index. -/
theorem wheel_strictInterl_prism {n : ℕ} (hn : 1 ≤ n) :
    StrictInterl (wheel n) (prism n) ∧
      ∀ r, (wheel n).IsRoot r → ¬(prism n).IsRoot r := by
  by_cases hn1 : n = 1
  · subst n
    exact wheel_one_strictInterl_prism_one
  · obtain ⟨d, hl, hu, hd⟩ := exists_wheel_insertion
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
    have hi := (wheel_quadratic_inserted_root hl hu hd k).1
    have hneg : ∀ r, (wheel (k + 2)).IsRoot r → r < 0 :=
      (wheel_quadratic_inserted_root hl hu hd k).2.2
    apply strictInterl_of_quadratic_elimination
      (p := wheel (k + 1)) (h := wheel (k + 3))
      (U := 4 * (13 * X - 2)) (V := -(2508 * X ^ 2 - 351 * X + 32))
      (T := -(1188 * X ^ 2 * (11 * X - 1)))
      (A := 2028) (B := -173) (K := 40)
      (wheel_pos_natDegree (k + 1)).1 (wheel_pos_natDegree (k + 2)).1
      (prism_pos_natDegree (k + 2)).1 hi.1 hi.2
      (by rw [(wheel_pos_natDegree _).2]; lia)
      (by rw [(wheel_pos_natDegree _).2, (prism_pos_natDegree _).2]; lia)
      (by rw [(prism_pos_natDegree _).2, (wheel_pos_natDegree _).2]; lia)
      hneg (by norm_num) (by norm_num) (by linarith) (by linarith)
    · have hq : (C (2028 : ℝ) * X ^ 2 + C (-173) * X - C 40) =
          (2028 * X ^ 2 - 173 * X - 40 : ℝ[X]) := by
        simp only [map_ofNat, map_neg]
        ring
      rw [hq]
      have he := wheel_elimination k
      linear_combination he
    · intro r hr
      have hs := wheel_neighbor_sign (n := k + 2) (by lia) (hneg r hr) hr
      simpa only [show k + 2 - 1 = k + 1 by lia, Nat.add_assoc, Nat.reduceAdd] using hs
    · intro r hr
      have hs := hneg r hr
      simp only [eval_mul, eval_sub, eval_ofNat, eval_X]
      linarith
    · intro r hr
      have hs := hneg r hr
      have hsq : 0 < 1188 * r ^ 2 := mul_pos (by norm_num) (sq_pos_of_neg hs)
      have hm := mul_neg_of_pos_of_neg hsq (show 11 * r - 1 < 0 by linarith)
      simpa only [eval_neg, eval_mul, eval_pow, eval_sub, eval_ofNat, eval_X, eval_one]
        using neg_pos.mpr hm

/-- Theorem 1.3: `W_n ≺ P_n ≺ W_(n+1)` for every positive index,
with strictness recorded by the absence of shared roots. -/
theorem wheel_prism_strictInterl {n : ℕ} (hn : 1 ≤ n) :
    (StrictInterl (wheel n) (prism n) ∧
      ∀ r, (wheel n).IsRoot r → ¬(prism n).IsRoot r) ∧
    (StrictInterl (prism n) (wheel (n + 1)) ∧
      ∀ r, (prism n).IsRoot r → ¬(wheel (n + 1)).IsRoot r) :=
  ⟨wheel_strictInterl_prism hn, prism_strictInterl_wheel hn⟩

end RealRooted.GenusPolynomials
