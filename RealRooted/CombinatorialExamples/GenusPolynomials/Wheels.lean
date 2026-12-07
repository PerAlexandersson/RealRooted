module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
public import RealRooted.SimpleRoots
import RealRooted.Interlacing.InsertedRoot
import RealRooted.CombinatorialExamples.GenusPolynomials.InitialInterlacing
import RealRooted.CombinatorialExamples.GenusPolynomials.WheelSigns
import Mathlib.Tactic

/-!
# Simple negative roots of all iterated 3-wheel polynomials

We prove Theorem 1.2 and Lemma 2.3 of Shi-Mei Ma, *Interlacing of genus
polynomials for iterated 3-wheels and 3-prisms*, arXiv:2612.06072, settling
the GMTW conjecture. The polynomials are defined by recurrence; their identification
with embedding counts is in the paper and is not formalized.
The companion prism result concerns Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- The all-index inserted-root induction, including strictness and root location. -/
theorem wheel_inserted_root (n : ℕ) :
    (StrictInterl ((X - C (-1 / 10)) * wheel (n + 1)) (wheel (n + 2)) ∧
      ∀ r, ((X - C (-1 / 10)) * wheel (n + 1)).IsRoot r →
        ¬(wheel (n + 2)).IsRoot r) ∧
      HasSimpleRoots (wheel (n + 2)) ∧ ∀ r, (wheel (n + 2)).IsRoot r → r < 0 := by
  have hb := wheel_inserted_initial (a := -1 / 10) (by norm_num) (by norm_num)
  apply strictInterl_insertedRoot_sequence (F := fun k => wheel (k + 1))
    (by norm_num) (fun k => (wheel_pos_natDegree (k + 1)).1)
    (fun k => by rw [wheel_eval_zero]; norm_num)
    (fun k => by rw [(wheel_pos_natDegree _).2, (wheel_pos_natDegree _).2]; lia)
    (fun k => by rw [(wheel_pos_natDegree _).2, (wheel_pos_natDegree _).2]; lia)
    hb.1.1 hb.1.2 hb.2
  · intro k r hr hroot
    have h := wheel_neighbor_sign (n := k + 2) (by lia) hr hroot
    simpa only [show k + 2 - 1 = k + 1 by lia, Nat.add_assoc, Nat.reduceAdd] using h
  · exact wheel_eval_mul_eval_neg

/-- The paper's induction statement: `(1+10X)W_n` strictly precedes `W_(n+1)`.
The second conjunct excludes shared roots, as required by the paper's `≺`. -/
theorem wheel_factor_strictInterl {n : ℕ} (hn : 1 ≤ n) :
    StrictInterl ((1 + 10 * X) * wheel n) (wheel (n + 1)) ∧
      ∀ r, ((1 + 10 * X) * wheel n).IsRoot r → ¬(wheel (n + 1)).IsRoot r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have h := (wheel_inserted_root k).1
  have he : (1 + 10 * X) * wheel (k + 1) =
      C 10 * ((X - C (-1 / 10)) * wheel (k + 1)) := by
    apply Polynomial.funext
    intro x
    norm_num
    ring
  refine ⟨?_, ?_⟩
  · rw [he]
    exact h.1.C_mul_left (by norm_num)
  · intro r hr
    apply h.2 r
    rw [he] at hr
    have : (10 : ℝ) * (((X - C (-1 / 10)) * wheel (k + 1)).eval r) = 0 := by
      simpa [Polynomial.IsRoot.def] using hr
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

/-- Theorem 1.2 (the GMTW conjecture): every positive-index wheel has only
simple negative real roots. -/
theorem wheel_roots {n : ℕ} (hn : 1 ≤ n) :
    (wheel n).Splits ∧ HasSimpleRoots (wheel n) ∧ ∀ r ∈ (wheel n).roots, r < 0 := by
  by_cases hn1 : n = 1
  · subst n
    have hd : (wheel 1).natDegree ≤ 1 := by rw [(wheel_pos_natDegree 1).2]
    refine ⟨Splits.of_natDegree_le_one hd,
      hasSimpleRoots_of_natDegree_le_one (wheel_pos_natDegree 1).1.ne_zero hd, ?_⟩
    intro r hr
    have he := (mem_roots (wheel_pos_natDegree 1).1.ne_zero).mp hr
    have : 1 + 7 * r = 0 := by simpa [wheel, recurrence, Polynomial.IsRoot.def] using he
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
    have h := wheel_inserted_root k
    refine ⟨h.1.1.2.1.2, h.2.1, ?_⟩
    intro r hr
    exact h.2.2 r ((mem_roots (wheel_pos_natDegree _).1.ne_zero).mp hr)

end RealRooted.GenusPolynomials
