module

public import RealRooted.Hypergeometric.Hypergeometric3F2Recurrence
import RealRooted.Hypergeometric.ThreeFTwoBoundary
import RealRooted.Basic.AffineInterlacing
import RealRooted.Interlacing.ReversalCommonFactor
import RealRooted.Linear
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Real-rootedness from the double-step hypergeometric recurrence

Theorem 1 of the unpublished short proof of A087727 applies throughout
`1 ≤ a ≤ b ≤ a + 1`, including both endpoints. We identify every solution
of its differential recurrence with a scaled terminating `₃F₂` and obtain
exact degree, simple negative roots and coprime consecutive interlacing.
The referee's strict disjunction is automatic: its two gaps sum to `1/2`.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.Hypergeometric

/-- The recurrence and its two seeds uniquely identify every row. -/
theorem eq_doublePochhammer_of_recurrence {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b)
    {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hone : P 1 = 1 + C ((a + b) * (a + b + 1) / (a * b)) * X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      doublePochhammerStep a b n (P (n + 1)) (P n)) (n : ℕ) :
    P n = doublePochhammer a b n := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simpa only [doublePochhammer_zero] using hzero
  | one => simpa only [doublePochhammer_one] using hone
  | more n ih ih' =>
    apply mul_left_cancel₀ (C_ne_zero.mpr (doublePochhammerD_pos ha₀ hb₀ n).ne')
    rw [hrec, ih, ih', doublePochhammer_recurrence ha hb]

/-- Every double-step Pochhammer row has exact degree equal to its index. -/
theorem natDegree_doublePochhammer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (doublePochhammer a b n).natDegree = n := by
  rw [doublePochhammer_eq_threeFTwo ha hb, natDegree_comp,
    natDegree_C_mul_X (-4) (by norm_num), mul_one]
  exact natDegree_threeFTwo ha hb (by positivity) (by positivity) n

/-- Every real zero of a double-step Pochhammer row is strictly negative. -/
theorem isRoot_doublePochhammer_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) {x : ℝ} (hx : (doublePochhammer a b n).IsRoot x) : x < 0 := by
  rw [doublePochhammer_eq_threeFTwo ha hb, IsRoot.def, eval_comp] at hx
  have hp := isRoot_threeFTwo_pos ha hb (by positivity : 0 < (a + b) / 2)
    (by positivity : 0 < (a + b + 1) / 2) n (x := -4 * x) (by simpa using hx)
  linarith

/-- On the full closed parameter strip the rows strictly interlace, in the
sense of interlacing and coprimality, and both rows have simple roots. -/
theorem doublePochhammer_interlaces_and_isCoprime {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) (n : ℕ) :
    Interlaces (doublePochhammer a b n) (doublePochhammer a b (n + 1)) ∧
      IsCoprime (doublePochhammer a b n) (doublePochhammer a b (n + 1)) ∧
      HasSimpleRoots (doublePochhammer a b n) ∧
      HasSimpleRoots (doublePochhammer a b (n + 1)) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have h := threeFTwo_interlaces_and_isCoprime_of_weak ha₀ hb₀
    (by positivity : 0 < (a + b) / 2) (by positivity : 0 < (a + b + 1) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by rcases lt_or_eq_of_le hab with hlt | heq
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)) n
  have hi := (interlaces_comp_neg_X h.1).comp_C_mul_X (by norm_num : (0 : ℝ) < 4)
  have heq (j : ℕ) :
      ((threeFTwo a b ((a + b) / 2) ((a + b + 1) / 2) j).comp (-X)).comp
          (C 4 * X) = doublePochhammer a b j := by
    rw [doublePochhammer_eq_threeFTwo ha₀ hb₀, comp_assoc]
    congr 1
    simp
  rw [heq, heq] at hi
  have hc : IsCoprime (doublePochhammer a b n) (doublePochhammer a b (n + 1)) := by
    rw [doublePochhammer_eq_threeFTwo ha₀ hb₀, doublePochhammer_eq_threeFTwo ha₀ hb₀]
    exact h.2.1.map (eval₂RingHom C (C (-4) * X))
  exact ⟨hi, hc, hi.toStrictInterl.hasSimpleRoots_of_isCoprime hc⟩

/-- Theorem 1: every solution of the stated recurrence has exactly `n` simple
negative zeros and coprime, interlacing consecutive rows. -/
theorem roots_of_doublePochhammer_recurrence {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1)
    (hone : P 1 = 1 + C ((a + b) * (a + b + 1) / (a * b)) * X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      doublePochhammerStep a b n (P (n + 1)) (P n)) (n : ℕ) :
    (P n).natDegree = n ∧ (P n).roots.card = n ∧ HasSimpleRoots (P n) ∧
      (∀ x ∈ (P n).roots, x < 0) ∧ Interlaces (P n) (P (n + 1)) ∧
      IsCoprime (P n) (P (n + 1)) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have heq := eq_doublePochhammer_of_recurrence ha hab hzero hone hrec
  rw [heq n, heq (n + 1)]
  have h := doublePochhammer_interlaces_and_isCoprime ha hab hba n
  have hd := natDegree_doublePochhammer ha₀ hb₀ n
  exact ⟨hd, h.1.2.1.2.natDegree_eq_card_roots ▸ hd, h.2.2.1,
    fun x hx => isRoot_doublePochhammer_neg ha₀ hb₀ n (isRoot_of_mem_roots hx), h.1, h.2.1⟩

/-- Splitting endpoint for a family specified only by its native recurrence and seeds. -/
theorem splits_of_doublePochhammer_recurrence {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1)
    (hone : P 1 = 1 + C ((a + b) * (a + b + 1) / (a * b)) * X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      doublePochhammerStep a b n (P (n + 1)) (P n)) (n : ℕ) : (P n).Splits := by
  exact (roots_of_doublePochhammer_recurrence ha hab hba hzero hone hrec n).2.2.2.2.1.2.1.2

end RealRooted.Hypergeometric
