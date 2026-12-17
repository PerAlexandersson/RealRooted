/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.Interlacing.WeightedTriangle.Basic
public import RealRooted.SimpleRoots
import RealRooted.Interlacing.WeightedTriangle.RootSigns
import RealRooted.CombinatorialExamples.BigDescents132.RootProperties
import Mathlib.Tactic

/-!
# The weighted triangle in the positive box: ordered roots

Assume `a m, b m, u m, w m k > 0`, `c m ≥ 0`, `c m a m ≤ u m` and `b m ≤ u m`
(`WeightedTriangle.PositiveBox`, Regime I of Abdelli).  Then every entry of row `m ≥ 2` of
`weightedTriangle a b u c w` has degree `m - 1` and positive leading coefficient, and it has
`m - 1` simple real roots: column `0` has `m - 1` negative roots `r₀`, and column `j ≥ 1` has
`m - 2` negative roots `r_j` and the root `0`.  They satisfy the within-row chain
`r₀⁽ⁱ⁾ < r₁⁽ⁱ⁾ < ⋯ < r_{m-1}⁽ⁱ⁾ < r₀⁽ⁱ⁺¹⁾`, and the roots of column `0` of row `m + 1`
strictly interlace those of row `m` (`WeightedTriangle.PositiveBox.exists_level_succ`).

The proof is Abdelli's four-step induction: (1) the column-`0` recurrence fixes the sign of
`p (m+1) 0` at the roots of `p m 0`; (2) the first and third difference identities fix the signs
of `p (m+1) 1` and `p (m+1) m` at the new roots; (3) the recurrence for column `j` fixes the sign
of `p (m+1) j` at the negative roots of `p m j`; (4) the second difference identity and the
uniqueness of ordered roots give the new within-row chain.  The sign bookkeeping uses
`RealRooted.WeightedTriangle.zero_lt_neg_one_pow_mul_eval_of_ordered_roots`.

Port of Khaled Abdelli's formalization (MIT license), 1khvled/symcat-open-problems @ 4c14afa
(`TriangleParams`, `LevelInterlacing`, `level_step`).  Root witnesses are `ℕ`-indexed sequences
instead of `Fin`-tuples, and the single 600-line induction step is split into the four steps.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted.WeightedTriangle

variable {a b u c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

/-- Regime I of Abdelli's weighted triangle: positive parameters in the box
`c m a m ≤ u m`, `b m ≤ u m`. -/
structure PositiveBox (a b u c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  /-- The constant terms of column `0` are positive. -/
  a_pos : ∀ m, 0 < a m
  /-- The linear terms of column `0` are positive. -/
  b_pos : ∀ m, 0 < b m
  /-- The diagonal weights are positive. -/
  u_pos : ∀ m, 0 < u m
  /-- The scalings of the lower part are nonnegative. -/
  c_nonneg : ∀ m, 0 ≤ c m
  /-- The weights are positive. -/
  w_pos : ∀ m k, 0 < w m k
  /-- First box inequality. -/
  c_mul_a_le : ∀ m, c m * a m ≤ u m
  /-- Second box inequality. -/
  b_le : ∀ m, b m ≤ u m

namespace PositiveBox

/-- In the positive box every entry of row `m` has degree `m - 1`. -/
theorem natDegree_weightedTriangle (H : PositiveBox a b u c w) {m j : ℕ} (hjm : j < m) :
    (weightedTriangle a b u c w m j).natDegree = m - 1 :=
  le_antisymm (natDegree_weightedTriangle_le m j) (le_natDegree_of_ne_zero
    (coeff_weightedTriangle_pred_pos H.b_pos H.u_pos H.c_nonneg (fun m k => (H.w_pos m k).le)
      hjm).ne')

/-- In the positive box every entry of the triangle has positive leading coefficient. -/
theorem leadingCoeff_weightedTriangle_pos (H : PositiveBox a b u c w) {m j : ℕ} (hjm : j < m) :
    0 < (weightedTriangle a b u c w m j).leadingCoeff := by
  rw [leadingCoeff, H.natDegree_weightedTriangle hjm]
  exact coeff_weightedTriangle_pred_pos H.b_pos H.u_pos H.c_nonneg
    (fun m k => (H.w_pos m k).le) hjm

private theorem natDegree_succ (H : PositiveBox a b u c w) {m j : ℕ} (hjm : j ≤ m) :
    (weightedTriangle a b u c w (m + 1) j).natDegree = m := by
  simpa using H.natDegree_weightedTriangle (m := m + 1) (j := j) (by lia)

/-! ### The level invariant -/

/-- Ordered roots of row `n + 2`: `R k i` for columns `k ≤ n + 1` and indices `i ≤ n`, with
`R k n = 0` for `k ≥ 1`, and the within-row chain. -/
private structure Level (a b u c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) (R : ℕ → ℕ → ℝ) : Prop where
  /-- Each column lists its roots increasingly. -/
  mono : ∀ k ≤ n + 1, ∀ ⦃i j⦄, i < j → j < n + 1 → R k i < R k j
  /-- The listed numbers are roots. -/
  root : ∀ k ≤ n + 1, ∀ i < n + 1, (weightedTriangle a b u c w (n + 2) k).IsRoot (R k i)
  /-- Column `0` has negative roots. -/
  last_neg : R 0 n < 0
  /-- The other columns have the last root `0`. -/
  last_zero : ∀ k, k ≠ 0 → k ≤ n + 1 → R k n = 0
  /-- Chain, first link. -/
  chain_zero : ∀ i < n, R 0 i < R 1 i
  /-- Chain, middle links. -/
  chain_succ : ∀ k, k ≠ 0 → k ≤ n → ∀ i < n, R k i < R (k + 1) i
  /-- Chain, closing link. -/
  chain_last : ∀ i < n, R (n + 1) i < R 0 (i + 1)

namespace Level

variable {n : ℕ} {R : ℕ → ℕ → ℝ}

private theorem mono_le (L : Level a b u c w n R) {k i j : ℕ} (hk : k ≤ n + 1) (hij : i ≤ j)
    (hj : j ≤ n) : R k i ≤ R k j := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (L.mono k hk h (by lia)).le

private theorem zero_lt (L : Level a b u c w n R) {k : ℕ} (hk0 : k ≠ 0) (hk : k ≤ n + 1)
    {i : ℕ} (hi : i ≤ n) : R 0 i < R k i := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · induction k with
    | zero => exact absurd rfl hk0
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · exact L.chain_zero i hi
      · exact (ih hk'.ne' (by lia)).trans (L.chain_succ k hk'.ne' (by lia) i hi)
  · rw [L.last_zero k hk0 hk]
    exact L.last_neg

private theorem lt_of_lt (L : Level a b u c w n R) {k l : ℕ} (hk0 : k ≠ 0) (hkl : k < l)
    (hl : l ≤ n + 1) {i : ℕ} (hi : i < n) : R k i < R l i := by
  induction l with
  | zero => lia
  | succ l ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkl) with h | rfl
    · exact (ih h (by lia)).trans (L.chain_succ l (by lia) (by lia) i hi)
    · exact L.chain_succ k hk0 (by lia) i hi

private theorem le_of_le (L : Level a b u c w n R) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n + 1)
    {i : ℕ} (hi : i ≤ n) : R k i ≤ R l i := by
  rcases eq_or_lt_of_le hkl with rfl | hkl
  · exact le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (L.zero_lt (by lia) hl hi).le
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact (L.lt_of_lt hk.ne' hkl hl hi).le
  · rw [L.last_zero k hk.ne' (by lia), L.last_zero l (by lia) hl]

private theorem lt_succ (L : Level a b u c w n R) {k l : ℕ} (hk : k ≤ n + 1) (hl : l ≤ n + 1)
    {i : ℕ} (hi : i < n) : R k i < R l (i + 1) :=
  (L.le_of_le hk le_rfl hi.le).trans_lt
    ((L.chain_last i hi).trans_le (L.le_of_le (Nat.zero_le l) hl (by lia)))

/-- The sign of an entry of row `n + 2` at a point with exactly `κ` roots of it below. -/
private theorem sign (H : PositiveBox a b u c w) (L : Level a b u c w n R) {k κ : ℕ}
    (hk : k ≤ n + 1) (hκ : κ ≤ n + 1) {x : ℝ} (hbelow : ∀ i < κ, R k i < x)
    (habove : ∀ i, κ ≤ i → i ≤ n → x < R k i) :
    0 < (-1 : ℝ) ^ (n + 1 - κ) * (weightedTriangle a b u c w (n + 2) k).eval x :=
  zero_lt_neg_one_pow_mul_eval_of_ordered_roots (H.natDegree_succ (m := n + 1) hk)
    (H.leadingCoeff_weightedTriangle_pos (by lia)) (L.mono k hk) (L.root k hk) hκ hbelow
    fun i h1 h2 => habove i h1 (by lia)

end Level

/-- The base case: row `2` is `a 1 + b 1 X`, `u 1 X`. -/
private theorem level_zero (H : PositiveBox a b u c w) :
    Level a b u c w 0 (fun k _ => if k = 0 then -(a 1 / b 1) else 0) where
  mono := by
    intro k _ i j hij hj
    lia
  root := by
    intro k hk i _
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have hb := (H.b_pos 1).ne'
      have hab : b 1 * (a 1 / b 1) = a 1 := by field_simp
      simp only [↓reduceIte]
      rw [IsRoot.def, weightedTriangle_two_zero, eval_add, eval_C, eval_mul, eval_C, eval_X,
        mul_neg, hab]
      ring
    · obtain rfl : k = 1 := by lia
      simp only [one_ne_zero, ↓reduceIte]
      rw [IsRoot.def, weightedTriangle_two_one, eval_mul, eval_X, mul_zero]
  last_neg := by
    simp only [↓reduceIte]
    exact neg_neg_of_pos (div_pos (H.a_pos 1) (H.b_pos 1))
  last_zero := by
    intro k hk0 _
    simp [hk0]
  chain_zero := by
    intro i hi
    lia
  chain_succ := by
    intro k hk0 hk
    lia
  chain_last := by
    intro i hi
    lia

namespace Level

variable {n : ℕ} {R : ℕ → ℕ → ℝ}

/-- Step 1: the roots of `p (n+3) 0` strictly interlace those of `p (n+2) 0`. -/
private theorem step_zero (H : PositiveBox a b u c w) (L : Level a b u c w n R) :
    ∃ U : ℕ → ℝ, (∀ t < n + 2, (weightedTriangle a b u c w (n + 2 + 1) 0).IsRoot (U t)) ∧
      (∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) ∧ U (n + 1) < 0 := by
  set P := weightedTriangle a b u c w (n + 2 + 1) 0 with hP
  have hdeg : P.natDegree = n + 2 := H.natDegree_succ (by lia)
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff
    (H.leadingCoeff_weightedTriangle_pos (m := n + 2 + 1) (j := 0) (by lia)) (R 0 0)
  rw [← hP, hdeg] at hL0sign
  have hroot_sign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n + 1 - i) * P.eval (R 0 i) := by
    intro i hi
    have hroot := L.root 0 (by lia) i (by lia)
    rw [hP, weightedTriangle_succ_zero (by lia), eval_add, eval_mul, hroot.eq_zero, mul_zero,
      zero_add, eval_finsetSum, mul_sum]
    refine sum_pos (fun k hk => ?_) ⟨1, by simp⟩
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    rw [eval_mul, eval_C, mul_left_comm]
    refine mul_pos (H.w_pos _ _) (L.sign H (k := k) (κ := i) (by lia) (by lia) (fun l hl => ?_)
      fun l hl1 hl2 => ?_)
    · exact (L.lt_succ (k := k) (l := 0) (by lia) (by lia) (by lia : l < n)).trans_le
        (L.mono_le (by lia) (by lia : l + 1 ≤ i) hi)
    · exact (L.mono_le (by lia) hl1 hl2).trans_lt (L.zero_lt (by lia) (by lia) hl2)
  let x : ℕ → ℝ := fun t => if t = 0 then L0 else if t ≤ n + 1 then R 0 (t - 1) else 0
  have hx0 : x 0 = L0 := by simp [x]
  have hxmid : ∀ t, t ≠ 0 → t ≤ n + 1 → x t = R 0 (t - 1) := fun t h0 h1 => by
    simp only [x, h0, h1, ↓reduceIte]
  have hxlast : x (n + 2) = 0 := by simp [x]
  obtain ⟨U, hU⟩ := exists_isRoot_between_of_alternating (f := P) (N := n + 2) (e := n + 2)
    (x := x) le_rfl
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0, hxmid 1 one_ne_zero (by lia)]
        exact hL0
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), hxmid (t + 1) (by lia) (by lia)]
        exact L.mono 0 (by lia) (by lia) (by lia)
      · rw [hxmid (n + 1) (by lia) le_rfl, hxlast]
        simpa using L.last_neg)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0]
        exact hL0sign
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), show n + 2 - t = n + 1 - (t - 1) by lia]
        exact hroot_sign (t - 1) (by lia)
      · rw [hxlast, Nat.sub_self, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
        exact coeff_zero_weightedTriangle_zero_pos H.a_pos (by lia))
  refine ⟨U, fun t ht => (hU t ht).2.2, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · have h := (hU i (by lia)).2.1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h
  · have h := (hU (i + 1) (by lia)).1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h
  · have h := (hU (n + 1) (by lia)).2.1
    rwa [hxlast] at h

/-- Columns left of `k` at a negative root of column `k`, with `i + 1` roots below. -/
private theorem lt_of_lt_of_lt (L : Level a b u c w n R) {k l : ℕ} (hkl : k < l)
    (hl : l ≤ n + 1) {i : ℕ} (hi : i < n) : R k i < R l i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact L.zero_lt (by lia) hl hi.le
  · exact L.lt_of_lt hk.ne' hkl hl hi

/-- The sign of column `0` of row `n + 2` at the roots of column `0` of row `n + 3`. -/
private theorem sign_zero_at (H : PositiveBox a b u c w) (L : Level a b u c w n R)
    {U : ℕ → ℝ} (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) {t : ℕ} (ht : t ≤ n + 1) :
    0 < (-1 : ℝ) ^ (n + 1 - t) * (weightedTriangle a b u c w (n + 2) 0).eval (U t) := by
  have hmono : ∀ ⦃i j⦄, i < j → j < n + 2 → U i < U j :=
    ordered_of_succ fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2
  have hbelow : ∀ i < t, R 0 i < U t := by
    intro i hi
    rcases eq_or_lt_of_le (show i + 1 ≤ t by lia) with h | h
    · rw [← h]
      exact (hUR i (by lia)).2
    · exact (hUR i (by lia)).2.trans (hmono h (by lia))
  have habove : ∀ i, t ≤ i → i ≤ n → U t < R 0 i := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with rfl | h
    · exact (hUR t hi2).1
    · exact (hmono h (by lia)).trans (hUR i hi2).1
  exact L.sign H (k := 0) (κ := t) (by lia) ht hbelow habove

private theorem neg_of_between (L : Level a b u c w n R) {U : ℕ → ℝ}
    (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) (hUn : U (n + 1) < 0) {t : ℕ}
    (ht : t ≤ n + 1) : U t < 0 := by
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact (hUR t (by lia)).1.trans_le ((L.mono_le (by lia) (by lia : t ≤ n) le_rfl).trans
      L.last_neg.le)
  · exact hUn

/-- Step 2, first column: `p (n+3) 1` has a root between consecutive roots of `p (n+3) 0`. -/
private theorem step_one (H : PositiveBox a b u c w) (L : Level a b u c w n R) {U : ℕ → ℝ}
    (hU0 : ∀ t < n + 2, (weightedTriangle a b u c w (n + 2 + 1) 0).IsRoot (U t))
    (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) (hUn : U (n + 1) < 0) :
    ∃ V : ℕ → ℝ, ∀ t < n + 1,
      U t < V t ∧ V t < U (t + 1) ∧ (weightedTriangle a b u c w (n + 2 + 1) 1).IsRoot (V t) := by
  refine exists_isRoot_between_of_alternating (e := n + 2) (by lia)
    (fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2) fun t ht => ?_
  have hsub := congrArg (eval (U t)) (weightedTriangle_sub_succ_one (a := a) (b := b)
    (u := u) (c := c) (w := w) (m := n + 2) (by lia))
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X] at hsub
  rw [(hU0 t (by lia)).eq_zero] at hsub
  have hs := L.sign_zero_at H hUR ht
  have hUneg := L.neg_of_between hUR hUn ht
  have hbu : 0 ≤ (b (n + 2) - u (n + 2)) * U t :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (H.b_le _)) hUneg.le
  have hfac : 0 < a (n + 2) + (b (n + 2) - u (n + 2)) * U t := by
    linarith [H.a_pos (n + 2)]
  rw [show n + 2 - t = n + 1 - t + 1 by lia, pow_succ]
  have hev : (weightedTriangle a b u c w (n + 2 + 1) 1).eval (U t) =
      -((a (n + 2) + (b (n + 2) - u (n + 2)) * U t) *
        (weightedTriangle a b u c w (n + 2) 0).eval (U t)) := by linarith
  rw [hev]
  calc 0 < (a (n + 2) + (b (n + 2) - u (n + 2)) * U t) *
        ((-1 : ℝ) ^ (n + 1 - t) * (weightedTriangle a b u c w (n + 2) 0).eval (U t)) :=
        mul_pos hfac hs
    _ = _ := by ring

/-- Step 2, last column: `p (n+3) (n+2)` has a root between consecutive roots of
`p (n+3) 0`. -/
private theorem step_last (H : PositiveBox a b u c w) (L : Level a b u c w n R) {U : ℕ → ℝ}
    (hU0 : ∀ t < n + 2, (weightedTriangle a b u c w (n + 2 + 1) 0).IsRoot (U t))
    (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) (hUn : U (n + 1) < 0) :
    ∃ Z : ℕ → ℝ, ∀ t < n + 1, U t < Z t ∧ Z t < U (t + 1) ∧
      (weightedTriangle a b u c w (n + 2 + 1) (n + 2)).IsRoot (Z t) := by
  refine exists_isRoot_between_of_alternating (e := n + 2) (by lia)
    (fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2) fun t ht => ?_
  have hself := congrArg (eval (U t)) (weightedTriangle_succ_self (a := a) (b := b)
    (u := u) (c := c) (w := w) (m := n + 2) (by lia))
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X] at hself
  rw [(hU0 t (by lia)).eq_zero] at hself
  have hs := L.sign_zero_at H hUR ht
  have hUneg := L.neg_of_between hUR hUn ht
  have hfac : 0 < u (n + 2) - c (n + 2) * a (n + 2) - c (n + 2) * b (n + 2) * U t := by
    rcases eq_or_lt_of_le (H.c_nonneg (n + 2)) with h | h
    · rw [← h]
      linarith [H.u_pos (n + 2)]
    · have := mul_neg_of_pos_of_neg (mul_pos h (H.b_pos (n + 2))) hUneg
      linarith [H.c_mul_a_le (n + 2)]
  rw [show n + 2 - t = n + 1 - t + 1 by lia, pow_succ, hself]
  calc 0 < -U t * (u (n + 2) - c (n + 2) * a (n + 2) - c (n + 2) * b (n + 2) * U t) *
        ((-1 : ℝ) ^ (n + 1 - t) * (weightedTriangle a b u c w (n + 2) 0).eval (U t)) :=
        mul_pos (mul_pos (neg_pos.mpr hUneg) hfac) hs
    _ = _ := by ring

/-- Step 3: the sign of `p (n+3) k` at the negative roots of `p (n+2) k`. -/
private theorem sign_middle (H : PositiveBox a b u c w) (L : Level a b u c w n R) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ n + 1) {i : ℕ} (hi : i < n) :
    0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 2 + 1) k).eval (R k i) := by
  have hxneg : R k i < 0 := (L.mono k hk hi (Nat.lt_succ_self n)).trans_eq (L.last_zero k hk0 hk)
  have hleft : ∀ k', k' < k →
      0 < (-1 : ℝ) ^ (n - i) * (weightedTriangle a b u c w (n + 2) k').eval (R k i) := by
    intro k' hk'
    have hbelow : ∀ l < i + 1, R k' l < R k i := fun l hl =>
      (L.lt_of_lt_of_lt hk' hk (by lia)).trans_le (L.mono_le hk (by lia) hi.le)
    have habove : ∀ l, i + 1 ≤ l → l ≤ n → R k i < R k' l := fun l hl1 hl2 =>
      (L.lt_succ hk (by lia) hi).trans_le (L.mono_le (by lia) hl1 hl2)
    have h := L.sign H (k := k') (κ := i + 1) (by lia) (by lia) hbelow habove
    rwa [show n + 1 - (i + 1) = n - i by lia] at h
  have hright : ∀ k', k < k' → k' ≤ n + 1 →
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 2) k').eval (R k i) := by
    intro k' hk' hk'n
    have hbelow : ∀ l < i, R k' l < R k i := fun l hl =>
      (L.lt_succ (k := k') (l := k) (by lia) hk (by lia)).trans_le
        (L.mono_le hk (by lia : l + 1 ≤ i) hi.le)
    have habove : ∀ l, i ≤ l → l ≤ n → R k i < R k' l := fun l hl1 hl2 =>
      (L.lt_of_lt hk0 hk' hk'n hi).trans_le (L.mono_le hk'n hl1 hl2)
    exact L.sign H (k := k') (κ := i) hk'n (by lia) hbelow habove
  have h1 : 0 < u (n + 2) *
      ((-1 : ℝ) ^ (n - i) * (weightedTriangle a b u c w (n + 2) 0).eval (R k i)) :=
    mul_pos (H.u_pos _) (hleft 0 (by lia))
  have h2 : 0 ≤ c (n + 2) * ((-1 : ℝ) ^ (n - i) * ∑ k' ∈ Ico 1 k,
      w (n + 2) k' * (weightedTriangle a b u c w (n + 2) k').eval (R k i)) := by
    refine mul_nonneg (H.c_nonneg _) ?_
    rw [mul_sum]
    refine sum_nonneg fun k' hk' => ?_
    rw [mul_left_comm]
    exact mul_nonneg (H.w_pos _ _).le (hleft k' (mem_Ico.mp hk').2).le
  have h3 : 0 ≤ (-1 : ℝ) ^ (n - i) * -1 * ∑ k' ∈ Ico k (n + 2),
      w (n + 2) k' * (weightedTriangle a b u c w (n + 2) k').eval (R k i) := by
    rw [← pow_succ, show n - i + 1 = n + 1 - i by lia, mul_sum]
    refine sum_nonneg fun k' hk' => ?_
    rcases eq_or_lt_of_le (mem_Ico.mp hk').1 with rfl | hlt
    · rw [(L.root k hk i (by lia)).eq_zero, mul_zero, mul_zero]
    · rw [mul_left_comm]
      have hk'n := (mem_Ico.mp hk').2
      exact mul_nonneg (H.w_pos _ _).le (hright k' hlt (by lia)).le
  have h4 := mul_pos (neg_pos.mpr hxneg) (add_pos_of_pos_of_nonneg h1 h2)
  rw [weightedTriangle_succ_of_le hk0 (by lia : k ≤ n + 2)]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_finsetSum]
  rw [show n + 1 - i = n - i + 1 by lia, pow_succ]
  linarith

private theorem isNegRoots_unique (H : PositiveBox a b u c w) {k : ℕ} (hk0 : k ≠ 0)
    (hk : k ≤ n + 2) {s s' : ℕ → ℝ}
    (hs : IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) k) n s)
    (hs' : IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) k) n s') {t : ℕ}
    (ht : t < n + 1) : s t = s' t :=
  hs.eq (leadingCoeff_ne_zero.mp (H.leadingCoeff_weightedTriangle_pos (by lia)).ne')
    (H.natDegree_succ hk).le (coeff_zero_weightedTriangle_of_ne_zero hk0) hs' ht

/-- Step 3: the negative roots of `p (n+3) k` strictly interlace those of `p (n+2) k`. -/
private theorem step_middle (H : PositiveBox a b u c w) (L : Level a b u c w n R) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ n + 1) :
    ∃ W : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) k) n W ∧
      ∀ i < n, W i < R k i ∧ R k i < W (i + 1) := by
  set P := weightedTriangle a b u c w (n + 2 + 1) k with hP
  have hdeg : P.natDegree = n + 2 := H.natDegree_succ (by lia)
  obtain ⟨ε, hεB, hε0, hεP⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero hk0)
    (coeff_one_weightedTriangle_pos H.a_pos H.u_pos (fun m k => (H.w_pos m k).le)
      (m := n + 2 + 1) hk0 (by lia)) L.last_neg
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff
    (H.leadingCoeff_weightedTriangle_pos (m := n + 2 + 1) (j := k) (by lia)) (R 0 0)
  rw [← hP, hdeg] at hL0sign
  let x : ℕ → ℝ := fun t => if t = 0 then L0 else if t ≤ n then R k (t - 1) else ε
  have hx0 : x 0 = L0 := by simp [x]
  have hxmid : ∀ t, t ≠ 0 → t ≤ n → x t = R k (t - 1) := fun t h0 h1 => by
    simp only [x, h0, h1, ↓reduceIte]
  have hxlast : x (n + 1) = ε := by simp [x]
  have hL0ε : L0 < ε :=
    hL0.trans_le ((L.mono_le (k := 0) (by lia) (Nat.zero_le n) le_rfl).trans hεB.le)
  obtain ⟨W, hW⟩ := exists_isRoot_between_of_alternating (f := P) (N := n + 1) (e := n + 2)
    (x := x) (by lia)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rcases Nat.eq_zero_or_pos n with hn | hn
        · rw [hx0, show (0 : ℕ) + 1 = n + 1 by lia, hxlast]
          exact hL0ε
        · rw [hx0, hxmid 1 one_ne_zero (by lia)]
          exact hL0.trans_le (L.le_of_le (Nat.zero_le k) hk (Nat.zero_le n))
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t ht0.ne' (by lia), hxmid (t + 1) (by lia) (by lia)]
        exact L.mono k hk (by lia) (by lia)
      · rw [hteq, hxmid n (by lia) le_rfl, hxlast]
        have h := L.lt_succ (k := k) (l := 0) hk (by lia) (show n - 1 < n by lia)
        rw [Nat.sub_add_cancel (by lia : 1 ≤ n)] at h
        exact h.trans hεB)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0]
        exact hL0sign
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), show n + 2 - t = n + 1 - (t - 1) by lia]
        exact L.sign_middle H hk0 hk (by lia)
      · rw [hxlast, show n + 2 - (n + 1) = 1 by lia, pow_one]
        linarith)
  refine ⟨W, isNegRoots_of_between hW (by rw [hxlast]; exact hε0.le), fun i hi => ⟨?_, ?_⟩⟩
  · have h := (hW i (by lia)).2.1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h
  · have h := (hW (i + 1) (by lia)).1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h

/-- Step 4: the negative roots of `p (n+3) (k+1)` strictly interlace those of `p (n+3) k`. -/
private theorem step_next (H : PositiveBox a b u c w) (L : Level a b u c w n R) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ n + 1) {W : ℕ → ℝ}
    (hW : IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) k) n W)
    (hWR : ∀ i < n, W i < R k i ∧ R k i < W (i + 1)) :
    ∃ Y : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) (k + 1)) n Y ∧
      ∀ i < n + 1, W i < Y i := by
  set Q := weightedTriangle a b u c w (n + 2 + 1) (k + 1) with hQ
  have hWle : ∀ ⦃i j⦄, i ≤ j → j ≤ n → W i ≤ W j := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (hW.mono h (by lia)).le
  have hsk : ∀ i ≤ n,
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 2) k).eval (W i) := by
    intro i hi
    refine L.sign H hk (by lia : i ≤ n + 1) (fun l hl => ?_) (fun l hl1 hl2 => ?_)
    · exact (hWR l (by lia)).2.trans_le (hWle (by lia : l + 1 ≤ i) hi)
    · rcases lt_or_eq_of_le hl2 with hl2 | rfl
      · exact (hWle hl1 hl2.le).trans_lt (hWR l hl2).1
      · rw [L.last_zero k hk0 hk]
        exact (hWle hi le_rfl).trans_lt hW.last_neg
  have hQsign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n + 2 - i) * Q.eval (W i) := by
    intro i hi
    have hsub := congrArg (eval (W i)) (weightedTriangle_sub_succ (a := a) (b := b) (u := u)
      (c := c) (w := w) (m := n + 2) (j := k) hk0 (by lia))
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one] at hsub
    rw [(hW.root i (by lia)).eq_zero] at hsub
    have hWneg : W i < 0 := (hWle hi le_rfl).trans_lt hW.last_neg
    have hcw : c (n + 2) * W i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (H.c_nonneg _) hWneg.le
    have hfac : 0 < (1 - c (n + 2) * W i) * w (n + 2) k :=
      mul_pos (by linarith) (H.w_pos _ _)
    rw [show n + 2 - i = n + 1 - i + 1 by lia, pow_succ]
    have hev : Q.eval (W i) = -((1 - c (n + 2) * W i) * w (n + 2) k *
        (weightedTriangle a b u c w (n + 2) k).eval (W i)) := by linarith
    rw [hev]
    calc 0 < (1 - c (n + 2) * W i) * w (n + 2) k *
          ((-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 2) k).eval (W i)) :=
          mul_pos hfac (hsk i hi)
      _ = _ := by ring
  obtain ⟨ε, hεB, hε0, hεQ⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero (j := k + 1) (by lia))
    (coeff_one_weightedTriangle_pos H.a_pos H.u_pos (fun m k => (H.w_pos m k).le)
      (j := k + 1) (m := n + 2 + 1) (by lia) (by lia)) hW.last_neg
  let x : ℕ → ℝ := fun t => if t ≤ n then W t else ε
  have hxmid : ∀ t ≤ n, x t = W t := fun t ht => by simp only [x, ht, ↓reduceIte]
  have hxlast : x (n + 1) = ε := by simp [x]
  obtain ⟨Y, hY⟩ := exists_isRoot_between_of_alternating (f := Q) (N := n + 1) (e := n + 2)
    (x := x) (by lia)
    (by
      intro t ht
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t (by lia), hxmid (t + 1) (by lia)]
        exact hW.mono (Nat.lt_succ_self t) (by lia)
      · rw [hteq, hxmid n le_rfl, hxlast]
        exact hεB)
    (by
      intro t ht
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t (by lia)]
        exact hQsign t (by lia)
      · rw [hxlast, show n + 2 - (n + 1) = 1 by lia, pow_one]
        linarith)
  refine ⟨Y, isNegRoots_of_between hY (by rw [hxlast]; exact hε0.le), fun i hi => ?_⟩
  have h := (hY i hi).1
  rwa [hxmid i (by lia)] at h

/-- The induction step: row `n + 3` has ordered roots with the within-row chain. -/
private theorem level_succ (H : PositiveBox a b u c w) (L : Level a b u c w n R) :
    ∃ U : ℕ → ℝ, (∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) ∧
      ∃ R', Level a b u c w (n + 1) R' ∧ R' 0 = U := by
  obtain ⟨U, hU0, hUR, hUn⟩ := L.step_zero H
  obtain ⟨V, hV⟩ := L.step_one H hU0 hUR hUn
  obtain ⟨Z, hZ⟩ := L.step_last H hU0 hUR hUn
  have hWex : ∀ k, ∃ W : ℕ → ℝ, k ≠ 0 → k ≤ n + 1 →
      IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) k) n W ∧
        ∀ i < n, W i < R k i ∧ R k i < W (i + 1) := by
    intro k
    by_cases h : k ≠ 0 ∧ k ≤ n + 1
    · obtain ⟨W, hW⟩ := L.step_middle H h.1 h.2
      exact ⟨W, fun _ _ => hW⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose W hW using hWex
  have hVneg : IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) 1) n V :=
    isNegRoots_of_between hV hUn.le
  have hZneg : IsNegRoots (weightedTriangle a b u c w (n + 2 + 1) (n + 2)) n Z :=
    isNegRoots_of_between hZ hUn.le
  have hW1 : ∀ i < n + 1, W 1 i = V i := fun i hi =>
    isNegRoots_unique H one_ne_zero (by lia) (hW 1 one_ne_zero (by lia)).1 hVneg hi
  have hWsucc : ∀ k, k ≠ 0 → k ≤ n → ∀ i < n + 1, W k i < W (k + 1) i := by
    intro k h1 h2 i hi
    obtain ⟨Y, hY1, hY2⟩ := L.step_next H h1 (by lia) (hW k h1 (by lia)).1 (hW k h1 (by lia)).2
    rw [isNegRoots_unique H (by lia) (by lia) (hW (k + 1) (by lia) (by lia)).1 hY1 hi]
    exact hY2 i hi
  have hWlast : ∀ i < n + 1, W (n + 1) i < Z i := by
    intro i hi
    obtain ⟨Y, hY1, hY2⟩ := L.step_next H (by lia) le_rfl (hW (n + 1) (by lia) le_rfl).1
      (hW (n + 1) (by lia) le_rfl).2
    rw [isNegRoots_unique H (k := n + 2) (by lia) le_rfl hZneg hY1 hi]
    exact hY2 i hi
  have hUmono : ∀ ⦃i j⦄, i < j → j < n + 2 → U i < U j :=
    ordered_of_succ fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2
  let R' : ℕ → ℕ → ℝ := fun k =>
    if k = 0 then U else if k ≤ n + 1 then extendZero n (W k) else extendZero n Z
  have hR'0 : R' 0 = U := by simp [R']
  have hR'mid : ∀ k, k ≠ 0 → k ≤ n + 1 → R' k = extendZero n (W k) := fun k h1 h2 => by
    simp only [R', h1, h2, ↓reduceIte]
  have hR'last : R' (n + 2) = extendZero n Z := by
    simp only [R', show n + 2 ≠ 0 by lia, show ¬ n + 2 ≤ n + 1 by lia, ↓reduceIte]
  have hcases : ∀ k, k ≤ n + 2 → k = 0 ∨ (k ≠ 0 ∧ k ≤ n + 1) ∨ k = n + 2 := fun k hk => by
    lia
  refine ⟨U, hUR, R', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hR'0⟩
  · intro k hk i j hij hj
    rcases hcases k hk with rfl | ⟨h1, h2⟩ | rfl
    · rw [hR'0]
      exact hUmono hij hj
    · rw [hR'mid k h1 h2]
      exact extendZero_ordered (hW k h1 h2).1.mono (hW k h1 h2).1.last_neg hij hj
    · rw [hR'last]
      exact extendZero_ordered hZneg.mono hZneg.last_neg hij hj
  · intro k hk i hi
    rcases hcases k hk with rfl | ⟨h1, h2⟩ | rfl
    · rw [hR'0]
      exact hU0 i hi
    · rw [hR'mid k h1 h2]
      exact extendZero_isRoot (hW k h1 h2).1.root (coeff_zero_weightedTriangle_of_ne_zero h1) i hi
    · rw [hR'last]
      exact extendZero_isRoot hZneg.root (coeff_zero_weightedTriangle_of_ne_zero (by lia)) i hi
  · rw [hR'0]
    exact hUn
  · intro k hk0 hk
    rcases hcases k hk with rfl | ⟨h1, h2⟩ | rfl
    · exact absurd rfl hk0
    · rw [hR'mid k h1 h2]
      exact extendZero_succ n _
    · rw [hR'last]
      exact extendZero_succ n _
  · intro i hi
    rw [hR'0, hR'mid 1 one_ne_zero (by lia), extendZero_of_le _ (by lia), hW1 i hi]
    exact (hV i hi).1
  · intro k hk0 hk i hi
    rw [hR'mid k hk0 hk, extendZero_of_le _ (by lia)]
    rcases lt_or_eq_of_le hk with hk' | rfl
    · rw [hR'mid (k + 1) (by lia) (by lia), extendZero_of_le _ (by lia)]
      exact hWsucc k hk0 (by lia) i hi
    · rw [hR'last, extendZero_of_le _ (by lia)]
      exact hWlast i hi
  · intro i hi
    rw [hR'last, hR'0, extendZero_of_le _ (by lia)]
    exact (hZ i hi).2.1

/-- Every root of an entry of row `n + 2` is one of the listed roots. -/
private theorem exists_eq_of_isRoot (H : PositiveBox a b u c w) (L : Level a b u c w n R)
    {k : ℕ} (hk : k ≤ n + 1) {x : ℝ} (hx : (weightedTriangle a b u c w (n + 2) k).IsRoot x) :
    ∃ t ≤ n, R k t = x := by
  have hf : weightedTriangle a b u c w (n + 2) k ≠ 0 :=
    leadingCoeff_ne_zero.mp (H.leadingCoeff_weightedTriangle_pos (by lia)).ne'
  have hmem := (mem_roots hf).mpr hx
  rw [(roots_eq_image_of_ordered_roots hf (H.natDegree_succ (m := n + 1) hk).le (L.mono k hk)
    (L.root k hk)).1, mem_val, mem_image] at hmem
  obtain ⟨t, ht, rfl⟩ := hmem
  exact ⟨t, by have := mem_range.mp ht; lia, rfl⟩

end Level

/-- Every row `n + 2` has ordered roots with the within-row chain. -/
private theorem exists_level (H : PositiveBox a b u c w) (n : ℕ) :
    ∃ R, Level a b u c w n R := by
  induction n with
  | zero => exact ⟨_, level_zero H⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨-, -, R', hR', -⟩ := hR.level_succ H
    exact ⟨R', hR'⟩

private theorem weightedTriangle_ne_zero (H : PositiveBox a b u c w) {m j : ℕ} (hjm : j < m) :
    weightedTriangle a b u c w m j ≠ 0 :=
  leadingCoeff_ne_zero.mp (H.leadingCoeff_weightedTriangle_pos hjm).ne'

/-- **Abdelli, Regime I.**  In the positive box every entry `p m j` (`j < m`) of the weighted
triangle has simple real roots. -/
theorem isSimpleRealRooted_weightedTriangle (H : PositiveBox a b u c w) {m j : ℕ}
    (hjm : j < m) : IsSimpleRealRooted (weightedTriangle a b u c w m j) := by
  obtain _ | _ | n := m
  · lia
  · obtain rfl : j = 0 := by lia
    rw [weightedTriangle_one_zero]
    exact isSimpleRealRooted_of_ordered_roots (d := 0) (r := 0) one_ne_zero (by simp)
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) fun _ hi => absurd hi (Nat.not_lt_zero _)
  · obtain ⟨R, L⟩ := exists_level H n
    exact isSimpleRealRooted_of_ordered_roots (H.weightedTriangle_ne_zero hjm)
      (H.natDegree_succ (m := n + 1) (by lia)).le (L.mono j (by lia)) (L.root j (by lia))

/-- In the positive box all roots of the triangle entries are nonpositive. -/
theorem weightedTriangle_root_nonpos (H : PositiveBox a b u c w) {m j : ℕ} (hjm : j < m)
    {x : ℝ} (hx : (weightedTriangle a b u c w m j).IsRoot x) : x ≤ 0 := by
  obtain _ | _ | n := m
  · lia
  · obtain rfl : j = 0 := by lia
    simp at hx
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hx
    calc R j t ≤ R (n + 1) n := (L.mono_le (by lia) ht le_rfl).trans
          (L.le_of_le (by lia) le_rfl le_rfl)
      _ = 0 := L.last_zero (n + 1) (by lia) le_rfl

/-- In the positive box the roots of the column-`0` entries are negative. -/
theorem weightedTriangle_zero_root_neg (H : PositiveBox a b u c w) {m : ℕ} (hm : m ≠ 0)
    {x : ℝ} (hx : (weightedTriangle a b u c w m 0).IsRoot x) : x < 0 := by
  obtain _ | _ | n := m
  · exact absurd rfl hm
  · simp at hx
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hx
    exact (L.mono_le (by lia) ht le_rfl).trans_lt L.last_neg

/-- **Abdelli, Regime I, within-row interlacing.**  In the positive box the entries of a row
interlace from left to right: `p m i ≪ p m j` for `i < j < m`. -/
theorem weightedTriangle_strictInterl_of_lt (H : PositiveBox a b u c w) {m i j : ℕ}
    (hij : i < j) (hjm : j < m) :
    StrictInterl (weightedTriangle a b u c w m i) (weightedTriangle a b u c w m j) := by
  obtain _ | _ | n := m
  · lia
  · lia
  · obtain ⟨R, L⟩ := exists_level H n
    exact strictInterl_of_ordered_roots (d := n + 1) (H.weightedTriangle_ne_zero (by lia))
      (H.weightedTriangle_ne_zero hjm) (H.natDegree_succ (m := n + 1) (by lia)).le
      (H.natDegree_succ (m := n + 1) (by lia)).le (L.mono i (by lia)) (L.root i (by lia))
      (L.mono j (by lia)) (L.root j (by lia))
      (fun t ht => L.le_of_le hij.le (by lia) (by lia))
      fun t ht => (L.lt_succ (k := j) (l := i) (by lia) (by lia) (by lia)).le

/-- In the positive box two entries `p m i`, `p m j` (`i < j < m`) of a row share no root,
except the root `0` when `i ≠ 0`. -/
theorem eq_zero_of_isRoot_weightedTriangle_of_lt (H : PositiveBox a b u c w) {m i j : ℕ}
    (hij : i < j) (hjm : j < m) {x : ℝ} (hi : (weightedTriangle a b u c w m i).IsRoot x)
    (hj : (weightedTriangle a b u c w m j).IsRoot x) : i ≠ 0 ∧ x = 0 := by
  obtain _ | _ | n := m
  · lia
  · lia
  obtain ⟨R, L⟩ := exists_level H n
  obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hi
  obtain ⟨t', ht', heq⟩ := L.exists_eq_of_isRoot H (by lia) hj
  rcases lt_trichotomy t t' with h | rfl | h
  · exact absurd heq ((L.lt_succ (k := i) (l := j) (by lia) (by lia) (by lia)).trans_le
      (L.mono_le (by lia) (by lia : t + 1 ≤ t') ht')).ne'
  · rcases lt_or_eq_of_le ht with ht | rfl
    · exact absurd heq (L.lt_of_lt_of_lt hij (by lia) ht).ne'
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact absurd heq (L.zero_lt (by lia) (by lia) le_rfl).ne'
      · exact ⟨hi0.ne', L.last_zero i hi0.ne' (by lia)⟩
  · exact absurd heq ((L.lt_succ (k := j) (l := i) (by lia) (by lia) (by lia)).trans_le
      (L.mono_le (by lia) (by lia : t' + 1 ≤ t) ht)).ne

/-- **Abdelli's master theorem, Regime I.**  In the positive box column `0` of the weighted
triangle interlaces from one row to the next: `p m 0 ≪ p (m + 1) 0`.  The interlacing is strict:
the two polynomials share no root (`not_isRoot_weightedTriangle_succ_zero`). -/
theorem weightedTriangle_strictInterl_succ (H : PositiveBox a b u c w) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl (weightedTriangle a b u c w m 0) (weightedTriangle a b u c w (m + 1) 0) := by
  obtain _ | _ | n := m
  · exact absurd rfl hm
  · rw [weightedTriangle_one_zero]
    exact strictInterl_of_ordered_roots_succ (d := 0) (r := 0) (s := fun _ => -(a 1 / b 1))
      one_ne_zero (H.weightedTriangle_ne_zero (by lia)) (by simp)
      (H.natDegree_weightedTriangle (m := 2) (by lia)).le
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ _ hij hj => by lia)
      (fun i hi => by simpa using (level_zero H).root 0 (Nat.zero_le _) i hi)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) fun _ hi => absurd hi (Nat.not_lt_zero _)
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨U, hUR, R', L', rfl⟩ := L.level_succ H
    exact strictInterl_of_ordered_roots_succ (d := n + 1) (H.weightedTriangle_ne_zero (by lia))
      (H.weightedTriangle_ne_zero (by lia)) (H.natDegree_succ (m := n + 1) (by lia)).le
      (H.natDegree_succ (m := n + 2) (by lia)).le (L.mono 0 (by lia)) (L.root 0 (by lia))
      (L'.mono 0 (by lia)) (L'.root 0 (by lia)) (fun i hi => (hUR i (by lia)).1.le)
      fun i hi => (hUR i (by lia)).2.le

/-- In the positive box consecutive column-`0` entries `p m 0` and `p (m + 1) 0` share no
root. -/
theorem not_isRoot_weightedTriangle_succ_zero (H : PositiveBox a b u c w) {m : ℕ} {x : ℝ}
    (hx : (weightedTriangle a b u c w m 0).IsRoot x) :
    ¬ (weightedTriangle a b u c w (m + 1) 0).IsRoot x := by
  obtain _ | _ | n := m
  · simp
  · simp at hx
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨U, hUR, R', L', rfl⟩ := L.level_succ H
    obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hx
    intro hy
    obtain ⟨t', ht', heq⟩ := L'.exists_eq_of_isRoot H (by lia) hy
    rcases le_or_gt t' t with h | h
    · exact absurd heq ((L'.mono_le (by lia) h (by lia)).trans_lt (hUR t ht).1).ne
    · exact absurd heq ((hUR t ht).2.trans_le (L'.mono_le (by lia) (by lia) (by lia))).ne'

end PositiveBox

end RealRooted.WeightedTriangle
