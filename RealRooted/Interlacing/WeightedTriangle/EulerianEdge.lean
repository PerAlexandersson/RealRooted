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
# The weighted triangle on the Eulerian edge

Assume `b m = 0` and `a m, u m, c m, w m k > 0` with `c m a m ≤ u m`
(`WeightedTriangle.EulerianEdge`, Regime II of Abdelli; the classical and `q`-Eulerian
polynomials live here).  Then for `m ≥ 2` the entries `p m j` with `j ≤ m - 2` have degree
`m - 2` and the last entry `p m (m - 1)` has degree `m - 1`, all with positive leading
coefficients.  For `m ≥ 3` column `0` has `m - 2` simple negative roots `r₀`, columns
`1 ≤ j ≤ m - 2` have `m - 3` simple negative roots and the root `0`, and the last column has
`m - 2` simple negative roots `r_last` and the root `0`, with
`r_last⁽ⁱ⁾ ≤ r₀⁽ⁱ⁾ < r₁⁽ⁱ⁾ < ⋯ < r_{m-2}⁽ⁱ⁾ < r_last⁽ⁱ⁺¹⁾`.  Column `0` of consecutive rows
strictly interlaces (`EulerianEdge.weightedTriangle_strictInterl_succ`).

The proof follows the same four steps as in the positive box
(`RealRooted.Interlacing.WeightedTriangle.PositiveBox`); the new points are the weak link
`r_last⁽ⁱ⁾ ≤ r₀⁽ⁱ⁾` (an equality exactly when `c a = u`) and a separate step for the last
column.

Port of Khaled Abdelli's formalization (MIT license), 1khvled/symcat-open-problems @ 4c14afa
(`EulerianEdgeParams`, `LevelInterlacingII`, `levelII_step`).  Root witnesses are
`ℕ`-indexed sequences and the induction step is split into lemmas; the hypothesis `b = 0` is a
field of the parameter structure instead of a separate triangle.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted.WeightedTriangle

variable {a b u c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

/-- Regime II of Abdelli's weighted triangle: the Eulerian edge `b = 0`, with positive
parameters and `c m a m ≤ u m`. -/
structure EulerianEdge (a b u c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  /-- The constant terms of column `0` are positive. -/
  a_pos : ∀ m, 0 < a m
  /-- The linear terms of column `0` vanish. -/
  b_eq_zero : ∀ m, b m = 0
  /-- The diagonal weights are positive. -/
  u_pos : ∀ m, 0 < u m
  /-- The scalings of the lower part are positive. -/
  c_pos : ∀ m, 0 < c m
  /-- The weights are positive. -/
  w_pos : ∀ m k, 0 < w m k
  /-- The box inequality. -/
  c_mul_a_le : ∀ m, c m * a m ≤ u m

namespace EulerianEdge

/-! ### Degrees and leading coefficients -/

private theorem coeff_nonneg (H : EulerianEdge a b u c w) (m j N : ℕ) :
    0 ≤ (weightedTriangle a b u c w m j).coeff N :=
  coeff_weightedTriangle_nonneg (fun m => (H.a_pos m).le) (fun m => (H.b_eq_zero m).ge)
    (fun m => (H.u_pos m).le) (fun m => (H.c_pos m).le) (fun m k => (H.w_pos m k).le) m j N

private theorem coeff_eq_zero (H : EulerianEdge a b u c w) {m j N : ℕ} (hjm : j + 1 < m)
    (hN : m - 1 ≤ N) : (weightedTriangle a b u c w m j).coeff N = 0 := by
  induction m generalizing j N with
  | zero => lia
  | succ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by lia
      obtain rfl : j = 0 := by lia
      rw [weightedTriangle_two_zero, H.b_eq_zero, map_zero, zero_mul, add_zero, coeff_C]
      simp only [show N ≠ 0 by lia, ↓reduceIte]
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by lia⟩
    have hlast : ∀ k, k < m → (weightedTriangle a b u c w m k).coeff (N + 1) = 0 :=
      fun k _ => coeff_eq_zero_of_natDegree_lt
        ((natDegree_weightedTriangle_le m k).trans_lt (by lia))
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_weightedTriangle_succ_zero (by lia), H.b_eq_zero, zero_mul, add_zero,
        hlast 0 (by lia), mul_zero, zero_add]
      exact sum_eq_zero fun k hk => by rw [hlast k (mem_Ico.mp hk).2, mul_zero]
    · rw [coeff_weightedTriangle_succ_of_le hj.ne' (by lia), ih (j := 0) (by lia) (by lia),
        mul_zero, zero_add, sum_eq_zero fun k hk => by
          rw [ih (j := k) (by have := mem_Ico.mp hk; lia) (by lia), mul_zero], mul_zero,
        zero_add]
      exact sum_eq_zero fun k hk => by rw [hlast k (mem_Ico.mp hk).2, mul_zero]

private theorem coeff_top_pos (H : EulerianEdge a b u c w) (n : ℕ) :
    (∀ j, j < n + 1 → 0 < (weightedTriangle a b u c w (n + 2) j).coeff n) ∧
      0 < (weightedTriangle a b u c w (n + 2) (n + 1)).coeff (n + 1) := by
  induction n with
  | zero =>
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain rfl : j = 0 := by lia
      rw [weightedTriangle_two_zero, H.b_eq_zero]
      simpa using H.a_pos 1
    · rw [weightedTriangle_two_one]
      simpa using H.u_pos 1
  | succ n ih =>
    obtain ⟨-, ih2⟩ := ih
    have hsum : ∀ (s : Finset ℕ) (M : ℕ),
        0 ≤ ∑ k ∈ s, w (n + 2) k * (weightedTriangle a b u c w (n + 2) k).coeff M :=
      fun s M => sum_nonneg fun k _ => mul_nonneg (H.w_pos _ _).le (H.coeff_nonneg _ _ _)
    have hpos : ∀ s : Finset ℕ, n + 1 ∈ s →
        0 < ∑ k ∈ s, w (n + 2) k * (weightedTriangle a b u c w (n + 2) k).coeff (n + 1) :=
      fun s hs => sum_pos' (fun k _ => mul_nonneg (H.w_pos _ _).le (H.coeff_nonneg _ _ _))
        ⟨n + 1, hs, mul_pos (H.w_pos _ _) ih2⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · change 0 < (weightedTriangle a b u c w (n + 2 + 1) j).coeff (n + 1)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [coeff_weightedTriangle_succ_zero (by lia), H.b_eq_zero, zero_mul, add_zero]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (H.a_pos _).le (H.coeff_nonneg _ _ _))
          (hpos _ (mem_Ico.mpr ⟨by lia, by lia⟩))
      · rw [coeff_weightedTriangle_succ_of_le hj0.ne' (by lia)]
        exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (H.u_pos _).le
          (H.coeff_nonneg _ _ _)) (mul_nonneg (H.c_pos _).le (hsum _ _)))
          (hpos _ (mem_Ico.mpr ⟨by lia, by lia⟩))
    · change 0 < (weightedTriangle a b u c w (n + 2 + 1) (n + 2)).coeff (n + 1 + 1)
      rw [coeff_weightedTriangle_succ_of_le (by lia) le_rfl, Ico_self, sum_empty, add_zero]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (H.u_pos _).le (H.coeff_nonneg _ _ _))
        (mul_pos (H.c_pos _) (hpos _ (mem_Ico.mpr ⟨by lia, by lia⟩)))

/-- On the Eulerian edge the entries `p (n + 2) j`, `j ≤ n`, have degree `n`. -/
theorem natDegree_weightedTriangle_of_lt (H : EulerianEdge a b u c w) {n j : ℕ}
    (hj : j < n + 1) : (weightedTriangle a b u c w (n + 2) j).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => H.coeff_eq_zero (by lia)
    (by lia)) (le_natDegree_of_ne_zero ((H.coeff_top_pos n).1 j hj).ne')

/-- On the Eulerian edge the last entry `p (n + 2) (n + 1)` has degree `n + 1`. -/
theorem natDegree_weightedTriangle_last (H : EulerianEdge a b u c w) (n : ℕ) :
    (weightedTriangle a b u c w (n + 2) (n + 1)).natDegree = n + 1 :=
  le_antisymm ((natDegree_weightedTriangle_le _ _).trans (by lia))
    (le_natDegree_of_ne_zero (H.coeff_top_pos n).2.ne')

/-- On the Eulerian edge the entries `p (n + 2) j`, `j ≤ n`, have positive leading
coefficient. -/
theorem leadingCoeff_weightedTriangle_pos_of_lt (H : EulerianEdge a b u c w) {n j : ℕ}
    (hj : j < n + 1) : 0 < (weightedTriangle a b u c w (n + 2) j).leadingCoeff := by
  rw [leadingCoeff, H.natDegree_weightedTriangle_of_lt hj]
  exact (H.coeff_top_pos n).1 j hj

/-- On the Eulerian edge the last entry `p (n + 2) (n + 1)` has positive leading
coefficient. -/
theorem leadingCoeff_weightedTriangle_last_pos (H : EulerianEdge a b u c w) (n : ℕ) :
    0 < (weightedTriangle a b u c w (n + 2) (n + 1)).leadingCoeff := by
  rw [leadingCoeff, H.natDegree_weightedTriangle_last]
  exact (H.coeff_top_pos n).2

private theorem natDegree_mid (H : EulerianEdge a b u c w) {n k : ℕ} (hk : k ≤ n + 1) :
    (weightedTriangle a b u c w (n + 3) k).natDegree = n + 1 :=
  H.natDegree_weightedTriangle_of_lt (n := n + 1) (by lia)

private theorem natDegree_last (H : EulerianEdge a b u c w) (n : ℕ) :
    (weightedTriangle a b u c w (n + 3) (n + 2)).natDegree = n + 2 :=
  H.natDegree_weightedTriangle_last (n + 1)

private theorem lc_mid (H : EulerianEdge a b u c w) {n k : ℕ} (hk : k ≤ n + 1) :
    0 < (weightedTriangle a b u c w (n + 3) k).leadingCoeff :=
  H.leadingCoeff_weightedTriangle_pos_of_lt (n := n + 1) (by lia)

private theorem lc_last (H : EulerianEdge a b u c w) (n : ℕ) :
    0 < (weightedTriangle a b u c w (n + 3) (n + 2)).leadingCoeff :=
  H.leadingCoeff_weightedTriangle_last_pos (n + 1)

private theorem ne_zero_mid (H : EulerianEdge a b u c w) {n k : ℕ} (hk : k ≤ n + 1) :
    weightedTriangle a b u c w (n + 3) k ≠ 0 :=
  leadingCoeff_ne_zero.mp (H.lc_mid hk).ne'

private theorem ne_zero_last (H : EulerianEdge a b u c w) (n : ℕ) :
    weightedTriangle a b u c w (n + 3) (n + 2) ≠ 0 :=
  leadingCoeff_ne_zero.mp (H.lc_last n).ne'

/-! ### The level invariant -/

/-- Ordered roots of row `n + 3` on the Eulerian edge: `R k i` for columns `k ≤ n + 1` and
indices `i ≤ n` (with `R k n = 0` for `k ≥ 1`), `R (n + 2) i` for `i ≤ n + 1` (with
`R (n + 2) (n + 1) = 0`), and the within-row chain. -/
private structure Level (a b u c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) (R : ℕ → ℕ → ℝ) : Prop where
  /-- The first `n + 2` columns list their roots increasingly. -/
  mono : ∀ k ≤ n + 1, ∀ ⦃i j⦄, i < j → j < n + 1 → R k i < R k j
  /-- The last column lists its roots increasingly. -/
  mono_last : ∀ ⦃i j⦄, i < j → j < n + 2 → R (n + 2) i < R (n + 2) j
  /-- Roots of the first `n + 2` columns. -/
  root : ∀ k ≤ n + 1, ∀ i < n + 1, (weightedTriangle a b u c w (n + 3) k).IsRoot (R k i)
  /-- Roots of the last column. -/
  root_last : ∀ i < n + 2, (weightedTriangle a b u c w (n + 3) (n + 2)).IsRoot (R (n + 2) i)
  /-- Column `0` has negative roots. -/
  last_neg : R 0 n < 0
  /-- The middle columns have the last root `0`. -/
  last_zero : ∀ k, k ≠ 0 → k ≤ n + 1 → R k n = 0
  /-- The last column has the last root `0`. -/
  last_last_zero : R (n + 2) (n + 1) = 0
  /-- The weak link of the chain. -/
  last_le : ∀ i ≤ n, R (n + 2) i ≤ R 0 i
  /-- Chain, first link. -/
  chain_zero : ∀ i < n, R 0 i < R 1 i
  /-- Chain, middle links. -/
  chain_succ : ∀ k, k ≠ 0 → k ≤ n → ∀ i < n, R k i < R (k + 1) i
  /-- Chain, closing link. -/
  chain_last : ∀ i < n, R (n + 1) i < R (n + 2) (i + 1)

namespace Level

variable {n : ℕ} {R : ℕ → ℕ → ℝ}

private theorem mono_le (L : Level a b u c w n R) {k i j : ℕ} (hk : k ≤ n + 1) (hij : i ≤ j)
    (hj : j ≤ n) : R k i ≤ R k j := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (L.mono k hk h (by lia)).le

private theorem mono_le_last (L : Level a b u c w n R) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n + 1) : R (n + 2) i ≤ R (n + 2) j := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (L.mono_last h (by lia)).le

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

private theorem lt_of_lt_of_lt (L : Level a b u c w n R) {k l : ℕ} (hkl : k < l)
    (hl : l ≤ n + 1) {i : ℕ} (hi : i < n) : R k i < R l i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact L.zero_lt (by lia) hl hi.le
  · exact L.lt_of_lt hk.ne' hkl hl hi

private theorem le_of_le (L : Level a b u c w n R) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n + 1)
    {i : ℕ} (hi : i ≤ n) : R k i ≤ R l i := by
  rcases eq_or_lt_of_le hkl with rfl | hkl
  · exact le_rfl
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact (L.lt_of_lt_of_lt hkl hl hi).le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (L.zero_lt (by lia) hl le_rfl).le
  · rw [L.last_zero k hk.ne' (by lia), L.last_zero l (by lia) hl]

private theorem lt_last_succ (L : Level a b u c w n R) {k : ℕ} (hk : k ≤ n + 1) {i : ℕ}
    (hi : i < n) : R k i < R (n + 2) (i + 1) :=
  (L.le_of_le hk le_rfl hi.le).trans_lt (L.chain_last i hi)

private theorem zero_lt_last_succ (L : Level a b u c w n R) {i : ℕ} (hi : i ≤ n) :
    R 0 i < R (n + 2) (i + 1) := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact L.lt_last_succ (by lia) hi
  · rw [L.last_last_zero]
    exact L.last_neg

private theorem lt_succ (L : Level a b u c w n R) {k l : ℕ} (hk : k ≤ n + 1) (hl : l ≤ n + 1)
    {i : ℕ} (hi : i < n) : R k i < R l (i + 1) :=
  ((L.lt_last_succ hk hi).trans_le (L.last_le (i + 1) (by lia))).trans_le
    (L.le_of_le (Nat.zero_le l) hl (by lia))

/-- The sign of an entry `p (n + 3) k`, `k ≤ n + 1`, with exactly `κ` of its roots below. -/
private theorem sign (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {k κ : ℕ}
    (hk : k ≤ n + 1) (hκ : κ ≤ n + 1) {x : ℝ} (hbelow : ∀ i < κ, R k i < x)
    (habove : ∀ i, κ ≤ i → i ≤ n → x < R k i) :
    0 < (-1 : ℝ) ^ (n + 1 - κ) * (weightedTriangle a b u c w (n + 3) k).eval x :=
  zero_lt_neg_one_pow_mul_eval_of_ordered_roots (H.natDegree_mid hk) (H.lc_mid hk)
    (L.mono k hk) (L.root k hk) hκ hbelow fun i h1 h2 => habove i h1 (by lia)

/-- The sign of the last entry `p (n + 3) (n + 2)` with exactly `κ` of its roots below. -/
private theorem sign_last (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {κ : ℕ}
    (hκ : κ ≤ n + 2) {x : ℝ} (hbelow : ∀ i < κ, R (n + 2) i < x)
    (habove : ∀ i, κ ≤ i → i ≤ n + 1 → x < R (n + 2) i) :
    0 < (-1 : ℝ) ^ (n + 2 - κ) * (weightedTriangle a b u c w (n + 3) (n + 2)).eval x :=
  zero_lt_neg_one_pow_mul_eval_of_ordered_roots (H.natDegree_last n) (H.lc_last n)
    L.mono_last L.root_last hκ hbelow fun i h1 h2 => habove i h1 (by lia)

end Level

/-! ### Row `3` -/

private theorem eval_three_zero (H : EulerianEdge a b u c w) (x : ℝ) :
    (weightedTriangle a b u c w 3 0).eval x = a 2 * a 1 + w 2 1 * (u 1 * x) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, weightedTriangle_succ_zero (by lia),
    weightedTriangle_two_zero, sum_Ico_succ_top le_rfl, Ico_self, sum_empty,
    weightedTriangle_two_one]
  simp [H.b_eq_zero]

private theorem eval_three_one (H : EulerianEdge a b u c w) (x : ℝ) :
    (weightedTriangle a b u c w 3 1).eval x = x * (u 2 * a 1 + w 2 1 * u 1) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, weightedTriangle_succ_of_le one_ne_zero (by lia),
    weightedTriangle_two_zero, Ico_self, sum_empty, sum_Ico_succ_top le_rfl, Ico_self,
    sum_empty, weightedTriangle_two_one]
  simp [H.b_eq_zero]
  ring

private theorem eval_three_two (H : EulerianEdge a b u c w) (x : ℝ) :
    (weightedTriangle a b u c w 3 2).eval x = x * (u 2 * a 1 + c 2 * w 2 1 * u 1 * x) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, weightedTriangle_succ_of_le two_ne_zero le_rfl,
    weightedTriangle_two_zero, Ico_self, sum_empty, sum_Ico_succ_top le_rfl, Ico_self,
    sum_empty, weightedTriangle_two_one]
  simp only [H.b_eq_zero, map_zero, zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_X,
    eval_zero]
  ring

/-- The base case: row `3`. -/
private theorem level_zero (H : EulerianEdge a b u c w) :
    Level a b u c w 0 (fun k i => if k = 0 then -(a 2 * a 1 / (w 2 1 * u 1)) else
      if k = 1 then 0 else if i = 0 then -(u 2 * a 1 / (c 2 * w 2 1 * u 1)) else 0) := by
  have hw := H.w_pos 2 1
  have hu := H.u_pos 1
  have hc := H.c_pos 2
  have ha1 := H.a_pos 1
  have ha2 := H.a_pos 2
  have hu2 := H.u_pos 2
  have hneg : -(u 2 * a 1 / (c 2 * w 2 1 * u 1)) < 0 := by
    have : 0 < u 2 * a 1 / (c 2 * w 2 1 * u 1) := by positivity
    linarith
  refine ⟨fun k _ i j hij hj => by lia, fun i j hij hj => ?_, fun k hk i hi => ?_,
    fun i hi => ?_, ?_, fun k hk0 hk => ?_, ?_, fun i hi => ?_, fun i hi => by lia,
    fun k _ hk => by lia, fun i hi => by lia⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by lia
    simpa using hneg
  · obtain rfl : i = 0 := by lia
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp only [↓reduceIte]
      rw [IsRoot.def, H.eval_three_zero]
      field_simp
      ring
    · obtain rfl : k = 1 := by lia
      simp only [one_ne_zero, ↓reduceIte]
      rw [IsRoot.def, H.eval_three_one, zero_mul]
  · rcases Nat.lt_or_ge i 1 with hi' | hi'
    · obtain rfl : i = 0 := by lia
      simp only [show (0 + 2 : ℕ) ≠ 0 by lia, show (0 + 2 : ℕ) ≠ 1 by lia, ↓reduceIte]
      rw [IsRoot.def, show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl, H.eval_three_two]
      field_simp
      ring
    · obtain rfl : i = 1 := by lia
      simp only [show (0 + 2 : ℕ) ≠ 0 by lia, show (0 + 2 : ℕ) ≠ 1 by lia, one_ne_zero,
        ↓reduceIte]
      rw [IsRoot.def, show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl, H.eval_three_two,
        zero_mul]
  · simp only [↓reduceIte]
    have : 0 < a 2 * a 1 / (w 2 1 * u 1) := by positivity
    linarith
  · obtain rfl : k = 1 := by lia
    simp
  · simp
  · obtain rfl : i = 0 := by lia
    simp only [show (0 + 2 : ℕ) ≠ 0 by lia, show (0 + 2 : ℕ) ≠ 1 by lia, ↓reduceIte]
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have hca := H.c_mul_a_le 2
    have : 0 ≤ (u 2 - c 2 * a 2) * (a 1 * w 2 1 * u 1) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith

namespace Level

variable {n : ℕ} {R : ℕ → ℕ → ℝ}

/-- The sign of a middle entry of row `n + 3` at a root of column `0`. -/
private theorem sign_mid_at_zero (H : EulerianEdge a b u c w) (L : Level a b u c w n R)
    {k : ℕ} (hk0 : k ≠ 0) (hk : k ≤ n + 1) {i : ℕ} (hi : i ≤ n) :
    0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 3) k).eval (R 0 i) :=
  L.sign H (κ := i) hk (by lia)
    (fun l hl => (L.lt_succ (k := k) (l := 0) hk (by lia) (by lia)).trans_le
      (L.mono_le (by lia) (by lia : l + 1 ≤ i) hi))
    fun l hl1 hl2 => (L.mono_le (by lia) hl1 hl2).trans_lt (L.zero_lt hk0 hk hl2)

/-- The sign of the last entry of row `n + 3` at a root of column `0`, possibly zero. -/
private theorem sign_last_at_zero (H : EulerianEdge a b u c w) (L : Level a b u c w n R)
    {i : ℕ} (hi : i ≤ n) :
    0 ≤ (-1 : ℝ) ^ (n + 1 - i) *
      (weightedTriangle a b u c w (n + 3) (n + 2)).eval (R 0 i) := by
  rcases eq_or_lt_of_le (L.last_le i hi) with h | h
  · rw [← h, (L.root_last i (by lia)).eq_zero, mul_zero]
  · have hs := L.sign_last H (κ := i + 1) (by lia)
      (fun l hl => (L.mono_le_last (by lia : l ≤ i) (by lia)).trans_lt h)
      fun l hl1 hl2 => (L.zero_lt_last_succ hi).trans_le (L.mono_le_last hl1 hl2)
    rw [show n + 2 - (i + 1) = n + 1 - i by lia] at hs
    exact hs.le

/-- Step 1: the roots of `p (n+4) 0` strictly interlace those of `p (n+3) 0`. -/
private theorem step_zero (H : EulerianEdge a b u c w) (L : Level a b u c w n R) :
    ∃ U : ℕ → ℝ, (∀ t < n + 2, (weightedTriangle a b u c w (n + 3 + 1) 0).IsRoot (U t)) ∧
      (∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) ∧ U (n + 1) < 0 := by
  set P := weightedTriangle a b u c w (n + 3 + 1) 0 with hP
  have hdeg : P.natDegree = n + 2 := H.natDegree_weightedTriangle_of_lt (n := n + 2) (by lia)
  have hlc : 0 < P.leadingCoeff :=
    H.leadingCoeff_weightedTriangle_pos_of_lt (n := n + 2) (by lia)
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (R 0 0)
  rw [hdeg] at hL0sign
  have hroot_sign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n + 1 - i) * P.eval (R 0 i) := by
    intro i hi
    have hroot := L.root 0 (by lia) i (by lia)
    rw [hP, weightedTriangle_succ_zero (by lia), eval_add, eval_mul, hroot.eq_zero, mul_zero,
      zero_add, eval_finsetSum, mul_sum]
    refine sum_pos' (fun k hk => ?_) ⟨1, mem_Ico.mpr ⟨le_rfl, by lia⟩, ?_⟩
    · obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
      rw [eval_mul, eval_C, mul_left_comm]
      refine mul_nonneg (H.w_pos _ _).le ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk2) with hk' | rfl
      · exact (L.sign_mid_at_zero H (by lia) (by lia) hi).le
      · exact L.sign_last_at_zero H hi
    · rw [eval_mul, eval_C, mul_left_comm]
      exact mul_pos (H.w_pos _ _) (L.sign_mid_at_zero H one_ne_zero (by lia) hi)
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
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t ht0.ne' (by lia), hxmid (t + 1) (by lia) (by lia)]
        exact L.mono 0 (by lia) (by lia) (by lia)
      · rw [hteq, hxmid (n + 1) (by lia) le_rfl, hxlast]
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

/-- The sign of column `0` of row `n + 3` at the roots of column `0` of row `n + 4`. -/
private theorem sign_zero_at (H : EulerianEdge a b u c w) (L : Level a b u c w n R)
    {U : ℕ → ℝ} (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) {t : ℕ} (ht : t ≤ n + 1) :
    0 < (-1 : ℝ) ^ (n + 1 - t) * (weightedTriangle a b u c w (n + 3) 0).eval (U t) := by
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

/-- Step 2, first column: `p (n+4) 1` has a root between consecutive roots of `p (n+4) 0`. -/
private theorem step_one (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {U : ℕ → ℝ}
    (hU0 : ∀ t < n + 2, (weightedTriangle a b u c w (n + 3 + 1) 0).IsRoot (U t))
    (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) (hUn : U (n + 1) < 0) :
    ∃ V : ℕ → ℝ, ∀ t < n + 1,
      U t < V t ∧ V t < U (t + 1) ∧ (weightedTriangle a b u c w (n + 3 + 1) 1).IsRoot (V t) := by
  refine exists_isRoot_between_of_alternating (e := n + 2) (by lia)
    (fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2) fun t ht => ?_
  have hsub := congrArg (eval (U t)) (weightedTriangle_sub_succ_one (a := a) (b := b)
    (u := u) (c := c) (w := w) (m := n + 3) (by lia))
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, H.b_eq_zero] at hsub
  rw [(hU0 t (by lia)).eq_zero] at hsub
  have hs := L.sign_zero_at H hUR ht
  have hUneg := L.neg_of_between hUR hUn ht
  have hbu : 0 ≤ (0 - u (n + 3)) * U t :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [H.u_pos (n + 3)]) hUneg.le
  have hfac : 0 < a (n + 3) + (0 - u (n + 3)) * U t := by
    linarith [H.a_pos (n + 3)]
  rw [show n + 2 - t = n + 1 - t + 1 by lia, pow_succ]
  have hev : (weightedTriangle a b u c w (n + 3 + 1) 1).eval (U t) =
      -((a (n + 3) + (0 - u (n + 3)) * U t) *
        (weightedTriangle a b u c w (n + 3) 0).eval (U t)) := by linarith
  rw [hev]
  calc 0 < (a (n + 3) + (0 - u (n + 3)) * U t) *
        ((-1 : ℝ) ^ (n + 1 - t) * (weightedTriangle a b u c w (n + 3) 0).eval (U t)) :=
        mul_pos hfac hs
    _ = _ := by ring

/-- Step 2, last column: the negative roots of `p (n+4) (n+3)` lie weakly left of those of
`p (n+4) 0`. -/
private theorem step_last (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {U : ℕ → ℝ}
    (hU0 : ∀ t < n + 2, (weightedTriangle a b u c w (n + 3 + 1) 0).IsRoot (U t))
    (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) (hUn : U (n + 1) < 0) :
    ∃ Z : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (n + 3)) (n + 1) Z ∧
      ∀ t ≤ n + 1, Z t ≤ U t := by
  have hself : ∀ x, (weightedTriangle a b u c w (n + 3 + 1) (n + 3)).eval x =
      c (n + 3) * x * (weightedTriangle a b u c w (n + 3 + 1) 0).eval x +
        x * (u (n + 3) - c (n + 3) * a (n + 3)) *
          (weightedTriangle a b u c w (n + 3) 0).eval x := by
    intro x
    rw [weightedTriangle_succ_self (by lia)]
    simp only [H.b_eq_zero, mul_zero, map_zero, zero_mul, sub_zero, eval_add, eval_mul, eval_C,
      eval_X]
  have hUmono : ∀ ⦃i j⦄, i < j → j < n + 2 → U i < U j :=
    ordered_of_succ fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2
  rcases eq_or_lt_of_le (H.c_mul_a_le (n + 3)) with heq | hlt
  · refine ⟨U, ⟨hUmono, hUn, fun t ht => ?_⟩, fun t _ => le_rfl⟩
    rw [IsRoot.def, hself, (hU0 t ht).eq_zero, heq, sub_self]
    ring
  set Q := weightedTriangle a b u c w (n + 3 + 1) (n + 3) with hQ
  have hdeg : Q.natDegree = n + 3 := H.natDegree_weightedTriangle_last (n + 2)
  have hlc : 0 < Q.leadingCoeff := H.leadingCoeff_weightedTriangle_last_pos (n + 2)
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (U 0)
  rw [hdeg] at hL0sign
  have hsign : ∀ t ≤ n + 1, 0 < (-1 : ℝ) ^ (n + 3 - (t + 1)) * Q.eval (U t) := by
    intro t ht
    have hs := L.sign_zero_at H hUR ht
    have hUneg := L.neg_of_between hUR hUn ht
    rw [hQ, hself, (hU0 t (by lia)).eq_zero, show n + 3 - (t + 1) = n + 1 - t + 1 by lia,
      pow_succ]
    calc 0 < -U t * (u (n + 3) - c (n + 3) * a (n + 3)) *
          ((-1 : ℝ) ^ (n + 1 - t) * (weightedTriangle a b u c w (n + 3) 0).eval (U t)) :=
          mul_pos (mul_pos (neg_pos.mpr hUneg) (sub_pos.mpr hlt)) hs
      _ = _ := by ring
  let x : ℕ → ℝ := fun t => if t = 0 then L0 else U (t - 1)
  have hx0 : x 0 = L0 := by simp [x]
  have hxs : ∀ t, x (t + 1) = U t := fun t => by simp [x]
  obtain ⟨Z, hZ⟩ := exists_isRoot_between_of_alternating (f := Q) (N := n + 2) (e := n + 3)
    (x := x) (by lia)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0, hxs]
        exact hL0
      · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by lia⟩
        rw [hxs, hxs]
        exact hUmono (Nat.lt_succ_self t) (by lia))
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0]
        exact hL0sign
      · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by lia⟩
        rw [hxs]
        exact hsign t (by lia))
  refine ⟨Z, isNegRoots_of_between hZ (by rw [hxs]; exact hUn.le), fun t ht => ?_⟩
  have h := (hZ t (by lia)).2.1
  rw [hxs] at h
  exact h.le

/-- Step 3: the sign of `p (n+4) k` at the negative roots of `p (n+3) k`. -/
private theorem sign_middle (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ n + 1) {i : ℕ} (hi : i < n) :
    0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 3 + 1) k).eval (R k i) := by
  have hxneg : R k i < 0 := (L.mono k hk hi (Nat.lt_succ_self n)).trans_eq (L.last_zero k hk0 hk)
  have hleft : ∀ k', k' < k →
      0 < (-1 : ℝ) ^ (n - i) * (weightedTriangle a b u c w (n + 3) k').eval (R k i) := by
    intro k' hk'
    have hbelow : ∀ l < i + 1, R k' l < R k i := fun l hl =>
      (L.lt_of_lt_of_lt hk' hk (by lia)).trans_le (L.mono_le hk (by lia) hi.le)
    have habove : ∀ l, i + 1 ≤ l → l ≤ n → R k i < R k' l := fun l hl1 hl2 =>
      (L.lt_succ hk (by lia) hi).trans_le (L.mono_le (by lia) hl1 hl2)
    have h := L.sign H (k := k') (κ := i + 1) (by lia) (by lia) hbelow habove
    rwa [show n + 1 - (i + 1) = n - i by lia] at h
  have hright : ∀ k', k < k' → k' ≤ n + 2 →
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 3) k').eval (R k i) := by
    intro k' hk' hk'n
    rcases lt_or_eq_of_le hk'n with hk'n | rfl
    · have hbelow : ∀ l < i, R k' l < R k i := fun l hl =>
        (L.lt_succ (k := k') (l := k) (by lia) hk (by lia)).trans_le
          (L.mono_le hk (by lia : l + 1 ≤ i) hi.le)
      have habove : ∀ l, i ≤ l → l ≤ n → R k i < R k' l := fun l hl1 hl2 =>
        (L.lt_of_lt hk0 hk' (by lia) hi).trans_le (L.mono_le (by lia) hl1 hl2)
      exact L.sign H (k := k') (κ := i) (by lia) (by lia) hbelow habove
    · have hbelow : ∀ l < i + 1, R (n + 2) l < R k i := fun l hl =>
        ((L.last_le l (by lia)).trans_lt (L.zero_lt hk0 hk (by lia))).trans_le
          (L.mono_le hk (by lia) hi.le)
      have habove : ∀ l, i + 1 ≤ l → l ≤ n + 1 → R k i < R (n + 2) l := fun l hl1 hl2 =>
        (L.lt_last_succ hk hi).trans_le (L.mono_le_last hl1 hl2)
      have h := L.sign_last H (κ := i + 1) (by lia) hbelow habove
      rwa [show n + 2 - (i + 1) = n + 1 - i by lia] at h
  have h1 : 0 < u (n + 3) *
      ((-1 : ℝ) ^ (n - i) * (weightedTriangle a b u c w (n + 3) 0).eval (R k i)) :=
    mul_pos (H.u_pos _) (hleft 0 (by lia))
  have h2 : 0 ≤ c (n + 3) * ((-1 : ℝ) ^ (n - i) * ∑ k' ∈ Ico 1 k,
      w (n + 3) k' * (weightedTriangle a b u c w (n + 3) k').eval (R k i)) := by
    refine mul_nonneg (H.c_pos _).le ?_
    rw [mul_sum]
    refine sum_nonneg fun k' hk' => ?_
    rw [mul_left_comm]
    exact mul_nonneg (H.w_pos _ _).le (hleft k' (mem_Ico.mp hk').2).le
  have h3 : 0 ≤ (-1 : ℝ) ^ (n - i) * -1 * ∑ k' ∈ Ico k (n + 3),
      w (n + 3) k' * (weightedTriangle a b u c w (n + 3) k').eval (R k i) := by
    rw [← pow_succ, show n - i + 1 = n + 1 - i by lia, mul_sum]
    refine sum_nonneg fun k' hk' => ?_
    rcases eq_or_lt_of_le (mem_Ico.mp hk').1 with rfl | hlt
    · rw [(L.root k hk i (by lia)).eq_zero, mul_zero, mul_zero]
    · rw [mul_left_comm]
      have hk'n := (mem_Ico.mp hk').2
      exact mul_nonneg (H.w_pos _ _).le (hright k' hlt (by lia)).le
  have h4 := mul_pos (neg_pos.mpr hxneg) (add_pos_of_pos_of_nonneg h1 h2)
  rw [weightedTriangle_succ_of_le hk0 (by lia : k ≤ n + 3)]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_finsetSum]
  rw [show n + 1 - i = n - i + 1 by lia, pow_succ]
  linarith

private theorem isNegRoots_unique (H : EulerianEdge a b u c w) {k : ℕ} (hk0 : k ≠ 0)
    (hk : k ≤ n + 2) {s s' : ℕ → ℝ}
    (hs : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) k) n s)
    (hs' : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) k) n s') {t : ℕ}
    (ht : t < n + 1) : s t = s' t :=
  hs.eq (leadingCoeff_ne_zero.mp
      (H.leadingCoeff_weightedTriangle_pos_of_lt (n := n + 2) (by lia)).ne')
    (H.natDegree_weightedTriangle_of_lt (n := n + 2) (by lia)).le
    (coeff_zero_weightedTriangle_of_ne_zero hk0) hs' ht

private theorem isNegRoots_unique_last (H : EulerianEdge a b u c w) {s s' : ℕ → ℝ}
    (hs : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (n + 3)) (n + 1) s)
    (hs' : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (n + 3)) (n + 1) s') {t : ℕ}
    (ht : t < n + 2) : s t = s' t :=
  hs.eq (leadingCoeff_ne_zero.mp (H.leadingCoeff_weightedTriangle_last_pos (n + 2)).ne')
    (H.natDegree_weightedTriangle_last (n + 2)).le
    (coeff_zero_weightedTriangle_of_ne_zero (by lia)) hs' ht

/-- Step 3: the negative roots of `p (n+4) k` strictly interlace those of `p (n+3) k`. -/
private theorem step_middle (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ n + 1) :
    ∃ W : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) k) n W ∧
      ∀ i < n, W i < R k i ∧ R k i < W (i + 1) := by
  set P := weightedTriangle a b u c w (n + 3 + 1) k with hP
  have hdeg : P.natDegree = n + 2 := H.natDegree_weightedTriangle_of_lt (n := n + 2) (by lia)
  have hlc : 0 < P.leadingCoeff :=
    H.leadingCoeff_weightedTriangle_pos_of_lt (n := n + 2) (by lia)
  obtain ⟨ε, hεB, hε0, hεP⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero hk0)
    (coeff_one_weightedTriangle_pos H.a_pos H.u_pos (fun m k => (H.w_pos m k).le)
      (m := n + 3 + 1) hk0 (by lia)) L.last_neg
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (R 0 0)
  rw [hdeg] at hL0sign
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

/-- Step 3, last column of row `n + 3`: the sign of `p (n+4) (n+2)` at the negative roots of
`p (n+3) (n+2)`. -/
private theorem sign_middle_last (H : EulerianEdge a b u c w) (L : Level a b u c w n R)
    {i : ℕ} (hi : i ≤ n) :
    0 < (-1 : ℝ) ^ (n + 2 - i) *
      (weightedTriangle a b u c w (n + 3 + 1) (n + 2)).eval (R (n + 2) i) := by
  have hxneg : R (n + 2) i < 0 :=
    (L.last_le i hi).trans_lt ((L.mono_le (by lia) hi le_rfl).trans_lt L.last_neg)
  have h0 : 0 ≤ (-1 : ℝ) ^ (n + 1 - i) *
      (weightedTriangle a b u c w (n + 3) 0).eval (R (n + 2) i) := by
    rcases eq_or_lt_of_le (L.last_le i hi) with h | h
    · rw [h, (L.root 0 (by lia) i (by lia)).eq_zero, mul_zero]
    · refine (L.sign H (k := 0) (κ := i) (by lia) (by lia) (fun l hl => ?_)
        fun l hl1 hl2 => ?_).le
      · exact (L.zero_lt_last_succ (by lia)).trans_le (L.mono_le_last (by lia) (by lia))
      · exact h.trans_le (L.mono_le (by lia) hl1 hl2)
  have hmid : ∀ l, l ≠ 0 → l ≤ n + 1 →
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 3) l).eval (R (n + 2) i) := by
    intro l hl0 hl
    refine L.sign H (k := l) (κ := i) hl (by lia) (fun t ht => ?_) fun t ht1 ht2 => ?_
    · exact (L.lt_last_succ hl (by lia : t < n)).trans_le (L.mono_le_last (by lia) (by lia))
    · exact (L.last_le i hi).trans_lt ((L.zero_lt hl0 hl hi).trans_le (L.mono_le hl ht1 ht2))
  have h2 : 0 < c (n + 3) * ((-1 : ℝ) ^ (n + 1 - i) * ∑ l ∈ Ico 1 (n + 2),
      w (n + 3) l * (weightedTriangle a b u c w (n + 3) l).eval (R (n + 2) i)) := by
    refine mul_pos (H.c_pos _) ?_
    rw [mul_sum]
    refine sum_pos (fun l hl => ?_) ⟨1, mem_Ico.mpr ⟨le_rfl, by lia⟩⟩
    rw [mul_left_comm]
    exact mul_pos (H.w_pos _ _) (hmid l (by have := mem_Ico.mp hl; lia)
      (by have := mem_Ico.mp hl; lia))
  have h3 : ∑ l ∈ Ico (n + 2) (n + 3),
      w (n + 3) l * (weightedTriangle a b u c w (n + 3) l).eval (R (n + 2) i) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    obtain rfl : l = n + 2 := by have := mem_Ico.mp hl; lia
    rw [(L.root_last i (by lia)).eq_zero, mul_zero]
  have h4 := mul_pos (neg_pos.mpr hxneg)
    (add_pos_of_nonneg_of_pos (mul_nonneg (H.u_pos (n + 3)).le h0) h2)
  rw [weightedTriangle_succ_of_le (m := n + 3) (j := n + 2) (by lia) (by lia)]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_finsetSum]
  rw [h3, show n + 2 - i = n + 1 - i + 1 by lia, pow_succ]
  linarith

/-- Step 3, last column of row `n + 3`: the negative roots of `p (n+4) (n+2)` strictly
interlace those of `p (n+3) (n+2)`. -/
private theorem step_middle_last (H : EulerianEdge a b u c w) (L : Level a b u c w n R) :
    ∃ W : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (n + 2)) n W ∧
      (∀ i ≤ n, R (n + 2) i < W i) ∧ ∀ i < n, W i < R (n + 2) (i + 1) := by
  have hBneg : R (n + 2) n < 0 :=
    (L.last_le n le_rfl).trans_lt L.last_neg
  obtain ⟨ε, hεB, hε0, hεP⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero (j := n + 2) (by lia))
    (coeff_one_weightedTriangle_pos H.a_pos H.u_pos (fun m k => (H.w_pos m k).le)
      (m := n + 3 + 1) (j := n + 2) (by lia) (by lia)) hBneg
  let x : ℕ → ℝ := fun t => if t ≤ n then R (n + 2) t else ε
  have hxmid : ∀ t ≤ n, x t = R (n + 2) t := fun t ht => by simp only [x, ht, ↓reduceIte]
  have hxlast : x (n + 1) = ε := by simp [x]
  obtain ⟨W, hW⟩ := exists_isRoot_between_of_alternating
    (f := weightedTriangle a b u c w (n + 3 + 1) (n + 2)) (N := n + 1) (e := n + 2)
    (x := x) (by lia)
    (by
      intro t ht
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t (by lia), hxmid (t + 1) (by lia)]
        exact L.mono_last (Nat.lt_succ_self t) (by lia)
      · rw [hteq, hxmid n le_rfl, hxlast]
        exact hεB)
    (by
      intro t ht
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t (by lia)]
        exact L.sign_middle_last H (by lia)
      · rw [hxlast, show n + 2 - (n + 1) = 1 by lia, pow_one]
        linarith)
  refine ⟨W, isNegRoots_of_between hW (by rw [hxlast]; exact hε0.le), fun i hi => ?_,
    fun i hi => ?_⟩
  · have h := (hW i (by lia)).1
    rwa [hxmid i hi] at h
  · have h := (hW i (by lia)).2.1
    rwa [hxmid (i + 1) (by lia)] at h

/-- Step 4: the negative roots of `p (n+4) (k+1)` strictly interlace those of `p (n+4) k`. -/
private theorem step_next (H : EulerianEdge a b u c w) (L : Level a b u c w n R) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ n + 1) {W : ℕ → ℝ}
    (hW : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) k) n W)
    (hWR : ∀ i < n, W i < R k i ∧ R k i < W (i + 1)) :
    ∃ Y : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (k + 1)) n Y ∧
      ∀ i < n + 1, W i < Y i := by
  set Q := weightedTriangle a b u c w (n + 3 + 1) (k + 1) with hQ
  have hWle : ∀ ⦃i j⦄, i ≤ j → j ≤ n → W i ≤ W j := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (hW.mono h (by lia)).le
  have hsk : ∀ i ≤ n,
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 3) k).eval (W i) := by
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
      (c := c) (w := w) (m := n + 3) (j := k) hk0 (by lia))
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one] at hsub
    rw [(hW.root i (by lia)).eq_zero] at hsub
    have hWneg : W i < 0 := (hWle hi le_rfl).trans_lt hW.last_neg
    have hcw : c (n + 3) * W i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (H.c_pos _).le hWneg.le
    have hfac : 0 < (1 - c (n + 3) * W i) * w (n + 3) k :=
      mul_pos (by linarith) (H.w_pos _ _)
    rw [show n + 2 - i = n + 1 - i + 1 by lia, pow_succ]
    have hev : Q.eval (W i) = -((1 - c (n + 3) * W i) * w (n + 3) k *
        (weightedTriangle a b u c w (n + 3) k).eval (W i)) := by linarith
    rw [hev]
    calc 0 < (1 - c (n + 3) * W i) * w (n + 3) k *
          ((-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (n + 3) k).eval (W i)) :=
          mul_pos hfac (hsk i hi)
      _ = _ := by ring
  obtain ⟨ε, hεB, hε0, hεQ⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero (j := k + 1) (by lia))
    (coeff_one_weightedTriangle_pos H.a_pos H.u_pos (fun m k => (H.w_pos m k).le)
      (j := k + 1) (m := n + 3 + 1) (by lia) (by lia)) hW.last_neg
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

/-- Step 4, last column: the negative roots of `p (n+4) (n+3)` lie right of those of
`p (n+4) (n+2)`, shifted by one. -/
private theorem step_next_last (H : EulerianEdge a b u c w) (L : Level a b u c w n R)
    {W : ℕ → ℝ} (hW : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (n + 2)) n W)
    (hWR : ∀ i ≤ n, R (n + 2) i < W i) (hWR' : ∀ i < n, W i < R (n + 2) (i + 1)) :
    ∃ Y : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) (n + 3)) (n + 1) Y ∧
      ∀ i ≤ n, W i < Y (i + 1) := by
  set Q := weightedTriangle a b u c w (n + 3 + 1) (n + 3) with hQ
  have hWle : ∀ ⦃i j⦄, i ≤ j → j ≤ n → W i ≤ W j := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (hW.mono h (by lia)).le
  have hsk : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n + 1 - i) *
      (weightedTriangle a b u c w (n + 3) (n + 2)).eval (W i) := by
    intro i hi
    have h := L.sign_last H (κ := i + 1) (by lia)
      (fun l hl => (L.mono_le_last (by lia : l ≤ i) (by lia)).trans_lt (hWR i hi))
      (fun l hl1 hl2 => by
        rcases lt_or_eq_of_le hi with hi' | rfl
        · exact (hWR' i hi').trans_le (L.mono_le_last hl1 hl2)
        · obtain rfl : l = i + 1 := by lia
          rw [L.last_last_zero]
          exact hW.last_neg)
    rwa [show n + 2 - (i + 1) = n + 1 - i by lia] at h
  have hQsign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n + 3 - (i + 1)) * Q.eval (W i) := by
    intro i hi
    have hsub := congrArg (eval (W i)) (weightedTriangle_sub_succ (a := a) (b := b) (u := u)
      (c := c) (w := w) (m := n + 3) (j := n + 2) (by lia) (by lia))
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one] at hsub
    rw [(hW.root i (by lia)).eq_zero] at hsub
    have hWneg : W i < 0 := (hWle hi le_rfl).trans_lt hW.last_neg
    have hcw : c (n + 3) * W i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (H.c_pos _).le hWneg.le
    have hfac : 0 < (1 - c (n + 3) * W i) * w (n + 3) (n + 2) :=
      mul_pos (by linarith) (H.w_pos _ _)
    rw [show n + 3 - (i + 1) = n + 1 - i + 1 by lia, pow_succ]
    have hev : Q.eval (W i) = -((1 - c (n + 3) * W i) * w (n + 3) (n + 2) *
        (weightedTriangle a b u c w (n + 3) (n + 2)).eval (W i)) := by linarith
    rw [hev]
    calc 0 < (1 - c (n + 3) * W i) * w (n + 3) (n + 2) *
          ((-1 : ℝ) ^ (n + 1 - i) *
            (weightedTriangle a b u c w (n + 3) (n + 2)).eval (W i)) :=
          mul_pos hfac (hsk i hi)
      _ = _ := by ring
  have hdeg : Q.natDegree = n + 3 := H.natDegree_weightedTriangle_last (n + 2)
  have hlc : 0 < Q.leadingCoeff := H.leadingCoeff_weightedTriangle_last_pos (n + 2)
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (W 0)
  rw [hdeg] at hL0sign
  obtain ⟨ε, hεB, hε0, hεQ⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero (j := n + 3) (by lia))
    (coeff_one_weightedTriangle_pos H.a_pos H.u_pos (fun m k => (H.w_pos m k).le)
      (j := n + 3) (m := n + 3 + 1) (by lia) (by lia)) hW.last_neg
  let x : ℕ → ℝ := fun t => if t = 0 then L0 else if t ≤ n + 1 then W (t - 1) else ε
  have hx0 : x 0 = L0 := by simp [x]
  have hxmid : ∀ t, t ≠ 0 → t ≤ n + 1 → x t = W (t - 1) := fun t h0 h1 => by
    simp only [x, h0, h1, ↓reduceIte]
  have hxlast : x (n + 2) = ε := by simp [x]
  obtain ⟨Y, hY⟩ := exists_isRoot_between_of_alternating (f := Q) (N := n + 2) (e := n + 3)
    (x := x) (by lia)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0, hxmid 1 one_ne_zero (by lia)]
        exact hL0
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t ht0.ne' (by lia), hxmid (t + 1) (by lia) (by lia)]
        exact hW.mono (by lia) (by lia)
      · rw [hteq, hxmid (n + 1) (by lia) le_rfl, hxlast, Nat.add_sub_cancel]
        exact hεB)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hx0]
        exact hL0sign
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), show n + 3 - t = n + 3 - (t - 1 + 1) by lia]
        exact hQsign (t - 1) (by lia)
      · rw [hxlast, show n + 3 - (n + 2) = 1 by lia, pow_one]
        linarith)
  refine ⟨Y, isNegRoots_of_between hY (by rw [hxlast]; exact hε0.le), fun i hi => ?_⟩
  have h := (hY (i + 1) (by lia)).1
  rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h

/-- The induction step: row `n + 4` has ordered roots with the within-row chain. -/
private theorem level_succ (H : EulerianEdge a b u c w) (L : Level a b u c w n R) :
    ∃ U : ℕ → ℝ, (∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) ∧
      ∃ R', Level a b u c w (n + 1) R' ∧ R' 0 = U := by
  obtain ⟨U, hU0, hUR, hUn⟩ := L.step_zero H
  obtain ⟨V, hV⟩ := L.step_one H hU0 hUR hUn
  obtain ⟨Z, hZ, hZU⟩ := L.step_last H hU0 hUR hUn
  obtain ⟨W', hW', hW'R, hW'R'⟩ := L.step_middle_last H
  obtain ⟨Y', hY', hW'Y'⟩ := L.step_next_last H hW' hW'R hW'R'
  have hWex : ∀ k, ∃ W : ℕ → ℝ, k ≠ 0 → k ≤ n + 1 →
      IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) k) n W ∧
        ∀ i < n, W i < R k i ∧ R k i < W (i + 1) := by
    intro k
    by_cases h : k ≠ 0 ∧ k ≤ n + 1
    · obtain ⟨W, hW⟩ := L.step_middle H h.1 h.2
      exact ⟨W, fun _ _ => hW⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose W hW using hWex
  have hVneg : IsNegRoots (weightedTriangle a b u c w (n + 3 + 1) 1) n V :=
    isNegRoots_of_between hV hUn.le
  have hW1 : ∀ i < n + 1, W 1 i = V i := fun i hi =>
    isNegRoots_unique H one_ne_zero (by lia) (hW 1 one_ne_zero (by lia)).1 hVneg hi
  have hWsucc : ∀ k, k ≠ 0 → k ≤ n → ∀ i < n + 1, W k i < W (k + 1) i := by
    intro k h1 h2 i hi
    obtain ⟨Y, hY1, hY2⟩ := L.step_next H h1 (by lia) (hW k h1 (by lia)).1 (hW k h1 (by lia)).2
    rw [isNegRoots_unique H (by lia) (by lia) (hW (k + 1) (by lia) (by lia)).1 hY1 hi]
    exact hY2 i hi
  have hWlast : ∀ i < n + 1, W (n + 1) i < W' i := by
    intro i hi
    obtain ⟨Y, hY1, hY2⟩ := L.step_next H (by lia) le_rfl (hW (n + 1) (by lia) le_rfl).1
      (hW (n + 1) (by lia) le_rfl).2
    rw [isNegRoots_unique H (k := n + 2) (by lia) le_rfl hW' hY1 hi]
    exact hY2 i hi
  have hZY : ∀ t < n + 2, Z t = Y' t := fun t ht => isNegRoots_unique_last H hZ hY' ht
  have hUmono : ∀ ⦃i j⦄, i < j → j < n + 2 → U i < U j :=
    ordered_of_succ fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2
  let R' : ℕ → ℕ → ℝ := fun k =>
    if k = 0 then U else if k ≤ n + 1 then extendZero n (W k) else
      if k = n + 2 then extendZero n W' else extendZero (n + 1) Z
  have hR'0 : R' 0 = U := by simp [R']
  have hR'mid : ∀ k, k ≠ 0 → k ≤ n + 1 → R' k = extendZero n (W k) := fun k h1 h2 => by
    simp only [R', h1, h2, ↓reduceIte]
  have hR'pen : R' (n + 2) = extendZero n W' := by
    simp only [R', show n + 2 ≠ 0 by lia, show ¬ n + 2 ≤ n + 1 by lia, ↓reduceIte]
  have hR'last : R' (n + 3) = extendZero (n + 1) Z := by
    simp only [R', show n + 3 ≠ 0 by lia, show ¬ n + 3 ≤ n + 1 by lia,
      show n + 3 ≠ n + 2 by lia, ↓reduceIte]
  have hcases : ∀ k, k ≤ n + 2 → k = 0 ∨ (k ≠ 0 ∧ k ≤ n + 1) ∨ k = n + 2 := fun k hk => by
    lia
  refine ⟨U, hUR, R', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hR'0⟩
  · intro k hk i j hij hj
    rcases hcases k hk with rfl | ⟨h1, h2⟩ | rfl
    · rw [hR'0]
      exact hUmono hij hj
    · rw [hR'mid k h1 h2]
      exact extendZero_ordered (hW k h1 h2).1.mono (hW k h1 h2).1.last_neg hij hj
    · rw [hR'pen]
      exact extendZero_ordered hW'.mono hW'.last_neg hij hj
  · intro i j hij hj
    rw [hR'last]
    exact extendZero_ordered hZ.mono hZ.last_neg hij hj
  · intro k hk i hi
    rcases hcases k hk with rfl | ⟨h1, h2⟩ | rfl
    · rw [hR'0]
      exact hU0 i hi
    · rw [hR'mid k h1 h2]
      exact extendZero_isRoot (hW k h1 h2).1.root (coeff_zero_weightedTriangle_of_ne_zero h1) i
        hi
    · rw [hR'pen]
      exact extendZero_isRoot hW'.root (coeff_zero_weightedTriangle_of_ne_zero (by lia)) i hi
  · intro i hi
    rw [hR'last]
    exact extendZero_isRoot hZ.root (coeff_zero_weightedTriangle_of_ne_zero (by lia)) i hi
  · rw [hR'0]
    exact hUn
  · intro k hk0 hk
    rcases hcases k hk with rfl | ⟨h1, h2⟩ | rfl
    · exact absurd rfl hk0
    · rw [hR'mid k h1 h2]
      exact extendZero_succ n _
    · rw [hR'pen]
      exact extendZero_succ n _
  · rw [hR'last]
    exact extendZero_succ (n + 1) _
  · intro i hi
    rw [hR'last, hR'0, extendZero_of_le _ hi]
    exact hZU i hi
  · intro i hi
    rw [hR'0, hR'mid 1 one_ne_zero (by lia), extendZero_of_le _ (by lia), hW1 i hi]
    exact (hV i hi).1
  · intro k hk0 hk i hi
    rw [hR'mid k hk0 hk, extendZero_of_le _ (by lia)]
    rcases lt_or_eq_of_le hk with hk' | rfl
    · rw [hR'mid (k + 1) (by lia) (by lia), extendZero_of_le _ (by lia)]
      exact hWsucc k hk0 (by lia) i hi
    · rw [hR'pen, extendZero_of_le _ (by lia)]
      exact hWlast i hi
  · intro i hi
    rw [hR'pen, hR'last, extendZero_of_le _ (by lia), extendZero_of_le _ (by lia),
      hZY (i + 1) (by lia)]
    exact hW'Y' i (by lia)

end Level

namespace Level

variable {n : ℕ} {R : ℕ → ℕ → ℝ}

/-- Every root of a middle entry of row `n + 3` is one of the listed roots. -/
private theorem exists_eq_of_isRoot (H : EulerianEdge a b u c w) (L : Level a b u c w n R)
    {k : ℕ} (hk : k ≤ n + 1) {x : ℝ} (hx : (weightedTriangle a b u c w (n + 3) k).IsRoot x) :
    ∃ t ≤ n, R k t = x := by
  have hmem := (mem_roots (H.ne_zero_mid hk)).mpr hx
  rw [(roots_eq_image_of_ordered_roots (H.ne_zero_mid hk) (H.natDegree_mid hk).le (L.mono k hk)
    (L.root k hk)).1, mem_val, mem_image] at hmem
  obtain ⟨t, ht, rfl⟩ := hmem
  exact ⟨t, by have := mem_range.mp ht; lia, rfl⟩

/-- Every root of the last entry of row `n + 3` is one of the listed roots. -/
private theorem exists_eq_of_isRoot_last (H : EulerianEdge a b u c w)
    (L : Level a b u c w n R) {x : ℝ}
    (hx : (weightedTriangle a b u c w (n + 3) (n + 2)).IsRoot x) :
    ∃ t ≤ n + 1, R (n + 2) t = x := by
  have hmem := (mem_roots (H.ne_zero_last n)).mpr hx
  rw [(roots_eq_image_of_ordered_roots (H.ne_zero_last n) (H.natDegree_last n).le L.mono_last
    L.root_last).1, mem_val, mem_image] at hmem
  obtain ⟨t, ht, rfl⟩ := hmem
  exact ⟨t, by have := mem_range.mp ht; lia, rfl⟩

end Level

/-- Every row `n + 3` has ordered roots with the within-row chain. -/
private theorem exists_level (H : EulerianEdge a b u c w) (n : ℕ) :
    ∃ R, Level a b u c w n R := by
  induction n with
  | zero => exact ⟨_, level_zero H⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨-, -, R', hR', -⟩ := hR.level_succ H
    exact ⟨R', hR'⟩

private theorem eval_two_zero (H : EulerianEdge a b u c w) (x : ℝ) :
    (weightedTriangle a b u c w 2 0).eval x = a 1 := by
  simp [weightedTriangle_two_zero, H.b_eq_zero]

private theorem not_isRoot_two_zero (H : EulerianEdge a b u c w) (x : ℝ) :
    ¬ (weightedTriangle a b u c w 2 0).IsRoot x := by
  rw [IsRoot.def, H.eval_two_zero]
  exact (H.a_pos 1).ne'

private theorem isRoot_two_one (H : EulerianEdge a b u c w) {x : ℝ} :
    (weightedTriangle a b u c w 2 1).IsRoot x ↔ x = 0 := by
  rw [IsRoot.def, weightedTriangle_two_one, eval_mul, eval_C, eval_X]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (H.u_pos 1).ne', fun h => by rw [h, mul_zero]⟩

private theorem ne_zero_of_lt (H : EulerianEdge a b u c w) {m j : ℕ} (hjm : j < m) :
    weightedTriangle a b u c w m j ≠ 0 := by
  obtain _ | _ | n := m
  · lia
  · obtain rfl : j = 0 := by lia
    simp
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with h | rfl
    · exact leadingCoeff_ne_zero.mp (H.leadingCoeff_weightedTriangle_pos_of_lt h).ne'
    · exact leadingCoeff_ne_zero.mp (H.leadingCoeff_weightedTriangle_last_pos n).ne'

/-- **Abdelli, Regime II.**  On the Eulerian edge every entry `p m j` (`j < m`) of the
weighted triangle has simple real roots. -/
theorem isSimpleRealRooted_weightedTriangle (H : EulerianEdge a b u c w) {m j : ℕ}
    (hjm : j < m) : IsSimpleRealRooted (weightedTriangle a b u c w m j) := by
  obtain _ | _ | _ | n := m
  · lia
  · obtain rfl : j = 0 := by lia
    rw [weightedTriangle_one_zero]
    exact isSimpleRealRooted_of_ordered_roots (d := 0) (r := 0) one_ne_zero (by simp)
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) fun _ hi => absurd hi (Nat.not_lt_zero _)
  · rcases Nat.lt_or_ge j 1 with hj | hj
    · obtain rfl : j = 0 := by lia
      exact isSimpleRealRooted_of_ordered_roots (d := 0) (r := 0) (H.ne_zero_of_lt hjm)
        (H.natDegree_weightedTriangle_of_lt (n := 0) hj).le
        (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) fun _ hi => absurd hi (Nat.not_lt_zero _)
    · obtain rfl : j = 1 := by lia
      exact isSimpleRealRooted_of_ordered_roots (d := 1) (r := 0) (H.ne_zero_of_lt hjm)
        (H.natDegree_weightedTriangle_last 0).le (fun _ _ hij hj => by lia)
        fun _ _ => H.isRoot_two_one.mpr rfl
  · obtain ⟨R, L⟩ := exists_level H n
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with h | rfl
    · exact isSimpleRealRooted_of_ordered_roots (H.ne_zero_of_lt hjm)
        (H.natDegree_mid (n := n) (by lia)).le (L.mono j (by lia)) (L.root j (by lia))
    · exact isSimpleRealRooted_of_ordered_roots (H.ne_zero_of_lt hjm) (H.natDegree_last n).le
        L.mono_last L.root_last

/-- On the Eulerian edge all roots of the triangle entries are nonpositive. -/
theorem weightedTriangle_root_nonpos (H : EulerianEdge a b u c w) {m j : ℕ} (hjm : j < m)
    {x : ℝ} (hx : (weightedTriangle a b u c w m j).IsRoot x) : x ≤ 0 := by
  obtain _ | _ | _ | n := m
  · lia
  · obtain rfl : j = 0 := by lia
    simp at hx
  · rcases Nat.lt_or_ge j 1 with hj | hj
    · obtain rfl : j = 0 := by lia
      exact absurd hx (H.not_isRoot_two_zero x)
    · obtain rfl : j = 1 := by lia
      exact (H.isRoot_two_one.mp hx).le
  · obtain ⟨R, L⟩ := exists_level H n
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with h | rfl
    · obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hx
      calc R j t ≤ R (n + 1) n := (L.mono_le (by lia) ht le_rfl).trans
            (L.le_of_le (by lia) le_rfl le_rfl)
        _ = 0 := L.last_zero (n + 1) (by lia) le_rfl
    · obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot_last H hx
      exact (L.mono_le_last ht le_rfl).trans_eq L.last_last_zero

/-- On the Eulerian edge the roots of the column-`0` entries are negative. -/
theorem weightedTriangle_zero_root_neg (H : EulerianEdge a b u c w) {m : ℕ} {x : ℝ}
    (hx : (weightedTriangle a b u c w m 0).IsRoot x) (hm : m ≠ 0) : x < 0 := by
  obtain _ | _ | _ | n := m
  · exact absurd rfl hm
  · simp at hx
  · exact absurd hx (H.not_isRoot_two_zero x)
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hx
    exact (L.mono_le (by lia) ht le_rfl).trans_lt L.last_neg

/-- **Abdelli, Regime II, within-row interlacing.**  On the Eulerian edge the entries of a row
interlace from left to right: `p m i ≪ p m j` for `i < j < m`. -/
theorem weightedTriangle_strictInterl_of_lt (H : EulerianEdge a b u c w) {m i j : ℕ}
    (hij : i < j) (hjm : j < m) :
    StrictInterl (weightedTriangle a b u c w m i) (weightedTriangle a b u c w m j) := by
  obtain _ | _ | _ | n := m
  · lia
  · lia
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by lia
    exact strictInterl_of_ordered_roots_succ (d := 0) (r := 0) (s := 0)
      (H.ne_zero_of_lt (m := 2) (by lia)) (H.ne_zero_of_lt hjm)
      (H.natDegree_weightedTriangle_of_lt (n := 0) (by lia)).le
      (H.natDegree_weightedTriangle_last 0).le
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ _ hij hj => by lia) (fun _ _ => H.isRoot_two_one.mpr rfl)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) fun _ hi => absurd hi (Nat.not_lt_zero _)
  · obtain ⟨R, L⟩ := exists_level H n
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with h | rfl
    · exact strictInterl_of_ordered_roots (d := n + 1) (H.ne_zero_of_lt (by lia))
        (H.ne_zero_of_lt hjm) (H.natDegree_mid (n := n) (by lia)).le
        (H.natDegree_mid (n := n) (by lia)).le (L.mono i (by lia)) (L.root i (by lia))
        (L.mono j (by lia)) (L.root j (by lia))
        (fun t ht => L.le_of_le hij.le (by lia) (by lia))
        fun t ht => (L.lt_succ (k := j) (l := i) (by lia) (by lia) (by lia)).le
    · refine strictInterl_of_ordered_roots_succ (d := n + 1) (H.ne_zero_of_lt (by lia))
        (H.ne_zero_of_lt hjm) (H.natDegree_mid (n := n) (by lia)).le (H.natDegree_last n).le
        (L.mono i (by lia)) (L.root i (by lia)) L.mono_last L.root_last
        (fun t ht => (L.last_le t (by lia)).trans (L.le_of_le (Nat.zero_le i) (by lia) (by lia)))
        fun t ht => ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · exact (L.lt_last_succ (by lia) ht').le
      · rw [hteq, L.last_last_zero, ← L.last_zero (n + 1) (by lia) le_rfl]
        exact L.le_of_le (by lia) le_rfl le_rfl

/-- **Abdelli's master theorem, Regime II.**  On the Eulerian edge column `0` of the weighted
triangle interlaces from one row to the next: `p m 0 ≪ p (m + 1) 0`.  The interlacing is strict:
the two polynomials share no root (`EulerianEdge.not_isRoot_weightedTriangle_succ_zero`). -/
theorem weightedTriangle_strictInterl_succ (H : EulerianEdge a b u c w) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl (weightedTriangle a b u c w m 0) (weightedTriangle a b u c w (m + 1) 0) := by
  obtain _ | _ | _ | n := m
  · exact absurd rfl hm
  · rw [weightedTriangle_one_zero]
    exact strictInterl_of_ordered_roots (d := 0) (r := 0) (s := 0) one_ne_zero
      (H.ne_zero_of_lt (m := 2) (by lia)) (by simp)
      (H.natDegree_weightedTriangle_of_lt (n := 0) (by lia)).le
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) fun _ hi => absurd hi (by lia)
  · obtain L := level_zero H
    exact strictInterl_of_ordered_roots_succ (d := 0) (r := 0)
      (s := fun _ => -(a 2 * a 1 / (w 2 1 * u 1))) (H.ne_zero_of_lt (m := 2) (by lia))
      (H.ne_zero_of_lt (m := 3) (by lia))
      (H.natDegree_weightedTriangle_of_lt (n := 0) (by lia)).le
      (H.natDegree_weightedTriangle_of_lt (n := 1) (by lia)).le
      (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ _ hij hj => by lia)
      (fun i hi => by simpa using L.root 0 (Nat.zero_le _) i hi)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) fun _ hi => absurd hi (Nat.not_lt_zero _)
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨U, hUR, R', L', rfl⟩ := L.level_succ H
    exact strictInterl_of_ordered_roots_succ (d := n + 1) (H.ne_zero_of_lt (by lia))
      (H.ne_zero_of_lt (by lia)) (H.natDegree_mid (n := n) (by lia)).le
      (H.natDegree_mid (n := n + 1) (by lia)).le (L.mono 0 (by lia)) (L.root 0 (by lia))
      (L'.mono 0 (by lia)) (L'.root 0 (by lia)) (fun i hi => (hUR i (by lia)).1.le)
      fun i hi => (hUR i (by lia)).2.le

/-- On the Eulerian edge consecutive column-`0` entries `p m 0` and `p (m + 1) 0` share no
root. -/
theorem not_isRoot_weightedTriangle_succ_zero (H : EulerianEdge a b u c w) {m : ℕ} {x : ℝ}
    (hx : (weightedTriangle a b u c w m 0).IsRoot x) :
    ¬ (weightedTriangle a b u c w (m + 1) 0).IsRoot x := by
  obtain _ | _ | _ | n := m
  · simp
  · simp at hx
  · exact absurd hx (H.not_isRoot_two_zero x)
  · obtain ⟨R, L⟩ := exists_level H n
    obtain ⟨U, hUR, R', L', rfl⟩ := L.level_succ H
    obtain ⟨t, ht, rfl⟩ := L.exists_eq_of_isRoot H (by lia) hx
    intro hy
    obtain ⟨t', ht', heq⟩ := L'.exists_eq_of_isRoot H (by lia) hy
    rcases le_or_gt t' t with h | h
    · exact absurd heq ((L'.mono_le (by lia) h (by lia)).trans_lt (hUR t ht).1).ne
    · exact absurd heq ((hUR t ht).2.trans_le (L'.mono_le (by lia) (by lia) (by lia))).ne'

end EulerianEdge

end RealRooted.WeightedTriangle
