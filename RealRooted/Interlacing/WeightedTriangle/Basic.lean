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

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Eulerian-type triangles

For real parameter sequences `a b u c : ℕ → ℝ` and weights `w : ℕ → ℕ → ℝ`, the triangle
`weightedTriangle a b u c w m j` (rows `m ≥ 1`, entries `0 ≤ j < m`) is defined by
`p 1 0 = 1` and, for `m ≥ 1`,
```
p (m+1) 0 = (a m + b m X) p m 0 + ∑_{1 ≤ k < m} w m k p m k,
p (m+1) j = X (u m p m 0 + c m ∑_{1 ≤ k < j} w m k p m k) + ∑_{j ≤ k < m} w m k p m k,
```
for `1 ≤ j ≤ m`; entries with `j ≥ m` vanish.  The constant choices of the parameters give
the classical, binomial, type B and colored Eulerian polynomials and their `q`-analogues in
column `0`.

This file contains the definition, the three difference identities
(`weightedTriangle_sub_succ_one`, `weightedTriangle_sub_succ`, `weightedTriangle_succ_self`)
and a coefficient recurrence giving the values at `0`, the linear coefficients, the degree bound
`m - 1` and the positivity of the coefficient of `X ^ (m - 1)`.

Port of Khaled Abdelli's formalization (MIT license), 1khvled/symcat-open-problems @ 4c14afa,
directory `eulerian-master-interlacing` (`pRaw` and its difference identities).  The degree,
evaluation and derivative facts there are replaced here by one coefficient recurrence.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted

/-- The weighted Eulerian-type triangle of Abdelli: row `m` has the entries `j < m`, with
`p 1 0 = 1`, `p (m+1) 0 = (a m + b m X) p m 0 + ∑_{1 ≤ k < m} w m k p m k` and, for
`1 ≤ j ≤ m`, `p (m+1) j = X (u m p m 0 + c m ∑_{1 ≤ k < j} w m k p m k) +
∑_{j ≤ k < m} w m k p m k`. -/
def weightedTriangle (a b u c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ[X]
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | m + 2, 0 =>
      (C (a (m + 1)) + C (b (m + 1)) * X) * weightedTriangle a b u c w (m + 1) 0 +
        ∑ k ∈ Ico 1 (m + 1), C (w (m + 1) k) * weightedTriangle a b u c w (m + 1) k
  | m + 2, j + 1 =>
      if j + 1 ≤ m + 1 then
        X * (C (u (m + 1)) * weightedTriangle a b u c w (m + 1) 0 +
            C (c (m + 1)) * ∑ k ∈ Ico 1 (j + 1),
              C (w (m + 1) k) * weightedTriangle a b u c w (m + 1) k) +
          ∑ k ∈ Ico (j + 1) (m + 1), C (w (m + 1) k) * weightedTriangle a b u c w (m + 1) k
      else 0

variable {a b u c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

/-- Row `0` is empty. -/
@[simp] theorem weightedTriangle_zero_left (j : ℕ) : weightedTriangle a b u c w 0 j = 0 := by
  rw [weightedTriangle]

/-- The initial entry `p 1 0 = 1`. -/
@[simp] theorem weightedTriangle_one_zero : weightedTriangle a b u c w 1 0 = 1 := by
  rw [weightedTriangle]

/-- Entries outside the triangle vanish. -/
theorem weightedTriangle_eq_zero_of_le {m j : ℕ} (h : m ≤ j) :
    weightedTriangle a b u c w m j = 0 := by
  obtain _ | _ | m := m
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
    simp only [weightedTriangle, show ¬ j + 1 ≤ m + 1 by lia, ↓reduceIte]

/-- The recurrence for column `0`. -/
theorem weightedTriangle_succ_zero {m : ℕ} (hm : m ≠ 0) :
    weightedTriangle a b u c w (m + 1) 0 =
      (C (a m) + C (b m) * X) * weightedTriangle a b u c w m 0 +
        ∑ k ∈ Ico 1 m, C (w m k) * weightedTriangle a b u c w m k := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
  rfl

/-- The recurrence for the columns `1 ≤ j ≤ m`. -/
theorem weightedTriangle_succ_of_le {m j : ℕ} (hj : j ≠ 0) (hjm : j ≤ m) :
    weightedTriangle a b u c w (m + 1) j =
      X * (C (u m) * weightedTriangle a b u c w m 0 +
          C (c m) * ∑ k ∈ Ico 1 j, C (w m k) * weightedTriangle a b u c w m k) +
        ∑ k ∈ Ico j m, C (w m k) * weightedTriangle a b u c w m k := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
  simp only [weightedTriangle, hjm, ↓reduceIte]

/-- Row `2`, column `0`: `a 1 + b 1 X`. -/
theorem weightedTriangle_two_zero :
    weightedTriangle a b u c w 2 0 = C (a 1) + C (b 1) * X := by
  rw [weightedTriangle_succ_zero one_ne_zero]
  simp

/-- Row `2`, column `1`: `u 1 X`. -/
theorem weightedTriangle_two_one :
    weightedTriangle a b u c w 2 1 = C (u 1) * X := by
  rw [weightedTriangle_succ_of_le one_ne_zero le_rfl]
  simp only [weightedTriangle_one_zero, Ico_self, sum_empty, mul_zero, add_zero]
  ring

/-- First difference identity:
`p (m+1) 0 - p (m+1) 1 = (a m + (b m - u m) X) p m 0`. -/
theorem weightedTriangle_sub_succ_one {m : ℕ} (hm : m ≠ 0) :
    weightedTriangle a b u c w (m + 1) 0 - weightedTriangle a b u c w (m + 1) 1 =
      (C (a m) + C (b m - u m) * X) * weightedTriangle a b u c w m 0 := by
  rw [weightedTriangle_succ_zero hm, weightedTriangle_succ_of_le one_ne_zero (by lia)]
  simp only [Ico_self, sum_empty, mul_zero, add_zero, map_sub]
  ring

/-- Second difference identity:
`p (m+1) j - p (m+1) (j+1) = (1 - c m X) w m j p m j` for `1 ≤ j < m`. -/
theorem weightedTriangle_sub_succ {m j : ℕ} (hj : j ≠ 0) (hjm : j < m) :
    weightedTriangle a b u c w (m + 1) j - weightedTriangle a b u c w (m + 1) (j + 1) =
      (1 - C (c m) * X) * C (w m j) * weightedTriangle a b u c w m j := by
  rw [weightedTriangle_succ_of_le hj hjm.le, weightedTriangle_succ_of_le (by lia) hjm,
    sum_Ico_succ_top (by lia : 1 ≤ j), sum_eq_sum_Ico_succ_bot hjm]
  ring

/-- Third difference identity:
`p (m+1) m = c m X p (m+1) 0 + X ((u m - c m a m) - c m b m X) p m 0`. -/
theorem weightedTriangle_succ_self {m : ℕ} (hm : m ≠ 0) :
    weightedTriangle a b u c w (m + 1) m =
      C (c m) * X * weightedTriangle a b u c w (m + 1) 0 +
        X * (C (u m - c m * a m) - C (c m * b m) * X) * weightedTriangle a b u c w m 0 := by
  rw [weightedTriangle_succ_of_le hm le_rfl, weightedTriangle_succ_zero hm]
  simp only [Ico_self, sum_empty, add_zero, map_sub, map_mul]
  ring

/-! ### Coefficients -/

/-- Coefficient recurrence for column `0`. -/
theorem coeff_weightedTriangle_succ_zero {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    (weightedTriangle a b u c w (m + 1) 0).coeff (N + 1) =
      a m * (weightedTriangle a b u c w m 0).coeff (N + 1) +
        b m * (weightedTriangle a b u c w m 0).coeff N +
        ∑ k ∈ Ico 1 m, w m k * (weightedTriangle a b u c w m k).coeff (N + 1) := by
  rw [weightedTriangle_succ_zero hm, coeff_add, add_mul, coeff_add, coeff_C_mul, mul_assoc,
    coeff_C_mul, coeff_X_mul, finsetSum_coeff]
  simp only [coeff_C_mul]

/-- Constant-coefficient recurrence for column `0`. -/
theorem coeff_zero_weightedTriangle_succ_zero {m : ℕ} (hm : m ≠ 0) :
    (weightedTriangle a b u c w (m + 1) 0).coeff 0 =
      a m * (weightedTriangle a b u c w m 0).coeff 0 +
        ∑ k ∈ Ico 1 m, w m k * (weightedTriangle a b u c w m k).coeff 0 := by
  rw [weightedTriangle_succ_zero hm, coeff_add, add_mul, coeff_add, coeff_C_mul, mul_assoc,
    coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero, finsetSum_coeff]
  simp only [coeff_C_mul]

/-- Coefficient recurrence for the columns `1 ≤ j ≤ m`. -/
theorem coeff_weightedTriangle_succ_of_le {m j : ℕ} (hj : j ≠ 0) (hjm : j ≤ m) (N : ℕ) :
    (weightedTriangle a b u c w (m + 1) j).coeff (N + 1) =
      u m * (weightedTriangle a b u c w m 0).coeff N +
        c m * ∑ k ∈ Ico 1 j, w m k * (weightedTriangle a b u c w m k).coeff N +
        ∑ k ∈ Ico j m, w m k * (weightedTriangle a b u c w m k).coeff (N + 1) := by
  rw [weightedTriangle_succ_of_le hj hjm, coeff_add, coeff_X_mul, coeff_add, coeff_C_mul,
    coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul]

/-- Constant-coefficient recurrence for the columns `1 ≤ j ≤ m`. -/
theorem coeff_zero_weightedTriangle_succ_of_le {m j : ℕ} (hj : j ≠ 0) (hjm : j ≤ m) :
    (weightedTriangle a b u c w (m + 1) j).coeff 0 =
      ∑ k ∈ Ico j m, w m k * (weightedTriangle a b u c w m k).coeff 0 := by
  rw [weightedTriangle_succ_of_le hj hjm, coeff_add, coeff_X_mul_zero, zero_add,
    finsetSum_coeff]
  simp only [coeff_C_mul]

/-- Every column `j ≠ 0` vanishes at `0`. -/
theorem coeff_zero_weightedTriangle_of_ne_zero {m j : ℕ} (hj : j ≠ 0) :
    (weightedTriangle a b u c w m j).coeff 0 = 0 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m j with h | h
    · rw [weightedTriangle_eq_zero_of_le (by lia), coeff_zero]
    · rw [coeff_zero_weightedTriangle_succ_of_le hj h]
      refine sum_eq_zero fun k hk => ?_
      rw [ih (by have := (mem_Ico.mp hk).1; lia), mul_zero]

/-- Column `0` is positive at `0` when every `a m` is positive. -/
theorem coeff_zero_weightedTriangle_zero_pos (ha : ∀ m, 0 < a m) {m : ℕ} (hm : m ≠ 0) :
    0 < (weightedTriangle a b u c w m 0).coeff 0 := by
  induction m with
  | zero => exact absurd rfl hm
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · rw [coeff_zero_weightedTriangle_succ_zero hm'.ne', sum_eq_zero fun k hk => by
        rw [coeff_zero_weightedTriangle_of_ne_zero (by have := (mem_Ico.mp hk).1; lia),
          mul_zero], add_zero]
      exact mul_pos (ha m) (ih hm'.ne')

/-- The columns `1 ≤ j < m` have a positive linear coefficient (they vanish simply at `0`). -/
theorem coeff_one_weightedTriangle_pos (ha : ∀ m, 0 < a m) (hu : ∀ m, 0 < u m)
    (hw : ∀ m k, 0 ≤ w m k) {m j : ℕ} (hj : j ≠ 0) (hjm : j < m) :
    0 < (weightedTriangle a b u c w m j).coeff 1 := by
  induction m generalizing j with
  | zero => lia
  | succ m ih =>
    have h := coeff_weightedTriangle_succ_of_le (a := a) (b := b) (u := u) (c := c) (w := w)
      (m := m) hj (by lia) 0
    rw [zero_add] at h
    rw [h, sum_eq_zero (s := Ico 1 j) fun k hk => by
      rw [coeff_zero_weightedTriangle_of_ne_zero (by have := (mem_Ico.mp hk).1; lia),
        mul_zero], mul_zero, add_zero]
    have h0 : 0 < u m * (weightedTriangle a b u c w m 0).coeff 0 :=
      mul_pos (hu m) (coeff_zero_weightedTriangle_zero_pos ha (by lia))
    have h1 : 0 ≤ ∑ k ∈ Ico j m, w m k * (weightedTriangle a b u c w m k).coeff 1 := by
      refine sum_nonneg fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
      exact mul_nonneg (hw m k) (ih (j := k) (by lia) hk2).le
    linarith

/-- Row `m` has degree at most `m - 1`. -/
theorem natDegree_weightedTriangle_le (m j : ℕ) :
    (weightedTriangle a b u c w m j).natDegree ≤ m - 1 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m j with h | h
    · rw [weightedTriangle_eq_zero_of_le (by lia), natDegree_zero]
      exact Nat.zero_le _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl : j = 0 := by lia
      simp
    have hz : ∀ k N, m - 1 < N → (weightedTriangle a b u c w m k).coeff N = 0 :=
      fun k N hN => coeff_eq_zero_of_natDegree_lt ((ih k).trans_lt hN)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by lia⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_weightedTriangle_succ_zero hm.ne', hz 0 _ (by lia), hz 0 _ (by lia),
        sum_eq_zero fun k _ => by rw [hz k _ (by lia), mul_zero]]
      ring
    · rw [coeff_weightedTriangle_succ_of_le hj.ne' h, hz 0 _ (by lia),
        sum_eq_zero fun k _ => by rw [hz k _ (by lia), mul_zero],
        sum_eq_zero fun k _ => by rw [hz k _ (by lia), mul_zero]]
      ring

/-- The coefficient of `X ^ (m - 1)` is positive in every entry of row `m` when the `b m` and
`u m` are positive and the `c m` and weights are nonnegative. -/
theorem coeff_weightedTriangle_pred_pos (hb : ∀ m, 0 < b m) (hu : ∀ m, 0 < u m)
    (hc : ∀ m, 0 ≤ c m) (hw : ∀ m k, 0 ≤ w m k) {m j : ℕ} (hjm : j < m) :
    0 < (weightedTriangle a b u c w m j).coeff (m - 1) := by
  induction m generalizing j with
  | zero => lia
  | succ m ih =>
    obtain _ | m := m
    · obtain rfl : j = 0 := by lia
      simp
    have hz : ∀ k, (weightedTriangle a b u c w (m + 1) k).coeff (m + 1) = 0 := fun k =>
      coeff_eq_zero_of_natDegree_lt ((natDegree_weightedTriangle_le (m + 1) k).trans_lt
        (by lia))
    have ih' : ∀ k < m + 1, 0 < (weightedTriangle a b u c w (m + 1) k).coeff m := fun k hk => by
      simpa using ih hk
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_weightedTriangle_succ_zero (by lia), hz 0,
        sum_eq_zero fun k _ => by rw [hz k, mul_zero]]
      simpa using mul_pos (hb (m + 1)) (ih' 0 (by lia))
    · rw [coeff_weightedTriangle_succ_of_le hj.ne' (by lia),
        sum_eq_zero (s := Ico j (m + 1)) fun k _ => by rw [hz k, mul_zero], add_zero]
      have h0 := mul_pos (hu (m + 1)) (ih' 0 (by lia))
      have h1 : 0 ≤ c (m + 1) * ∑ k ∈ Ico 1 j,
          w (m + 1) k * (weightedTriangle a b u c w (m + 1) k).coeff m :=
        mul_nonneg (hc _) (sum_nonneg fun k hk => mul_nonneg (hw _ _)
          (ih' k (by have := (mem_Ico.mp hk).2; lia)).le)
      linarith

/-- With nonnegative parameters every coefficient of the triangle is nonnegative. -/
theorem coeff_weightedTriangle_nonneg (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    (hu : ∀ m, 0 ≤ u m) (hc : ∀ m, 0 ≤ c m) (hw : ∀ m k, 0 ≤ w m k) (m j N : ℕ) :
    0 ≤ (weightedTriangle a b u c w m j).coeff N := by
  induction m generalizing j N with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [weightedTriangle_one_zero, coeff_one]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · rw [weightedTriangle_eq_zero_of_le (by lia), coeff_zero]
    have hsum : ∀ (s : Finset ℕ) (M : ℕ),
        0 ≤ ∑ k ∈ s, w m k * (weightedTriangle a b u c w m k).coeff M :=
      fun s M => sum_nonneg fun k _ => mul_nonneg (hw m k) (ih k M)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · cases N with
      | zero =>
        rw [coeff_zero_weightedTriangle_succ_zero hm.ne']
        exact add_nonneg (mul_nonneg (ha m) (ih 0 0)) (hsum _ _)
      | succ N =>
        rw [coeff_weightedTriangle_succ_zero hm.ne']
        exact add_nonneg (add_nonneg (mul_nonneg (ha m) (ih 0 _)) (mul_nonneg (hb m) (ih 0 _)))
          (hsum _ _)
    rcases le_or_gt j m with hjm | hjm
    · cases N with
      | zero =>
        rw [coeff_zero_weightedTriangle_succ_of_le hj.ne' hjm]
        exact hsum _ _
      | succ N =>
        rw [coeff_weightedTriangle_succ_of_le hj.ne' hjm]
        exact add_nonneg (add_nonneg (mul_nonneg (hu m) (ih 0 _)) (mul_nonneg (hc m) (hsum _ _)))
          (hsum _ _)
    · rw [weightedTriangle_eq_zero_of_le (by lia), coeff_zero]

end RealRooted
