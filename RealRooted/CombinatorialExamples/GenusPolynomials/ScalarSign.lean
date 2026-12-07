module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The scalar sign lemma for genus recurrences

We formalize Lemma 2.2 of Shi-Mei Ma, *Interlacing of genus polynomials for
iterated 3-wheels and 3-prisms*, arXiv:2612.06072, with arbitrary initial
polynomials. The polynomials are defined by recurrence; their identification
with embedding counts is in the paper and is not formalized.
The two applications concern the GMTW conjecture and Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- Strict diagonal dominance forces the largest absolute value before a
zero to occur immediately before that zero. -/
private theorem max_before_zero {u : ℕ → ℝ} {a b c d : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hu0 : 0 < u 0)
    (hinit : u 0 < max |u 1| |u 2|) (hun : u n = 0)
    (hdom : |a| + |d| + |c| < b)
    (hrec : ∀ j, b * u (j + 1) = a * u (j + 2) + d * u (j + 3) + c * u j) :
    0 < |u (n - 1)| ∧ |u (n - 2)| ≤ |u (n - 1)| := by
  obtain ⟨j, hj, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun k => |u k|)
    ⟨0, Finset.mem_range.mpr (by lia)⟩
  have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
  have h0 := hmax 0 (Finset.mem_range.mpr (by lia))
  have h1 := hmax 1 (Finset.mem_range.mpr (by lia))
  have h2 := hmax 2 (Finset.mem_range.mpr (by lia))
  have hpos : 0 < |u j| := lt_trans hu0 (lt_of_lt_of_le hinit (max_le h1 h2))
  have hj0 : 1 ≤ j := by
    by_contra hj0
    have : j = 0 := by lia
    rw [this, abs_of_pos hu0] at h1 h2
    exact (not_lt_of_ge (max_le h1 h2)) hinit
  have hjlt : j < n := by
    by_contra hjlt
    have : j = n := by lia
    rw [this, hun, abs_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hjlast : j = n - 1 := by
    by_contra hjlast
    have hbound : j + 2 ≤ n := by lia
    have hr := hrec (j - 1)
    have he1 : j - 1 + 1 = j := by lia
    have he2 : j - 1 + 2 = j + 1 := by lia
    have he3 : j - 1 + 3 = j + 2 := by lia
    rw [he1, he2, he3] at hr
    have hb : 0 < b := lt_of_le_of_lt (by positivity) hdom
    have hineq : b * |u j| ≤
        |a| * |u (j + 1)| + |d| * |u (j + 2)| + |c| * |u (j - 1)| := by
      calc
        b * |u j| = |b * u j| := by rw [abs_mul, abs_of_pos hb]
        _ = |a * u (j + 1) + d * u (j + 2) + c * u (j - 1)| := congrArg abs hr
        _ ≤ |a * u (j + 1) + d * u (j + 2)| + |c * u (j - 1)| := abs_add_le _ _
        _ ≤ |a * u (j + 1)| + |d * u (j + 2)| + |c * u (j - 1)| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by simp only [abs_mul]
    have hm1 := hmax (j + 1) (Finset.mem_range.mpr (by lia))
    have hm2 := hmax (j + 2) (Finset.mem_range.mpr (by lia))
    have hm0 := hmax (j - 1) (Finset.mem_range.mpr (by lia))
    have ha := mul_le_mul_of_nonneg_left hm1 (abs_nonneg a)
    have hd := mul_le_mul_of_nonneg_left hm2 (abs_nonneg d)
    have hc := mul_le_mul_of_nonneg_left hm0 (abs_nonneg c)
    have hstrict := mul_lt_mul_of_pos_right hdom hpos
    nlinarith only [hineq, ha, hd, hc, hstrict]
  subst j
  exact ⟨hpos, hmax (n - 2) (Finset.mem_range.mpr (by lia))⟩

/-- The diagonal-dominance estimate used after scaling by `(-6s)^j`. -/
theorem scalar_diagonal_dominance {s : ℝ} (hs : s < 0) :
    |1 + 144 * s| + |6 * s| + |-162 * s * (1 - 11 * s)| <
      9 * (2 - 29 * s + 306 * s ^ 2) := by
  have hc : 0 < -162 * s * (1 - 11 * s) := by
    have : 0 < 1 - 11 * s := by linarith
    exact mul_pos (by linarith) this
  rw [abs_of_neg (by linarith : 6 * s < 0), abs_of_pos hc]
  have hab : |1 + 144 * s| ≤ 1 - 144 * s := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [sq_nonneg (s + (17 / 648 : ℝ))]

/-- Lemma 2.2: at a negative zero, the two neighboring values have opposite
signs. The initial polynomials remain arbitrary. -/
theorem eval_mul_eval_neg_of_recurrence {F : ℕ → ℝ[X]} {s : ℝ} {n : ℕ}
    (hrec : ∀ j, F (j + 3) = (1 + 144 * X) * F (j + 2) +
      54 * X * (2 - 29 * X + 306 * X ^ 2) * F (j + 1) -
      5832 * X ^ 3 * (1 - 11 * X) * F j)
    (hs : s < 0) (h0 : 0 < (F 0).eval s)
    (hinit : (F 0).eval s <
      max (|(F 1).eval s| / (-6 * s)) (|(F 2).eval s| / (36 * s ^ 2)))
    (hn : 2 ≤ n) (hroot : (F n).IsRoot s) :
    (F (n - 1)).eval s * (F (n + 1)).eval s < 0 := by
  let u : ℕ → ℝ := fun j => (F j).eval s / (-6 * s) ^ j
  let b := 9 * (2 - 29 * s + 306 * s ^ 2)
  let c := -162 * s * (1 - 11 * s)
  have ht : 0 < -6 * s := by linarith
  have ht0 : -6 * s ≠ 0 := ne_of_gt ht
  have hu : ∀ j, (F j).eval s = (-6 * s) ^ j * u j := by
    intro j
    dsimp [u]
    exact (mul_div_cancel₀ _ (pow_ne_zero j ht0)).symm
  have hscaled : ∀ j, b * u (j + 1) =
      (1 + 144 * s) * u (j + 2) + (6 * s) * u (j + 3) + c * u j := by
    intro j
    have hv := congrArg (Polynomial.eval s) (hrec j)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one, eval_X] at hv
    rw [hu (j + 3), hu (j + 2), hu (j + 1), hu j] at hv
    simp only [pow_add, pow_one] at hv
    have hz : (-6 * s) ^ j * (36 * s ^ 2) *
        (b * u (j + 1) - ((1 + 144 * s) * u (j + 2) +
          6 * s * u (j + 3) + c * u j)) = 0 := by
      dsimp [b, c]
      linear_combination hv
    have hnz : (-6 * s) ^ j * (36 * s ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j ht0) (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (ne_of_lt hs)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hnz)
  have hun : u n = 0 := by simp [u, hroot.eq_zero]
  have hu0 : 0 < u 0 := by simpa [u] using h0
  have hui : u 0 < max |u 1| |u 2| := by
    have hsq : (-6 * s) ^ 2 = 36 * s ^ 2 := by ring
    simpa only [u, pow_zero, div_one, abs_div, pow_one, abs_of_pos ht, hsq,
      abs_of_pos (show 0 < 36 * s ^ 2 from mul_pos (by norm_num) (sq_pos_of_neg hs))] using hinit
  obtain ⟨hpos, hbound⟩ := max_before_zero hn hu0 hui hun
    (scalar_diagonal_dominance hs) hscaled
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (by linarith) (by linarith)
  have hbc : c < b := by
    have := scalar_diagonal_dominance hs
    rw [abs_of_pos hc] at this
    dsimp [b]
    linarith [abs_nonneg (1 + 144 * s), abs_nonneg (6 * s)]
  have hr := hscaled (n - 2)
  have he1 : n - 2 + 1 = n - 1 := by lia
  have he2 : n - 2 + 2 = n := by lia
  have he3 : n - 2 + 3 = n + 1 := by lia
  rw [he1, he2, he3, hun, mul_zero, zero_add] at hr
  have hsq : 0 < (u (n - 1)) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hpos)
  have hprod : u (n - 2) * u (n - 1) ≤ (u (n - 1)) ^ 2 := by
    calc
      _ ≤ |u (n - 2) * u (n - 1)| := le_abs_self _
      _ = |u (n - 2)| * |u (n - 1)| := abs_mul _ _
      _ ≤ |u (n - 1)| * |u (n - 1)| :=
        mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
      _ = _ := by rw [← sq, sq_abs]
  have hstrict := mul_lt_mul_of_pos_right hbc hsq
  have hle := mul_le_mul_of_nonneg_left hprod hc.le
  have hm := congrArg (fun x => x * u (n - 1)) hr
  have hop : u (n - 1) * u (n + 1) < 0 := by
    have hneg : 6 * s < 0 := by linarith
    have hpositive : 0 < (6 * s) * (u (n - 1) * u (n + 1)) := by
      nlinarith only [hstrict, hle, hm]
    rcases mul_pos_iff.mp hpositive with h | h
    · linarith [h.1]
    · exact h.2
  rw [hu (n - 1), hu (n + 1)]
  have := mul_neg_of_pos_of_neg (mul_pos (pow_pos ht (n - 1)) (pow_pos ht (n + 1))) hop
  nlinarith only [this]

end RealRooted.GenusPolynomials
