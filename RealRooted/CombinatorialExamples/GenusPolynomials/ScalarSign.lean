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
  have hm : ∀ k, k ≤ n → |u k| ≤ |u j| := fun k hk =>
    hmax k (Finset.mem_range.mpr (by lia))
  have hpos : 0 < |u j| :=
    hu0.trans (hinit.trans_le (max_le (hm 1 (by lia)) (hm 2 (by lia))))
  have hj0 : j ≠ 0 := by
    rintro rfl
    have := hinit.trans_le (max_le (hm 1 (by lia)) (hm 2 (by lia)))
    rw [abs_of_pos hu0] at this
    exact this.false
  have hjn : j ≠ n := by rintro rfl; rw [hun, abs_zero] at hpos; exact hpos.false
  have hjle := Finset.mem_range.mp hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
  have hjlast : i + 1 = n - 1 := by
    by_contra hne
    have h := (abs_add_le (a * u (i + 2) + d * u (i + 3)) (c * u i)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    simp only [← hrec i, abs_mul,
      abs_of_pos (lt_of_le_of_lt (by positivity) hdom : 0 < b)] at h
    nlinarith [mul_le_mul_of_nonneg_left (hm (i + 2) (by lia)) (abs_nonneg a),
      mul_le_mul_of_nonneg_left (hm (i + 3) (by lia)) (abs_nonneg d),
      mul_le_mul_of_nonneg_left (hm i (by lia)) (abs_nonneg c),
      mul_lt_mul_of_pos_right hdom hpos]
  rw [hjlast] at hpos hm
  exact ⟨hpos, hm (n - 2) (by lia)⟩

/-- The diagonal-dominance estimate used after scaling by `(-6s)^j`. -/
theorem scalar_diagonal_dominance {s : ℝ} (hs : s < 0) :
    |1 + 144 * s| + |6 * s| + |-162 * s * (1 - 11 * s)| <
      9 * (2 - 29 * s + 306 * s ^ 2) := by
  rw [abs_of_neg (by linarith : 6 * s < 0),
    abs_of_pos (mul_pos (by linarith : 0 < -162 * s) (by linarith : 0 < 1 - 11 * s)),
    ← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt, abs_lt]
  constructor <;> nlinarith [sq_nonneg (s + (17 / 648 : ℝ))]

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
  have hu : ∀ j, (F j).eval s = (-6 * s) ^ j * u j := fun j =>
    (mul_div_cancel₀ _ (pow_ne_zero j ht0)).symm
  have hscaled : ∀ j, b * u (j + 1) =
      (1 + 144 * s) * u (j + 2) + (6 * s) * u (j + 3) + c * u j := by
    intro j
    have hv := congrArg (Polynomial.eval s) (hrec j)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one, eval_X] at hv
    rw [hu (j + 3), hu (j + 2), hu (j + 1), hu j] at hv
    simp only [pow_add, pow_one] at hv
    have hnz : (-6 * s) ^ j * (36 * s ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j ht0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs.ne))
    exact mul_left_cancel₀ hnz (by dsimp [b, c]; linear_combination hv)
  have hun : u n = 0 := by simp [u, hroot.eq_zero]
  have hu0 : 0 < u 0 := by simpa [u] using h0
  have hui : u 0 < max |u 1| |u 2| := by
    have hsq : (-6 * s) ^ 2 = 36 * s ^ 2 := by ring
    simpa only [u, pow_zero, div_one, abs_div, pow_one, abs_of_pos ht, hsq,
      abs_of_pos (show 0 < 36 * s ^ 2 from mul_pos (by norm_num) (sq_pos_of_neg hs))] using hinit
  obtain ⟨hpos, hbound⟩ := max_before_zero hn hu0 hui hun
    (scalar_diagonal_dominance hs) hscaled
  have hc : 0 < c := mul_pos (by linarith) (by linarith)
  have hbc : c < b := by
    have := scalar_diagonal_dominance hs
    rw [abs_of_pos hc] at this
    dsimp [b]
    linarith [abs_nonneg (1 + 144 * s), abs_nonneg (6 * s)]
  have hr := hscaled (n - 2)
  have hr : b * u (n - 1) = 6 * s * u (n + 1) + c * u (n - 2) := by
    simpa only [show n - 2 + 1 = n - 1 by lia, Nat.sub_add_cancel hn,
      show n - 2 + 3 = n + 1 by lia, hun, mul_zero, zero_add] using hr
  have hsq : 0 < (u (n - 1)) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hpos)
  have hprod : u (n - 2) * u (n - 1) ≤ (u (n - 1)) ^ 2 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (by
      rw [← sq_abs (u (n - 1)), sq]; exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)))
  have hstrict := mul_lt_mul_of_pos_right hbc hsq
  have hle := mul_le_mul_of_nonneg_left hprod hc.le
  have hm := congrArg (fun x => x * u (n - 1)) hr
  have hop : u (n - 1) * u (n + 1) < 0 := neg_of_mul_pos_right
    (by nlinarith only [hstrict, hle, hm] : 0 < (6 * s) * (u (n - 1) * u (n + 1)))
    (by linarith)
  rw [hu (n - 1), hu (n + 1)]
  have := mul_neg_of_pos_of_neg (mul_pos (pow_pos ht (n - 1)) (pow_pos ht (n + 1))) hop
  nlinarith only [this]

end RealRooted.GenusPolynomials
