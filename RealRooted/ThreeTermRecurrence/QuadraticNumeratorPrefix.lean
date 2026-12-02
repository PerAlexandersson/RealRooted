module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorTrigonometric
public import RealRooted.SimpleRoots
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# No bounded prefix test at order two

The explicit numerator in issue #2687 has simple real-rooted rows through
any prescribed index. The proof uses a Chebyshev sign grid with an extra
half-grid point, uniformly for `0 < ε ≤ 1 / m²`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The perturbed row has simple roots in `(-2, 2)` throughout the explicit prefix range. -/
theorem isSimpleRealRooted_of_prefix_bound {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : 2 ≤ m) (hbound : ε ≤ 1 / (m : ℝ) ^ 2) :
    IsSimpleRealRooted (polynomial 1 2 (1 + ε) m) ∧
      ∀ r ∈ (polynomial 1 2 (1 + ε) m).roots, -2 < r ∧ r < 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by lia)
  let θ : Fin (m + 1) → ℝ := fun i =>
    if i.val = 0 then 0 else if i.val = 1 then Real.pi / (2 * m)
    else ((i.val - 1 : ℕ) : ℝ) * Real.pi / m
  let x : Fin (m + 1) → ℝ := fun i => -2 * Real.cos (θ i)
  have hθrange (i : Fin (m + 1)) : 0 ≤ θ i ∧ θ i < Real.pi := by
    by_cases h0 : i.val = 0
    · simp [θ, h0, Real.pi_pos]
    by_cases h1 : i.val = 1
    · simp only [θ, h1, Nat.one_ne_zero, ite_false, ite_true]
      constructor
      · positivity
      · apply (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
        have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [Real.pi_pos]
    · simp only [θ, h0, h1, ite_false]
      constructor
      · positivity
      · apply (div_lt_iff₀ hmpos).2
        have hi : i.val - 1 < m := by have := i.isLt; lia
        have hireal : ((i.val - 1 : ℕ) : ℝ) < m := by exact_mod_cast hi
        simpa only [mul_comm (m : ℝ)] using mul_lt_mul_of_pos_right hireal Real.pi_pos
  have hθpos (i : Fin (m + 1)) (hi : 0 < i.val) : 0 < θ i := by
    have h0 : i.val ≠ 0 := by lia
    by_cases h1 : i.val = 1
    · simp only [θ, h1, Nat.one_ne_zero, ite_false, ite_true]
      exact div_pos Real.pi_pos (mul_pos (by norm_num) hmpos)
    · simp only [θ, h0, h1, ite_false]
      have hi' : 0 < i.val - 1 := by lia
      positivity
  have hθmono : StrictMono θ := by
    intro i j hij
    have hijval : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · simpa only [θ, hi0, ite_true] using hθpos j (by lia)
    have hj0 : j.val ≠ 0 := by lia
    have hj1 : j.val ≠ 1 := by lia
    by_cases hi1 : i.val = 1
    · simp only [θ, hi1, hj0, hj1, Nat.one_ne_zero, ite_false, ite_true]
      rw [show Real.pi / (2 * (m : ℝ)) = (1 / 2) * Real.pi / m by ring]
      apply div_lt_div_of_pos_right _ hmpos
      have hjlarge : (1 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia)
      have he := mul_le_mul_of_nonneg_right hjlarge Real.pi_pos.le
      linarith [Real.pi_pos]
    · simp only [θ, hi0, hi1, hj0, hj1, ite_false]
      apply div_lt_div_of_pos_right _ hmpos
      apply mul_lt_mul_of_pos_right _ Real.pi_pos
      exact_mod_cast (show i.val - 1 < j.val - 1 by lia)
  have hx : StrictMono x := by
    intro i j hij
    have he := Real.cos_lt_cos_of_nonneg_of_le_pi
      (hθrange i).1 (hθrange j).2.le (hθmono hij)
    dsimp [x]
    linarith
  have hpow (k : ℕ) : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hsign (i : Fin (m + 1)) :
      0 < (-1 : ℝ) ^ i.val *
        ((-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval (x i)) := by
    by_cases hi0 : i.val = 0
    · simp only [x, θ, hi0, ite_true, Real.cos_zero, mul_one, pow_zero, one_mul]
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
      have hmshape : m = n + 2 := by lia
      rw [hmshape, eval_neg_two]
      simp only [← mul_assoc, hpow, one_mul]
      positivity
    by_cases hi1 : i.val = 1
    · simp only [x, θ, hi1, Nat.one_ne_zero, ite_false, ite_true, pow_one, neg_one_mul]
      exact neg_pos.2 (eval_neg_cos_half_grid_neg hε hm hbound)
    · have hj : 0 < i.val - 1 := by lia
      have hjm : i.val - 1 < m := by have := i.isLt; lia
      simp only [x, θ, hi0, hi1, ite_false]
      rw [eval_neg_cos_grid ε (by lia : 0 < m) hj hjm,
        show i.val - 1 + 1 = i.val by lia]
      rw [mul_comm ε, ← mul_assoc, hpow, one_mul]
      exact hε
  have hchanges (i : Fin m) :
      (polynomial 1 2 (1 + ε) m).eval (x i.castSucc) *
        (polynomial 1 2 (1 + ε) m).eval (x i.succ) < 0 := by
    have he := mul_pos (hsign i.castSucc) (hsign i.succ)
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at he
    rcases neg_one_pow_eq_or ℝ m with hm | hm <;>
      rcases neg_one_pow_eq_or ℝ i.val with hi | hi <;>
      simp only [hm, hi, one_mul, neg_mul, mul_neg, neg_neg, mul_one] at he <;> nlinarith
  obtain ⟨_, hsplits, hnodup, hroots⟩ :=
    splits_nodup_roots_of_strict_sign_changes
      (isMonicOfDegree 1 2 (1 + ε) m).monic.ne_zero
      (isMonicOfDegree 1 2 (1 + ε) m).natDegree_eq.le x hx hchanges
  refine ⟨⟨(isMonicOfDegree 1 2 (1 + ε) m).monic.ne_zero, hsplits,
    HasSimpleRoots.of_roots_nodup (isMonicOfDegree 1 2 (1 + ε) m).monic.ne_zero hnodup⟩, ?_⟩
  intro r hr
  have hloc := hroots r hr
  have hx0 : x 0 = -2 := by simp [x, θ]
  have hxlast : x (Fin.last m) < 2 := by
    have he := Real.cos_lt_cos_of_nonneg_of_le_pi
      (hθrange (Fin.last m)).1 (by rfl : Real.pi ≤ Real.pi)
      (hθrange (Fin.last m)).2
    rw [Real.cos_pi] at he
    dsimp [x]
    linarith
  exact ⟨by simpa only [hx0] using hloc.1, hloc.2.trans hxlast⟩

/-- The explicit perturbation `1 / N²` has a simple real-rooted prefix of arbitrary length. -/
theorem isSimpleRealRooted_prefix {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hnN : n ≤ N) :
    IsSimpleRealRooted (polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by lia)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · refine ⟨(isMonicOfDegree 1 2 (1 + 1 / (N : ℝ) ^ 2) 1).monic.ne_zero,
      Splits.of_natDegree_le_one (by simp), ?_⟩
    exact hasSimpleRoots_of_natDegree_le_one
      (isMonicOfDegree 1 2 (1 + 1 / (N : ℝ) ^ 2) 1).monic.ne_zero (by simp)
  · apply (isSimpleRealRooted_of_prefix_bound (by positivity) (by lia) ?_).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n ^ 2)
    have hnNreal : (n : ℝ) ≤ N := by exact_mod_cast hnN
    nlinarith

/-- Nonlinear rows in the explicit prefix have all their roots in `(-2, 2)`. -/
theorem roots_prefix {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) (hnN : n ≤ N) :
    ∀ r ∈ (polynomial 1 2 (1 + 1 / (N : ℝ) ^ 2) n).roots, -2 < r ∧ r < 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by lia)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  apply (isSimpleRealRooted_of_prefix_bound (by positivity) hn ?_).2
  apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n ^ 2)
  have hnNreal : (n : ℝ) ≤ N := by exact_mod_cast hnN
  nlinarith

end RealRooted.QuadraticNumerator
