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
  have hθ : StrictMono θ := by
    refine Fin.strictMono_iff_lt_succ.2 fun ⟨i, hi⟩ => ?_
    rcases i with _ | _ | k
    · simpa [θ] using (by positivity : (0 : ℝ) < Real.pi / (2 * m))
    · simpa [θ] using div_lt_div_of_pos_left Real.pi_pos hmpos (by linarith : (m : ℝ) < 2 * m)
    · simpa [θ] using div_lt_div_of_pos_right
        (by nlinarith [Real.pi_pos] : ((k : ℝ) + 1) * Real.pi < ((k : ℝ) + 1 + 1) * Real.pi) hmpos
  have hθl : θ (Fin.last m) < Real.pi := by
    simp only [θ, Fin.val_last, show m ≠ 0 by lia, show m ≠ 1 by lia, ite_false]
    rw [div_lt_iff₀ hmpos, Nat.cast_sub (by lia), Nat.cast_one]
    nlinarith [Real.pi_pos]
  have hmem (i : Fin (m + 1)) : θ i ∈ Set.Icc 0 Real.pi :=
    ⟨by simpa [θ] using hθ.monotone (Fin.zero_le i), (hθ.monotone (Fin.le_last i)).trans hθl.le⟩
  have hx : StrictMono x := fun i j hij => by
    simp only [x]
    linarith [Real.strictAntiOn_cos (hmem i) (hmem j) (hθ hij)]
  have hsign (i : Fin (m + 1)) :
      0 < (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval (x i)) := by
    rcases i with ⟨_ | _ | k, hk⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp only [x, θ, ite_true, Real.cos_zero, mul_one, pow_zero, one_mul, eval_neg_two,
        ← mul_assoc, ← mul_pow]
      norm_num
      positivity
    · simpa [x, θ] using eval_neg_cos_half_grid_neg hε hm hbound
    · simp only [x, θ, show k + 1 + 1 ≠ 0 by lia, show k + 1 + 1 ≠ 1 by lia, ite_false,
        Nat.add_sub_cancel, eval_neg_cos_grid ε (by lia : 0 < m) (j := k + 1) (by lia) (by lia)]
      rw [mul_left_comm, ← mul_pow]
      norm_num [hε]
  have hchanges (i : Fin m) :
      (polynomial 1 2 (1 + ε) m).eval (x i.castSucc) *
        (polynomial 1 2 (1 + ε) m).eval (x i.succ) < 0 := by
    have he := mul_pos (hsign i.castSucc) (hsign i.succ)
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at he
    rcases neg_one_pow_eq_or ℝ m with hm | hm <;>
      rcases neg_one_pow_eq_or ℝ i.val with hi | hi <;>
      simp only [hm, hi, one_mul, neg_mul, mul_neg, neg_neg, mul_one] at he <;> nlinarith
  have hp := (isMonicOfDegree 1 2 (1 + ε) m).monic.ne_zero
  obtain ⟨_, hsplits, hnodup, hroots⟩ := splits_nodup_roots_of_strict_sign_changes hp
    (isMonicOfDegree 1 2 (1 + ε) m).natDegree_eq.le x hx hchanges
  refine ⟨⟨hp, hsplits, .of_roots_nodup hp hnodup⟩, fun r hr => ?_⟩
  have hc := Real.strictAntiOn_cos (hmem _) ⟨Real.pi_pos.le, le_rfl⟩ hθl
  rw [Real.cos_pi] at hc
  have h0 : x 0 = -2 := by simp [x, θ]
  have := hroots r hr
  rw [h0] at this
  exact ⟨this.1, by simp only [x] at this; linarith⟩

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
