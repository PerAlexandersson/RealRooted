module

public import RealRooted.RootAmplitude.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential

/-!
# Minimum root-amplitude bounds

Two routes propagate a lower bound at the smallest finite-sequence amplitude:
one through convexity and one through reciprocal-distance sums.
-/

public section

namespace RealRooted.RootAmplitude

open Finset

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable (g : ℕ → K)

/-- For a positive strictly increasing convex sequence, every amplitude is at
least the amplitude at its smallest index, under the supplied tail estimates. -/
theorem amplitude_zero_le (hpos : ∀ i, 0 < g i) (hsm : StrictMono g)
    (hconv : ∀ i, gap g i ≤ gap g (i + 1)) (n : ℕ)
    (htail : ∀ k, k + 1 < n →
      ∏ j ∈ Ico (2 * k + 2) n, (1 + (g (k + 1) - g k) / (g j - g (k + 1)))
        ≤ 1 + (g (k + 1) - g k) / g k) :
    ∀ k, k < n → amplitude g n 0 ≤ amplitude g n k := by
  intro k
  induction k with
  | zero => intro _; exact le_refl _
  | succ m ih =>
      intro hm
      exact le_trans (ih (by lia))
        (amplitude_le_amplitude_of_convex_tail g hpos hsm hconv n m (by lia) (htail m (by lia)))

end

variable (g : ℕ → ℝ)

noncomputable section

/-- `exp (z / (1 + z)) ≤ 1 + z` for nonnegative `z`. -/
theorem exp_div_le_one_add {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (z / (1 + z)) ≤ 1 + z := by
  have hdenom : (0 : ℝ) < 1 + z := by linarith
  have hexp : (0 : ℝ) < Real.exp (z / (1 + z)) := Real.exp_pos _
  have hbound := Real.add_one_le_exp (-(z / (1 + z)))
  rw [show -(z / (1 + z)) + 1 = (1 + z)⁻¹ by field_simp; ring, Real.exp_neg] at hbound
  exact (inv_le_inv₀ hdenom hexp).mp hbound

/-- A reciprocal-distance-sum criterion implies one step of amplitude
monotonicity, without a convexity hypothesis. -/
theorem amplitude_le_amplitude_of_sum (hpos : ∀ i, 0 < g i) (hsm : StrictMono g)
    (n k : ℕ) (hk1 : k + 1 < n)
    (hsum : ∑ j ∈ Ico (k + 2) n, 1 / (g j - g (k + 1))
      ≤ 1 / g (k + 1) + ∑ j ∈ range k, 1 / (g (k + 1) - g j)) :
    amplitude g n k ≤ amplitude g n (k + 1) := by
  refine amplitude_le_amplitude_of_core g hpos hsm n k hk1 ?_
  set D := g (k + 1) - g k
  have hD : 0 ≤ D := (sub_pos.mpr (hsm (Nat.lt_succ_self k))).le
  have bound (x y : ℝ) (hx : 0 < x) (hy : y = x + D) :
      Real.exp (D / y) ≤ 1 + D / x := by
    rw [hy, show D / (x + D) = (D / x) / (1 + D / x) by field_simp]
    exact exp_div_le_one_add (div_nonneg hD hx.le)
  have hmiddle := mul_le_mul_of_nonneg_left hsum hD
  simp only [mul_add, Finset.mul_sum, mul_one_div] at hmiddle
  have hexp := Real.exp_le_exp.mpr hmiddle
  rw [Real.exp_add, Real.exp_sum, Real.exp_sum] at hexp
  refine le_trans ?_ (hexp.trans ?_)
  · refine Finset.prod_le_prod₀ ?_ fun j _ => ?_
    · intro j hj
      have hj' : k + 1 < j := (Finset.mem_Ico.mp hj).1
      exact add_nonneg zero_le_one (div_nonneg hD (sub_nonneg.mpr (hsm hj').le))
    · rw [add_comm]
      exact Real.add_one_le_exp _
  · have hbase := bound (g k) (g (k + 1)) (hpos k) (by unfold D; ring)
    refine mul_le_mul hbase ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      ((Real.exp_pos _).le.trans hbase)
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j hj => ?_
    exact bound _ _ (sub_pos.mpr (hsm (Finset.mem_range.mp hj))) (by unfold D; ring)

/-- A reciprocal-distance-sum criterion at every index makes the smallest
amplitude a lower bound for all finite-sequence amplitudes. -/
theorem amplitude_zero_le_of_sum (hpos : ∀ i, 0 < g i) (hsm : StrictMono g) (n : ℕ)
    (hsum : ∀ k, k + 1 < n →
      ∑ j ∈ Ico (k + 2) n, 1 / (g j - g (k + 1))
        ≤ 1 / g (k + 1) + ∑ j ∈ range k, 1 / (g (k + 1) - g j)) :
    ∀ k, k < n → amplitude g n 0 ≤ amplitude g n k := by
  intro k
  induction k with
  | zero => intro _; exact le_refl _
  | succ m ih =>
      intro hm
      exact le_trans (ih (by lia))
        (amplitude_le_amplitude_of_sum g hpos hsm n m (by lia) (hsum m (by lia)))

end

end RealRooted.RootAmplitude
