module

public import RealRooted.Recurrence.CubicEvaluation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Degree.Defs
import RealRooted.Recurrence.CubicSignChanges
import RealRooted.Recurrence.CubicGrowth
import RealRooted.Recurrence.CubicGeometry
import Mathlib.Tactic

/-!
# Bounded perturbations of a cubic recurrence

The full criterion of the unpublished manuscript `A361357: Noncrossing
caterpillars by diameter`, incorporating the referee's precise strict margins.
It applies to arbitrary polynomial seeds and arbitrary polynomial perturbations
bounded on `[-27/4,0]`. No coefficient-positivity assumption is imposed.
-/

@[expose] public section

namespace RealRooted.CubicRecurrence

open Polynomial Real Set

/-- The three uniform lower bounds for the conjugate-root modulus power. -/
noncomputable def growthBound (u : ℝ) : ℝ :=
  if u ≤ 4 / 3 then 23 / 5 else if u ≤ 3 then 4 else 9

private theorem growthBound_pos (u : ℝ) : 0 < growthBound u := by
  unfold growthBound
  split_ifs <;> norm_num

private theorem growthBound_le_radius_pow {θ : ℝ} {n : ℕ} (hθ : θ ∈ Ioo 0 π)
    (hn : 4 ≤ n) (hsample : π ≤ (n : ℝ) * θ) :
    growthBound (parameter θ) ≤ radius θ ^ n := by
  unfold growthBound
  split_ifs with h₁ h₂
  · exact first_interval_le_radius_pow hθ h₁ hsample
  · exact four_le_radius_pow hθ hn hsample
  · exact last_interval_le_radius_pow hθ hn (lt_of_not_ge h₂)

private theorem margin_mono {a L M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hL : 0 < L) (hLM : L ≤ M) :
    (1 - a) * L - a / L ^ 2 ≤ (1 - a) * M - a / M ^ 2 := by
  have hM : 0 < M := hL.trans_le hLM
  have h₁ := mul_le_mul_of_nonneg_left hLM (sub_nonneg.mpr ha')
  have h₂ : a / M ^ 2 ≤ a / L ^ 2 :=
    div_le_div_of_nonneg_left ha (sq_pos_of_pos hL) (pow_le_pow_left₀ hL.le hLM 2)
  linarith

private theorem signed_eval_gt (P : ℕ → ℝ[X]) (hzero : P 0 = 1)
    (hrec : ∀ j, P (j + 3) = (X + 3) * P (j + 2) - 3 * P (j + 1) + P j)
    {c : ℝ}
    (hA : ∀ u ∈ Ioo (1 : ℝ) 4,
      0 ≤ amplitude P u ∧ amplitude P u ≤ 1 ∧
      c < (1 - amplitude P u) * growthBound u - amplitude P u / growthBound u ^ 2)
    {n k : ℕ} (hn : 4 ≤ n) (hk : 0 < k) {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hsample : (n : ℝ) * θ = k * π) :
    c < (-1 : ℝ) ^ k * (P n).eval (coordinate (parameter θ)) := by
  obtain ⟨ha, ha', hmargin⟩ := hA _ (parameter_mem hθ)
  have hpow : 0 < radius θ ^ n := pow_pos (by linarith [(radius_mem hθ).1]) n
  have hg := growthBound_le_radius_pow hθ hn (by
    rw [hsample]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [pi_pos])
  have hm := margin_mono ha ha' (growthBound_pos _) hg
  rw [eval_at_sample P hzero hrec hθ hsample]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;>
    nlinarith [div_nonneg ha (sq_nonneg (radius θ ^ n))]

/-- **Cubic perturbation criterion.** Suppose `P₀ = 1` and
`Pⱼ₊₃ = (X + 3)Pⱼ₊₂ - 3Pⱼ₊₁ + Pⱼ`. If the real characteristic amplitude lies in
`[0,1]` and its three modulus margins exceed `c`, then every bounded polynomial
perturbation of a degree-`n` row (`n ≥ 4`) with positive leading coefficient and
positive value at zero has exactly `n` distinct negative roots. -/
theorem roots_add_of_bounded (P : ℕ → ℝ[X]) (hzero : P 0 = 1)
    (hrec : ∀ j, P (j + 3) = (X + 3) * P (j + 2) - 3 * P (j + 1) + P j)
    {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ u ∈ Ioo (1 : ℝ) 4,
      0 ≤ amplitude P u ∧ amplitude P u ≤ 1 ∧
      c < (1 - amplitude P u) * growthBound u - amplitude P u / growthBound u ^ 2)
    {n : ℕ} (hn : 4 ≤ n) (H : ℝ[X])
    (hH : ∀ t ∈ Icc (-(27 / 4) : ℝ) 0, |H.eval t| ≤ c)
    (hdegree : (P n + H).natDegree = n) (hlc : 0 < (P n + H).leadingCoeff)
    (hpos : 0 < (P n + H).eval 0) :
    (P n + H).Splits ∧ (P n + H).roots.Nodup ∧
      ∀ z ∈ (P n + H).roots, z < 0 := by
  have hnpos : 0 < n := by lia
  have hnreal : (0 : ℝ) < n := by positivity
  let θ : Fin n → ℝ := fun i => (i : ℝ) * π / n
  let x : Fin n → ℝ := fun i => coordinate (parameter (θ i))
  have hθ (i : Fin n) (hi : 0 < (i : ℕ)) : θ i ∈ Ioo (0 : ℝ) π := by
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have hin : (i : ℝ) < n := by exact_mod_cast i.isLt
    dsimp [θ]
    constructor
    · positivity
    · exact (div_lt_iff₀ hnreal).mpr (by nlinarith [pi_pos])
  have hxzero : x ⟨0, hnpos⟩ = 0 := by
    simp [x, θ, parameter, radius_zero, coordinate]
  have hxneg (i : Fin n) : x i ≤ 0 := by
    by_cases hi : (i : ℕ) = 0
    · have heq : i = ⟨0, hnpos⟩ := Fin.ext hi
      rw [heq, hxzero]
    · exact (coordinate_mem (parameter_mem (hθ i (Nat.pos_of_ne_zero hi)))).2.le
  have hx : StrictAnti x := by
    intro i j hij
    have hθj := hθ j (by have := i.isLt; change i.val < j.val at hij; lia)
    have hθij : θ i < θ j := by
      dsimp [θ]
      apply div_lt_div_of_pos_right _ hnreal
      apply mul_lt_mul_of_pos_right _ pi_pos
      exact_mod_cast hij
    by_cases hi : (i : ℕ) = 0
    · have heq : i = ⟨0, hnpos⟩ := Fin.ext hi
      rw [heq, hxzero]
      exact (coordinate_mem (parameter_mem hθj)).2
    · have hθi := hθ i (Nat.pos_of_ne_zero hi)
      apply coordinate_strictAntiOn (parameter_mem hθi).1 (parameter_mem hθj).1
      dsimp [parameter]
      have hr := radius_strictMonoOn ⟨hθi.1.le, hθi.2.le⟩ ⟨hθj.1.le, hθj.2.le⟩ hθij
      nlinarith [(radius_mem hθi).1]
  apply roots_of_phase_signs hnpos hdegree hlc x hx hxneg
  intro i
  by_cases hi : (i : ℕ) = 0
  · have heq : i = ⟨0, hnpos⟩ := Fin.ext hi
    simpa only [heq, hxzero, Fin.val_mk, pow_zero, one_mul] using hpos
  · have hit := hθ i (Nat.pos_of_ne_zero hi)
    have hs : (n : ℝ) * θ i = (i : ℝ) * π := by
      dsimp [θ]
      field_simp
    have hp := signed_eval_gt P hzero hrec hA hn (Nat.pos_of_ne_zero hi) hit hs
    have ht := coordinate_mem (parameter_mem hit)
    have hpert := abs_le.mp (hH (x i) ⟨ht.1.le, ht.2.le⟩)
    have hsH : -c ≤ (-1 : ℝ) ^ (i : ℕ) * H.eval (x i) := by
      by_cases h : 0 ≤ (-1 : ℝ) ^ (i : ℕ) * H.eval (x i)
      · exact (neg_nonpos.mpr hc).trans h
      · rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> rw [h] <;> nlinarith
    simp only [eval_add, mul_add]
    exact lt_of_lt_of_le (by linarith [hp] : 0 <
      (-1 : ℝ) ^ (i : ℕ) * (P n).eval (x i) - c) (by linarith [hsH])

end RealRooted.CubicRecurrence
