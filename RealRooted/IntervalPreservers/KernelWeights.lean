module

public import RealRooted.IntervalPreservers.Weights
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Ring

/-!
# A coefficient inequality for limits at the kernel

We prove the division-free inequality used by the shorter kernel argument in
AlexanderssonFormalizations issue 283 for `l:kernel` of the interval-preserver
manuscript. It follows directly from a two-by-two Toeplitz minor, including when
some of the coefficients vanish.
-/

open Polynomial Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The cross-coefficient inequality in the shorter proof of `l:kernel`
(AlexanderssonFormalizations issue 283). -/
theorem weights_cross_le (u : List ℝ) (hu : ∀ x ∈ u, x ∈ Set.Icc (0 : ℝ) 1)
    (j i a : ℕ) (hji : j < i) (hia : i < a) :
    (weights u).coeff j * (weights u).coeff a ≤
      (weights u).coeff i * (weights u).coeff (j + a - i) := by
  have hminor := ((weights_isPF u hu).to_sequence (by simp [hia]) (by simp [hji]) :
    0 ≤ ((RealRooted.toeplitz fun k => (weights u).coeff k).submatrix
      ![i, a] ![0, i - j]).det)
  erw [Matrix.det_fin_two] at hminor
  have hsub : a - (i - j) = j + a - i := by lia
  simpa [Matrix.submatrix_apply, RealRooted.toeplitz_apply,
    Nat.sub_le, show i - j ≤ a by lia, Nat.sub_sub_self hji.le,
    hsub, sub_nonneg] using hminor

/-- The same kernel inequality holds with an anchor on either side (`l:kernel`). -/
theorem weights_cross_le_of_between (u : List ℝ)
    (hu : ∀ x ∈ u, x ∈ Set.Icc (0 : ℝ) 1) (j i a : ℕ)
    (hbetween : j < i ∧ i < a ∨ a < i ∧ i < j) :
    (weights u).coeff j * (weights u).coeff a ≤
      (weights u).coeff i * (weights u).coeff (j + a - i) := by
  rcases hbetween with h | h
  · exact weights_cross_le u hu j i a h.1 h.2
  · simpa [Nat.add_comm, mul_comm] using weights_cross_le u hu a i j h.1 h.2

/-- A normalized weight beyond the nearest surviving index tends to zero
under the hypotheses used in the shorter proof of `l:kernel`
(AlexanderssonFormalizations issue 283).
The vanishing shifted weight and positive anchor are explicit hypotheses. -/
theorem normalized_weight_tendsto_zero (u : ℕ → List ℝ)
    (hu : ∀ k x, x ∈ u k → x ∈ Set.Icc (0 : ℝ) 1)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (C A : ℝ)
    (j i a : ℕ) (hbetween : j < i ∧ i < a ∨ a < i ∧ i < j) (hA : 0 < A)
    (hbound : ∀ k, (weights (u k)).coeff i / L k ≤ C)
    (hanchor : Tendsto (fun k => (weights (u k)).coeff a) atTop (𝓝 A))
    (hshift : Tendsto (fun k => (weights (u k)).coeff (j + a - i)) atTop (𝓝 0)) :
    Tendsto (fun k => (weights (u k)).coeff j / L k) atTop (𝓝 0) := by
  have hpos : ∀ᶠ k in atTop, 0 < (weights (u k)).coeff a :=
    (tendsto_order.mp hanchor).1 0 hA
  apply squeeze_zero' (Filter.Eventually.of_forall fun k =>
    div_nonneg (weights_nonneg (u k) (hu k) j) (hL k).le)
      (g := fun k => C * (weights (u k)).coeff (j + a - i) /
        (weights (u k)).coeff a)
  · filter_upwards [hpos] with k hk
    have hcross := div_le_div_of_nonneg_right
      (weights_cross_le_of_between (u k) (hu k) j i a hbetween) (hL k).le
    have hcross' : (weights (u k)).coeff j / L k * (weights (u k)).coeff a ≤
        ((weights (u k)).coeff i / L k) * (weights (u k)).coeff (j + a - i) := by
      convert hcross using 1 <;> ring
    exact ((le_div_iff₀ hk).mpr hcross').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound k)
        (weights_nonneg (u k) (hu k) (j + a - i))) hk.le)
  · have hc : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    have h := (hc.mul hshift).div hanchor hA.ne'
    simpa only [Pi.div_def, mul_zero, zero_div] using h

end

end

end RealRooted.IntervalPreservers
