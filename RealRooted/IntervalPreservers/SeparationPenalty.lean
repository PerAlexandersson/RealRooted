module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The compact penalty argument

We prove the compactness step preceding `e:separator` in the proof of
`t:sharp` in the interval-preserver manuscript. The geometric statement identifying
the zero set of the endpoint-weight penalty is kept separate.
-/

open Set

namespace RealRooted.IntervalPreservers

public section

/-- The nonnegative penalty makes `F` uniformly positive on a compact set
once `F` is positive on the penalty's zero set (`t:sharp`, §4). -/
theorem exists_positive_penalty {α : Type*} [TopologicalSpace α]
    (K : Set α) (hK : IsCompact K) (F H : α → ℝ)
    (hF : Continuous F) (hH : Continuous H)
    (hHnn : ∀ x ∈ K, 0 ≤ H x) (hzero : ∀ x ∈ K, H x = 0 → 0 < F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε < F x + C * H x := by
  by_cases hne : K.Nonempty
  swap
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let B := {x ∈ K | F x ≤ 0}
  have hB : IsCompact B := hK.inter_right (isClosed_le hF continuous_const)
  have hex : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, 0 < F x + C * H x := by
    by_cases hBne : B.Nonempty
    · obtain ⟨y, hy, hminH⟩ := hB.exists_isMinOn hBne hH.continuousOn
      have hyH : 0 < H y := by
        apply lt_of_le_of_ne (hHnn y hy.1)
        intro hz
        have hp := hzero y hy.1 hz.symm
        exact not_lt_of_ge hy.2 hp
      obtain ⟨w, hw, hminF⟩ := hK.exists_isMinOn hne hF.continuousOn
      let C := (|F w| + 1) / H y
      have hC : 0 ≤ C := by dsimp [C]; positivity
      refine ⟨C, hC, ?_⟩
      intro x hx
      by_cases hFx : F x ≤ 0
      · have hHxy : H y ≤ H x := hminH ⟨hx, hFx⟩
        have hprod := mul_le_mul_of_nonneg_left hHxy hC
        have hcancel : C * H y = |F w| + 1 := by
          dsimp [C]
          exact div_mul_cancel₀ _ hyH.ne'
        rw [hcancel] at hprod
        have hFwx : F w ≤ F x := hminF hx
        linarith [neg_abs_le (F w)]
      · exact add_pos_of_pos_of_nonneg (lt_of_not_ge hFx)
          (mul_nonneg hC (hHnn x hx))
    · refine ⟨0, le_rfl, ?_⟩
      intro x hx
      have hFx : 0 < F x := by
        by_contra h
        exact hBne ⟨x, hx, le_of_not_gt h⟩
      simpa using hFx
  obtain ⟨C, hC, hpos⟩ := hex
  have hG : ContinuousOn (fun x => F x + C * H x) K := (hF.add (hH.const_mul C)).continuousOn
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hG
  refine ⟨C, hC, (F x + C * H x) / 2, by linarith [hpos x hx], ?_⟩
  intro y hy
  have hm : F x + C * H x ≤ F y + C * H y := hmin hy
  linarith [hpos x hx]

end

end RealRooted.IntervalPreservers
