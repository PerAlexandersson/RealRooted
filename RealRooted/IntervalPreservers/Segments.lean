module

public import RealRooted.IntervalPreservers.BlockNormalization
public import RealRooted.IntervalPreservers.Normalization
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Entire segments realized by tested paths

We prove the segment assertion following `e:weights` and used in `l:kernel`
in the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The real version of the column path `e:path` after normalization. -/
@[expose] def realColumnPath (v : ℕ → ℝ[X]) (i j : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ h ∈ range (j - i + 1), pathWeight (j - i) h t • v (i + h)

/-- Only the two endpoint columns contribute between successive surviving
indices (`e:path`, `l:kernel`). -/
theorem realColumnPath_eq_two (v : ℕ → ℝ[X]) (i j : ℕ) (hij : i < j)
    (hzero : ∀ k, i < k → k < j → v k = 0) (t : ℝ) :
    realColumnPath v i j t = (1 - t) ^ (j - i) • v i + t ^ (j - i) • v j := by
  rw [realColumnPath, sum_range_succ]
  have hsum : (∑ h ∈ range (j - i), pathWeight (j - i) h t • v (i + h)) =
      (1 - t) ^ (j - i) • v i := by
    rw [sum_eq_single 0]
    · simp [pathWeight]
    · intro h hh hh0
      have hhi : i < i + h := by lia
      have hhj : i + h < j := by have := mem_range.mp hh; lia
      simp [hzero (i + h) hhi hhj]
    · simp [show 0 < j - i by lia]
  rw [hsum]
  simp [pathWeight, Nat.add_sub_of_le hij.le]

/-- The normalized two-endpoint Bernstein path attains every convex weight
(`e:weights`, `l:kernel`). -/
theorem exists_path_ratio (m : ℕ) (hm : 0 < m) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      0 < a * (1 - t) ^ m + b * t ^ m ∧
      b * t ^ m / (a * (1 - t) ^ m + b * t ^ m) = s := by
  let L : ℝ → ℝ := fun t => a * (1 - t) ^ m + b * t ^ m
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, 0 < L t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · simp [L, heq, zero_pow hm.ne', hb]
    · have hfirst : 0 < a * (1 - t) ^ m := mul_pos ha (pow_pos (sub_pos.mpr hlt) _)
      have hsecond : 0 ≤ b * t ^ m := mul_nonneg hb.le (pow_nonneg ht.1 _)
      exact add_pos_of_pos_of_nonneg hfirst hsecond
  have hcontL : Continuous L := by unfold L; fun_prop
  have hcont : ContinuousOn (fun t => b * t ^ m / L t) (Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_id.pow m)).continuousOn.div hcontL.continuousOn
      (fun t ht => (hL t ht).ne')
  have h0 : b * (0 : ℝ) ^ m / L 0 = 0 := by simp [L, zero_pow hm.ne']
  have h1 : b * (1 : ℝ) ^ m / L 1 = 1 := by simp [L, zero_pow hm.ne', hb.ne']
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hcont
    (show s ∈ Icc (b * (0 : ℝ) ^ m / L 0) (b * (1 : ℝ) ^ m / L 1) by
      simpa only [h0, h1] using hs)
  exact ⟨t, ht, hL t ht, heq⟩

/-- The entire segment of normalized surviving columns is realized by their
normalized tested path (`e:weights`, `l:kernel`). -/
theorem segment_eq_normalized_path (v : ℕ → ℝ[X]) (i j d : ℕ) (hij : i < j)
    (hzero : ∀ k, i < k → k < j → v k = 0)
    (hi : 0 < (v i).coeff d) (hj : 0 < (v j).coeff d)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      0 < (realColumnPath v i j t).coeff d ∧
      ((realColumnPath v i j t).coeff d)⁻¹ • realColumnPath v i j t =
        (1 - s) • ((v i).coeff d)⁻¹ • v i + s • ((v j).coeff d)⁻¹ • v j := by
  obtain ⟨t, ht, hL, hratio⟩ := exists_path_ratio (j - i) (by lia)
    ((v i).coeff d) ((v j).coeff d) hi hj s hs
  have hcoeff : (realColumnPath v i j t).coeff d =
      (v i).coeff d * (1 - t) ^ (j - i) + (v j).coeff d * t ^ (j - i) := by
    rw [realColumnPath_eq_two v i j hij hzero]
    simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    ring
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [hcoeff] using hL
  · rw [hcoeff, realColumnPath_eq_two v i j hij hzero]
    simp only [smul_add, smul_smul]
    congr 1
    · congr 1
      rw [← hratio]
      field_simp [hL.ne', hi.ne']
      ring
    · congr 1
      rw [← hratio]
      field_simp [hL.ne', hj.ne']

end

end

end RealRooted.IntervalPreservers
