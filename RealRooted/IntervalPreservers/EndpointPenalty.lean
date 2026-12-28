module

public import RealRooted.IntervalPreservers.NormalizedInputs
public import RealRooted.IntervalPreservers.SeparationPenalty
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The endpoint penalty for a missed test

We define the linear endpoint-coordinate functional `H` from the proof of
`t:sharp`, §4 of the interval-preserver manuscript. Nonnegative coordinates turn its
zero condition into divisibility by the prescribed endpoint factors.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The sum of endpoint coordinates outside `[j,j+m]` (`t:sharp`). -/
@[expose] def endpointPenalty (n j m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ k : Fin (n + 1), if (k : ℕ) < j ∨ j + m < k then
    (endpointBasis n).repr (truncate n p) k else 0
  map_add' p q := by
    simp only [map_add, Finsupp.add_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  map_smul' c p := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp

/-- The endpoint coordinates of an interval product are exactly its weights
(`e:bern`, used in `t:sharp`). -/
theorem endpoint_coordinates_input (u : List ℝ) (k : Fin (u.length + 1)) :
    (endpointBasis u.length).repr (truncate u.length (input u)) k = (weights u).coeff k := by
  have heq : truncate u.length (input u) = ∑ j : Fin (u.length + 1),
      (weights u).coeff j • endpointBasis u.length j := by
    rw [input_eq_sum]
    simp only [map_sum, map_smul, ← endpointBasis_val, truncate_coe]
  rw [heq]
  simp [Finsupp.single_apply, eq_comm]

/-- The penalty is nonnegative on every interval input (`t:sharp`). -/
theorem endpointPenalty_nonneg (u : List ℝ)
    (hu : ∀ x ∈ u, x ∈ Icc (0 : ℝ) 1) (j m : ℕ) :
    0 ≤ endpointPenalty u.length j m (input u) := by
  change 0 ≤ ∑ k : Fin (u.length + 1), if (k : ℕ) < j ∨ j + m < k then
    (endpointBasis u.length).repr (truncate u.length (input u)) k else 0
  apply sum_nonneg
  intro k _
  split_ifs
  · rw [endpoint_coordinates_input]
    exact weights_nonneg u hu k
  · exact le_rfl

/-- A zero penalty forces every forbidden endpoint coordinate to vanish
(`t:sharp`). -/
theorem weights_eq_zero_of_endpointPenalty_zero (u : List ℝ)
    (hu : ∀ x ∈ u, x ∈ Icc (0 : ℝ) 1) (j m : ℕ)
    (hH : endpointPenalty u.length j m (input u) = 0)
    (k : Fin (u.length + 1)) (hk : (k : ℕ) < j ∨ j + m < k) :
    (weights u).coeff k = 0 := by
  change (∑ k : Fin (u.length + 1), if (k : ℕ) < j ∨ j + m < k then
    (endpointBasis u.length).repr (truncate u.length (input u)) k else 0) = 0 at hH
  simp only [endpoint_coordinates_input] at hH
  apply le_antisymm _ (weights_nonneg u hu k)
  have hle := single_le_sum (f := fun k : Fin (u.length + 1) =>
    if (k : ℕ) < j ∨ j + m < k then (weights u).coeff k else 0)
    (fun l (_ : l ∈ Finset.univ) => by
      split_ifs
      · exact weights_nonneg u hu l
      · exact le_rfl)
    (mem_univ k)
  simpa only [ite_eq_left hk, hH] using hle

/-- The zero penalty supplies the fixed endpoint factors of the missed
input, without assumptions on multiplicities of its remaining roots (`t:sharp`). -/
theorem endpoint_factors_dvd_of_penalty_zero (u : List ℝ)
    (hu : ∀ x ∈ u, x ∈ Icc (0 : ℝ) 1) (i j m : ℕ)
    (hlen : i + j + m = u.length)
    (hH : endpointPenalty u.length j m (input u) = 0) :
    X ^ i * (X - 1) ^ j ∣ input u := by
  rw [input_eq_sum]
  apply dvd_sum
  intro k _
  by_cases hk : (k : ℕ) < j ∨ j + m < k
  · rw [weights_eq_zero_of_endpointPenalty_zero u hu j m hH k hk, zero_smul]
    exact dvd_zero _
  · have hkj : j ≤ (k : ℕ) := by lia
    have hki : i ≤ u.length - (k : ℕ) := by lia
    have hpow : X ^ i * (X - 1) ^ j ∣ endpoint u.length k :=
      mul_dvd_mul (pow_dvd_pow (X : ℝ[X]) hki) (pow_dvd_pow (X - 1 : ℝ[X]) hkj)
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hpow _

/-- The penalty reads the forbidden endpoint coordinate on each basis
vector (`t:sharp`). -/
theorem endpointPenalty_endpoint (n j m : ℕ) (k : Fin (n + 1)) :
    endpointPenalty n j m (endpoint n k) =
      if (k : ℕ) < j ∨ j + m < k then 1 else 0 := by
  rw [← endpointBasis_val n k]
  change (∑ l : Fin (n + 1), if (l : ℕ) < j ∨ j + m < l then
    (endpointBasis n).repr (truncate n (endpointBasis n k).val) l else 0) = _
  rw [truncate_coe, Module.Basis.repr_self]
  rw [sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- The required test itself has zero endpoint penalty (`e:path`, `t:sharp`). -/
theorem endpointPenalty_test (i j m : ℕ) (t : ℝ) :
    endpointPenalty (i + j + m) j m
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m) = 0 := by
  rw [map_test_expansion]
  apply sum_eq_zero
  intro h hh
  have hhm : h ≤ m := by have := mem_range.mp hh; lia
  let k : Fin (i + j + m + 1) := ⟨j + h, by lia⟩
  have heq : endpointPenalty (i + j + m) j m (endpoint (i + j + m) (j + h)) = 0 := by
    change endpointPenalty (i + j + m) j m (endpoint (i + j + m) k) = 0
    rw [endpointPenalty_endpoint]
    simp only [k, show ¬ (j + h < j ∨ j + m < j + h) by lia, ite_false]
  simp only [heq, smul_zero]

end

end

end RealRooted.IntervalPreservers
