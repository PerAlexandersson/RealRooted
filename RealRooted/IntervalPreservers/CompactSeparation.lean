module

public import RealRooted.IntervalPreservers.SeparationDefect
public import RealRooted.IntervalPreservers.Tuples

/-!
# Uniform separation from a missed test

We apply the compact penalty argument in `t:sharp`, §4, in root-tuple
coordinates. The family is closed in coefficient space, so permutations
of the roots do not change the missed-input condition.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Coefficient coordinates for the compact monic input family (`t:sharp`). -/
@[expose] def tupleCoefficients (n : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun k => (tupleInput u).coeff k

/-- The coefficient map on the root cube is continuous (`t:sharp`). -/
theorem continuous_tupleCoefficients (n : ℕ) : Continuous (tupleCoefficients n) := by
  exact continuous_pi (fun k => continuous_tupleInput_coeff n k)

/-- Every linear scalar functional is continuous on the compact input
parameters (`t:sharp`). -/
theorem continuous_functional_tupleInput (n : ℕ) (H : ℝ[X] →ₗ[ℝ] ℝ) :
    Continuous (fun u : Fin n → ℝ => H (tupleInput u)) := by
  have heq (u : Fin n → ℝ) : H (tupleInput u) =
      ∑ j ∈ range (n + 1), (tupleInput u).coeff j * H (X ^ j) := by
    conv_lhs => rw [(tupleInput u).as_sum_range_C_mul_X_pow'
      (by simp : (tupleInput u).natDegree < n + 1)]
    simp only [← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]
  simp_rw [heq]
  apply continuous_finsetSum
  intro j _
  exact (continuous_tupleInput_coeff n j).mul continuous_const

/-- The moment defect is continuous in all root parameters (`t:sharp`). -/
theorem continuous_separationDefect (n j m : ℕ) (t : ℝ) :
    Continuous (fun u : Fin n → ℝ => separationDefect j m t (List.ofFn u)) := by
  simp only [separationDefect, List.map_ofFn, List.sum_ofFn]
  fun_prop

/-- If a closed coefficient family omits a required test, its compact
root-tuple preimage admits a uniformly positive penalized defect (`t:sharp`). -/
theorem exists_separation_margin (n i j m : ℕ) (hlen : i + j + m = n) (t : ℝ)
    (K : Set (Fin (n + 1) → ℝ)) (hK : IsClosed K)
    (hmiss : (fun k : Fin (n + 1) =>
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) ∉ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ u : Fin n → ℝ, (∀ k, u k ∈ Icc (0 : ℝ) 1) → tupleCoefficients n u ∈ K →
        ε < separationDefect j m t (List.ofFn u) + C * endpointPenalty n j m (tupleInput u) := by
  let A : Set (Fin n → ℝ) := {u | (∀ k, u k ∈ Icc (0 : ℝ) 1) ∧
    tupleCoefficients n u ∈ K}
  have hA : IsCompact A := (isCompact_rootCube n).inter_right
    (hK.preimage (continuous_tupleCoefficients n))
  have hHnn : ∀ u ∈ A, 0 ≤ endpointPenalty n j m (tupleInput u) := by
    intro u hu
    simpa only [tupleInput, List.length_ofFn] using
      endpointPenalty_nonneg (List.ofFn u) (by simpa using hu.1) j m
  have hFpos : ∀ u ∈ A, endpointPenalty n j m (tupleInput u) = 0 →
      0 < separationDefect j m t (List.ofFn u) := by
    intro u hu hzero
    have h := separationDefect_on_zero_penalty (List.ofFn u) (by simpa using hu.1)
      i j m t (by simpa using hlen) (by simpa only [List.length_ofFn, tupleInput] using hzero)
    apply lt_of_le_of_ne h.1
    intro hz
    have heq := h.2 hz.symm
    apply hmiss
    have hcoeff : tupleCoefficients n u = (fun k : Fin (n + 1) =>
        (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) := by
      funext k
      exact congrArg (fun p : ℝ[X] => p.coeff k) heq
    exact hcoeff ▸ hu.2
  obtain ⟨C, hC, ε, hε, hmargin⟩ := exists_positive_penalty A hA
    (fun u => separationDefect j m t (List.ofFn u))
    (fun u => endpointPenalty n j m (tupleInput u))
    (continuous_separationDefect n j m t)
    (continuous_functional_tupleInput n (endpointPenalty n j m)) hHnn hFpos
  exact ⟨C, hC, ε, hε, fun u hu hKu => hmargin u ⟨hu, hKu⟩⟩

/-- The moment defect vanishes on the required root multiset (`t:sharp`). -/
theorem separationDefect_test (i j m : ℕ) (t : ℝ) :
    separationDefect j m t
      (List.replicate i 0 ++ List.replicate j 1 ++ List.replicate m t) = 0 := by
  simp only [separationDefect, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, nsmul_eq_mul, zero_pow (by decide : 2 ≠ 0), one_pow, mul_zero,
    mul_one, zero_add]
  ring

end

end

end RealRooted.IntervalPreservers
