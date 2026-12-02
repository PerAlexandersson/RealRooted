module

public import RealRooted.Combinatorics.BellCatalyticIdentities
public import RealRooted.EulerOperator
import RealRooted.InterlacingSequence.Pascal
import RealRooted.InterlacingSequence.CommonLeftEndpoint
import RealRooted.OperatorMatrix.Directed
import RealRooted.PosCombo
import RealRooted.AffineProperPosition
import Mathlib.Tactic

/-!
# Bell catalytic order from ordinary adjacency

We prove the delayed strong induction of
[issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990).
Ordinary ordered-PF adjacency is the explicit family hypothesis. The all-threshold
adjacency assertion is not claimed: the unconditional real-rootedness conjecture fails at
threshold nine. No endpoint, derivative-lag, or all-pairs hypothesis is imposed on the caller.
-/

public section

open Finset Polynomial

noncomputable section

namespace RealRooted

private theorem bellRemainder_coeff_zero_pos {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    0 < (bellRemainder j k).coeff 0 := by
  rw [bellRemainder, finsetSum_coeff]
  have hfirst : 0 < (C (k.choose 0 : ℝ) * thresholdBell j (k - 0)).coeff 0 := by
    simpa only [bellSmall, Nat.choose_zero_right, Nat.cast_one, map_one, Nat.sub_zero,
      one_mul] using bellSmall_pos hj k
  exact hfirst.trans_le (single_le_sum
    (fun r _ => (hasNonnegCoeffs_C_mul (a := (k.choose r : ℝ)) (by positivity)
      (thresholdBell_hasNonnegCoeffs j (k - r))) 0)
      (mem_range.mpr (by lia) : 0 ∈ range (min k (j - 2) + 1)))

private theorem bellRemainder_ne_zero {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    bellRemainder j k ≠ 0 := by
  intro hz
  have h := bellRemainder_coeff_zero_pos hj k
  rw [hz, coeff_zero] at h
  exact (lt_irrefl 0) h

private theorem bellActive_ne_zero {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) :
    bellActive j k ≠ 0 := by
  rw [bellActive]
  apply add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
    (thresholdBell_hasNonnegCoeffs j k).derivative
    (hasNonnegCoeffs_C_mul (by positivity) (thresholdBell_hasNonnegCoeffs j (k - j + 1)))
  exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (Nat.choose_pos (by lia)).ne'))
    (thresholdBell_ne_zero hj _)

private theorem bellStates_of_lt {j k : ℕ} (hj : 2 ≤ j) (hk : k < j) :
    IsPFPolynomial (bellActive j k) ∧ IsPFPolynomial (bellRemainder j k) ∧
      Interl (bellActive j k) (bellRemainder j k) := by
  have hA : (bellActive j k).natDegree = 0 := by
    rw [bellActive, thresholdBell_eq_C_bellSmall hj hk, derivative_C, zero_add,
      thresholdBell_eq_C_bellSmall hj (show k - j + 1 < j by lia), ← map_mul,
      natDegree_C]
  have hR : (bellRemainder j k).natDegree = 0 := by
    rw [bellRemainder]
    apply le_antisymm ?_ (Nat.zero_le _)
    apply natDegree_sum_le_of_forall_le
    intro r _
    rw [thresholdBell_eq_C_bellSmall hj (show k - r < j by lia), ← map_mul, natDegree_C]
  have hAC := eq_C_of_natDegree_eq_zero hA
  have hRC := eq_C_of_natDegree_eq_zero hR
  refine ⟨?_, ?_, ?_⟩
  · rw [hAC]
    exact IsPFPolynomial.of_C_nonneg (bellActive_hasNonnegCoeffs j k 0)
  · rw [hRC]
    exact IsPFPolynomial.of_C_nonneg (bellRemainder_hasNonnegCoeffs j k 0)
  · rw [hAC, hRC]
    exact interl_C_C _ _

private theorem bellPascalState_interl_of_endpoints {j : ℕ} (hj : 2 ≤ j) (m : ℕ)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1)))
    (hend : ∀ s, s ≤ m →
      IsPFPolynomial (bellActive j s) ∧ IsPFPolynomial (bellRemainder j s) ∧
        Interl (bellActive j s) (bellRemainder j s)) :
    ∀ i, i ≤ m → Interl (bellPascalState j m i) (thresholdBell j (m + 1)) := by
  apply interl_pascalState_of_prefix (thresholdBell j) (bellPascalState j) m
    (fun k _ => ⟨thresholdBell_ne_zero hj k, (hadj k).1⟩)
    (fun k _ => (hadj k).2)
    (fun k _ => bellPascalState_zero j k)
    (fun k _ i _ => bellPascalState_succ j k i)
    (fun k _ i _ => bellPascalState_hasNonnegCoeffs j k i) ?_ m le_rfl
  intro k hk
  rw [bellPascalState_self hj, thresholdBell_succ_eq_active_remainder hj]
  exact bellCatalyticEndpoints_interl_of_active_remainder j k
    (hend k hk).1 (hend k hk).2.1 (hend k hk).2.2

/-- Ordinary ordered-PF adjacency implies active/remainder order by delayed strong induction.
At rank `k ≥ j`, the Pascal endpoint step uses earlier catalytic packets only through `k - j`. -/
theorem bellCatalyticStates_of_adjacency {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1))) (k : ℕ) :
    IsPFPolynomial (bellActive j k) ∧ IsPFPolynomial (bellRemainder j k) ∧
      Interl (bellActive j k) (bellRemainder j k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hk : k < j
      · exact bellStates_of_lt (by lia) hk
      · have hjk : j ≤ k := by lia
        let m := k - j
        have hk_eq : k = m + j := by dsimp [m]; lia
        have hpascal : ∀ i, i ≤ m →
            Interl (bellPascalState j m i) (thresholdBell j (m + 1)) :=
          bellPascalState_interl_of_endpoints (by lia) m hadj
            (fun s hs => ih s (by dsimp [m] at hs; lia))
        have hlag : Interl (thresholdBell j k).derivative (thresholdBell j (m + 1)) := by
          rw [hk_eq, thresholdBell_derivative_eq_sum_pascalState (by lia)]
          apply Interl.finsetSum_right_of_nonneg
          · intro i hi
            exact (hpascal i (by have := mem_range.mp hi; lia)).C_mul_left_of_nonneg
              (by positivity)
          · intro i _
            exact hasNonnegCoeffs_C_mul (by positivity) (bellPascalState_hasNonnegCoeffs j m i)
        have hrolle := (hadj k).1.derivative_interl_self
        have hwindow := interl_chain_of_common_left_endpoints (thresholdBell j)
          (a := m + 1) (b := k) (by dsimp [m]; lia)
          (fun i _ _ => ⟨thresholdBell_ne_zero (by lia) i, (hadj i).1⟩)
          (fun i _ _ => (hadj i).2) hlag hrolle
          (fun hz => False.elim ((thresholdBell_derivative_ne_zero (by lia) hjk) hz))
        have hAR : Interl (bellActive j k) (bellRemainder j k) := by
          rw [bellActive, bellRemainder]
          apply interl_add_left_of_common_right_of_nonneg
          · apply Interl.finsetSum_left_of_nonneg
            · intro r hr
              have hri : m + 1 ≤ k - r := by
                have hr' := mem_range.mp hr
                have := min_le_right k (j - 2)
                dsimp [m]
                lia
              exact (hwindow.2 (k - r) hri (Nat.sub_le _ _)).C_mul_right_of_nonneg
                (by positivity)
            · intro r _
              exact hasNonnegCoeffs_C_mul (by positivity)
                (thresholdBell_hasNonnegCoeffs j (k - r))
          · apply Interl.finsetSum_left_of_nonneg
            · intro r hr
              have hri : m + 1 ≤ k - r := by
                have hr' := mem_range.mp hr
                have := min_le_right k (j - 2)
                dsimp [m]
                lia
              have hint := hwindow.1 (m + 1) (k - r) le_rfl hri (Nat.sub_le _ _)
              rw [show k - j + 1 = m + 1 by rfl]
              exact (hint.C_mul_left_of_nonneg (by positivity)).C_mul_right_of_nonneg
                (by positivity)
            · intro r _
              exact hasNonnegCoeffs_C_mul (by positivity)
                (thresholdBell_hasNonnegCoeffs j (k - r))
          · exact (thresholdBell_hasNonnegCoeffs j k).derivative
          · exact hasNonnegCoeffs_C_mul (by positivity) (thresholdBell_hasNonnegCoeffs j _)
        have hstrict := hAR.toStrictInterl_of_ne (bellActive_ne_zero (by lia) hjk)
          (bellRemainder_ne_zero (by lia) k)
        exact ⟨IsPFPolynomial.of_realRooted_nonneg (bellActive_hasNonnegCoeffs j k)
            hstrict.1.2,
          IsPFPolynomial.of_realRooted_nonneg (bellRemainder_hasNonnegCoeffs j k)
            hstrict.2.1.2, hAR⟩

/-- Every Pascal control follows from ordinary adjacency, with no endpoint hypothesis. -/
theorem bellPascalState_interl_of_adjacency {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1))) (k i : ℕ) (hi : i ≤ k) :
    Interl (bellPascalState j k i) (thresholdBell j (k + 1)) :=
  bellPascalState_interl_of_endpoints (by lia) k hadj
    (fun s _ => bellCatalyticStates_of_adjacency hj hadj s) i hi

/-- The derivative lag follows from the finite positive Pascal expansion. -/
theorem thresholdBell_derivative_interl_lag {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1))) {k : ℕ} (hk : j ≤ k) :
    Interl (thresholdBell j k).derivative (thresholdBell j (k - j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + j := ⟨k - j, by lia⟩
  rw [thresholdBell_derivative_eq_sum_pascalState (by lia), Nat.add_sub_cancel]
  apply Interl.finsetSum_right_of_nonneg
  · intro i hi
    exact (bellPascalState_interl_of_adjacency hj hadj m i
      (by have := mem_range.mp hi; lia)).C_mul_left_of_nonneg (by positivity)
  · intro i _
    exact hasNonnegCoeffs_C_mul (by positivity) (bellPascalState_hasNonnegCoeffs j m i)

/-- Ordinary adjacency orders every window of width strictly less than the threshold. -/
theorem thresholdBell_interl_of_le_of_lt_add {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1)))
    {a b : ℕ} (hab : a ≤ b) (hba : b < a + j) :
    Interl (thresholdBell j a) (thresholdBell j b) := by
  by_cases hb : b < j
  · rw [thresholdBell_eq_C_bellSmall (by lia) (show a < j by lia),
      thresholdBell_eq_C_bellSmall (by lia) hb]
    exact interl_C_C _ _
  · have hlag := thresholdBell_derivative_interl_lag hj hadj (show j ≤ b by lia)
    have hwin := interl_chain_of_common_left_endpoints (thresholdBell j)
      (a := b - j + 1) (b := b) (by lia)
      (fun i _ _ => ⟨thresholdBell_ne_zero (by lia) i, (hadj i).1⟩)
      (fun i _ _ => (hadj i).2) hlag (hadj b).1.derivative_interl_self
      (fun hz => False.elim ((thresholdBell_derivative_ne_zero (by lia) (by lia)) hz))
    exact hwin.1 a b (by lia) hab le_rfl

/-- The oldest row in the Bell window precedes the moving Euler envelope of the newest row.
Positive normalization of the two rows gives the normalized comparison used in issue #1773. -/
theorem thresholdBell_interl_thetaPlusOne {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1))) {k : ℕ} (hk : j ≤ k) :
    Interl (thresholdBell j (k - j + 1)) (thetaPlusOne (thresholdBell j k)) := by
  let p := thresholdBell j k
  let old := thresholdBell j (k - j + 1)
  have hp : IsPFPolynomial p := (hadj k).1
  have hlag : Interl p.derivative old := thresholdBell_derivative_interl_lag hj hadj hk
  have hrolle : Interl p.derivative p := hp.derivative_interl_self
  have hpout : Interl p (thetaPlusOne p) := by
    exact interl_add_right_of_common_left_of_nonneg hp.interl_theta hp.interl_self
      (theta_preserves_pf hp).hasNonnegCoeffs hp.hasNonnegCoeffs
  have hderX : Interl p.derivative (theta p) := by
    exact (interl_iff_interl_X_mul hp.derivative hp.derivative).mp hp.derivative.interl_self
  have hderout : Interl p.derivative (thetaPlusOne p) :=
    interl_add_right_of_common_left_of_nonneg hderX hrolle
      (theta_preserves_pf hp).hasNonnegCoeffs hp.hasNonnegCoeffs
  have hp0 : p ≠ 0 := thresholdBell_ne_zero (by lia) k
  have hold0 : old ≠ 0 := thresholdBell_ne_zero (by lia) _
  have hout0 : thetaPlusOne p ≠ 0 := by
    intro hz
    have he := congrArg (fun q : ℝ[X] => q.coeff 0) hz
    rw [coeff_thetaPlusOne] at he
    have hpos := bellSmall_pos (by lia : 2 ≤ j) k
    simp only [Nat.cast_zero, zero_add, one_mul, coeff_zero] at he
    exact hpos.ne' he
  have hder0 : p.derivative ≠ 0 := thresholdBell_derivative_ne_zero (by lia) hk
  let F : ℕ → ℝ[X] := fun i => if i = 0 then old else if i = 1 then p else thetaPlusOne p
  have hcons : ∀ i, 0 ≤ i → i < 2 → StrictInterl (F i) (F (i + 1)) := by
    intro i _ hi
    interval_cases i
    · have h := thresholdBell_interl_of_le_of_lt_add hj hadj
        (a := k - j + 1) (b := k) (by lia) (by lia)
      simpa [F] using h.toStrictInterl_of_ne hold0 hp0
    · simpa [F] using hpout.toStrictInterl_of_ne hp0 hout0
  have hwin := strictInterl_chain_of_common_left_endpoints F (a := 0) (b := 2)
    (by norm_num) hcons
    (by simpa [F] using hlag.toStrictInterl_of_ne hder0 hold0)
    (by simpa [F] using hderout.toStrictInterl_of_ne hder0 hout0)
  simpa [F] using
    (hwin.1 0 2 le_rfl (by norm_num) le_rfl).toInterl

/-- The moving Euler-envelope comparison for rows normalized at the origin. -/
theorem bellNormalized_interl_thetaPlusOne {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1))) {k : ℕ} (hk : j ≤ k) :
    Interl (bellNormalized j (k - j + 1)) (thetaPlusOne (bellNormalized j k)) := by
  have h := ((thresholdBell_interl_thetaPlusOne hj hadj hk).C_mul_left_of_nonneg
    (a := (bellSmall j (k - j + 1))⁻¹)
    (inv_nonneg.mpr (bellSmall_pos (by lia) _).le)).C_mul_right_of_nonneg
      (a := (bellSmall j k)⁻¹) (inv_nonneg.mpr (bellSmall_pos (by lia) _).le)
  rw [bellNormalized, bellNormalized]
  convert h using 1
  simp only [thetaPlusOne, theta, derivative_C_mul]
  ring

end RealRooted
