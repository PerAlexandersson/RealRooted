module

public import RealRooted.IntervalPreservers.OutputWeights
import RealRooted.IntervalPreservers.KernelLimits
import Mathlib.Topology.Order.IntermediateValue

/-!
# Excluding real output zeros outside the target

Consecutive normalized columns have a tested segment. We use its lack of
zeros at a real point outside the target to propagate the strict sign.
This proves the real-zero step of `t:main`, including disconnected targets.
-/

open Polynomial Set Finset RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem same_sign_of_segment (a b : ℝ)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * a + t * b ≠ 0) :
    (0 < a ↔ 0 < b) := by
  have ha : a ≠ 0 := by simpa using hne 0 (by simp)
  have hb : b ≠ 0 := by simpa using hne 1 (by simp)
  have hc : ContinuousOn (fun t : ℝ => (1 - t) * a + t * b) (Icc 0 1) := by fun_prop
  constructor
  · intro hap
    by_contra hbp
    have hbneg : b < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hb
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hc
      (show (0 : ℝ) ∈ Icc ((1 - 1) * a + 1 * b) ((1 - 0) * a + 0 * b) by
        simpa using And.intro hbneg.le hap.le)
    exact hne t ht hzero
  · intro hbp
    by_contra hap
    have haneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hap) ha
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one hc
      (show (0 : ℝ) ∈ Icc ((1 - 0) * a + 0 * b) ((1 - 1) * a + 1 * b) by
        simpa using And.intro haneg.le hbp.le)
    exact hne t ht hzero

private theorem signs_of_successive (v : ℕ → ℝ[X]) (n : ℕ) (f : ℕ → ℝ)
    (hstep : ∀ i j, i < j → j ≤ n → v i ≠ 0 → v j ≠ 0 →
      (∀ k, i < k → k < j → v k = 0) → (0 < f i ↔ 0 < f j))
    (a : ℕ) (ha : v a ≠ 0) (hfirst : ∀ k < a, v k = 0) :
    ∀ k ≤ n, v k ≠ 0 → (0 < f k ↔ 0 < f a) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn hk
    have hak : a ≤ k := by
      by_contra h
      exact hk (hfirst k (lt_of_not_ge h))
    by_cases hka : k = a
    · simp [hka]
    let F := (range k).filter (fun j => v j ≠ 0)
    have hF : F.Nonempty := ⟨a, mem_filter.mpr ⟨mem_range.mpr (by lia), ha⟩⟩
    let j := F.max' hF
    have hj := mem_filter.mp (Finset.max'_mem F hF)
    have hjk : j < k := mem_range.mp hj.1
    have hmid : ∀ l, j < l → l < k → v l = 0 := by
      intro l hjl hlk
      by_contra hl
      have hlmem : l ∈ F := mem_filter.mpr ⟨mem_range.mpr hlk, hl⟩
      have := Finset.le_max' F l hlmem
      lia
    exact (hstep j k hjk hkn hj.2 hk hmid).symm.trans (ih j hjk (by lia) hj.2)

/-- All surviving monic columns have the same strict sign outside `J`
(`t:main`, first paragraph of §3). -/
theorem NormalizedColumns.column_signs {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (x : ℝ) (hx : x ∉ J) (a : ℕ) (_ha : a ≤ n) (ha0 : S (endpoint n a) ≠ 0)
    (hfirst : ∀ k < a, S (endpoint n k) = 0) :
    ∀ k ≤ n, S (endpoint n k) ≠ 0 →
      (0 < (((S (endpoint n k)).coeff d)⁻¹ • S (endpoint n k)).eval x ↔
        0 < (((S (endpoint n a)).coeff d)⁻¹ • S (endpoint n a)).eval x) := by
  apply signs_of_successive (fun j => S (endpoint n j)) n _ ?_ a ha0 hfirst
  intro i j hij hj hi0 hj0 hmid
  apply same_sign_of_segment
  intro t ht hzero
  have hr := hS.segment_rooted J htest i j hij hj hi0 hj0 hmid t ht
  apply hx
  apply hr.mem_of_isRoot
  change ((1 - t) • ((S (endpoint n i)).coeff d)⁻¹ • S (endpoint n i) +
    t • ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)).eval x = 0
  simpa only [eval_add, eval_smul, smul_eq_mul] using hzero

/-- Every real zero of a surviving interval-input output lies in `J`
(`t:main`), without connectedness of `J`. -/
theorem NormalizedColumns.real_root_mem {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hne : S (tupleInput u) ≠ 0) (x : ℝ) (hxroot : (S (tupleInput u)).IsRoot x) :
    x ∈ J := by
  classical
  by_contra hx
  obtain ⟨hpos, hweights, hsum, hzero, heq⟩ := hS.outputWeight_data u hu hne
  have hex : ∃ a : ℕ, a ≤ n ∧ S (endpoint n a) ≠ 0 := by
    by_contra h
    have hall : ∀ j : Fin (n + 1), outputWeight S d u j = 0 := by
      intro j
      apply hzero j
      by_contra hj
      exact h ⟨j, by lia, hj⟩
    simp only [hall, sum_const_zero] at hsum
    norm_num at hsum
  let a := Nat.find hex
  have ha := Nat.find_spec hex
  have hfirst : ∀ k < a, S (endpoint n k) = 0 := by
    intro k hk
    by_contra hk0
    exact Nat.find_min hex hk ⟨by lia, hk0⟩
  let f : Fin (n + 1) → ℝ := fun j =>
    (((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)).eval x
  have hsign := hS.column_signs J htest x hx a ha.1 ha.2 hfirst
  have hfne (k : Fin (n + 1)) (hk : S (endpoint n k) ≠ 0) : f k ≠ 0 := by
    have htestk := htest (n - k) k 0 (by lia) 0 (by simp)
    have hr : IsRealRootedIn J (S (endpoint n k)) := by
      apply Or.resolve_left (by simpa [endpoint] using htestk) hk
    intro h
    apply hx (hr.mem_of_isRoot ?_)
    change (S (endpoint n k)).eval x = 0
    change ((((S (endpoint n k)).coeff d)⁻¹) • S (endpoint n k)).eval x = 0 at h
    simpa only [eval_smul, smul_eq_mul, mul_eq_zero, inv_eq_zero,
      (hS.coeff_pos k (by lia) hk).ne', false_or] using h
  have hfa : (((S (endpoint n a)).coeff d)⁻¹ • S (endpoint n a)).eval x ≠ 0 :=
    hfne ⟨a, by lia⟩ ha.2
  have heval : ∑ j : Fin (n + 1), outputWeight S d u j * f j = 0 := by
    have h := congrArg (fun p : ℝ[X] => p.eval x) heq
    have hxroot' : (S (tupleInput u)).eval x = 0 := hxroot
    simpa only [eval_smul, eval_finsetSum, hxroot', smul_zero, smul_eq_mul, mul_zero, f]
      using h.symm
  have hexpos : ∃ j : Fin (n + 1), 0 < outputWeight S d u j := by
    by_contra h
    push Not at h
    have hle := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => h j)
    rw [hsum] at hle
    linarith
  obtain ⟨j, hj⟩ := hexpos
  have hj0 : S (endpoint n j) ≠ 0 := by intro h; rw [hzero j h] at hj; linarith
  rcases lt_or_gt_of_ne hfa with hneg | hpositive
  · have hnonpos (k : Fin (n + 1)) : outputWeight S d u k * f k ≤ 0 := by
      by_cases hk0 : S (endpoint n k) = 0
      · simp [hzero k hk0]
      · have hk : f k ≤ 0 := le_of_not_gt (fun h =>
          (not_lt_of_ge hneg.le) ((hsign k (by lia) hk0).mp h))
        exact mul_nonpos_of_nonneg_of_nonpos (hweights k) hk
    have hjneg : f j < 0 := by
      have hjne : f j ≠ 0 := hfne j hj0
      exact lt_of_le_of_ne (by
        by_contra h
        have := (hsign j (by lia) hj0).mp (lt_of_not_ge h)
        linarith) hjne
    have hsumneg : (∑ k : Fin (n + 1), outputWeight S d u k * f k) < 0 :=
      Finset.sum_neg' (fun k _ => hnonpos k) ⟨j, mem_univ _, mul_neg_of_pos_of_neg hj hjneg⟩
    linarith
  · have hnonneg (k : Fin (n + 1)) : 0 ≤ outputWeight S d u k * f k := by
      by_cases hk0 : S (endpoint n k) = 0
      · simp [hzero k hk0]
      · exact mul_nonneg (hweights k) ((hsign k (by lia) hk0).mpr hpositive).le
    have hsumpos : 0 < ∑ k : Fin (n + 1), outputWeight S d u k * f k :=
      Finset.sum_pos' (fun k _ => hnonneg k)
        ⟨j, mem_univ _, mul_pos hj ((hsign j (by lia) hj0).mpr hpositive)⟩
    linarith

end

end

end RealRooted.IntervalPreservers
