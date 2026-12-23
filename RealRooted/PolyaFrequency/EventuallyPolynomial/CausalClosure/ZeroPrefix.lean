module

import RealRooted.PolyaFrequency.EventuallyPolynomial.CausalClosure
import RealRooted.AissenSchoenbergWhitney
import RealRooted.PolyaFrequency.EventuallyPolynomial
import RealRooted.Mathlib.Analysis.Polynomial.Asymptotics
public import RealRooted.Mathlib.Algebra.Group.ForwardDiff
public import RealRooted.AissenSchoenbergWhitneyBase

/-!
# Causal forward differences after a finite zero prefix

This leaf combines the positive-initial-value causal closure with the existing
Pólya-frequency prefix and tail operations.
-/

public section

open Filter Polynomial Topology

namespace RealRooted

/-- A Pólya-frequency sequence with a nonzero eventual polynomial tail has a
Pólya-frequency causal forward difference. -/
theorem IsPolyaFreqSeq.causalFwdDiff_of_eventually_polynomial
    {a : ℕ → ℝ} (ha : IsPolyaFreqSeq a) {p : ℝ[X]} (hp : p ≠ 0)
    (hap : ∀ᶠ k in atTop, a k = p.eval (k : ℝ)) :
    IsPolyaFreqSeq (Function.causalFwdDiff a) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ha.eventually_pos_of_eventually_polynomial hp hap)
  have hex : ∃ n, a n ≠ 0 := ⟨n, (hn n le_rfl).ne'⟩
  obtain ⟨s, hspos, hzero⟩ : ∃ s, 0 < a s ∧ ∀ k < s, a k = 0 :=
    ⟨Nat.find hex, (ha.nonneg _).lt_of_ne (Nat.find_spec hex).symm,
      fun k hk => not_not.1 (Nat.find_min hex hk)⟩
  have hdiffb := (ha.tail_of_zeros s hzero).causalFwdDiff_of_eventually_polynomial_of_pos_zero
    (Polynomial.comp_X_add_C_ne_zero_iff.mpr hp)
    (by simpa using Polynomial.eventually_eq_eval_nat_add hap s) (by simpa using hspos)
  have haeq : a = fun m => if s ≤ m then (fun n => a (n + s)) (m - s) else 0 := by
    funext m
    by_cases hsm : s ≤ m
    · simp [hsm, Nat.sub_add_cancel hsm]
    · simp [hsm, hzero m (not_le.1 hsm)]
  rw [haeq, Function.causalFwdDiff_prefix (fun n => a (n + s)) s]
  exact hdiffb.prefix_zeros s

end RealRooted
