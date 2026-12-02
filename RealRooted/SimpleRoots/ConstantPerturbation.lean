module

public import RealRooted.SimpleRoots
import RealRooted.CriticalValueContinuation
import RealRooted.IteratedDerivativeShift
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic

/-!
# Constant perturbations and simple real roots

A simple real-rooted polynomial remains real-rooted after sufficiently small
constant perturbations. Conversely, two opposite nonzero constant perturbations
that are real-rooted exclude a repeated real root at the midpoint. These facts
let splitting preservers transfer simplicity when they act nontrivially on
constant polynomials.
-/

public section

open Polynomial Filter Topology

namespace RealRooted

/-- Small scalar shifts of a simple split polynomial continue to split. -/
theorem IsSimpleRealRooted.eventually_splits_add_C {p : ℝ[X]} (hp : IsSimpleRealRooted p) :
    ∀ᶠ u : ℝ in 𝓝 0, (p + C u).Splits := by
  by_cases hd : p.natDegree = 0
  · exact .of_forall fun u => Splits.of_natDegree_le_one (by simp [hd])
  obtain ⟨_, _, h⟩ := exists_eventually_polynomial_root_branches (fun u : ℝ => p + C u)
    (t := 0) (D := p.natDegree) hd (.of_forall fun _ => natDegree_add_C)
    (by simpa using hp.2.1) (by simpa using hp.2.2) (by
      intro x _
      simp only [eval_add, eval_C]
      exact (((Polynomial.contDiff_aeval p 1).comp contDiff_snd).add contDiff_fst).contDiffAt)
  exact h.mono fun _ hu => hu.1

/-- A simple split polynomial admits opposite positive-size constant perturbations
which both split, including when the polynomial is constant. -/
theorem IsSimpleRealRooted.exists_pos_splits_add_C {p : ℝ[X]} (hp : IsSimpleRealRooted p) :
    ∃ ε : ℝ, 0 < ε ∧ (p + C ε).Splits ∧ (p + C (-ε)).Splits := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hp.eventually_splits_add_C
  refine ⟨δ / 2, half_pos hδ, hball ?_, hball ?_⟩ <;>
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos hδ)] using half_lt_self hδ

/-- Two opposite nonzero scalar shifts that split exclude a repeated root at the midpoint. -/
theorem hasSimpleRoots_of_splits_add_C_of_splits_sub_C {p : ℝ[X]} (hp : p ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (hpos : (p + C v).Splits) (hneg : (p + C (-v)).Splits) :
    HasSimpleRoots p := by
  by_cases hd : p.natDegree ≤ 1
  · exact hasSimpleRoots_of_natDegree_le_one hp hd
  intro r hr
  by_contra hm
  have hval : p.eval r = 0 := hr
  have hder : p.derivative.eval r = 0 :=
    ((one_lt_rootMultiplicity_iff_isRoot hp).1 (by
      have := (rootMultiplicity_pos hp).2 hr
      lia)).2
  have h₁ := deriv2_mul_lt_deriv_sq_at_non_root hpos (by rw [natDegree_add_C]; lia)
    (by rw [eval_add, eval_C, hval, zero_add]; exact hv)
  have h₂ := deriv2_mul_lt_deriv_sq_at_non_root hneg (by rw [natDegree_add_C]; lia)
    (by rw [eval_add, eval_C, hval, zero_add]; exact neg_ne_zero.mpr hv)
  simp only [derivative_add, derivative_C, add_zero, hder, eval_add, eval_C, hval, zero_add,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_neg] at h₁ h₂
  linarith

end RealRooted
