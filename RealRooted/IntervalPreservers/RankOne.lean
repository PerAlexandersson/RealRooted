module

public import RealRooted.IntervalPreservers.Endpoint
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Operators of rank at most one

We prove the rank-at-most-one case used in `t:main`, starting from the endpoint
basis in `e:bern`. Admissibility uses actual complex zeros in the real image
of the target, as required by Alexandersson–Brändén–Shapiro Problem 1.1.
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Admissibility in `t:main`: zero, or every complex zero lies in the real target. -/
@[expose] def Admissible (J : Set ℝ) (p : ℂ[X]) : Prop :=
  p = 0 ∨ ∀ z : ℂ, p.IsRoot z → z ∈ Complex.ofReal '' J

/-- Zero is admissible, including for the empty target (`t:main`). -/
theorem admissible_zero (J : Set ℝ) : Admissible J 0 := Or.inl rfl

/-- Scalar multiples of admissible polynomials are admissible (`t:main`). -/
theorem Admissible.smul {J : Set ℝ} {p : ℂ[X]} (hp : Admissible J p) (a : ℂ) :
    Admissible J (a • p) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using admissible_zero J
  rcases hp with rfl | hp
  · simpa using admissible_zero J
  · right
    intro z hz
    apply hp z
    simpa [Polynomial.IsRoot, eval_smul, ha] using hz

/-- The endpoint tests suffice for every output of an operator of rank at most one
(`t:main`, the rank-zero and rank-one reduction preceding `l:sign`). -/
theorem admissible_of_rank_le_one (n : ℕ) (J : Set ℝ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : ∀ j, Admissible J (T (endpointBasis n j)))
    (p : degreeLT ℂ (n + 1)) : Admissible J (T p) := by
  by_cases hzero : ∀ j, T (endpointBasis n j) = 0
  · simpa [map_eq_zero_of_endpoint n T hzero] using admissible_zero J
  obtain ⟨j, hj⟩ := not_forall.1 hzero
  obtain ⟨v, -, hv⟩ := (rank_submodule_le_one_iff _).1 hrank
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hv (T.mem_range_self (endpointBasis n j)))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hv (T.mem_range_self p))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hj (by simpa using ha.symm)
  rw [← hb, show v = a⁻¹ • T (endpointBasis n j) by
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul], smul_smul]
  exact (htest j).smul _

end

end

end RealRooted.IntervalPreservers
