module

import Mathlib.Topology.Algebra.MvPolynomial
public import RealRooted.AffineLineRestriction
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
public import RealRooted.SamePhaseStability
public import RealRooted.Mathlib.RingTheory.MvPolynomial.Hyperbolic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Real stability implies same-phase stability

This file transfers multivariate real stability to every nonnegative
common-phase restriction.  Strictly positive weights follow from affine-line
restriction; zero weights are obtained by a bounded-degree closed-root limit.
-/

public section

open Filter Polynomial Topology

namespace RealRooted

noncomputable section

/-- A strictly positive common-phase restriction of a real-stable polynomial
is both nonzero and split over the reals. -/
theorem MvRealStable.commonPhaseRestriction_splits_ne_zero_of_pos
    {σ : Type*} {P : MvPolynomial σ ℝ} (hP : MvRealStable P)
    (wt : σ → ℝ) (hwt : ∀ i, 0 < wt i) :
    (commonPhaseRestriction wt P).Splits ∧
      commonPhaseRestriction wt P ≠ 0 := by
  simpa [commonPhaseRestriction, realAffineLineRestriction] using
    hP.realAffineLineRestriction_splits_ne_zero (fun _ => 0) wt hwt

/-- Every real-stable multivariate polynomial is same-phase stable, including
restrictions in which some coordinate weights vanish. -/
theorem MvRealStable.samePhaseStable {σ : Type*}
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) :
    SamePhaseStable P := by
  intro wt hwt
  let wtApprox : ℕ → σ → ℝ := fun n i => wt i + 1 / ((n : ℝ) + 1)
  have hwtApprox (n : ℕ) (i : σ) : 0 < wtApprox n i := by
    have := hwt i
    dsimp [wtApprox]
    positivity
  have hq_degree (n : ℕ) :
      (commonPhaseRestriction (wtApprox n) P).natDegree ≤ P.totalDegree := by
    simpa [commonPhaseRestriction, MvPolynomial.affineLineRestriction] using
      MvPolynomial.natDegree_affineLineRestriction_le (fun _ : σ => 0) (wtApprox n) P
  have heval (z : ℂ) : Tendsto
      (fun n => ((commonPhaseRestriction (wtApprox n) P).map Complex.ofRealHom).eval z) atTop
      (𝓝 (((commonPhaseRestriction wt P).map Complex.ofRealHom).eval z)) := by
    have hweight (i : σ) : Tendsto (fun n => wtApprox n i) atTop (𝓝 (wt i)) := by
      simpa [wtApprox] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Function.comp_def, eval_map_commonPhaseRestriction] using
      (MvPolynomial.continuous_eval (complexifyMv P)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun i =>
          ((Complex.continuous_ofReal.tendsto _).comp (hweight i)).mul_const z)
  exact (Polynomial.eq_zero_or_splits_of_tendsto_eval_of_natDegree_le hq_degree
    (fun n => Or.inr (hP.commonPhaseRestriction_splits_ne_zero_of_pos _ (hwtApprox n)).1)
    heval).elim (fun h => h ▸ Polynomial.Splits.zero) id

/-- A polynomial that is zero or multivariate real stable is same-phase
stable.  This packages the zero boundary explicitly because `MvRealStable`
itself excludes the zero polynomial. -/
theorem samePhaseStable_of_eq_zero_or_mvRealStable {σ : Type*}
    {P : MvPolynomial σ ℝ} (hP : P = 0 ∨ MvRealStable P) :
    SamePhaseStable P := by
  rcases hP with rfl | hstable
  · exact samePhaseStable_zero
  · exact hstable.samePhaseStable

end

end RealRooted
