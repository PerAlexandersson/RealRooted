module

public import RealRooted.ClassicalHurwitzMatrix.Stability
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
public import RealRooted.HermiteBiehler.Basic

/-!
# Closed limits of Hurwitz-stable polynomials

This file packages the closed-root transport theorem for fixed-degree monic
polynomial sequences as a right-half-plane stability result.
-/

public section

open Polynomial Filter Topology

namespace RealRooted

/-- A nonzero pointwise limit of fixed-degree monic right-half-plane-stable
polynomials is right-half-plane stable. -/
theorem isRightHalfPlaneStable_of_monic_tendsto_eval
    {P : ℕ → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hp₀ : p₀ ≠ 0)
    (hm : ∀ k, (P k).Monic)
    (hdegree : ∀ k, (P k).natDegree = N)
    (hstable : ∀ k, IsRightHalfPlaneStable (P k))
    (heval : ∀ z : ℂ, Tendsto (fun k => (P k).eval z) atTop (𝓝 (p₀.eval z))) :
    IsRightHalfPlaneStable p₀ := by
  exact fun z hz hroot => not_le_of_gt hz <| roots_mem_of_tendsto_eval
    (isClosed_le Complex.continuous_re continuous_const) hm hdegree
    (fun k w hw => le_of_not_gt (hstable k w · (mem_roots'.1 hw).2)) heval z
    (mem_roots'.2 ⟨hp₀, hroot⟩)

end RealRooted
