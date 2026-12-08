module

public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
import Mathlib.Tactic

/-!
# Closure of root location under bounded-degree limits

A nonzero pointwise limit of real polynomials rooted in a closed set stays rooted there
when the degrees are uniformly bounded. This includes the one-sided closure needed at zero
endpoint evaluations in [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial Filter Topology

namespace RealRooted

/-- Root location in a closed real set is preserved by nonzero bounded-degree limits of
complexified evaluations. No monicity or separation of roots is required. -/
theorem IsRealRootedIn.of_tendsto_eval {S : Set ℝ} (hS : IsClosed S)
    {p : ℕ → ℝ[X]} {p₀ : ℝ[X]} {N : ℕ} (hp₀ : p₀ ≠ 0)
    (hdeg : ∀ k, (p k).natDegree ≤ N) (hp : ∀ k, IsRealRootedIn S (p k))
    (heval : ∀ z : ℂ, Tendsto (fun k ↦ ((p k).map Complex.ofRealHom).eval z)
      atTop (𝓝 ((p₀.map Complex.ofRealHom).eval z))) : IsRealRootedIn S p₀ := by
  have hs := (eq_zero_or_splits_of_tendsto_eval_of_natDegree_le hdeg
    (fun k ↦ Or.inr (hp k).splits) heval).resolve_left hp₀
  refine ⟨hp₀, hs, fun r hr ↦ ?_⟩
  have hclosed : IsClosed {z : ℂ | z.re ∈ S} := hS.preimage Complex.continuous_re
  have hz : (r : ℂ) ∈ (p₀.map Complex.ofRealHom).roots := by
    rw [hs.roots_map Complex.ofRealHom]
    exact Multiset.mem_map.mpr ⟨r, hr, rfl⟩
  have h := roots_mem_of_tendsto_eval_of_natDegree_le hclosed
    (fun k ↦ by simpa using hdeg k) (fun k z hz ↦ ?_) heval (r : ℂ) hz
  · exact h
  · rw [(hp k).splits.roots_map Complex.ofRealHom] at hz
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hz
    exact (hp k).mem_of_mem_roots hs

end RealRooted
