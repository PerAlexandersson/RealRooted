module

public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real

/-!
# Closure of root location under bounded-degree limits

A nonzero pointwise limit of real polynomials rooted in a closed set stays rooted there
when the degrees are uniformly bounded. This includes the one-sided closure needed at zero
endpoint evaluations in [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
Both statements are instances of `Polynomial.splits_and_roots_mem_of_tendsto_eval`.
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
      atTop (𝓝 ((p₀.map Complex.ofRealHom).eval z))) : IsRealRootedIn S p₀ :=
  ⟨hp₀, splits_and_roots_mem_of_tendsto_eval hS hdeg (.of_forall fun k ↦ (hp k).2) heval⟩

/-- Root location in a closed real set is preserved by nonzero bounded-degree coefficientwise
limits along any nontrivial filter. -/
theorem IsRealRootedIn.of_tendsto_coeff {ι : Type*} {l : Filter ι} [l.NeBot] {S : Set ℝ}
    (hS : IsClosed S) {p : ι → ℝ[X]} {p₀ : ℝ[X]} {N : ℕ} (hp₀ : p₀ ≠ 0)
    (hdeg : ∀ i, (p i).natDegree ≤ N) (hp : ∀ᶠ i in l, IsRealRootedIn S (p i))
    (hcoeff : ∀ k, Tendsto (fun i ↦ (p i).coeff k) l (𝓝 (p₀.coeff k))) :
    IsRealRootedIn S p₀ :=
  ⟨hp₀, splits_and_roots_mem_of_tendsto_coeff hS hdeg hcoeff (hp.mono fun _ h ↦ h.2)⟩

end RealRooted
