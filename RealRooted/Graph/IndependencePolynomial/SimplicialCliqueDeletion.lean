module

import RealRooted.Graph.IndependencePolynomial.ClawFree
public import RealRooted.Graph.MatchingPolynomial
import RealRooted.Compatibility.Three

/-!
# Weighted simplicial-clique deletion

Using the weighted Chudnovsky--Seymour induction invariant, this module
derives directed proper position after deleting a simplicial clique.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted
namespace Graph

universe u

/-- Deleting a simplicial clique from a finite support of a nonnegatively
weighted claw-free graph puts its independence polynomial in directed proper
position below the original independence polynomial. -/
theorem strictInterl_weightedIndepPolyOn_sdiff_of_simplicialClique
    {V : Type u} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : ClawFree G)
    (wt : V → ℝ) (hwt : ∀ v, 0 ≤ wt v) {S K : Finset V}
    (hK : IsSimplicialCliqueOn G S K) :
    StrictInterl (weightedIndepPolyOn G (S \ K) wt)
      (weightedIndepPolyOn G S wt) := by
  have hinv := weightedSupportClawFreeInvariants hG wt hwt S
  have hpair : Compatible (weightedIndepPolyOn G (S \ K) wt)
      (weightedIndepPolyOn G S wt) := by
    simpa using hinv.2.1 hK (isSimplicialCliqueOn_empty G S)
  have hshift : Compatible (X * weightedIndepPolyOn G (S \ K) wt)
      (weightedIndepPolyOn G S wt) :=
    (hinv.2.2.1 hK).comm
  exact strictInterl_of_compatible_and_X_mul_left
    (weightedIndepPolyOn_ne_zero G (S \ K) wt)
    (weightedIndepPolyOn_ne_zero G S wt)
    (weightedIndepPolyOn_hasNonnegCoeffs G fun v _hv ↦ hwt v)
    (weightedIndepPolyOn_hasNonnegCoeffs G fun v _hv ↦ hwt v)
    hpair hshift

/-- The edges incident to a fixed vertex form a simplicial clique in the line
graph, relative to the full edge support. -/
theorem lineGraph_incidentEdges_isSimplicialCliqueOn
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] (v : V) :
    IsSimplicialCliqueOn G.lineGraph Finset.univ
      (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) := by
  classical
  refine ⟨by simp, fun e he f hf hef => ?_, fun e he f hf g hg hfg => ?_⟩
  · exact _root_.SimpleGraph.lineGraph_adj_iff_exists.2
      ⟨hef, v, (Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2⟩
  · obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨hg1, hg2⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨-, x, hxe, hxf⟩ :=
      _root_.SimpleGraph.lineGraph_adj_iff_exists.mp (Finset.mem_filter.mp hf1).2
    obtain ⟨-, y, hye, hyg⟩ :=
      _root_.SimpleGraph.lineGraph_adj_iff_exists.mp (Finset.mem_filter.mp hg1).2
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
    rw [hz, Sym2.mem_iff] at hxe hye
    have hfv : v ∉ (f : Sym2 V) := fun h => hf2 (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
    have hgv : v ∉ (g : Sym2 V) := fun h => hg2 (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h⟩)
    exact _root_.SimpleGraph.lineGraph_adj_iff_exists.2
      ⟨hfg, z, (hxe.resolve_left fun h => hfv (h ▸ hxf)) ▸ hxf,
        (hye.resolve_left fun h => hgv (h ▸ hyg)) ▸ hyg⟩

/-- The weighted matching-generating polynomial after deleting all edges
incident to a specified vertex. -/
@[expose] def weightedMatchingGeneratingPolynomialDeleteVertex
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ) (v : V) : ℝ[X] := by
  classical
  exact weightedIndepPolyOn G.lineGraph
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∉ (e : Sym2 V)) wt

/-- Removing all edges incident to a vertex puts the restricted weighted
matching-generating polynomial below the original polynomial in directed
proper position. -/
theorem matchingPolynomial_strictInterl_deleteVertex
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ)
    (hwt : ∀ e, 0 ≤ wt e) (v : V) :
    StrictInterl (weightedMatchingGeneratingPolynomialDeleteVertex G wt v)
      (weightedMatchingGeneratingPolynomial G wt) := by
  classical
  unfold weightedMatchingGeneratingPolynomialDeleteVertex
  rw [weightedMatchingGeneratingPolynomial,
    weightedIndepPoly_eq_weightedIndepPolyOn_univ]
  have h := strictInterl_weightedIndepPolyOn_sdiff_of_simplicialClique
    (lineGraph_clawFree G) wt hwt
    (lineGraph_incidentEdges_isSimplicialCliqueOn G v)
  have hsupp :
      Finset.univ \ (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) =
        Finset.univ.filter fun e : G.edgeSet ↦ v ∉ (e : Sym2 V) := by
    ext e
    simp
  rwa [← hsupp]

end Graph
end RealRooted
