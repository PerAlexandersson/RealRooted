module

import RealRooted.Graph.IndependencePolynomial.Recurrence
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import RealRooted.Graph.IndependencePolynomial.Basic
public import RealRooted.Graph.ClawFree

/-!
# Matching-polynomial graph interface

This file defines matching-generating and intrinsic edge-matching polynomials,
relates their coefficients, and proves that line graphs are claw-free.
It deliberately does not import the high-level claw-free real-rootedness theorem.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted
namespace Graph

universe u

/-- The support-restricted independence polynomial is the ordinary independence
polynomial of the induced graph on that support. -/
theorem indepPolyOn_univ_induce_finset {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    indepPolyOn (G.induce (S : Set V)) Finset.univ = indepPolyOn G S := by
  classical
  let e : {x // x ∈ (S : Set V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hfull : Finset.univ.map e = S := by ext x; simp [e]
  have hind (t : Finset {x // x ∈ (S : Set V)}) :
      G.IsIndepSet (t.map e : Set V) ↔ (G.induce (S : Set V)).IsIndepSet (t : Set _) := by
    simp only [SimpleGraph.IsIndepSet, Finset.coe_map,
      e.injective.injOn.pairwise_image]
    rfl
  unfold indepPolyOn indepSetsOn
  refine Finset.sum_bij (fun t _ ↦ t.map e) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, ht⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (hind t).mpr ht⟩
    exact (Finset.map_subset_map.mpr (Finset.subset_univ _)).trans hfull.subset
  · exact fun _ _ _ _ h ↦ Finset.map_injective e h
  · intro t ht
    obtain ⟨hsub, ht⟩ := Finset.mem_filter.mp ht
    have hsub' : t ⊆ Finset.univ.map e :=
      (Finset.mem_powerset.mp hsub).trans hfull.symm.subset
    obtain ⟨s, hs, rfl⟩ := Finset.subset_map_iff.mp hsub'
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, (hind s).mp ht⟩, rfl⟩
  · simp

/-- Ordinary independence polynomials of induced graphs recover the
support-restricted independence polynomial. -/
theorem indepPoly_induce_finset {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    indepPoly (G.induce (S : Set V)) = indepPolyOn G S := by
  classical
  rw [indepPoly_eq_indepPolyOn_univ]
  exact indepPolyOn_univ_induce_finset G S

/-- Vertex insertion recurrence for independence polynomials of induced
subgraphs. -/
theorem indepPoly_induce_insert {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∉ S) :
    indepPoly (G.induce ((insert v S : Finset V) : Set V)) =
      indepPoly (G.induce (S : Set V)) +
        X * indepPoly (G.induce ((S.filter fun w => ¬ G.Adj v w) : Set V)) := by
  rw [indepPoly_induce_finset G (insert v S),
    indepPoly_induce_finset G S,
    indepPoly_induce_finset G (S.filter fun w => ¬ G.Adj v w),
    indepPolyOn_insert G hv]

/-- A finite set of edges is a matching if distinct edges do not share a vertex. -/
def IsMatchingEdgeFinset {V : Type u} (G : _root_.SimpleGraph V)
    (M : Finset G.edgeSet) : Prop :=
  ∀ ⦃e₁ : G.edgeSet⦄, e₁ ∈ M → ∀ ⦃e₂ : G.edgeSet⦄, e₂ ∈ M →
    e₁ ≠ e₂ → ¬ (((e₁ : Sym2 V) ∩ (e₂ : Sym2 V) : Set V).Nonempty)

/-- Edge-set matchings are exactly independent sets in the line graph. -/
theorem isMatchingEdgeFinset_iff_lineGraph_isIndepSet {V : Type u}
    (G : _root_.SimpleGraph V) (M : Finset G.edgeSet) :
    IsMatchingEdgeFinset G M ↔ G.lineGraph.IsIndepSet (M : Set G.edgeSet) := by
  constructor
  · intro h e₁ he₁ e₂ he₂ hne hadj
    exact h he₁ he₂ hne hadj.2
  · intro h e₁ he₁ e₂ he₂ hne hnonempty
    exact h he₁ he₂ hne ⟨hne, hnonempty⟩

/-- Matching-generating polynomial, represented as the independence polynomial
of the line graph. -/
def matchingGeneratingPolynomial {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) : ℝ[X] := by
  classical
  exact indepPoly G.lineGraph

/-- Weighted matching-generating polynomial, represented as the weighted
independence polynomial of the line graph. -/
def weightedMatchingGeneratingPolynomial
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ) : ℝ[X] := by
  classical
  exact weightedIndepPoly G.lineGraph wt

/-- Intrinsic matching-generating polynomial as a sum over finite matchings of
edge sets. -/
def matchingPolynomialByEdges {V : Type u} [Fintype V]
    (G : _root_.SimpleGraph V) : ℝ[X] := by
  classical
  exact ∑ M ∈ (Finset.univ.filter fun M : Finset G.edgeSet =>
      IsMatchingEdgeFinset G M),
    (X : ℝ[X]) ^ M.card

/-- Intrinsic weighted matching-generating polynomial as a sum over finite
matchings of edge sets. -/
def weightedMatchingPolynomialByEdges
    {V : Type u} [Fintype V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ) : ℝ[X] := by
  classical
  exact ∑ M ∈ (Finset.univ.filter fun M : Finset G.edgeSet =>
      IsMatchingEdgeFinset G M),
    (∏ e ∈ M, C (wt e)) * (X : ℝ[X]) ^ M.card

/-- Total weight of the size-`k` edge matchings of a graph. -/
def weightedMatchingNumber
    {V : Type u} [Fintype V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ) (k : ℕ) : ℝ := by
  classical
  exact ∑ M ∈ (Finset.univ.filter fun M : Finset G.edgeSet ↦
      IsMatchingEdgeFinset G M),
    if M.card = k then ∏ e ∈ M, wt e else 0

/-- Coefficients of the intrinsic weighted matching polynomial are weighted
matching numbers. -/
theorem coeff_weightedMatchingPolynomialByEdges
    {V : Type u} [Fintype V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ) (k : ℕ) :
    (weightedMatchingPolynomialByEdges G wt).coeff k =
      weightedMatchingNumber G wt k := by
  classical
  rw [weightedMatchingPolynomialByEdges, weightedMatchingNumber]
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro M hM
  have hprod : (∏ e ∈ M, C (wt e)) = C (∏ e ∈ M, wt e) := by simp only [map_prod]
  rw [hprod, coeff_C_mul]
  simp [coeff_X_pow, eq_comm]

/-- The intrinsic weighted edge-matching polynomial agrees with the weighted
line-graph independence-polynomial definition. -/
theorem weightedMatchingPolynomialByEdges_eq_weightedMatchingGeneratingPolynomial
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (wt : G.edgeSet → ℝ) :
    weightedMatchingPolynomialByEdges G wt =
      weightedMatchingGeneratingPolynomial G wt := by
  classical
  simp [weightedMatchingPolynomialByEdges,
    weightedMatchingGeneratingPolynomial, weightedIndepPoly,
    weightedIndepPolyOn, indepSetsOn,
    isMatchingEdgeFinset_iff_lineGraph_isIndepSet]

/-- The intrinsic edge-matching polynomial agrees with the line-graph
independence-polynomial definition. -/
theorem matchingPolynomialByEdges_eq_matchingGeneratingPolynomial
    {V : Type u} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) :
    matchingPolynomialByEdges G = matchingGeneratingPolynomial G := by
  classical
  simpa [weightedMatchingPolynomialByEdges, matchingPolynomialByEdges,
    weightedMatchingGeneratingPolynomial, matchingGeneratingPolynomial,
    weightedIndepPoly_one] using
    weightedMatchingPolynomialByEdges_eq_weightedMatchingGeneratingPolynomial
      G (fun _ ↦ 1)

/-- Line graphs are claw-free.

If three distinct neighbors of an edge in the line graph were pairwise
nonadjacent, choosing for each neighbor a shared endpoint with the original edge
would inject three vertices into the two endpoints of the original edge. -/
theorem lineGraph_clawFree {V : Type u} (G : _root_.SimpleGraph V) :
    ClawFree G.lineGraph := by
  classical
  intro v s hneigh hind
  have hs_card : Fintype.card {w // w ∈ s} = s.card := by simp
  have hv_card :
      Fintype.card {x // x ∈ (v : Sym2 V).toFinset} =
        (v : Sym2 V).toFinset.card := by simp
  have hshared : ∀ w : {w // w ∈ s},
      ∃ x : V, x ∈ (v : Sym2 V) ∧ x ∈ ((w.val : G.edgeSet) : Sym2 V) :=
    fun w => (_root_.SimpleGraph.lineGraph_adj_iff_exists.mp (hneigh w.val w.property)).2
  let φ : {w // w ∈ s} → {x // x ∈ (v : Sym2 V).toFinset} := fun w =>
    ⟨Classical.choose (hshared w), by
      rw [Sym2.mem_toFinset]
      exact (Classical.choose_spec (hshared w)).1⟩
  have hφ_edge : ∀ w : {w // w ∈ s}, (φ w : V) ∈ ((w.val : G.edgeSet) : Sym2 V) :=
    fun w => (Classical.choose_spec (hshared w)).2
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    by_contra hval_ne
    have hcommon : (φ a : V) ∈ ((b.val : G.edgeSet) : Sym2 V) := by simp_all
    have hadj : G.lineGraph.Adj a.val b.val := by
      rw [_root_.SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨hval_ne, ⟨(φ a : V), hφ_edge a, hcommon⟩⟩
    exact hind.isIndepSet a.property b.property hval_ne hadj
  have hcard_le_endpoints : s.card ≤ (v : Sym2 V).toFinset.card := by
    rw [← hs_card, ← hv_card]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hv_not_diag : ¬ (v : Sym2 V).IsDiag :=
    G.not_isDiag_of_mem_edgeSet v.property
  have hcard_le_two : s.card ≤ 2 := by
    simpa [Sym2.card_toFinset_of_not_isDiag (v : Sym2 V) hv_not_diag] using
      hcard_le_endpoints
  rw [hind.card_eq] at hcard_le_two
  simp_all

end Graph
end RealRooted
