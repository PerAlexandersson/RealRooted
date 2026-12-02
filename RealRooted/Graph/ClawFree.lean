module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Claw-free graph geometry

This file defines claw-free graphs and the finite-support neighborhood and
simplicial-clique constructions used by the Chudnovsky--Seymour argument.
It contains only graph geometry; independence polynomials and compatibility
belong in higher modules.
-/

@[expose] public section

open Finset

namespace RealRooted
namespace Graph

universe u

/-- Claw-free graph: no vertex has three pairwise non-adjacent neighbors. -/
def ClawFree {V : Type u} (G : _root_.SimpleGraph V) : Prop :=
  ∀ v : V, ∀ s : Finset V, (∀ w ∈ s, G.Adj v w) → ¬ G.IsNIndepSet 3 s

/-- Induced subgraphs of claw-free graphs are claw-free. -/
theorem ClawFree.induce {V : Type u} {G : _root_.SimpleGraph V}
    (hG : ClawFree G) (s : Set V) : ClawFree (G.induce s) := by
  intro v t hneigh hind
  let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht'_neigh : ∀ w ∈ t', G.Adj v w := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨x, hx, rfl⟩
    simp_all
  have ht'_ind : G.IsNIndepSet 3 t' := by
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hne hadj
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', hb_eq⟩
      subst hb_eq
      exact hind.isIndepSet ha' hb' (fun h => hne (congrArg Subtype.val h)) hadj
    · rw [Finset.card_map]
      exact hind.card_eq
  exact hG v t' ht'_neigh ht'_ind

private theorem ClawFree.adj_of_forced_triangle {V : Type u}
    {G : _root_.SimpleGraph V} (hG : ClawFree G)
    {z a b c : V} (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c) : G.Adj b c := by
  classical
  by_contra hbc
  apply hG z {a, b, c} (by simp_all)
  refine ⟨?_, by simp [hab_ne, hac_ne, hbc_ne]⟩
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  grind [G.adj_comm]

/-- Neighbors of a vertex inside a finite support. -/
def neighborSetOn {V : Type u}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => G.Adj v w

/-- Closed neighborhood of a vertex inside a finite support. -/
def closedNeighborSetOn {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => w = v ∨ G.Adj v w

/-- Common closed neighborhood of two vertices inside a finite support. -/
def commonClosedNeighborSetOn {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) : Finset V :=
  closedNeighborSetOn G S u ∩ closedNeighborSetOn G S v

/-- The common closed neighborhood inside `S` is a sub-support of `S`. -/
theorem commonClosedNeighborSetOn_subset {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    commonClosedNeighborSetOn G S u v ⊆ S := by
  intro w hw
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1

/-- Neighbors of a vertex in a finite support, excluding a clique. -/
def neighborOutsideCliqueOn {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) : Finset V :=
  neighborSetOn G S v \ K

/-- A support-level version of the simplicial clique condition from
Chudnovsky--Seymour. -/
def IsSimplicialCliqueOn {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) : Prop :=
  K ⊆ S ∧ G.IsClique (K : Set V) ∧
    ∀ v ∈ K, G.IsClique (neighborOutsideCliqueOn G S K v : Set V)

/-- The empty clique is simplicial on every finite support. -/
theorem isSimplicialCliqueOn_empty {V : Type u} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsSimplicialCliqueOn G S ∅ := by
  simp [IsSimplicialCliqueOn]

/-- Chudnovsky--Seymour Lemma 2.6 graph ingredient, in finite-support form.
After deleting the common closed neighborhood of adjacent vertices `u` and `v`,
the remaining neighbors of `u` form a simplicial clique.  The corresponding
statement for `v` follows by symmetry. -/
theorem ClawFree.neighborSetOn_sdiff_commonClosedNeighbor_simplicial
    {V : Type u} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : ClawFree G)
    {S : Finset V} {u v : V} (huv : G.Adj u v) :
    IsSimplicialCliqueOn G (S \ commonClosedNeighborSetOn G S u v)
      (neighborSetOn G (S \ commonClosedNeighborSetOn G S u v) u) := by
  classical
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [neighborSetOn, commonClosedNeighborSetOn, closedNeighborSetOn,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at hx hy
    apply hG.adj_of_forced_triangle huv hx.2 hy.2 <;> grind
  · intro n hn x hx y hy hxy
    simp only [neighborOutsideCliqueOn, neighborSetOn, commonClosedNeighborSetOn,
      closedNeighborSetOn, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_coe, Finset.mem_filter] at hn hx hy
    apply hG.adj_of_forced_triangle hn.2.symm hx.1.2 hy.1.2 <;> grind [G.adj_comm]

/-- Symmetric version of
`ClawFree.neighborSetOn_sdiff_commonClosedNeighbor_simplicial`. -/
theorem ClawFree.neighborSetOn_sdiff_commonClosedNeighbor_simplicial_right
    {V : Type u} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : ClawFree G)
    {S : Finset V} {u v : V} (huv : G.Adj u v) :
    IsSimplicialCliqueOn G (S \ commonClosedNeighborSetOn G S u v)
      (neighborSetOn G (S \ commonClosedNeighborSetOn G S u v) v) := by
  simpa [commonClosedNeighborSetOn, inter_comm] using
    hG.neighborSetOn_sdiff_commonClosedNeighbor_simplicial (S := S) huv.symm

/-- Removing an arbitrary set of vertices preserves a support-level simplicial
clique after subtracting the same vertices from the clique. -/
theorem IsSimplicialCliqueOn.sdiff_right {V : Type u} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {S K : Finset V}
    (hK : IsSimplicialCliqueOn G S K) (L : Finset V) :
    IsSimplicialCliqueOn G (S \ L) (K \ L) := by
  classical
  refine ⟨Finset.sdiff_subset_sdiff hK.1 Subset.rfl,
    hK.2.1.subset (by simp), ?_⟩
  intro v hv
  apply (hK.2.2 v (Finset.mem_sdiff.mp hv).1).subset
  intro x hx
  simp only [neighborOutsideCliqueOn, neighborSetOn, Finset.mem_coe,
    Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
  tauto

/-- Chudnovsky--Seymour Lemma 2.4, in finite-support form.  In a claw-free
graph, deleting a simplicial clique leaves each outside-neighbor set as a
simplicial clique in the remaining support. -/
theorem ClawFree.simplicialClique_neighborOutside {V : Type u} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hG : ClawFree G)
    {S K : Finset V} (hK : IsSimplicialCliqueOn G S K) {k : V} (hk : k ∈ K) :
    IsSimplicialCliqueOn G (S \ K) (neighborOutsideCliqueOn G S K k) := by
  classical
  refine ⟨?_, hK.2.2 k hk, ?_⟩
  · exact fun n hn ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1, (Finset.mem_sdiff.mp hn).2⟩
  · intro n hn x hx y hy hxy
    simp only [neighborOutsideCliqueOn, neighborSetOn, Finset.mem_sdiff,
      Finset.mem_coe, Finset.mem_filter] at hn hx hy
    apply hG.adj_of_forced_triangle hn.1.2.symm hx.1.2 hy.1.2 <;> grind

end Graph
end RealRooted
