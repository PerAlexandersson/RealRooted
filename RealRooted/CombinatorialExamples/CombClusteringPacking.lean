/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CombClustering
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Comb clustering polynomials count graph packings

This file supplies the counting bridge of RealRooted issue #2648: the recurrence rows
`polynomial s n` of `RealRooted.CombClustering` are the packing enumerators of the comb.

A *piece* of edge cap `s` in a graph is a nonempty connected set of at most `s` edges, and a
*packing* is a set of pairwise vertex-disjoint pieces; unused vertices are allowed and the empty
packing is counted. The packing enumerator gives weight `t` to each piece (`packingPoly`).
Connectivity of an edge set `F` means that `F` cannot be split into two nonempty parts
without a common vertex (`EdgeConnected`), i.e. the edge-induced subgraph is connected.

The comb with `n` spine vertices has vertices `(i, false)` (spine) and `(i, true)` (leaf) for
`i < n`, spine edges `(i, false) — (i + 1, false)` and teeth `(i, false) — (i, true)`
(`combEdges`).

## Main results

* `card_intervalPieces`: the pieces whose spine vertices are exactly `m, …, n` consist of the
  `n - m` spine edges and some of the `n - m + 1` teeth; there are `pieceCount s (n - m)` of them.
* `packingPoly_combEdges_succ`: decomposition at the last spine vertex,
  `B_{n+1} = B_n + t ∑_{m ≤ n} pieceCount s (n - m) B_m`.
* `packingPoly_combEdges`: for every edge cap `s`, the packing enumerator of the comb is
  `row (combKernel s) n`, where `combKernel s = ∑_j pieceCount s j z^j`.
* `packingPoly_combEdges_eq_polynomial`: for `s = 2, 3, 4, 5` it equals `polynomial s n`,
  so the root and interlacing theorems of `CombClustering` and `CombClusteringFive` are
  statements about the graph-packing enumerators.

## Proof

Decompose a packing of the comb with `n + 1` spine vertices at the last spine vertex `n`. If no
piece contains it, the packing lives on the comb with `n` spine vertices. Otherwise the piece
containing it has a smallest spine vertex `m`; connectivity forces it to contain every spine
edge between `m` and `n`, and the remaining pieces avoid the spine vertices `m, …, n`, so they
form a packing of the comb with `m` spine vertices.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.CombClustering

section Packing

variable {V : Type*}

/-- Two finite edge sets are vertex-disjoint when no edge of the first shares an endpoint with
an edge of the second. -/
def VertexDisjoint (A B : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ A, ∀ f ∈ B, ∀ v ∈ e, v ∉ f

/-- A finite edge set is connected when it cannot be split into two nonempty vertex-disjoint
parts, i.e. its edge-induced subgraph is connected. -/
def EdgeConnected [DecidableEq V] (F : Finset (Sym2 V)) : Prop :=
  ∀ A ⊆ F, A.Nonempty → (F \ A).Nonempty → ¬ VertexDisjoint A (F \ A)

/-- A piece of edge cap `s`: a nonempty connected edge set with at most `s` edges. -/
def IsPiece [DecidableEq V] (s : ℕ) (F : Finset (Sym2 V)) : Prop :=
  F.Nonempty ∧ F.card ≤ s ∧ EdgeConnected F

/-- A packing of edge cap `s`: a set of pairwise vertex-disjoint pieces. -/
def IsPacking [DecidableEq V] (s : ℕ) (P : Finset (Finset (Sym2 V))) : Prop :=
  (∀ F ∈ P, IsPiece s F) ∧ (P : Set (Finset (Sym2 V))).Pairwise VertexDisjoint

open scoped Classical in
/-- The packings of edge cap `s` of the finite graph with edge set `E`. -/
def packings [DecidableEq V] (s : ℕ) (E : Finset (Sym2 V)) : Finset (Finset (Finset (Sym2 V))) :=
  {P ∈ E.powerset.powerset | IsPacking s P}

/-- The packing enumerator of the graph with edge set `E`: weight `X` per piece. -/
def packingPoly [DecidableEq V] (s : ℕ) (E : Finset (Sym2 V)) : ℝ[X] :=
  ∑ P ∈ packings s E, X ^ P.card

/-- Vertex-disjointness is symmetric. -/
theorem VertexDisjoint.symm {A B : Finset (Sym2 V)} (h : VertexDisjoint A B) :
    VertexDisjoint B A :=
  fun e he f hf v hve hvf => h f hf e he v hvf hve

/-- Membership in `packings`. -/
theorem mem_packings [DecidableEq V] {s : ℕ} {E : Finset (Sym2 V)}
    {P : Finset (Finset (Sym2 V))} :
    P ∈ packings s E ↔ (∀ F ∈ P, F ⊆ E) ∧ IsPacking s P := by
  classical
  simp only [packings, mem_filter, mem_powerset]
  exact and_congr_left' ⟨fun h F hF => mem_powerset.1 (h hF),
    fun h F hF => mem_powerset.2 (h F hF)⟩

/-- Packings of a subgraph are the packings all of whose pieces lie in it. -/
theorem packings_eq_filter [DecidableEq V] {s : ℕ} {E E' : Finset (Sym2 V)} (h : E' ⊆ E) :
    packings s E' = {P ∈ packings s E | ∀ F ∈ P, F ⊆ E'} := by
  ext P
  simp only [mem_filter, mem_packings]
  exact ⟨fun ⟨hP, hpk⟩ => ⟨⟨fun F hF => (hP F hF).trans h, hpk⟩, hP⟩,
    fun ⟨⟨_, hpk⟩, hP⟩ => ⟨hP, hpk⟩⟩

/-- The empty graph has only the empty packing. -/
theorem packings_empty [DecidableEq V] (s : ℕ) :
    packings s (∅ : Finset (Sym2 V)) = {∅} := by
  ext P
  rw [mem_packings, mem_singleton]
  constructor
  · rintro ⟨hsub, hpk, -⟩
    rw [eq_empty_iff_forall_notMem]
    intro F hF
    obtain ⟨e, he⟩ := (hpk F hF).1
    exact notMem_empty e (hsub F hF he)
  · rintro rfl
    exact ⟨by simp, by simp [IsPacking]⟩

/-- The packing enumerator of the empty graph is one. -/
theorem packingPoly_empty [DecidableEq V] (s : ℕ) :
    packingPoly s (∅ : Finset (Sym2 V)) = 1 := by
  simp [packingPoly, packings_empty]

end Packing

/-! ### The comb -/

/-- The spine edge joining the spine vertices `(i, false)` and `(i + 1, false)`. -/
def spineEdge (i : ℕ) : Sym2 (ℕ × Bool) := s((i, false), (i + 1, false))

/-- The tooth joining the spine vertex `(i, false)` to its leaf `(i, true)`. -/
def tooth (i : ℕ) : Sym2 (ℕ × Bool) := s((i, false), (i, true))

/-- The edge set of the comb with `n` spine vertices `(i, false)`, `i < n`, each carrying the
leaf `(i, true)`. -/
def combEdges (n : ℕ) : Finset (Sym2 (ℕ × Bool)) :=
  (range (n - 1)).image spineEdge ∪ (range n).image tooth

/-- The vertices of a spine edge. -/
theorem mem_spineEdge {i : ℕ} {v : ℕ × Bool} :
    v ∈ spineEdge i ↔ v = (i, false) ∨ v = (i + 1, false) :=
  Sym2.mem_iff

/-- The vertices of a tooth. -/
theorem mem_tooth {i : ℕ} {v : ℕ × Bool} :
    v ∈ tooth i ↔ v = (i, false) ∨ v = (i, true) :=
  Sym2.mem_iff

/-- The edges of the comb. -/
theorem mem_combEdges {n : ℕ} {e : Sym2 (ℕ × Bool)} :
    e ∈ combEdges n ↔ (∃ i, i + 1 < n ∧ spineEdge i = e) ∨ ∃ i < n, tooth i = e := by
  have h : ∀ i, i < n - 1 ↔ i + 1 < n := fun i => by lia
  simp only [combEdges, mem_union, mem_image, mem_range, h]

/-- Distinct indices give distinct spine edges. -/
theorem spineEdge_injective : Function.Injective spineEdge := by
  intro i j h
  simp only [spineEdge, Sym2.eq_iff, Prod.mk.injEq, and_true] at h
  lia

/-- Distinct indices give distinct teeth. -/
theorem tooth_injective : Function.Injective tooth := by
  intro i j h
  simp only [tooth, Sym2.eq_iff, Prod.mk.injEq] at h
  lia

/-- No spine edge is a tooth. -/
theorem spineEdge_ne_tooth (i j : ℕ) : spineEdge i ≠ tooth j := by
  intro h
  have : (j, true) ∈ spineEdge i := h ▸ mem_tooth.2 (Or.inr rfl)
  simp [mem_spineEdge] at this

/-- Every vertex of a comb edge has spine index below the spine length. -/
theorem fst_lt_of_mem_combEdges {n : ℕ} {e : Sym2 (ℕ × Bool)} {v : ℕ × Bool}
    (he : e ∈ combEdges n) (hv : v ∈ e) : v.1 < n := by
  rcases mem_combEdges.1 he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rcases mem_spineEdge.1 hv with rfl | rfl <;> dsimp only <;> lia
  · rcases mem_tooth.1 hv with rfl | rfl <;> exact hi

/-- Every vertex of a comb edge is dominated by a spine vertex of the same edge. -/
theorem exists_spine_mem_of_mem_combEdges {n : ℕ} {e : Sym2 (ℕ × Bool)} {v : ℕ × Bool}
    (he : e ∈ combEdges n) (hv : v ∈ e) : ∃ j, v.1 ≤ j ∧ j < n ∧ (j, false) ∈ e := by
  rcases mem_combEdges.1 he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨i + 1, ?_, hi, mem_spineEdge.2 (Or.inr rfl)⟩
    rcases mem_spineEdge.1 hv with rfl | rfl
    · exact Nat.le_succ i
    · exact le_rfl
  · refine ⟨i, ?_, hi, mem_tooth.2 (Or.inl rfl)⟩
    rcases mem_tooth.1 hv with rfl | rfl <;> exact le_rfl

/-- The combs are nested. -/
theorem combEdges_mono {m n : ℕ} (h : m ≤ n) : combEdges m ⊆ combEdges n := by
  intro e he
  rw [mem_combEdges] at he ⊢
  rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, by lia, rfl⟩
  · exact Or.inr ⟨i, by lia, rfl⟩

/-- A comb edge whose vertices have spine index below `m` belongs to the comb of length `m`. -/
theorem mem_combEdges_of_forall_lt {m n : ℕ} {e : Sym2 (ℕ × Bool)} (he : e ∈ combEdges n)
    (h : ∀ v ∈ e, v.1 < m) : e ∈ combEdges m := by
  rw [mem_combEdges] at he ⊢
  rcases he with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact Or.inl ⟨i, h _ (mem_spineEdge.2 (Or.inr rfl)), rfl⟩
  · exact Or.inr ⟨i, h _ (mem_tooth.2 (Or.inl rfl)), rfl⟩

/-- An edge of the longer comb either lies in the shorter comb or contains the last spine
vertex. -/
theorem mem_combEdges_succ {n : ℕ} {e : Sym2 (ℕ × Bool)} (he : e ∈ combEdges (n + 1)) :
    e ∈ combEdges n ∨ (n, false) ∈ e := by
  rcases mem_combEdges.1 he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact Or.inl (mem_combEdges.2 (Or.inl ⟨i, h, rfl⟩))
    · obtain rfl : n = i + 1 := by lia
      exact Or.inr (mem_spineEdge.2 (Or.inr rfl))
  · rcases Nat.lt_or_ge i n with h | h
    · exact Or.inl (mem_combEdges.2 (Or.inr ⟨i, h, rfl⟩))
    · obtain rfl : n = i := by lia
      exact Or.inr (mem_tooth.2 (Or.inl rfl))

/-! ### Pieces on a spine interval -/

/-- The spine edges `i` with `m ≤ i < n`. -/
def spineRun (m n : ℕ) : Finset (Sym2 (ℕ × Bool)) := (Ico m n).image spineEdge

/-- The teeth `i` with `m ≤ i ≤ n`. -/
def teethOn (m n : ℕ) : Finset (Sym2 (ℕ × Bool)) := (Icc m n).image tooth

/-- The pieces of edge cap `s` whose spine vertices are exactly `m, …, n`: all spine edges
between them together with some of their teeth. -/
def intervalPieces (s m n : ℕ) : Finset (Finset (Sym2 (ℕ × Bool))) :=
  ({T ∈ (teethOn m n).powerset |
    (spineRun m n ∪ T).Nonempty ∧ (spineRun m n ∪ T).card ≤ s}).image (spineRun m n ∪ ·)

/-- Membership in `intervalPieces`. -/
theorem mem_intervalPieces {s m n : ℕ} {F : Finset (Sym2 (ℕ × Bool))} :
    F ∈ intervalPieces s m n ↔
      ∃ T ⊆ teethOn m n, F = spineRun m n ∪ T ∧ F.Nonempty ∧ F.card ≤ s := by
  simp only [intervalPieces, mem_image, mem_filter, mem_powerset]
  constructor
  · rintro ⟨T, ⟨hT, hne, hc⟩, rfl⟩
    exact ⟨T, hT, rfl, hne, hc⟩
  · rintro ⟨T, hT, rfl, hne, hc⟩
    exact ⟨T, ⟨hT, hne, hc⟩, rfl⟩

/-- An interval piece is an edge set of the comb. -/
theorem subset_combEdges_of_mem_intervalPieces {s m n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hF : F ∈ intervalPieces s m n) : F ⊆ combEdges (n + 1) := by
  obtain ⟨T, hT, rfl, -, -⟩ := mem_intervalPieces.1 hF
  intro e he
  rw [mem_combEdges]
  rcases mem_union.1 he with h | h
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    rw [mem_Ico] at hi
    exact Or.inl ⟨i, by lia, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hT h)
    rw [mem_Icc] at hi
    exact Or.inr ⟨i, by lia, rfl⟩

/-- An interval piece on `m, …, n` only uses vertices of spine index at least `m`. -/
theorem le_fst_of_mem_intervalPieces {s m n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hF : F ∈ intervalPieces s m n) : ∀ e ∈ F, ∀ v ∈ e, m ≤ v.1 := by
  obtain ⟨T, hT, rfl, -, -⟩ := mem_intervalPieces.1 hF
  intro e he v hv
  rcases mem_union.1 he with h | h
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    rw [mem_Ico] at hi
    rcases mem_spineEdge.1 hv with rfl | rfl <;> dsimp only <;> lia
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hT h)
    rw [mem_Icc] at hi
    rcases mem_tooth.1 hv with rfl | rfl <;> exact hi.1

/-- An interval piece on `m, …, n` covers each of the spine vertices `m, …, n`. -/
theorem exists_spine_mem_of_mem_intervalPieces {s m n i : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hF : F ∈ intervalPieces s m n) (hmi : m ≤ i) (hin : i ≤ n) :
    ∃ e ∈ F, (i, false) ∈ e := by
  obtain ⟨T, hT, rfl, hne, -⟩ := mem_intervalPieces.1 hF
  rcases (hmi.trans hin).lt_or_eq with hlt | heq
  · rcases Nat.lt_or_ge i n with hi | hi
    · exact ⟨spineEdge i, mem_union_left _ (mem_image_of_mem _ (mem_Ico.2 ⟨hmi, hi⟩)),
        mem_spineEdge.2 (Or.inl rfl)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
      exact ⟨spineEdge k, mem_union_left _ (mem_image_of_mem _ (mem_Ico.2 ⟨by lia, by lia⟩)),
        mem_spineEdge.2 (Or.inr rfl)⟩
  · obtain ⟨e, he⟩ := hne
    refine ⟨e, he, ?_⟩
    rcases mem_union.1 he with h | h
    · simp [spineRun, heq] at h
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 (hT h)
      rw [mem_Icc] at hj
      obtain rfl : j = i := by lia
      exact mem_tooth.2 (Or.inl rfl)

/-- The spine interval of an interval piece is determined by the piece. -/
theorem eq_of_mem_intervalPieces {s m m' n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hF : F ∈ intervalPieces s m n) (hF' : F ∈ intervalPieces s m' n) (hm : m ≤ n)
    (hm' : m' ≤ n) : m = m' := by
  obtain ⟨e, he, hve⟩ := exists_spine_mem_of_mem_intervalPieces hF le_rfl hm
  obtain ⟨e', he', hve'⟩ := exists_spine_mem_of_mem_intervalPieces hF' le_rfl hm'
  have h1 := le_fst_of_mem_intervalPieces hF e' he' _ hve'
  have h2 := le_fst_of_mem_intervalPieces hF' e he _ hve
  dsimp only at h1 h2
  lia

/-- Interval pieces are connected: consecutive spine edges share a vertex, and each tooth
meets a spine edge of the run (or is the only edge). -/
theorem edgeConnected_of_mem_intervalPieces {s m n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hmn : m ≤ n) (hF : F ∈ intervalPieces s m n) : EdgeConnected F := by
  obtain ⟨T, hT, rfl, -, -⟩ := mem_intervalPieces.1 hF
  intro A hA hAne hBne hdisj
  rcases hmn.lt_or_eq with hlt | heq
  · have hrun : ∀ i, m ≤ i → i < n → spineEdge i ∈ spineRun m n ∪ T := fun i h1 h2 =>
      mem_union_left _ (mem_image_of_mem _ (mem_Ico.2 ⟨h1, h2⟩))
    have hside : ∀ i, m ≤ i → i < n → (spineEdge i ∈ A ↔ spineEdge m ∈ A) := by
      intro i hi hin
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hmi ih =>
        rw [← ih (by lia)]
        have hv1 : (i + 1, false) ∈ spineEdge i := mem_spineEdge.2 (Or.inr rfl)
        have hv2 : (i + 1, false) ∈ spineEdge (i + 1) := mem_spineEdge.2 (Or.inl rfl)
        constructor
        · intro h
          by_contra h'
          exact hdisj _ h _ (mem_sdiff.2 ⟨hrun i hmi (by lia), h'⟩) _ hv2 hv1
        · intro h
          by_contra h'
          exact hdisj _ h _ (mem_sdiff.2 ⟨hrun (i + 1) (by lia) hin, h'⟩) _ hv1 hv2
    have htouch :
        ∀ e ∈ spineRun m n ∪ T, ∃ i, m ≤ i ∧ i < n ∧ ∃ v ∈ e, v ∈ spineEdge i := by
      intro e he
      rcases mem_union.1 he with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
        rw [mem_Ico] at hi
        exact ⟨i, hi.1, hi.2, _, mem_spineEdge.2 (Or.inl rfl), mem_spineEdge.2 (Or.inl rfl)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hT h)
        rw [mem_Icc] at hi
        rcases Nat.lt_or_ge i n with hin | hin
        · exact ⟨i, hi.1, hin, _, mem_tooth.2 (Or.inl rfl), mem_spineEdge.2 (Or.inl rfl)⟩
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
          exact ⟨k, by lia, by lia, _, mem_tooth.2 (Or.inl rfl), mem_spineEdge.2 (Or.inr rfl)⟩
    obtain ⟨e, he⟩ := hAne
    obtain ⟨f, hf⟩ := hBne
    obtain ⟨i, hi1, hi2, v, hve, hvi⟩ := htouch e (hA he)
    obtain ⟨j, hj1, hj2, w, hwf, hwj⟩ := htouch f (mem_sdiff.1 hf).1
    by_cases hm : spineEdge m ∈ A
    · exact hdisj _ ((hside j hj1 hj2).2 hm) _ hf _ hwj hwf
    · have hiB : spineEdge i ∈ (spineRun m n ∪ T) \ A :=
        mem_sdiff.2 ⟨hrun i hi1 hi2, fun h => hm ((hside i hi1 hi2).1 h)⟩
      exact hdisj _ he _ hiB _ hve hvi
  · have hone : ∀ e ∈ spineRun m n ∪ T, e = tooth n := by
      intro e he
      rcases mem_union.1 he with h | h
      · simp [spineRun, heq] at h
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hT h)
        rw [mem_Icc] at hi
        rw [show i = n by lia]
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    rw [mem_sdiff] at hb
    exact hb.2 (by rwa [hone b hb.1, ← hone a (hA ha)])

/-- Interval pieces are pieces. -/
theorem isPiece_of_mem_intervalPieces {s m n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hmn : m ≤ n) (hF : F ∈ intervalPieces s m n) : IsPiece s F := by
  obtain ⟨-, -, -, hne, hc⟩ := mem_intervalPieces.1 hF
  exact ⟨hne, hc, edgeConnected_of_mem_intervalPieces hmn hF⟩

/-- A piece of the comb of length `n + 1` that contains the last spine vertex is an interval
piece on `m, …, n` for some `m ≤ n`. This is where connectivity is used. -/
theorem exists_mem_intervalPieces {s n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    (hFE : F ⊆ combEdges (n + 1)) (hF : IsPiece s F) (hv : ∃ e ∈ F, (n, false) ∈ e) :
    ∃ m ≤ n, F ∈ intervalPieces s m n := by
  classical
  obtain ⟨hne, hcard, hconn⟩ := hF
  have hex : ∃ m, ∃ e ∈ F, ∃ v ∈ e, v.1 = m := by
    obtain ⟨e, he, hve⟩ := hv
    exact ⟨n, e, he, _, hve, rfl⟩
  obtain ⟨m, ⟨e₀, he₀, v₀, hv₀, hv₀m⟩, hmin⟩ :
      ∃ m, (∃ e ∈ F, ∃ v ∈ e, v.1 = m) ∧ ∀ e ∈ F, ∀ v ∈ e, m ≤ v.1 :=
    ⟨Nat.find hex, Nat.find_spec hex,
      fun e he v hv => Nat.find_min' hex ⟨e, he, v, hv, rfl⟩⟩
  have hmn : m ≤ n := by
    obtain ⟨e, he, hve⟩ := hv
    exact hmin e he _ hve
  have hsub : F ⊆ spineRun m n ∪ teethOn m n := by
    intro e he
    rcases mem_combEdges.1 (hFE he) with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have := hmin _ he _ (mem_spineEdge.2 (Or.inl rfl))
      exact mem_union_left _ (mem_image_of_mem _ (mem_Ico.2 ⟨this, by lia⟩))
    · have := hmin _ he _ (mem_tooth.2 (Or.inl rfl))
      exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.2 ⟨this, by lia⟩))
  have hrun : spineRun m n ⊆ F := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := mem_image.1 he
    rw [mem_Ico] at hk
    by_contra hkF
    apply hconn {e ∈ F | ∀ v ∈ e, v.1 ≤ k} (filter_subset _ _)
    · refine ⟨e₀, mem_filter.2 ⟨he₀, ?_⟩⟩
      rcases mem_combEdges.1 (hFE he₀) with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · have him : m ≤ i := hmin _ he₀ _ (mem_spineEdge.2 (Or.inl rfl))
        have hi_eq : i = m := by
          rcases mem_spineEdge.1 hv₀ with rfl | rfl
          · exact hv₀m
          · dsimp only at hv₀m
            lia
        intro v hv
        rcases mem_spineEdge.1 hv with rfl | rfl
        · dsimp only
          lia
        · dsimp only
          by_contra hlt
          obtain rfl : k = i := by lia
          exact hkF he₀
      · have hi_eq : i = m := by
          rcases mem_tooth.1 hv₀ with rfl | rfl <;> exact hv₀m
        intro v hv
        rcases mem_tooth.1 hv with rfl | rfl <;> (dsimp only; lia)
    · obtain ⟨e, he, hve⟩ := hv
      refine ⟨e, mem_sdiff.2 ⟨he, fun h => ?_⟩⟩
      have := (mem_filter.1 h).2 _ hve
      dsimp only at this
      lia
    · intro e he f hf w hwe hwf
      obtain ⟨hfF, hfA⟩ := mem_sdiff.1 hf
      have hwk := (mem_filter.1 he).2 w hwe
      simp only [mem_filter, not_and, not_forall, not_le] at hfA
      obtain ⟨u, huf, hu⟩ := hfA hfF
      rcases mem_combEdges.1 (hFE hfF) with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases mem_spineEdge.1 hwf with rfl | rfl <;> rcases mem_spineEdge.1 huf with rfl | rfl
        · dsimp only at hwk hu
          lia
        · dsimp only at hwk hu
          obtain rfl : i = k := by lia
          exact hkF hfF
        · dsimp only at hwk hu
          lia
        · dsimp only at hwk hu
          lia
      · rcases mem_tooth.1 hwf with rfl | rfl <;> rcases mem_tooth.1 huf with rfl | rfl <;>
          (dsimp only at hwk hu; lia)
  refine ⟨m, hmn, mem_intervalPieces.2
    ⟨F \ spineRun m n, ?_, (union_sdiff_of_subset hrun).symm, hne, hcard⟩⟩
  intro e he
  rw [mem_sdiff] at he
  rcases mem_union.1 (hsub he.1) with h | h
  · exact absurd h he.2
  · exact h

/-! ### Counting interval pieces -/

/-- The number of pieces of edge cap `s` on `j + 1` consecutive spine vertices: `j` spine edges
together with `k` of the `j + 1` teeth, with between `1` and `s` edges in total. -/
def pieceCount (s j : ℕ) : ℕ :=
  ∑ k ∈ range (j + 2), (j + 1).choose k * if 1 ≤ j + k ∧ j + k ≤ s then 1 else 0

/-- The interval kernel `∑_j pieceCount s j z^j` for an arbitrary edge cap `s`. -/
def combKernel (s : ℕ) : ℝ[X] :=
  ∑ j ∈ range (s + 1), C (pieceCount s j : ℝ) * X ^ j

/-- A piece on more than `s + 1` spine vertices has more than `s` edges. -/
theorem pieceCount_eq_zero {s j : ℕ} (h : s < j) : pieceCount s j = 0 :=
  sum_eq_zero fun k _ => by
    split_ifs with hk
    · lia
    · rw [mul_zero]

/-- The coefficients of `combKernel s` are the piece counts. -/
theorem coeff_combKernel (s j : ℕ) : (combKernel s).coeff j = pieceCount s j := by
  simp only [combKernel, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [pieceCount_eq_zero (by lia), Nat.cast_zero]

/-- The run `m, …, n` has `n - m` spine edges. -/
theorem card_spineRun (m n : ℕ) : (spineRun m n).card = n - m := by
  rw [spineRun, card_image_of_injective _ spineEdge_injective, Nat.card_Ico]

/-- There are `n + 1 - m` teeth on `m, …, n`. -/
theorem card_teethOn (m n : ℕ) : (teethOn m n).card = n + 1 - m := by
  rw [teethOn, card_image_of_injective _ tooth_injective, Nat.card_Icc]

/-- Spine edges and teeth are disjoint. -/
theorem disjoint_spineRun_teethOn (m n : ℕ) : Disjoint (spineRun m n) (teethOn m n) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  obtain ⟨j, -, hj⟩ := mem_image.1 he'
  exact spineEdge_ne_tooth i j hj.symm

/-- There are `pieceCount s (n - m)` pieces on the spine interval `m, …, n`. -/
theorem card_intervalPieces {s m n : ℕ} (hmn : m ≤ n) :
    (intervalPieces s m n).card = pieceCount s (n - m) := by
  have hdisj := disjoint_spineRun_teethOn m n
  have hcard : ∀ T ⊆ teethOn m n, (spineRun m n ∪ T).card = n - m + T.card := fun T hT => by
    rw [card_union_of_disjoint (disjoint_of_subset_right hT hdisj), card_spineRun]
  rw [intervalPieces, card_image_of_injOn, card_filter]
  · have hterm : ∀ T ∈ (teethOn m n).powerset,
        (if (spineRun m n ∪ T).Nonempty ∧ (spineRun m n ∪ T).card ≤ s then 1 else 0) =
          (fun k => if 1 ≤ n - m + k ∧ n - m + k ≤ s then 1 else 0) T.card := by
      intro T hT
      have hiff : ((spineRun m n ∪ T).Nonempty ∧ (spineRun m n ∪ T).card ≤ s) ↔
          (1 ≤ n - m + T.card ∧ n - m + T.card ≤ s) := by
        rw [← card_pos, hcard T (mem_powerset.1 hT), Nat.pos_iff_ne_zero,
          Nat.one_le_iff_ne_zero]
      exact if_congr hiff rfl rfl
    rw [sum_congr rfl hterm,
      sum_powerset_apply_card (fun k => if 1 ≤ n - m + k ∧ n - m + k ≤ s then 1 else 0),
      card_teethOn, show n + 1 - m = n - m + 1 by lia, pieceCount]
    exact sum_congr rfl fun k _ => smul_eq_mul _ _
  · intro T hT T' hT' h
    rw [mem_coe, mem_filter, mem_powerset] at hT hT'
    rw [← union_sdiff_cancel_left (disjoint_of_subset_right hT.1 hdisj),
      ← union_sdiff_cancel_left (disjoint_of_subset_right hT'.1 hdisj)]
    exact congrArg (· \ spineRun m n) h

/-! ### Decomposition at the last spine vertex -/

/-- Inserting an interval piece on `m, …, n` into a packing of the comb of length `m` gives a
packing of the comb of length `n + 1` with a piece containing the last spine vertex. -/
theorem insert_mem_packings {s m n : ℕ} {F : Finset (Sym2 (ℕ × Bool))}
    {Q : Finset (Finset (Sym2 (ℕ × Bool)))} (hmn : m ≤ n) (hF : F ∈ intervalPieces s m n)
    (hQ : Q ∈ packings s (combEdges m)) :
    F ∉ Q ∧ insert F Q ∈ packings s (combEdges (n + 1)) ∧
      ¬ ∀ G ∈ insert F Q, G ⊆ combEdges n := by
  obtain ⟨hQE, hQpc, hQpw⟩ := mem_packings.1 hQ
  obtain ⟨e, he, hve⟩ := exists_spine_mem_of_mem_intervalPieces hF hmn le_rfl
  have hdisj : ∀ G ∈ Q, VertexDisjoint F G := fun G hG e₁ he₁ f hf v hv₁ hvf => by
    have h1 := le_fst_of_mem_intervalPieces hF e₁ he₁ v hv₁
    have h2 := fst_lt_of_mem_combEdges (hQE G hG hf) hvf
    lia
  refine ⟨fun hFQ => ?_, mem_packings.2 ⟨?_, ?_, ?_⟩, fun h => ?_⟩
  · have := fst_lt_of_mem_combEdges (hQE F hFQ he) hve
    dsimp only at this
    lia
  · intro G hG
    rcases mem_insert.1 hG with rfl | hG
    · exact subset_combEdges_of_mem_intervalPieces hF
    · exact (hQE G hG).trans (combEdges_mono (by lia))
  · intro G hG
    rcases mem_insert.1 hG with rfl | hG
    · exact isPiece_of_mem_intervalPieces hmn hF
    · exact hQpc G hG
  · rw [coe_insert, Set.pairwise_insert]
    exact ⟨hQpw, fun G hG _ => ⟨hdisj G hG, (hdisj G hG).symm⟩⟩
  · have := fst_lt_of_mem_combEdges (h F (mem_insert_self F Q) he) hve
    dsimp only at this
    lia

/-- Removing the piece through the last spine vertex. -/
theorem erase_mem_packings {s n : ℕ} {P : Finset (Finset (Sym2 (ℕ × Bool)))}
    (hP : P ∈ packings s (combEdges (n + 1))) (hP' : ¬ ∀ G ∈ P, G ⊆ combEdges n) :
    ∃ m ≤ n, ∃ F ∈ intervalPieces s m n,
      F ∈ P ∧ P.erase F ∈ packings s (combEdges m) := by
  obtain ⟨hPE, hPpc, hPpw⟩ := mem_packings.1 hP
  simp only [not_forall, not_subset] at hP'
  obtain ⟨F, hFP, e, heF, heE⟩ := hP'
  have hve : (n, false) ∈ e := (mem_combEdges_succ (hPE F hFP heF)).resolve_left heE
  obtain ⟨m, hmn, hF⟩ := exists_mem_intervalPieces (hPE F hFP) (hPpc F hFP) ⟨e, heF, hve⟩
  refine ⟨m, hmn, F, hF, hFP, mem_packings.2 ⟨fun G hG => ?_, fun G hG => hPpc G
    (mem_of_mem_erase hG), hPpw.mono (coe_subset.2 (erase_subset _ _))⟩⟩
  obtain ⟨hGF, hGP⟩ := mem_erase.1 hG
  intro f hf
  refine mem_combEdges_of_forall_lt (hPE G hGP hf) fun v hv => ?_
  by_contra hvm
  obtain ⟨j, hvj, hjn, hjf⟩ := exists_spine_mem_of_mem_combEdges (hPE G hGP hf) hv
  obtain ⟨e', he', hje'⟩ := exists_spine_mem_of_mem_intervalPieces (i := j) hF (by lia) (by lia)
  exact hPpw hFP hGP (Ne.symm hGF) e' he' f hf _ hje' hjf

/-- The packings through the last spine vertex, summed by the interval piece containing it. -/
theorem sum_packings_not_subset (s n : ℕ) :
    ∑ P ∈ packings s (combEdges (n + 1)) with ¬ ∀ G ∈ P, G ⊆ combEdges n, X ^ P.card =
      ∑ x ∈ (range (n + 1)).sigma (fun m => intervalPieces s m n ×ˢ packings s (combEdges m)),
        (X : ℝ[X]) ^ (x.2.2.card + 1) := by
  symm
  refine sum_bij (fun x _ => insert x.2.1 x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨m, F, Q⟩ hx
    simp only [mem_sigma, mem_range, mem_product] at hx
    obtain ⟨hm, hF, hQ⟩ := hx
    obtain ⟨-, h1, h2⟩ := insert_mem_packings (by lia) hF hQ
    exact mem_filter.2 ⟨h1, h2⟩
  · rintro ⟨m, F, Q⟩ hx ⟨m', F', Q'⟩ hx' h
    simp only [mem_sigma, mem_range, mem_product] at hx hx' h
    obtain ⟨hm, hF, hQ⟩ := hx
    obtain ⟨hm', hF', hQ'⟩ := hx'
    obtain ⟨hFQ, -, -⟩ := insert_mem_packings (by lia) hF hQ
    obtain ⟨hFQ', -, -⟩ := insert_mem_packings (by lia) hF' hQ'
    have hFF : F = F' := by
      have hmem : F ∈ insert F' Q' := h ▸ mem_insert_self F Q
      rcases mem_insert.1 hmem with h' | h'
      · exact h'
      · obtain ⟨e, he, hve⟩ := exists_spine_mem_of_mem_intervalPieces hF (by lia) le_rfl
        have := fst_lt_of_mem_combEdges ((mem_packings.1 hQ').1 F h' he) hve
        dsimp only at this
        lia
    subst hFF
    obtain rfl := eq_of_mem_intervalPieces hF hF' (by lia) (by lia)
    have hQQ : Q = Q' := by rw [← erase_insert hFQ, h, erase_insert hFQ']
    subst hQQ
    rfl
  · intro P hP
    obtain ⟨hP, hP'⟩ := mem_filter.1 hP
    obtain ⟨m, hmn, F, hF, hFP, hQ⟩ := erase_mem_packings hP hP'
    exact ⟨⟨m, F, P.erase F⟩,
      mem_sigma.2 ⟨mem_range.2 (by lia), mem_product.2 ⟨hF, hQ⟩⟩, insert_erase hFP⟩
  · rintro ⟨m, F, Q⟩ hx
    simp only [mem_sigma, mem_range, mem_product] at hx
    obtain ⟨hm, hF, hQ⟩ := hx
    obtain ⟨hFQ, -, -⟩ := insert_mem_packings (by lia) hF hQ
    rw [card_insert_of_notMem hFQ]

/-- Decomposition at the last spine vertex:
`B_{n+1} = B_n + t ∑_{m ≤ n} #(pieces on m, …, n) B_m`. -/
theorem packingPoly_combEdges_succ (s n : ℕ) :
    packingPoly s (combEdges (n + 1)) = packingPoly s (combEdges n) +
      X * ∑ m ∈ range (n + 1),
        C ((intervalPieces s m n).card : ℝ) * packingPoly s (combEdges m) := by
  unfold packingPoly
  rw [← sum_filter_add_sum_filter_not (packings s (combEdges (n + 1)))
      (fun P => ∀ G ∈ P, G ⊆ combEdges n),
    ← packings_eq_filter (combEdges_mono (Nat.le_succ n)), sum_packings_not_subset, sum_sigma]
  refine congrArg (_ + ·) ?_
  rw [mul_sum (range (n + 1))]
  refine sum_congr rfl fun m _ => ?_
  simp only [sum_product, pow_succ, ← sum_mul, sum_const, nsmul_eq_mul, map_natCast]
  ring

/-! ### The counting identity -/

/-- **Counting bridge.** For every edge cap `s`, the packing enumerator of the comb with `n`
spine vertices is the `n`th row of `1 / (1 - z - t z K(z))` with `K = combKernel s`. -/
theorem packingPoly_combEdges (s n : ℕ) :
    packingPoly s (combEdges n) = row (combKernel s) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [row_zero, show combEdges 0 = ∅ by simp [combEdges], packingPoly_empty]
    | succ n =>
      rw [packingPoly_combEdges_succ, row_succ, ih n (by lia),
        Fin.sum_univ_eq_sum_range (fun j => C ((combKernel s).coeff (n - j)) *
          row (combKernel s) j)]
      refine congrArg (row (combKernel s) n + X * ·) (sum_congr rfl fun m hm => ?_)
      rw [mem_range] at hm
      rw [card_intervalPieces (by lia), coeff_combKernel, ih m (by lia)]

/-- The general interval kernel agrees with `kernel s` at the edge caps two to five. -/
theorem combKernel_eq_kernel {s : ℕ} (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) :
    combKernel s = kernel s := by
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [combKernel, kernel, sum_range_succ, sum_range_zero,
      show pieceCount 2 0 = 1 by decide, show pieceCount 2 1 = 3 by decide,
      show pieceCount 2 2 = 1 by decide, show pieceCount 3 0 = 1 by decide,
      show pieceCount 3 1 = 4 by decide, show pieceCount 3 2 = 4 by decide,
      show pieceCount 3 3 = 1 by decide, show pieceCount 4 0 = 1 by decide,
      show pieceCount 4 1 = 4 by decide, show pieceCount 4 2 = 7 by decide,
      show pieceCount 4 3 = 5 by decide, show pieceCount 4 4 = 1 by decide,
      show pieceCount 5 0 = 1 by decide, show pieceCount 5 1 = 4 by decide,
      show pieceCount 5 2 = 8 by decide, show pieceCount 5 3 = 11 by decide,
      show pieceCount 5 4 = 6 by decide, show pieceCount 5 5 = 1 by decide,
      Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one] <;> ring

/-- **Issue #2648, counting bridge.** At the edge caps `s = 2, 3, 4, 5` the recurrence rows
`polynomial s n` are the packing enumerators of the comb with `n` spine vertices: they count
vertex-disjoint packings of connected edge sets with one through `s` edges, with weight `t` per
piece. -/
theorem packingPoly_combEdges_eq_polynomial {s : ℕ} (hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5)
    (n : ℕ) : packingPoly s (combEdges n) = polynomial s n := by
  rw [packingPoly_combEdges, combKernel_eq_kernel hs, polynomial]

end RealRooted.CombClustering
