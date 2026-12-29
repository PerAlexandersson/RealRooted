module

public import RealRooted.Applications.BipartiteClusteringLimit
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import all RealRooted.Applications.BipartiteClusteringLimit
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Applications of the bipartite Hermite limit: connected pieces and full cap three

This file supplies the applications in RealRooted issue #2683 of the Hermite-limit theorem of
`Applications/BipartiteClusteringLimit`.

A *piece* is a connected bipartite graph `pieceGraph E` on `p` labelled left and `q` labelled
right vertices, with edge set `E ⊆ [p] × [q]`. Let `pieceCount j p q` be the number of pieces with
at most `j` edges, and let `pieceBlock j = ∑_{p,q ≥ 1} pieceCount j p q / (p! q!) x^p y^q`.

* `pieceCount_eq_zero`: pieces with at most `j` edges have at most `j + 1` vertices, so
  `pieceBlock j` satisfies the support condition `p + q ≤ j + 1` (`pieceBlock_support`).
* `pieceCount_one`: there is exactly one star with `p ≤ j` leaves, so `a = b_{j,1} = 1/j!`.
* `pieceCount_succ_two`, `pieceCount_pred_two`: **the tree count.** The pieces with at most `j`
  edges on `j - 1` left and two right vertices are the spanning trees of `K_{j-1,2}`, and there
  are `(j - 1) 2^{j-2}` of them.
* `blockVariance_pieceBlock`: hence `v = j² + j (j - 1) 2^{j-2}` (and `v = 1` for `j = 1`).
* `pieceBlock_three`: full cap three,
  `B = xy + (x²y + xy²)/2 + (x³y + xy³)/6 + x²y²`, is the case `j = 3`, with
  `(d, a, b, v) = (3, 1/6, 1, 21)` (`coeff_capThree`, `blockVariance_capThree`).

For both families we record the Hermite limit (`tendsto_coeff_scaledBlockRow_pieceBlock`,
`tendsto_coeff_scaledBlockRow_capThree`) and the eventual simple negative roots and strict
interlacing (`eventually_pieceBlock_interlacing`, `eventually_capThree_interlacing`), from the
bundled `eventually_blockRow_interlacing`.

The tree count uses that a connected piece with two right vertices has a left vertex adjacent
to both (`exists_both_of_connected`); counting edges at the left vertices (`card_eq_sum_two`)
shows that there is exactly one such vertex, and the trees are parametrized by `treeEdges`.
-/

public section
noncomputable section
open Polynomial Filter Topology

namespace RealRooted.BipartiteClustering

/-- The bipartite graph on `p` left and `q` right vertices with edge set `E ⊆ [p] × [q]`. -/
def pieceGraph {p q : ℕ} (E : Finset (Fin p × Fin q)) : SimpleGraph (Fin p ⊕ Fin q) where
  Adj
    | .inl i, .inr k => (i, k) ∈ E
    | .inr k, .inl i => (i, k) ∈ E
    | _, _ => False
  symm := ⟨by rintro (i | k) (j | l) h <;> exact h⟩
  loopless := ⟨by rintro (i | k) h <;> exact h⟩

section Graph

variable {p q : ℕ} {E : Finset (Fin p × Fin q)}

/-- Adjacency from a left to a right vertex. -/
@[simp] theorem pieceGraph_adj_inl_inr {i : Fin p} {k : Fin q} :
    (pieceGraph E).Adj (.inl i) (.inr k) ↔ (i, k) ∈ E := Iff.rfl

/-- Adjacency from a right to a left vertex. -/
@[simp] theorem pieceGraph_adj_inr_inl {i : Fin p} {k : Fin q} :
    (pieceGraph E).Adj (.inr k) (.inl i) ↔ (i, k) ∈ E := Iff.rfl

/-- Two left vertices are never adjacent. -/
@[simp] theorem pieceGraph_adj_inl_inl {i j : Fin p} :
    ¬(pieceGraph E).Adj (.inl i) (.inl j) := id

/-- Two right vertices are never adjacent. -/
@[simp] theorem pieceGraph_adj_inr_inr {k l : Fin q} :
    ¬(pieceGraph E).Adj (.inr k) (.inr l) := id

private theorem mem_of_walk {V : Type*} {G : SimpleGraph V} (S : V → Prop)
    (hS : ∀ u v, G.Adj u v → S u → S v) {u v : V} (w : G.Walk u v) (hu : S u) : S v := by
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih (hS _ _ h hu)

/-- In a connected piece with a right vertex, every left vertex has a neighbour. -/
theorem exists_mem_of_connected (hE : (pieceGraph E).Connected) (k₀ : Fin q) (i : Fin p) :
    ∃ k, (i, k) ∈ E := by
  obtain ⟨w⟩ := hE.preconnected (.inl i) (.inr k₀)
  cases w with
  | @cons _ v _ h _ =>
    rcases v with j | k
    · simp at h
    · exact ⟨k, h⟩

/-- A piece is connected when all right vertices are reachable from one of them and every left
vertex has a neighbour. -/
theorem pieceGraph_connected (r : Fin q)
    (hright : ∀ k, (pieceGraph E).Reachable (.inr r) (.inr k))
    (hleft : ∀ i, ∃ k, (i, k) ∈ E) : (pieceGraph E).Connected := by
  have hreach : ∀ u, (pieceGraph E).Reachable (.inr r) u := by
    rintro (i | k)
    · obtain ⟨k, hk⟩ := hleft i
      exact (hright k).trans (pieceGraph_adj_inr_inl.2 hk).reachable
    · exact hright k
  have : Nonempty (Fin p ⊕ Fin q) := ⟨.inr r⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

/-- Exchanging the two sides is an isomorphism of pieces. -/
def pieceGraphSwap (E : Finset (Fin p × Fin q)) :
    pieceGraph E ≃g pieceGraph (E.map (Equiv.prodComm _ _).toEmbedding) where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (i | k) (j | l) <;> simp

private theorem card_edgeSet_le (E : Finset (Fin p × Fin q)) :
    Nat.card (pieceGraph E).edgeSet ≤ E.card := by
  have hf : Function.Surjective fun x : E =>
      (⟨s(.inl x.1.1, .inr x.1.2), x.2⟩ : (pieceGraph E).edgeSet) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      rcases u with i | k <;> rcases v with j | l
      · simp at he
      · exact ⟨⟨(i, l), he⟩, rfl⟩
      · exact ⟨⟨(j, k), he⟩, Subtype.ext Sym2.eq_swap⟩
      · simp at he
  simpa using Nat.card_le_card_of_surjective _ hf

end Graph

/-- The number of connected bipartite graphs with at most `j` edges on `p` labelled left and
`q` labelled right vertices. -/
def pieceCount (j p q : ℕ) : ℕ :=
  (@Finset.filter _ (fun E : Finset (Fin p × Fin q) => E.card ≤ j ∧ (pieceGraph E).Connected)
    (Classical.decPred _) Finset.univ).card

/-- A connected piece has at most one more vertex than edges, so pieces with at most `j` edges
have at most `j + 1` vertices. -/
theorem pieceCount_eq_zero {j p q : ℕ} (h : j + 1 < p + q) : pieceCount j p q = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun E hE => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
  obtain ⟨hcard, hconn⟩ := hE
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := card_edgeSet_le E
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at h1 h2
  lia

/-- The number of pieces is symmetric in the two sides. -/
theorem pieceCount_comm (j p q : ℕ) : pieceCount j p q = pieceCount j q p := by
  rw [pieceCount, pieceCount]
  refine Finset.card_bij (fun E _ => E.map (Equiv.prodComm _ _).toEmbedding) ?_ ?_ ?_
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hE ⊢
    exact ⟨hE.1, (pieceGraphSwap E).connected_iff.1 hE.2⟩
  · intro E _ E' _ h
    exact Finset.map_injective _ h
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    refine ⟨E.map (Equiv.prodComm _ _).toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map]
      exact ⟨hE.1, (pieceGraphSwap E).connected_iff.1 hE.2⟩
    · ext x
      simp

/-- **Stars.** For `p ≤ j` there is exactly one piece with `p` left vertices and one right
vertex. -/
theorem pieceCount_one {j p : ℕ} (hp : p ≤ j) : pieceCount j p 1 = 1 := by
  rw [pieceCount, Finset.card_eq_one]
  refine ⟨Finset.univ, ?_⟩
  ext E
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hE⟩
    refine Finset.eq_univ_of_forall fun ⟨i, k⟩ => ?_
    obtain ⟨k', hk'⟩ := exists_mem_of_connected hE 0 i
    rwa [Subsingleton.elim k k']
  · rintro rfl
    refine ⟨by simpa using hp, pieceGraph_connected 0 (fun k => ?_) fun i => ⟨0, by simp⟩⟩
    rw [Subsingleton.elim k 0]

section Trees

variable {n : ℕ}

/-- The number of edges of a piece with two right vertices, counted at the left vertices. -/
theorem card_eq_sum_two (E : Finset (Fin n × Fin 2)) :
    E.card = ∑ i, ((if (i, 0) ∈ E then 1 else 0) + if (i, 1) ∈ E then 1 else 0) := by
  have h := Finset.card_filter (· ∈ E) (Finset.univ : Finset (Fin n × Fin 2))
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  rw [h, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

/-- A connected piece with two right vertices has a left vertex adjacent to both. -/
theorem exists_both_of_connected {E : Finset (Fin n × Fin 2)} (hE : (pieceGraph E).Connected) :
    ∃ i, (i, 0) ∈ E ∧ (i, 1) ∈ E := by
  by_contra hno
  push Not at hno
  have hS : ∀ u v, (pieceGraph E).Adj u v → Sum.elim (fun i => (i, 0) ∈ E) (· = 0) u →
      Sum.elim (fun i => (i, 0) ∈ E) (fun k : Fin 2 => k = 0) v := by
    rintro (i | k) (j | l) h hu
    · simp at h
    · simp only [Sum.elim_inl, Sum.elim_inr] at hu ⊢
      fin_cases l
      · rfl
      · exact absurd h (hno i hu)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hu ⊢
      exact hu ▸ h
    · simp at h
  obtain ⟨w⟩ := hE.preconnected (.inr 0) (.inr 1)
  have := mem_of_walk _ hS w rfl
  simp at this

private theorem ite_add_ite_fin_two (k : Fin 2) :
    ((if k = 0 then 1 else 0) + if k = 1 then 1 else 0) = 1 := by
  fin_cases k <;> rfl

private theorem one_le_of_mem {E : Finset (Fin n × Fin 2)} {i : Fin n} {k : Fin 2}
    (hk : (i, k) ∈ E) : 1 ≤ (if (i, 0) ∈ E then 1 else 0) + if (i, 1) ∈ E then 1 else 0 := by
  fin_cases k <;> simp_all

/-- The spanning tree of `K_{n,2}` in which `i₀` is adjacent to both right vertices and every
other left vertex `i` is adjacent to `c i`. -/
def treeEdges (i₀ : Fin n) (c : {i // i ≠ i₀} → Fin 2) : Finset (Fin n × Fin 2) :=
  Finset.univ.filter fun e => ∀ h : e.1 ≠ i₀, c ⟨e.1, h⟩ = e.2

/-- Membership in `treeEdges`. -/
theorem mem_treeEdges {i₀ : Fin n} {c : {i // i ≠ i₀} → Fin 2} {i : Fin n} {k : Fin 2} :
    (i, k) ∈ treeEdges i₀ c ↔ ∀ h : i ≠ i₀, c ⟨i, h⟩ = k := by
  simp [treeEdges]

private theorem card_treeEdges (i₀ : Fin n) (c : {i // i ≠ i₀} → Fin 2) :
    (treeEdges i₀ c).card = n + 1 := by
  rw [card_eq_sum_two]
  have h (i : Fin n) : ((if (i, 0) ∈ treeEdges i₀ c then 1 else 0) +
      if (i, 1) ∈ treeEdges i₀ c then 1 else 0) = 1 + if i = i₀ then 1 else 0 := by
    by_cases hi : i = i₀
    · subst hi
      simp [mem_treeEdges]
    · simpa [mem_treeEdges, hi] using ite_add_ite_fin_two (c ⟨i, hi⟩)
  simp [h, Finset.sum_add_distrib]

private theorem connected_treeEdges (i₀ : Fin n) (c : {i // i ≠ i₀} → Fin 2) :
    (pieceGraph (treeEdges i₀ c)).Connected := by
  have hi₀ (k : Fin 2) : (i₀, k) ∈ treeEdges i₀ c := mem_treeEdges.2 fun h => absurd rfl h
  refine pieceGraph_connected 0 (fun k => ?_) fun i => ?_
  · fin_cases k
    · rfl
    · exact (pieceGraph_adj_inr_inl.2 (hi₀ 0)).reachable.trans
        (pieceGraph_adj_inl_inr.2 (hi₀ 1)).reachable
  · by_cases hi : i = i₀
    · exact ⟨0, hi ▸ hi₀ 0⟩
    · exact ⟨c ⟨i, hi⟩, mem_treeEdges.2 fun _ => rfl⟩

/-- **Tree count.** The connected bipartite graphs with at most `n + 1` edges on `n` left and
two right vertices are the spanning trees of `K_{n,2}`; there are `n 2^{n-1}` of them. -/
theorem pieceCount_succ_two (n : ℕ) : pieceCount (n + 1) n 2 = n * 2 ^ (n - 1) := by
  have hD : (Finset.univ.sigma fun i₀ : Fin n =>
      (Finset.univ : Finset ({i // i ≠ i₀} → Fin 2))).card = n * 2 ^ (n - 1) := by
    simp
  rw [← hD, pieceCount]
  symm
  refine Finset.card_bij (fun x _ => treeEdges x.1 x.2) ?_ ?_ ?_
  · rintro ⟨i₀, c⟩ -
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(card_treeEdges i₀ c).le, connected_treeEdges i₀ c⟩
  · rintro ⟨i₀, c⟩ - ⟨i₁, c'⟩ - h
    simp only at h
    obtain rfl : i₀ = i₁ := by
      by_contra hne
      have h0 : (i₀, 0) ∈ treeEdges i₁ c' := h ▸ mem_treeEdges.2 fun hh => absurd rfl hh
      have h1 : (i₀, 1) ∈ treeEdges i₁ c' := h ▸ mem_treeEdges.2 fun hh => absurd rfl hh
      exact absurd ((mem_treeEdges.1 h0 hne).symm.trans (mem_treeEdges.1 h1 hne)) (by decide)
    obtain rfl : c = c' := funext fun ⟨i, hi⟩ => by
      have : (i, c ⟨i, hi⟩) ∈ treeEdges i₀ c' := h ▸ mem_treeEdges.2 fun _ => rfl
      exact (mem_treeEdges.1 this hi).symm
    rfl
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    obtain ⟨hcard, hconn⟩ := hE
    have hleft := exists_mem_of_connected hconn 0
    obtain ⟨i₀, h0, h1⟩ := exists_both_of_connected hconn
    have hnot (i₁ : Fin n) (hne : i₁ ≠ i₀) (ha : (i₁, 0) ∈ E) : (i₁, 1) ∉ E := by
      intro hb
      have hle : ∑ i : Fin n, (1 + (if i = i₀ then 1 else 0) + if i = i₁ then 1 else 0) ≤
          E.card := by
        rw [card_eq_sum_two]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi0 : i = i₀
        · subst hi0
          simp [hne.symm, h0, h1]
        · by_cases hi1 : i = i₁
          · subst hi1
            simp [hne, ha, hb]
          · obtain ⟨k, hk⟩ := hleft i
            simpa [hi0, hi1] using one_le_of_mem hk
      simp [Finset.sum_add_distrib] at hle
      lia
    refine ⟨⟨i₀, fun i => if (i.1, 0) ∈ E then 0 else 1⟩, by simp, ?_⟩
    ext ⟨i, k⟩
    rw [mem_treeEdges]
    by_cases hi : i = i₀
    · subst hi
      simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_iff]
      fin_cases k
      · exact h0
      · exact h1
    · by_cases hi0 : (i, 0) ∈ E
      · have := hnot i hi hi0
        fin_cases k <;> simp_all
      · have hi1 : (i, 1) ∈ E := by
          obtain ⟨k', hk'⟩ := hleft i
          fin_cases k' <;> simp_all
        fin_cases k <;> simp_all

/-- **Tree count**, in the form of RealRooted #2683: for `j ≥ 1` there are `(j - 1) 2^{j-2}`
connected bipartite graphs with at most `j` edges on `j - 1` left and two right vertices. -/
theorem pieceCount_pred_two {j : ℕ} (hj : j ≠ 0) :
    pieceCount j (j - 1) 2 = (j - 1) * 2 ^ (j - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact pieceCount_succ_two n

end Trees

/-! ### The block polynomial of connected pieces -/

/-- The block polynomial `∑_{p,q ≥ 1} pieceCount j p q / (p! q!) x^p y^q` of connected
bipartite pieces with at most `j` edges. The outer variable is `y` (right vertices), so
`monomial q (monomial p c) = c x^p y^q`. Pieces have at most `j` vertices on each side
(`pieceCount_eq_zero`), so the sum over `1 ≤ p, q ≤ j` is the full generating function
(`coeff_coeff_pieceBlock`). -/
def pieceBlock (j : ℕ) : ℝ[X][X] :=
  ∑ q ∈ Finset.Icc 1 j, monomial q
    (∑ p ∈ Finset.Icc 1 j, monomial p ((pieceCount j p q : ℝ) / (p.factorial * q.factorial)))

/-- The coefficient of `x^p y^q` in `pieceBlock j`, for all `p` and `q`. -/
theorem coeff_coeff_pieceBlock (j p q : ℕ) :
    ((pieceBlock j).coeff q).coeff p =
      if p = 0 ∨ q = 0 then 0 else (pieceCount j p q : ℝ) / (p.factorial * q.factorial) := by
  have hz (hp : p ≠ 0) (hq : q ≠ 0) (h : ¬(p ≤ j ∧ q ≤ j)) : pieceCount j p q = 0 :=
    pieceCount_eq_zero (by lia)
  have hin : (∑ p' ∈ Finset.Icc 1 j, monomial p'
      ((pieceCount j p' q : ℝ) / (p'.factorial * q.factorial))).coeff p =
      if 1 ≤ p ∧ p ≤ j then (pieceCount j p q : ℝ) / (p.factorial * q.factorial) else 0 := by
    rw [finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_Icc]
  rw [pieceBlock, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_Icc]
  by_cases h0 : p = 0 ∨ q = 0
  · rw [ite_eq_left h0]
    split_ifs with hq
    · rw [hin, ite_eq_right (by lia)]
    · exact coeff_zero p
  · rw [ite_eq_right h0]
    by_cases hpq : p ≤ j ∧ q ≤ j
    · rw [ite_eq_left (by lia), hin, ite_eq_left (by lia)]
    · rw [hz (by tauto) (by tauto) hpq, Nat.cast_zero, zero_div]
      split_ifs with hq
      · rw [hin, ite_eq_right (by lia)]
      · exact coeff_zero p

/-- Pieces use a right vertex: `pieceBlock j` has no `y⁰` term. -/
theorem coeff_zero_pieceBlock (j : ℕ) : (pieceBlock j).coeff 0 = 0 := by
  ext p
  simp [coeff_coeff_pieceBlock]

/-- The support condition: `x^p y^q` occurs in `pieceBlock j` only if `p + q ≤ j + 1`. -/
theorem pieceBlock_support (j : ℕ) :
    ∀ p q, ((pieceBlock j).coeff q).coeff p ≠ 0 → p + q ≤ j + 1 := by
  intro p q h
  by_contra hpq
  rw [coeff_coeff_pieceBlock, pieceCount_eq_zero (by lia)] at h
  simp at h

/-- The star coefficient `a = b_{j,1} = 1/j!`. -/
theorem coeff_pieceBlock_star {j : ℕ} (hj : j ≠ 0) :
    ((pieceBlock j).coeff 1).coeff j = (j.factorial : ℝ)⁻¹ := by
  rw [coeff_coeff_pieceBlock, ite_eq_right (by lia), pieceCount_one le_rfl]
  simp

/-- The tree coefficient `b = b_{j-1,2} = (j - 1) 2^{j-2} / ((j - 1)! 2!)` (zero for `j = 1`). -/
theorem coeff_pieceBlock_tree {j : ℕ} (hj : j ≠ 0) :
    ((pieceBlock j).coeff 2).coeff (j - 1) =
      (((j - 1) * 2 ^ (j - 2) : ℕ) : ℝ) / ((j - 1).factorial * 2) := by
  rw [coeff_coeff_pieceBlock, pieceCount_pred_two hj]
  by_cases h1 : j - 1 = 0
  · simp [h1]
  · rw [ite_eq_right (by lia)]
    norm_num

/-- The limiting variance `v = d² + 2b/a`, unfolded. -/
theorem blockVariance_eq (B : ℝ[X][X]) (d : ℕ) :
    blockVariance B d = (d : ℝ) ^ 2 + 2 * (B.coeff 2).coeff (d - 1) / (B.coeff 1).coeff d := by
  rw [blockVariance]

/-- **Limiting variance for connected pieces** (RealRooted #2683). For pieces with at most
`j ≥ 1` edges, `v = j² + j (j - 1) 2^{j-2}`; in particular `v = 1` for `j = 1`. -/
theorem blockVariance_pieceBlock {j : ℕ} (hj : j ≠ 0) :
    blockVariance (pieceBlock j) j = (j : ℝ) ^ 2 + j * (j - 1) * 2 ^ (j - 2) := by
  rw [blockVariance_eq, coeff_pieceBlock_star hj, coeff_pieceBlock_tree hj]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rcases n with _ | n
  · norm_num
  · simp only [Nat.succ_eq_add_one, show n + 1 + 1 - 2 = n by lia, Nat.add_sub_cancel,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ### The eventual conclusions for the applications -/

/-- All eventual conclusions of RealRooted #2683 for one block polynomial: for fixed `n` and
large `m`, `P_{m,n}` has degree `n` and `n` simple negative roots, and strictly interlaces
`P_{m,n+1}`, `P_{m+1,n+1}` and `P_{m+1,n}`. -/
theorem eventually_blockRow_interlacing {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (hd : d ≠ 0)
    (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, HasSimpleNegativeRoots (blockRow B m n) ∧
      (blockRow B m n).natDegree = n ∧
      StrictInterlaces (blockRow B m n) (blockRow B m (n + 1)) ∧
      StrictInterlaces (blockRow B m n) (blockRow B (m + 1) (n + 1)) ∧
      StrictInterlaces (blockRow B m n) (blockRow B (m + 1) n) := by
  filter_upwards [eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb n,
    eventually_strictInterlaces_blockRow_succ hB0 hsupp hd ha hb n,
    eventually_strictInterlaces_blockRow_succ_succ hB0 hsupp hd ha hb n,
    eventually_strictInterlaces_blockRow_succ_left hB0 hsupp hd ha hb n] with m h1 h2 h3 h4
  exact ⟨h1.1, h1.2, h2, h3, h4⟩

private theorem coeff_pieceBlock_star_pos {j : ℕ} (hj : j ≠ 0) :
    0 < ((pieceBlock j).coeff 1).coeff j := by
  rw [coeff_pieceBlock_star hj]
  positivity

private theorem coeff_pieceBlock_tree_nonneg {j : ℕ} (hj : j ≠ 0) :
    0 ≤ ((pieceBlock j).coeff 2).coeff (j - 1) := by
  rw [coeff_pieceBlock_tree hj]
  positivity

/-- **Hermite limit for connected pieces** (RealRooted #2683). For pieces with at most `j ≥ 1`
edges, `m^{n/2} P_{m,n}((-1 + z/√m) j!/m^j) → Hₙ(z; j² + j (j - 1) 2^{j-2})`
coefficientwise. -/
theorem tendsto_coeff_scaledBlockRow_pieceBlock {j : ℕ} (hj : j ≠ 0) (n k : ℕ) :
    Tendsto (fun m : ℕ => (scaledBlockRow (pieceBlock j) j m n).coeff k) atTop
      (𝓝 ((hermiteHomogeneous X
        (C (-((j : ℝ) ^ 2 + j * (j - 1) * 2 ^ (j - 2)) / 2)) n).coeff k)) := by
  rw [← blockVariance_pieceBlock hj]
  exact tendsto_coeff_scaledBlockRow (coeff_zero_pieceBlock j) (pieceBlock_support j)
    (coeff_pieceBlock_star_pos hj).ne' n k

/-- **Eventual simple roots and strict interlacing for connected pieces** (RealRooted #2683),
for pieces with at most `j ≥ 1` edges. -/
theorem eventually_pieceBlock_interlacing {j : ℕ} (hj : j ≠ 0) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, HasSimpleNegativeRoots (blockRow (pieceBlock j) m n) ∧
      (blockRow (pieceBlock j) m n).natDegree = n ∧
      StrictInterlaces (blockRow (pieceBlock j) m n) (blockRow (pieceBlock j) m (n + 1)) ∧
      StrictInterlaces (blockRow (pieceBlock j) m n)
        (blockRow (pieceBlock j) (m + 1) (n + 1)) ∧
      StrictInterlaces (blockRow (pieceBlock j) m n) (blockRow (pieceBlock j) (m + 1) n) :=
  eventually_blockRow_interlacing (coeff_zero_pieceBlock j) (pieceBlock_support j) hj
    (coeff_pieceBlock_star_pos hj) (coeff_pieceBlock_tree_nonneg hj) n

/-! ### Full cap three -/

/-- The full cap-three block polynomial
`B = xy + (x²y + xy²)/2 + (x³y + xy³)/6 + x²y²`, written with
`monomial q (monomial p c) = c x^p y^q`. -/
def capThree : ℝ[X][X] :=
  monomial 1 (monomial 1 1) + monomial 1 (monomial 2 (1 / 2)) +
    monomial 2 (monomial 1 (1 / 2)) + monomial 1 (monomial 3 (1 / 6)) +
    monomial 3 (monomial 1 (1 / 6)) + monomial 2 (monomial 2 1)

/-- Full cap three is the connected-piece family with at most three edges. -/
theorem pieceBlock_three : pieceBlock 3 = capThree := by
  have h1 (p : ℕ) (hp : p ≤ 3) : pieceCount 3 1 p = 1 := by
    rw [pieceCount_comm, pieceCount_one hp]
  have h22 : pieceCount 3 2 2 = 4 := pieceCount_succ_two 2
  have h23 : pieceCount 3 2 3 = 0 := pieceCount_eq_zero (by norm_num)
  have h32 : pieceCount 3 3 2 = 0 := pieceCount_eq_zero (by norm_num)
  have h33 : pieceCount 3 3 3 = 0 := pieceCount_eq_zero (by norm_num)
  rw [pieceBlock, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  have h4 : (4 : ℝ) / (2 * 2) = 1 := by norm_num
  simp [pieceCount_one, h1, h22, h23, h32, h33, h4, Nat.factorial, capThree]
  abel

/-- The parameters of full cap three: `a = b_{3,1} = 1/6` and `b = b_{2,2} = 1`. -/
theorem coeff_capThree : (capThree.coeff 1).coeff 3 = 1 / 6 ∧ (capThree.coeff 2).coeff 2 = 1 := by
  rw [← pieceBlock_three]
  refine ⟨?_, ?_⟩
  · rw [coeff_pieceBlock_star three_ne_zero]
    norm_num [Nat.factorial]
  · rw [show (2 : ℕ) = 3 - 1 from rfl, coeff_pieceBlock_tree three_ne_zero]
    norm_num

/-- **Full cap three** (RealRooted #2683): `(d, a, b, v) = (3, 1/6, 1, 21)`. -/
theorem blockVariance_capThree : blockVariance capThree 3 = 21 := by
  rw [← pieceBlock_three, blockVariance_pieceBlock three_ne_zero]
  norm_num

/-- **Hermite limit for full cap three** (RealRooted #2683):
`m^{n/2} P_{m,n}(6(-1 + z/√m)/m³) → Hₙ(z; 21)` coefficientwise. -/
theorem tendsto_coeff_scaledBlockRow_capThree (n k : ℕ) :
    Tendsto (fun m : ℕ => (scaledBlockRow capThree 3 m n).coeff k) atTop
      (𝓝 ((hermiteHomogeneous X (C (-21 / 2)) n).coeff k)) := by
  rw [← blockVariance_capThree, ← pieceBlock_three]
  exact tendsto_coeff_scaledBlockRow (coeff_zero_pieceBlock 3) (pieceBlock_support 3)
    (coeff_pieceBlock_star_pos three_ne_zero).ne' n k

/-- **Eventual simple roots and strict interlacing for full cap three** (RealRooted #2683). -/
theorem eventually_capThree_interlacing (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, HasSimpleNegativeRoots (blockRow capThree m n) ∧
      (blockRow capThree m n).natDegree = n ∧
      StrictInterlaces (blockRow capThree m n) (blockRow capThree m (n + 1)) ∧
      StrictInterlaces (blockRow capThree m n) (blockRow capThree (m + 1) (n + 1)) ∧
      StrictInterlaces (blockRow capThree m n) (blockRow capThree (m + 1) n) := by
  rw [← pieceBlock_three]
  exact eventually_pieceBlock_interlacing three_ne_zero n

end RealRooted.BipartiteClustering
