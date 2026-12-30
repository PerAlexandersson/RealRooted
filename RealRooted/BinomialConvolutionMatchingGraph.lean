module

public import RealRooted.BinomialConvolutionMatching
public import RealRooted.Graph.IndependencePolynomial.SimplicialCliqueDeletion
import RealRooted.BinomialConvolutionMatchingComposition
import RealRooted.Graph.IndependencePolynomial.Recurrence
import RealRooted.HeilmannLieb
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.MultiplierSequence.JensenHypergeometric

/-!
# The decorated complete graph behind the matching derivative map

RealRooted #2360 (weighted-matching extension) explains the preservation properties of
`A_{a,b} f(x) = ∑_k (b x)^k / k! f^{(2k)}(a x)` by weighted matchings. For
`f = ∏_{i ∈ S} (X + r_i)`, take a complete graph on the base vertices `S` with edge weight
`γ = 2 b / a`, and attach to each base vertex `i` a private pendant edge of weight `r_i`.
If `Z_S` is the weighted matching-generating polynomial of this decorated complete graph, then
`A_{a,b} f (y / a) = y^{|S|} Z_S (1 / y)`. In Lean the right side is the ambient-degree
reciprocal `reciprocalShift |S| Z_S`, and the substitution `y = a x` is `comp (C a * X)`.

We prove the identity by the vertex recurrence on both sides. Clique deletion in the line
graph at the new base vertex `v` gives
`Z_{S ∪ v} = (1 + r_v X) Z_S + ∑_{i ∈ S} γ X Z_{S \ i}`, while
`A ((X + r_v) f) = (a X + r_v) A f + 2 b X A f'` and `f' = ∑_i f / (X + r_i)`.

Deleting the base vertex `i` of the full graph leaves its pendant vertex isolated, and what
remains is the decorated graph of `f / (X + r_i)`. Weighted vertex-deletion interlacing,
reciprocation at consecutive ambient degrees and dilation give
`A_{a,b} (f / (X + r_i)) ≪ A_{a,b} f`, while the weighted Heilmann--Lieb theorem shows that
`A_{a,b} f` is PF. These conclusions are already proved in
`RealRooted.BinomialConvolutionMatching` through the even-derivative operator; this module
supplies the graph-theoretic proof suggested in the issue.
-/

@[expose] public section

open Polynomial Finset
open RealRooted.Graph

noncomputable section

namespace RealRooted

/-- The decorated complete graph on `ι ⊕ ι`: the base vertices `Sum.inl i` form a complete
graph, and each base vertex `Sum.inl i` carries one private pendant vertex `Sum.inr i`. -/
def decoratedCompleteGraph (ι : Type*) : SimpleGraph (ι ⊕ ι) where
  Adj u v := u ≠ v ∧ (u.isLeft ∧ v.isLeft ∨ Sum.elim id id u = Sum.elim id id v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {ι : Type*}

/-- Two base vertices are adjacent exactly when they are distinct. -/
@[simp] theorem decoratedCompleteGraph_adj_inl_inl {i j : ι} :
    (decoratedCompleteGraph ι).Adj (.inl i) (.inl j) ↔ i ≠ j := by
  simp [decoratedCompleteGraph]

/-- A base vertex is adjacent only to its own pendant vertex. -/
@[simp] theorem decoratedCompleteGraph_adj_inl_inr {i j : ι} :
    (decoratedCompleteGraph ι).Adj (.inl i) (.inr j) ↔ i = j := by
  simp [decoratedCompleteGraph]

/-- A pendant vertex is adjacent only to its own base vertex. -/
@[simp] theorem decoratedCompleteGraph_adj_inr_inl {i j : ι} :
    (decoratedCompleteGraph ι).Adj (.inr i) (.inl j) ↔ i = j := by
  simp [decoratedCompleteGraph]

/-- Pendant vertices are pairwise nonadjacent. -/
@[simp] theorem decoratedCompleteGraph_not_adj_inr_inr {i j : ι} :
    ¬ (decoratedCompleteGraph ι).Adj (.inr i) (.inr j) := by
  simp [decoratedCompleteGraph]

/-- Edge weights on the decorated complete graph: `γ` on base edges and `r i` on the pendant
edge at `Sum.inl i`. The value on non-edges is irrelevant. -/
def decoratedWeight (γ : ℝ) (r : ι → ℝ) : Sym2 (ι ⊕ ι) → ℝ :=
  Sym2.lift ⟨fun u v => match u, v with
    | .inl _, .inl _ => γ
    | .inl _, .inr j => r j
    | .inr i, .inl _ => r i
    | .inr _, .inr _ => 0, by rintro (i | i) (j | j) <;> rfl⟩

/-- Base edges carry the weight `γ`. -/
@[simp] theorem decoratedWeight_inl_inl (γ : ℝ) (r : ι → ℝ) (i j : ι) :
    decoratedWeight γ r s(.inl i, .inl j) = γ := rfl

/-- The pendant edge at `Sum.inl j` carries the weight `r j`. -/
@[simp] theorem decoratedWeight_inl_inr (γ : ℝ) (r : ι → ℝ) (i j : ι) :
    decoratedWeight γ r s(.inl i, .inr j) = r j := rfl

/-- Nonnegative base and pendant weights give nonnegative decorated weights. -/
theorem decoratedWeight_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (e : Sym2 (ι ⊕ ι)) : 0 ≤ decoratedWeight γ r e := by
  induction e using Sym2.ind with
  | h u v =>
    rcases u with i | i <;> rcases v with j | j
    exacts [hγ, hr j, hr i, le_rfl]

/-- Every edge of the decorated complete graph is a base edge or a pendant edge. -/
private theorem decorated_edge_cases (e : (decoratedCompleteGraph ι).edgeSet) :
    (∃ i j, i ≠ j ∧ (e : Sym2 (ι ⊕ ι)) = s(.inl i, .inl j)) ∨
      ∃ i, (e : Sym2 (ι ⊕ ι)) = s(.inl i, .inr i) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with i | i <;> rcases v with j | j
    · exact Or.inl ⟨i, j, by simpa using he, rfl⟩
    · obtain rfl : i = j := by simpa using he
      exact Or.inr ⟨i, rfl⟩
    · obtain rfl : i = j := by simpa using he
      exact Or.inr ⟨i, Sym2.eq_swap⟩
    · exact absurd he (by simp)

/-- The edges of the decorated complete graph spanned by the base vertices in `S` and their
pendant vertices. -/
def decoratedEdgeSupport [Fintype ι] (S : Finset ι) :
    Finset (decoratedCompleteGraph ι).edgeSet := by
  classical
  exact univ.filter fun e => ∀ v ∈ (e : Sym2 (ι ⊕ ι)), Sum.elim id id v ∈ S

/-- An edge lies in the support of `S` when both endpoints have base index in `S`. -/
theorem mem_decoratedEdgeSupport [Fintype ι] {S : Finset ι}
    {e : (decoratedCompleteGraph ι).edgeSet} :
    e ∈ decoratedEdgeSupport S ↔ ∀ v ∈ (e : Sym2 (ι ⊕ ι)), Sum.elim id id v ∈ S := by
  simp [decoratedEdgeSupport]

/-- The weighted matching-generating polynomial of the decorated complete graph on the base
vertices in `S` and their pendant vertices: base edges have weight `γ` and the pendant edge at
`i` has weight `r i`. It is the weighted independence polynomial of the line graph on the
support `decoratedEdgeSupport S`. -/
def decoratedMatchingPolynomial [Fintype ι] [DecidableEq ι] (γ : ℝ) (r : ι → ℝ)
    (S : Finset ι) : ℝ[X] := by
  classical
  exact weightedIndepPolyOn (decoratedCompleteGraph ι).lineGraph (decoratedEdgeSupport S)
    fun e => decoratedWeight γ r e

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- The empty decorated graph has matching polynomial `1`. -/
theorem decoratedMatchingPolynomial_empty (γ : ℝ) (r : ι → ℝ) :
    decoratedMatchingPolynomial γ r ∅ = 1 := by
  classical
  have h : decoratedEdgeSupport (∅ : Finset ι) = ∅ := by
    ext f
    simp only [mem_decoratedEdgeSupport, notMem_empty, iff_false]
    exact fun h => h _ (Sym2.out_fst_mem _)
  rw [show decoratedMatchingPolynomial γ r ∅ = weightedIndepPolyOn
      (decoratedCompleteGraph ι).lineGraph (decoratedEdgeSupport ∅)
      (fun e => decoratedWeight γ r e) from rfl, h, weightedIndepPolyOn_empty]

/-- **Vertex recurrence.** Inserting a base vertex `v` with its pendant edge:
`Z_{S ∪ v} = (1 + r_v X) Z_S + ∑_{i ∈ S} γ X Z_{S \ i}`. This is clique deletion in the line
graph at the clique of edges through `Sum.inl v`. -/
theorem decoratedMatchingPolynomial_insert (γ : ℝ) (r : ι → ℝ) {S : Finset ι} {v : ι}
    (hv : v ∉ S) :
    decoratedMatchingPolynomial γ r (insert v S) =
      (1 + C (r v) * X) * decoratedMatchingPolynomial γ r S +
        ∑ i ∈ S, C γ * X * decoratedMatchingPolynomial γ r (S.erase i) := by
  classical
  have hp : s(Sum.inl v, Sum.inr v) ∈ (decoratedCompleteGraph ι).edgeSet := by simp
  have hb (i : ι) (hi : i ∈ S) :
      s(Sum.inl v, Sum.inl i) ∈ (decoratedCompleteGraph ι).edgeSet := by
    simpa using fun h : v = i => hv (h ▸ hi)
  obtain ⟨K, hKdef⟩ : ∃ K, K = (decoratedEdgeSupport (insert v S)).filter
      fun e : (decoratedCompleteGraph ι).edgeSet => Sum.inl v ∈ (e : Sym2 (ι ⊕ ι)) :=
    ⟨_, rfl⟩
  have hK : (decoratedCompleteGraph ι).lineGraph.IsClique (K : Set _) := by
    intro e he f hf hef
    rw [mem_coe, hKdef, mem_filter] at he hf
    exact SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hef, _, he.2, hf.2⟩
  have hKE : K ⊆ decoratedEdgeSupport (insert v S) := hKdef ▸ filter_subset _ _
  have hpK : (⟨_, hp⟩ : (decoratedCompleteGraph ι).edgeSet) ∈ K := by
    rw [hKdef, mem_filter, mem_decoratedEdgeSupport]
    simp
  have hsdiff : decoratedEdgeSupport (insert v S) \ K = decoratedEdgeSupport S := by
    ext f
    rw [mem_sdiff, hKdef, mem_filter]
    rcases decorated_edge_cases f with ⟨i, j, -, hf⟩ | ⟨i, hf⟩ <;>
      simp [mem_decoratedEdgeSupport, hf] <;> grind
  have hpend : deleteClosedNeighborSupport (decoratedCompleteGraph ι).lineGraph
      (decoratedEdgeSupport (insert v S)) ⟨_, hp⟩ = decoratedEdgeSupport S := by
    ext f
    simp only [deleteClosedNeighborSupport, mem_filter, mem_erase]
    rcases decorated_edge_cases f with ⟨i, j, -, hf⟩ | ⟨i, hf⟩ <;>
      simp [mem_decoratedEdgeSupport, SimpleGraph.lineGraph_adj_iff_exists, Subtype.ext_iff,
        hf] <;> grind
  have hbase (i : ι) (hi : i ∈ S) : deleteClosedNeighborSupport
      (decoratedCompleteGraph ι).lineGraph (decoratedEdgeSupport (insert v S)) ⟨_, hb i hi⟩ =
        decoratedEdgeSupport (S.erase i) := by
    ext f
    simp only [deleteClosedNeighborSupport, mem_filter, mem_erase]
    rcases decorated_edge_cases f with ⟨j, k, -, hf⟩ | ⟨j, hf⟩ <;>
      simp [mem_decoratedEdgeSupport, SimpleGraph.lineGraph_adj_iff_exists, Subtype.ext_iff,
        hf] <;> grind
  have hsum : ∑ e ∈ K.erase ⟨_, hp⟩, C (decoratedWeight γ r e) * X *
        weightedIndepPolyOn (decoratedCompleteGraph ι).lineGraph
          (deleteClosedNeighborSupport (decoratedCompleteGraph ι).lineGraph
            (decoratedEdgeSupport (insert v S)) e) (fun e => decoratedWeight γ r e) =
      ∑ i ∈ S, C γ * X * decoratedMatchingPolynomial γ r (S.erase i) := by
    symm
    refine sum_bij (fun i hi => (⟨_, hb i hi⟩ : (decoratedCompleteGraph ι).edgeSet))
      (fun i hi => ?_) (fun i hi j hj h => ?_) (fun f hf => ?_) (fun i hi => ?_)
    · rw [mem_erase, hKdef, mem_filter, mem_decoratedEdgeSupport]
      simp [hi]
    · simp only [Subtype.mk.injEq, Sym2.eq_iff, Sum.inl.injEq] at h
      grind
    · rw [mem_erase, hKdef, mem_filter, mem_decoratedEdgeSupport] at hf
      obtain ⟨hfp, hfE, hvf⟩ := hf
      rcases decorated_edge_cases f with ⟨i, j, hij, hf'⟩ | ⟨i, hf'⟩
      · rw [hf'] at hfE hvf
        simp only [Sym2.mem_iff, Sum.inl.injEq] at hvf
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sum.elim_inl, id_eq,
          mem_insert] at hfE
        rcases hvf with rfl | rfl
        · exact ⟨j, by grind, Subtype.ext hf'.symm⟩
        · exact ⟨i, by grind, Subtype.ext (Sym2.eq_swap.trans hf'.symm)⟩
      · rw [hf'] at hvf
        simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hvf
        subst hvf
        exact absurd (Subtype.ext hf') hfp
    · dsimp only
      rw [hbase i hi]
      rfl
  rw [show decoratedMatchingPolynomial γ r (insert v S) =
      weightedIndepPolyOn (decoratedCompleteGraph ι).lineGraph
        (decoratedEdgeSupport (insert v S)) (fun e => decoratedWeight γ r e) from rfl,
    weightedIndepPolyOn_sdiff_clique _ _ _ K hK hKE, hsdiff, ← add_sum_erase K _ hpK, hsum,
    hpend]
  change decoratedMatchingPolynomial γ r S +
    (C (r v) * X * decoratedMatchingPolynomial γ r S + _) = _
  ring

/-- The decorated matching polynomial on `S` has degree at most `|S|`. -/
theorem natDegree_decoratedMatchingPolynomial_le (γ : ℝ) (r : ι → ℝ) (S : Finset ι) :
    (decoratedMatchingPolynomial γ r S).natDegree ≤ S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [decoratedMatchingPolynomial_empty]
    · have hvT : v ∉ S.erase v := notMem_erase v S
      rw [← insert_erase hv, decoratedMatchingPolynomial_insert γ r hvT,
        card_insert_of_notMem hvT]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · exact (natDegree_mul_le_of_le (by compute_degree!) (ih _ (erase_ssubset hv))).trans
          (by lia)
      · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        have h := ih _ ((erase_ssubset hi).trans (erase_ssubset hv))
        have hc := card_erase_le (s := S.erase v) (a := i)
        exact (natDegree_mul_le_of_le ((natDegree_C_mul_le γ X).trans natDegree_X_le) h).trans
          (by lia)

/-- Decorated matching polynomials have nonnegative coefficients for nonnegative weights. -/
theorem hasNonnegCoeffs_decoratedMatchingPolynomial {γ : ℝ} (hγ : 0 ≤ γ) {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (S : Finset ι) :
    HasNonnegCoeffs (decoratedMatchingPolynomial γ r S) := by
  classical
  exact weightedIndepPolyOn_hasNonnegCoeffs _ fun e _ => decoratedWeight_nonneg hγ hr e

/-- On all base vertices, the decorated matching polynomial is the weighted
matching-generating polynomial of the decorated complete graph. -/
theorem decoratedMatchingPolynomial_univ (γ : ℝ) (r : ι → ℝ) :
    decoratedMatchingPolynomial γ r univ = weightedMatchingGeneratingPolynomial
      (decoratedCompleteGraph ι) fun e => decoratedWeight γ r e := by
  classical
  rw [weightedMatchingGeneratingPolynomial, weightedIndepPoly_eq_weightedIndepPolyOn_univ]
  unfold decoratedMatchingPolynomial
  congr 1
  ext e
  simp [mem_decoratedEdgeSupport]

/-- **Vertex deletion.** Deleting the base vertex `Sum.inl i` (all edges through it) leaves the
pendant vertex `Sum.inr i` isolated; the remaining matching polynomial is the decorated
matching polynomial on the other base vertices. -/
theorem decoratedMatchingPolynomial_erase (γ : ℝ) (r : ι → ℝ) (i : ι) :
    decoratedMatchingPolynomial γ r (univ.erase i) =
      weightedMatchingGeneratingPolynomialDeleteVertex (decoratedCompleteGraph ι)
        (fun e => decoratedWeight γ r e) (.inl i) := by
  classical
  unfold decoratedMatchingPolynomial weightedMatchingGeneratingPolynomialDeleteVertex
  congr 1
  ext e
  rcases decorated_edge_cases e with ⟨j, k, -, he⟩ | ⟨j, he⟩ <;>
    simp [mem_decoratedEdgeSupport, he] <;> grind

private theorem reflect_finsetSum {κ : Type*} (s : Finset κ) (f : κ → ℝ[X]) (N : ℕ) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  ext n
  simp only [coeff_reflect, finsetSum_coeff]

/-- **Ambient-degree reciprocation of the vertex recurrence.** With `R_S = X^{|S|} Z_S(1/X)`,
`R_{S ∪ v} = (X + r_v) R_S + ∑_{i ∈ S} γ X R_{S \ i}`. -/
theorem reciprocalShift_decoratedMatchingPolynomial_insert (γ : ℝ) (r : ι → ℝ)
    {S : Finset ι} {v : ι} (hv : v ∉ S) :
    reciprocalShift (insert v S).card (decoratedMatchingPolynomial γ r (insert v S)) =
      (X + C (r v)) * reciprocalShift S.card (decoratedMatchingPolynomial γ r S) +
        ∑ i ∈ S, C γ * X *
          reciprocalShift (S.erase i).card (decoratedMatchingPolynomial γ r (S.erase i)) := by
  rw [decoratedMatchingPolynomial_insert γ r hv, card_insert_of_notMem hv]
  simp only [reciprocalShift]
  rw [reflect_add, reflect_finsetSum]
  congr 1
  · rw [add_comm S.card 1, reflect_mul (1 + C (r v) * X) _ (F := 1) (by compute_degree!)
      (natDegree_decoratedMatchingPolynomial_le γ r S)]
    congr 1
    simp [reflect_add, reflect_one, reflect_C_mul]
  · refine sum_congr rfl fun i hi => ?_
    have hdeg := natDegree_decoratedMatchingPolynomial_le γ r (S.erase i)
    have hcard : S.card + 1 = 1 + ((S.erase i).card + 1) := by
      rw [card_erase_of_mem hi]
      have := card_pos.2 ⟨i, hi⟩
      lia
    rw [hcard, mul_assoc, reflect_C_mul, reflect_mul X _ (F := 1) natDegree_X_le
      (hdeg.trans (Nat.le_succ _)), reflect_one_X, one_mul]
    exact (congrArg (C γ * ·) (reciprocalShift_succ_eq_X_mul hdeg)).trans (mul_assoc _ _ _).symm

/-- **Decorated-complete-graph identity** (RealRooted #2360). For `a ≠ 0`, the matching
derivative map of `∏_{i ∈ S} (X + r_i)` is the ambient-degree reciprocal of the weighted
matching-generating polynomial of the decorated complete graph with base-edge weight
`2 b / a` and pendant weights `r_i`, dilated by `a`:
`A_{a,b} f (y / a) = y^{|S|} Z_S (1 / y)`. -/
theorem matchingDerivativeMap_prod_eq_reciprocalShift {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (r : ι → ℝ) (S : Finset ι) :
    matchingDerivativeMap a b (∏ i ∈ S, (X + C (r i))) =
      (reciprocalShift S.card (decoratedMatchingPolynomial (2 * b / a) r S)).comp
        (C a * X) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [decoratedMatchingPolynomial_empty, reciprocalShift, reflect_one,
        matchingDerivativeMap_apply, evenDerivativeOperator]
    · have hvT : v ∉ S.erase v := notMem_erase v S
      have hT := ih _ (erase_ssubset hv)
      have hTi (i : ι) (hi : i ∈ S.erase v) :=
        ih _ ((erase_ssubset hi).trans (erase_ssubset hv))
      have hγ (Q : ℝ[X]) : C (2 * b / a) * (C a * X) * Q = C (2 * b) * X * Q := by
        rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ ha]
      rw [← insert_erase hv, prod_insert hvT,
        reciprocalShift_decoratedMatchingPolynomial_insert _ r hvT, add_mul, map_add,
        matchingDerivativeMap_X_mul ha, linearMap_C_mul, derivative_prod_finset, map_sum, hT]
      simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one]
      rw [sum_congr rfl hTi]
      simp only [add_comp, mul_comp, X_comp, C_comp, Polynomial.sum_comp, hγ, mul_sum]
      ring

/-- The decorated-complete-graph identity in evaluated form, as stated in RealRooted #2360:
`A_{a,b} f (y / a) = y^{|S|} Z_S (1 / y)` for `y ≠ 0`. -/
theorem eval_matchingDerivativeMap_prod {a : ℝ} (ha : a ≠ 0) (b : ℝ) (r : ι → ℝ)
    (S : Finset ι) {y : ℝ} (hy : y ≠ 0) :
    (matchingDerivativeMap a b (∏ i ∈ S, (X + C (r i)))).eval (y / a) =
      y ^ S.card * (decoratedMatchingPolynomial (2 * b / a) r S).eval y⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hy)
  have h := eval₂_reflect_mul_pow (RingHom.id ℝ) y⁻¹ S.card _
    (natDegree_decoratedMatchingPolynomial_le (2 * b / a) r S)
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
  rw [matchingDerivativeMap_prod_eq_reciprocalShift ha, eval_comp, eval_mul, eval_C, eval_X,
    mul_div_cancel₀ y ha, reciprocalShift, ← h, inv_pow, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]

end Finite

/-- **Graph proof of the PF assertion.** For `a > 0`, `b ≥ 0` and `r ≥ 0`, the matching
derivative map sends `∏ (X + r_i)` to a PF polynomial, by the weighted Heilmann--Lieb theorem
for the decorated complete graph. -/
theorem isPFPolynomial_matchingDerivativeMap_prod [Fintype ι] {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    IsPFPolynomial (matchingDerivativeMap a b (∏ i, (X + C (r i)))) := by
  classical
  have hγ : 0 ≤ 2 * b / a := by positivity
  have hZ : IsPFPolynomial (decoratedMatchingPolynomial (2 * b / a) r univ) := by
    refine IsPFPolynomial.of_realRooted_nonneg
      (hasNonnegCoeffs_decoratedMatchingPolynomial hγ hr _) ?_
    rw [decoratedMatchingPolynomial_univ]
    exact weightedMatchingGeneratingPolynomial_splits _ _ fun e => decoratedWeight_nonneg hγ hr e
  rw [matchingDerivativeMap_prod_eq_reciprocalShift ha.ne']
  simpa only [map_zero, add_zero] using
    (hZ.reciprocalShift (natDegree_decoratedMatchingPolynomial_le _ _ _)).comp_C_mul_X_add_C
      ha (le_refl 0)

/-- **Graph proof of the deletion interlacing** (RealRooted #2360). For `a > 0`, `b ≥ 0` and
`r ≥ 0`, `A_{a,b} (f / (X + r_i)) ≪ A_{a,b} f` for `f = ∏_j (X + r_j)`. The proof deletes the
base vertex `i` of the decorated complete graph, applies weighted vertex-deletion interlacing,
reciprocates at the consecutive ambient degrees `|ι| - 1` and `|ι|`, and dilates. -/
theorem strictInterl_matchingDerivativeMap_prod_erase [Fintype ι] [DecidableEq ι] {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (i : ι) :
    StrictInterl (matchingDerivativeMap a b (∏ j ∈ univ.erase i, (X + C (r j))))
      (matchingDerivativeMap a b (∏ j, (X + C (r j)))) := by
  have hγ : 0 ≤ 2 * b / a := by positivity
  have hgraph := matchingPolynomial_strictInterl_deleteVertex (decoratedCompleteGraph ι)
    (fun e => decoratedWeight (2 * b / a) r e) (fun e => decoratedWeight_nonneg hγ hr e)
    (.inl i)
  rw [← decoratedMatchingPolynomial_erase, ← decoratedMatchingPolynomial_univ] at hgraph
  have hpf (S : Finset ι) (hS : (decoratedMatchingPolynomial (2 * b / a) r S).Splits) :
      IsPFPolynomial (decoratedMatchingPolynomial (2 * b / a) r S) :=
    .of_realRooted_nonneg (hasNonnegCoeffs_decoratedMatchingPolynomial hγ hr S) hS
  have hcard : (univ : Finset ι).card = (univ.erase i).card + 1 :=
    (card_erase_add_one (mem_univ i)).symm
  rw [matchingDerivativeMap_prod_eq_reciprocalShift ha.ne',
    matchingDerivativeMap_prod_eq_reciprocalShift ha.ne', hcard]
  exact (strictInterl_reciprocalShift_succ (hpf _ hgraph.1.2) (hpf _ hgraph.2.1.2)
    (natDegree_decoratedMatchingPolynomial_le _ _ _)
    ((natDegree_decoratedMatchingPolynomial_le _ _ _).trans hcard.le) hgraph).comp_C_mul_X ha

end RealRooted
