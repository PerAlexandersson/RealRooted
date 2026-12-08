module

public import RealRooted.Graph.IndependentChoices
public import RealRooted.Graph.MatchingPolynomial
import RealRooted.HeilmannLieb

/-!
# Independent local edge choices with abstention

The mutual-choice identity of issue #2694, equation (3), and its thinning and
Poisson-binomial consequences. Each vertex chooses at most one incident edge;
unused probability is assigned to abstention. The conflict graph is the line
graph, so the existing weighted matching theorem applies to every finite graph.

Source: [RealRooted issue #2694](https://github.com/PerAlexandersson/RealRooted/issues/2694).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The incident edges available to a vertex. -/
abbrev IncidentEdge (v : V) := {e : G.edgeSet // v ∈ e.1}

noncomputable instance (v : V) : Fintype (IncidentEdge G v) := Fintype.ofFinite _

/-- Arbitrary probabilities of choosing incident edges, allowing abstention. -/
structure LocalChoiceLaw where
  /-- The probability of choosing an incident edge. -/
  prob : ∀ v, IncidentEdge G v → ℝ
  /-- Choice probabilities are nonnegative. -/
  nonneg : ∀ v e, 0 ≤ prob v e
  /-- The remaining probability is assigned to abstention. -/
  sum_le_one : ∀ v, ∑ e, prob v e ≤ 1

variable {G} in
/-- The local law on an optional incident edge. -/
def LocalChoiceLaw.mass (law : LocalChoiceLaw G) (v : V) : Option (IncidentEdge G v) → ℝ
  | none => 1 - ∑ e, law.prob v e
  | some e => law.prob v e

omit [DecidableRel G.Adj] in
omit [DecidableEq V] in
variable {G} in
/-- The optional edge law is normalized. -/
theorem LocalChoiceLaw.sum_mass (law : LocalChoiceLaw G) (v : V) :
    ∑ a, law.mass v a = 1 := by
  rw [Fintype.sum_option]
  simp only [LocalChoiceLaw.mass, sub_add_cancel]

omit [DecidableRel G.Adj] in
omit [DecidableEq V] in
variable {G} in
/-- The abstention mass is nonnegative, including at isolated vertices. -/
theorem LocalChoiceLaw.mass_nonneg (law : LocalChoiceLaw G) (v : V)
    (a : Option (IncidentEdge G v)) : 0 ≤ law.mass v a := by
  cases a with
  | none => exact sub_nonneg.mpr (law.sum_le_one v)
  | some e => exact law.nonneg v e

/-- A mutual edge requires its two endpoints to choose that edge. -/
def mutualRequest (e : G.edgeSet) (v : V) : Option (Option (IncidentEdge G v)) :=
  if h : v ∈ e.1 then some (some ⟨e, h⟩) else none

omit [DecidableRel G.Adj] in
omit [Fintype V] in
/-- A request at a vertex exists exactly when the edge is incident there. -/
theorem mutualRequest_eq_some {e : G.edgeSet} {v : V} {a : Option (IncidentEdge G v)} :
    mutualRequest G e v = some a ↔ ∃ h : v ∈ e.1, a = some ⟨e, h⟩ := by
  unfold mutualRequest
  split <;> simp_all [eq_comm]

omit [DecidableRel G.Adj] in
omit [Fintype V] in
private theorem mutualRequest_separate (e f : G.edgeSet) (hne : e ≠ f)
    (hnadj : ¬ G.lineGraph.Adj e f) (v : V) (a b : Option (IncidentEdge G v))
    (ha : mutualRequest G e v = some a) (hb : mutualRequest G f v = some b) : False := by
  obtain ⟨he, _⟩ := (mutualRequest_eq_some G).mp ha
  obtain ⟨hf, _⟩ := (mutualRequest_eq_some G).mp hb
  exact hnadj ⟨hne, ⟨v, he, hf⟩⟩

omit [DecidableRel G.Adj] in
omit [Fintype V] in
private theorem mutualRequest_conflict (e f : G.edgeSet) (h : G.lineGraph.Adj e f) :
    ∃ v a b, mutualRequest G e v = some a ∧ mutualRequest G f v = some b ∧ a ≠ b := by
  obtain ⟨hne, v, hv, hw⟩ := h
  refine ⟨v, some ⟨e, hv⟩, some ⟨f, hw⟩,
    (mutualRequest_eq_some G).mpr ⟨hv, rfl⟩,
    (mutualRequest_eq_some G).mpr ⟨hw, rfl⟩, ?_⟩
  intro heq
  exact hne (congrArg Subtype.val (Option.some.inj heq))

/-- Mutual edges of a local choice configuration. -/
def mutualEdges (f : ∀ v, Option (IncidentEdge G v)) : Finset G.edgeSet :=
  univ.filter fun e => ∀ v (h : v ∈ e.1), f v = some ⟨e, h⟩

/-- The request model is exactly the mutual-edge model. -/
theorem requestEvents_mutualRequest (f : ∀ v, Option (IncidentEdge G v)) :
    requestEvents (mutualRequest G) f = mutualEdges G f := by
  ext e
  simp only [requestEvents, mutualEdges, mem_filter, mem_univ, true_and]
  constructor
  · intro h v hv
    exact h v _ ((mutualRequest_eq_some G).mpr ⟨hv, rfl⟩)
  · intro h v a ha
    obtain ⟨hv, rfl⟩ := (mutualRequest_eq_some G).mp ha
    exact h v hv

/-- The mutual-edge probability, as the product of the probabilities at its endpoints. -/
def mutualEdgeWeight (law : LocalChoiceLaw G) (e : G.edgeSet) : ℝ :=
  ∏ v, if h : v ∈ e.1 then law.prob v ⟨e, h⟩ else 1

omit [DecidableRel G.Adj] in
/-- Request weights agree with endpoint choice products. -/
theorem requestWeight_mutualRequest (law : LocalChoiceLaw G) (e : G.edgeSet) :
    requestWeight law.mass (mutualRequest G) e = mutualEdgeWeight G law e := by
  unfold requestWeight mutualEdgeWeight
  refine prod_congr rfl fun v _ => ?_
  unfold mutualRequest
  split <;> rfl

omit [DecidableRel G.Adj] in
/-- For `e = uv`, the mutual probability is `π(u,e) π(v,e)`. -/
theorem mutualEdgeWeight_mk (law : LocalChoiceLaw G) {u v : V} (h : G.Adj u v) :
    mutualEdgeWeight G law ⟨s(u, v), h⟩ =
      law.prob u ⟨⟨s(u, v), h⟩, Sym2.mem_mk_left u v⟩ *
        law.prob v ⟨⟨s(u, v), h⟩, Sym2.mem_mk_right u v⟩ := by
  unfold mutualEdgeWeight
  rw [Finset.prod_eq_mul_prod_sdiff_singleton u _ (fun h => (h (mem_univ u)).elim)]
  simp only [Sym2.mem_mk_left, dite_true]
  rw [Finset.prod_eq_single_of_mem v (by simp [h.ne.symm])]
  · simp
  · intro a ha hav
    have hau : a ≠ u := by simpa using ha
    simp [Sym2.mem_iff, hau, hav]

/-- The PGF of the number of mutual edges with arbitrary independent edge retention. -/
def mutualChoicePolynomial (law : LocalChoiceLaw G) (r : G.edgeSet → ℝ) : ℝ[X] :=
  thinnedIndicatorPolynomial (choiceMass law.mass) (mutualEdges G) r

private theorem mutual_jointWeight [DecidableRel G.lineGraph.Adj]
    (law : LocalChoiceLaw G) (S : Finset G.edgeSet) :
    indicatorJointWeight (choiceMass law.mass) (mutualEdges G) S =
      if G.lineGraph.IsIndepSet (S : Set G.edgeSet) then ∏ e ∈ S, mutualEdgeWeight G law e
      else 0 := by
  have hevents : mutualEdges G = requestEvents (mutualRequest G) :=
    funext fun f => (requestEvents_mutualRequest G f).symm
  rw [hevents]
  have h := indicatorJointWeight_requestEvents G.lineGraph law.mass law.sum_mass
    (mutualRequest G) (mutualRequest_separate G) (mutualRequest_conflict G) S
  simpa only [requestWeight_mutualRequest] using h

/-- The mutual-choice indicator identity, with arbitrary probabilities, abstention and thinning. -/
theorem mutualChoicePolynomial_comp_X_add_one (law : LocalChoiceLaw G) (r : G.edgeSet → ℝ) :
    (mutualChoicePolynomial G law r).comp (X + C 1) =
      weightedMatchingGeneratingPolynomial G (fun e => r e * mutualEdgeWeight G law e) := by
  classical
  rw [weightedMatchingGeneratingPolynomial]
  have h := thinnedIndicatorPolynomial_comp_eq_weightedIndepPoly G.lineGraph _ _ _ r
    (mutual_jointWeight G law)
  refine h.trans ?_
  unfold weightedIndepPoly
  congr 1
  ext e
  simp only [mem_univ]

/-- Every finite graph has a real-rooted mutual-choice count PGF, also after thinning. -/
theorem mutualChoicePolynomial_splits (law : LocalChoiceLaw G) (r : G.edgeSet → ℝ)
    (hr : ∀ e, r e ∈ Set.Icc 0 1) : (mutualChoicePolynomial G law r).Splits := by
  apply (splits_iff_comp_splits_of_natDegree_eq_one
    (g := X + C 1) (by simp)).mpr
  rw [mutualChoicePolynomial_comp_X_add_one]
  apply weightedMatchingGeneratingPolynomial_splits
  intro e
  apply mul_nonneg (hr e).1
  rw [← requestWeight_mutualRequest]
  exact requestWeight_nonneg _ law.mass_nonneg _ e

/-- Mutual-choice counts are Poisson-binomial for all graphs and all local laws. -/
theorem mutualChoicePolynomial_bernoulli_factors (law : LocalChoiceLaw G) (r : G.edgeSet → ℝ)
    (hr : ∀ e, r e ∈ Set.Icc 0 1) :
    ∃ θ : Multiset ℝ, (∀ t ∈ θ, t ∈ Set.Ioc 0 1) ∧
      mutualChoicePolynomial G law r = (θ.map fun t => C (1 - t) + C t * X).prod := by
  apply exists_bernoulli_factors (mutualChoicePolynomial_splits G law r hr)
  · exact thinnedIndicatorPolynomial_coeff_nonneg _ _ r
      (choiceMass_nonneg _ law.mass_nonneg) hr
  · exact thinnedIndicatorPolynomial_eval_one _ _ r (sum_choiceMass _ law.sum_mass)

end RealRooted.Graph
