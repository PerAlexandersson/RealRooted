module

public import RealRooted.Graph.MutualChoices
public import RealRooted.Graph.MinimaLocalOrder

/-!
# First-choice marginals of arbitrary local laws

Only the chosen first incident edge matters to mutual minima. The outcomes at
a vertex may be total orders, linear extensions, or any finite space equipped
with a first-choice map. Independently sampling those outcomes induces exactly
the product of their first-choice marginal laws (issue #2694, section 2).

Source: [RealRooted issue #2694](https://github.com/PerAlexandersson/RealRooted/issues/2694).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
variable {A : V → Type*} [∀ v, Fintype (A v)]

/-- The edge-choice law induced by arbitrary finite local outcomes and their first choices. -/
def LocalChoiceLaw.ofChoices (w : ∀ v, A v → ℝ)
    (first : ∀ v, A v → Option (IncidentEdge G v))
    (hnn : ∀ v a, 0 ≤ w v a) (hnorm : ∀ v, ∑ a, w v a = 1) : LocalChoiceLaw G where
  prob v e := choiceMarginal w first v (some e)
  nonneg v e := choiceMarginal_nonneg w first hnn v (some e)
  sum_le_one v := by
    have hs := sum_choiceMarginal w first hnorm v
    rw [Fintype.sum_option] at hs
    linarith [choiceMarginal_nonneg w first hnn v none]

omit [DecidableRel G.Adj] in
omit [DecidableEq V] in
/-- The abstention mass is also exactly its first-choice marginal. -/
theorem LocalChoiceLaw.mass_ofChoices (w : ∀ v, A v → ℝ)
    (first : ∀ v, A v → Option (IncidentEdge G v))
    (hnn : ∀ v a, 0 ≤ w v a) (hnorm : ∀ v, ∑ a, w v a = 1)
    (v : V) (a : Option (IncidentEdge G v)) :
    (LocalChoiceLaw.ofChoices G w first hnn hnorm).mass v a = choiceMarginal w first v a := by
  cases a with
  | none =>
    have hs := sum_choiceMarginal w first hnorm v
    rw [Fintype.sum_option] at hs
    dsimp only [LocalChoiceLaw.mass, LocalChoiceLaw.ofChoices]
    linarith
  | some e => rfl

/-- Independently sampled local outcomes have precisely the mutual-choice PGF of their
first-choice marginals, also after arbitrary independent edge thinning. -/
theorem mutualChoicePolynomial_ofChoices (w : ∀ v, A v → ℝ)
    (first : ∀ v, A v → Option (IncidentEdge G v))
    (hnn : ∀ v a, 0 ≤ w v a) (hnorm : ∀ v, ∑ a, w v a = 1) (r : G.edgeSet → ℝ) :
    thinnedIndicatorPolynomial (choiceMass w)
        (fun f => mutualEdges G (fun v => first v (f v))) r =
      mutualChoicePolynomial G (LocalChoiceLaw.ofChoices G w first hnn hnorm) r := by
  rw [thinnedIndicatorPolynomial_choiceMarginal]
  unfold mutualChoicePolynomial
  have hmass : (LocalChoiceLaw.ofChoices G w first hnn hnorm).mass = choiceMarginal w first := by
    funext v a
    exact LocalChoiceLaw.mass_ofChoices G w first hnn hnorm v a
  rw [hmass]

/-- The first incident edge in a local ranking, with abstention at isolated vertices. -/
def firstLocalEdge (v : V) (σ : G.neighborSet v ≃ Fin (minimaDegree G v)) :
    Option (IncidentEdge G v) :=
  if h : 0 < minimaDegree G v then
    let x := σ.symm ⟨0, h⟩
    some ⟨⟨s(v, x.1), x.2⟩, Sym2.mem_mk_left v x.1⟩
  else none

omit [DecidableRel G.Adj] in
omit [Fintype V] [DecidableEq V] in
/-- An edge is selected first exactly when its neighbour has rank zero. -/
theorem firstLocalEdge_eq_some (v : V)
    (σ : G.neighborSet v ≃ Fin (minimaDegree G v)) (x : G.neighborSet v) :
    firstLocalEdge G v σ = some ⟨⟨s(v, x.1), x.2⟩, Sym2.mem_mk_left v x.1⟩ ↔
      (σ x).val = 0 := by
  unfold firstLocalEdge
  split
  · rename_i h
    simp only [Option.some.injEq, Subtype.mk.injEq]
    constructor
    · intro he
      have hx : σ.symm ⟨0, h⟩ = x := Subtype.ext (Sym2.congr_right.mp (congrArg Subtype.val he))
      rw [← hx, σ.apply_symm_apply]
    · intro hx
      have hfin : σ x = ⟨0, h⟩ := Fin.ext hx
      have he := σ.symm_apply_apply x
      rw [hfin] at he
      apply Subtype.ext
      exact congrArg (fun a : G.neighborSet v => s(v, a.1)) he
  · rename_i h
    constructor
    · intro he
      contradiction
    · intro hx
      have := (σ x).isLt
      lia

/-- Taking first choices in the existing local-order model gives exactly its mutual minima. -/
theorem mutualEdges_firstLocalEdge (L : LocalOrder G) :
    mutualEdges G (fun v => firstLocalEdge G v (L v)) = L.mutualMinima := by
  apply Finset.ext
  intro e
  have hchar := LocalOrder.subset_mutualMinima_iff L {e}
  simp only [singleton_subset_iff, mem_singleton] at hchar
  rw [hchar]
  simp only [mutualEdges, mem_filter, mem_univ, true_and]
  constructor
  · intro h v x he
    have hv : v ∈ e.1 := by rw [← congrArg Subtype.val he]; exact Sym2.mem_mk_left _ _
    have hf := h v hv
    have hcast : (⟨e, hv⟩ : IncidentEdge G v) =
        ⟨⟨s(v, x.1), x.2⟩, Sym2.mem_mk_left v x.1⟩ := Subtype.ext he.symm
    exact (firstLocalEdge_eq_some G v (L v) x).mp (hf.trans (congrArg some hcast))
  · intro h v hv
    have hadj : G.Adj v (Sym2.Mem.other hv) := by
      rw [← SimpleGraph.mem_edgeSet, Sym2.other_spec hv]
      exact e.2
    let x : G.neighborSet v := ⟨Sym2.Mem.other hv, hadj⟩
    have he : (⟨s(v, x.1), x.2⟩ : G.edgeSet) = e := Subtype.ext (Sym2.other_spec hv)
    have hf := (firstLocalEdge_eq_some G v (L v) x).mpr (h v x he)
    simpa only [he] using hf

/-- Arbitrary independent laws on local total orders depend only on their first-edge marginals. -/
theorem localOrderPolynomial_eq_mutualChoicePolynomial
    (w : ∀ v, (G.neighborSet v ≃ Fin (minimaDegree G v)) → ℝ)
    (hnn : ∀ v a, 0 ≤ w v a) (hnorm : ∀ v, ∑ a, w v a = 1) (r : G.edgeSet → ℝ) :
    thinnedIndicatorPolynomial (choiceMass w) (fun L : LocalOrder G => L.mutualMinima) r =
      mutualChoicePolynomial G
        (LocalChoiceLaw.ofChoices G w (firstLocalEdge G) hnn hnorm) r := by
  have hevents : (fun L : LocalOrder G => L.mutualMinima) =
      (fun L => mutualEdges G (fun v => firstLocalEdge G v (L v))) := by
    funext L
    exact (mutualEdges_firstLocalEdge G L).symm
  rw [hevents]
  exact mutualChoicePolynomial_ofChoices G w (firstLocalEdge G) hnn hnorm r

end RealRooted.Graph
