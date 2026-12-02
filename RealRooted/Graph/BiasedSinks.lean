module

public import RealRooted.Graph.IndependentChoices
public import RealRooted.Graph.AllOrientationSinkIdentity

/-!
# Independently biased graph orientations

The sink indicator identity and its claw-free real-rootedness consequence,
including independent thinning, from issue #2694, equations (1) and (4).
An outcome chooses one dart on every edge; `ofDartChoice` is the existing
orientation constructor. Zero and one probabilities are allowed.

Source: [RealRooted issue #2694](https://github.com/PerAlexandersson/RealRooted/issues/2694).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The two possible directions on an edge. -/
abbrev EdgeDirection (e : G.edgeSet) := {d : G.Dart // d.edge = e}

noncomputable instance (e : G.edgeSet) : Fintype (EdgeDirection G e) := Fintype.ofFinite _

/-- Independent edge-direction probabilities. -/
structure OrientationLaw where
  /-- The probability of each directed edge. -/
  prob : G.Dart → ℝ
  /-- Direction probabilities are nonnegative. -/
  nonneg : ∀ d, 0 ≤ prob d
  /-- The two directions have total probability one. -/
  add_symm : ∀ d, prob d + prob d.symm = 1

/-- The direction requested by the sink event at a vertex. -/
def sinkRequest (v : V) (e : G.edgeSet) : Option (EdgeDirection G e) :=
  if h : ∃ d : EdgeDirection G e, d.1.snd = v then some (Classical.choose h) else none

omit [DecidableRel G.Adj] in
omit [Fintype V] [DecidableEq V] in
private theorem direction_eq_of_snd {e : G.edgeSet} {a b : EdgeDirection G e}
    (h : a.1.snd = b.1.snd) : a = b := by
  apply Subtype.ext
  rcases (SimpleGraph.dart_edge_eq_iff a.1 b.1).mp (a.2.trans b.2.symm) with hab | hab
  · exact hab
  · have hne := b.1.fst_ne_snd
    rw [hab] at h
    change b.1.fst = b.1.snd at h
    exact (hne h).elim

/-- A dart's head requests exactly that dart. -/
theorem sinkRequest_snd {e : G.edgeSet} (d : EdgeDirection G e) :
    sinkRequest G d.1.snd e = some d := by
  let hex : ∃ a : EdgeDirection G e, a.1.snd = d.1.snd := ⟨d, rfl⟩
  rw [sinkRequest, dite_eq_left hex]
  exact congrArg some (direction_eq_of_snd G (Classical.choose_spec hex))

/-- Requests are precisely the incoming darts. -/
theorem sinkRequest_eq_some {v : V} {e : G.edgeSet} {d : EdgeDirection G e} :
    sinkRequest G v e = some d ↔ d.1.snd = v := by
  constructor
  · intro h
    unfold sinkRequest at h
    split at h
    · rename_i hex
      have hc := Classical.choose_spec hex
      rw [Option.some.inj h] at hc
      exact hc
    · contradiction
  · rintro rfl
    exact sinkRequest_snd G d

omit [DecidableEq V] in
private theorem sum_direction_prob (law : OrientationLaw G) (e : G.edgeSet) :
    ∑ d : EdgeDirection G e, law.prob d.1 = 1 := by
  classical
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    let d : EdgeDirection G ⟨s(u, v), he⟩ := ⟨⟨(u, v), he⟩, rfl⟩
    let d' : EdgeDirection G ⟨s(u, v), he⟩ :=
      ⟨d.1.symm, by rw [SimpleGraph.Dart.edge_symm]; exact d.2⟩
    have hne : d ≠ d' := fun h => d.1.symm_ne (congrArg Subtype.val h).symm
    have huniv : (univ : Finset (EdgeDirection G ⟨s(u, v), he⟩)) = {d, d'} := by
      ext a
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      rcases (SimpleGraph.dart_edge_eq_iff a.1 d.1).mp a.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    rw [huniv, sum_pair hne]
    exact law.add_symm d.1

private theorem sinkRequest_separate (u v : V) (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (e : G.edgeSet) (a b : EdgeDirection G e)
    (ha : sinkRequest G u e = some a) (hb : sinkRequest G v e = some b) : False := by
  have hau := (sinkRequest_eq_some G).mp ha
  have hbv := (sinkRequest_eq_some G).mp hb
  rcases (SimpleGraph.dart_edge_eq_iff a.1 b.1).mp (a.2.trans b.2.symm) with h | h
  · exact hne (hau.symm.trans ((congrArg (fun d : G.Dart => d.snd) h).trans hbv))
  · apply hnadj
    have hadj := b.1.adj
    rw [h] at hau
    change b.1.fst = u at hau
    simpa only [hau, hbv] using hadj

private theorem sinkRequest_conflict (u v : V) (h : G.Adj u v) :
    ∃ e a b, sinkRequest G u e = some a ∧ sinkRequest G v e = some b ∧ a ≠ b := by
  let e : G.edgeSet := ⟨s(u, v), h⟩
  let b : EdgeDirection G e := ⟨⟨(u, v), h⟩, rfl⟩
  let a : EdgeDirection G e := ⟨b.1.symm, by simp [b, e]⟩
  refine ⟨e, a, b, (sinkRequest_eq_some G).mpr rfl,
    (sinkRequest_eq_some G).mpr rfl, ?_⟩
  exact fun hab => b.1.symm_ne (congrArg Subtype.val hab)

/-- The orientation represented by independently chosen directions. -/
def directionOrientation (f : ∀ e, EdgeDirection G e) : Orientation G :=
  AllOrientationSinkIdentity.ofDartChoice (fun e => (f e).1) (fun e => (f e).2)

/-- Independent dart choices parametrize every orientation exactly once. -/
def edgeDirectionEquiv : (∀ e, EdgeDirection G e) ≃ Orientation G where
  toFun := directionOrientation G
  invFun O e := ⟨AllOrientationSinkIdentity.chosenDart O e,
    AllOrientationSinkIdentity.chosenDart_edge O e⟩
  left_inv f := by
    funext e
    apply Subtype.ext
    apply AllOrientationSinkIdentity.directed_dart_unique (directionOrientation G f)
    · exact (AllOrientationSinkIdentity.chosenDart_edge _ e).trans (f e).2.symm
    · exact AllOrientationSinkIdentity.chosenDart_directed _ e
    · exact AllOrientationSinkIdentity.ofDartChoice_directed_self
        (fun e => (f e).1) (fun e => (f e).2) e
  right_inv O := AllOrientationSinkIdentity.ofDartChoice_chosenDart O

/-- The request model gives exactly the existing orientation's sinks. -/
theorem requestEvents_sinkRequest (f : ∀ e, EdgeDirection G e) :
    requestEvents (sinkRequest G) f = (directionOrientation G f).sinks := by
  ext v
  simp only [requestEvents, mem_filter, mem_univ, true_and, Orientation.mem_sinks]
  constructor
  · intro h w hvw
    rw [directionOrientation, AllOrientationSinkIdentity.ofDartChoice_directed] at hvw
    obtain ⟨hadj, heq⟩ := hvw
    let e : G.edgeSet := ⟨s(v, w), hadj⟩
    let d : EdgeDirection G e := ⟨⟨(w, v), hadj.symm⟩, Sym2.eq_swap⟩
    have hf := h e d ((sinkRequest_eq_some G).mpr rfl)
    have hvw' := congrArg (fun a : EdgeDirection G e => a.1.snd) hf
    rw [heq] at hvw'
    exact hadj.ne hvw'.symm
  · intro h e d hd
    have hdv := (sinkRequest_eq_some G).mp hd
    apply Subtype.ext
    rcases (SimpleGraph.dart_edge_eq_iff (f e).1 d.1).mp ((f e).2.trans d.2.symm) with heq | heq
    · exact heq
    · have hdir := AllOrientationSinkIdentity.ofDartChoice_directed_self
        (fun e => (f e).1) (fun e => (f e).2) e
      change (directionOrientation G f).Directed (f e).1.fst (f e).1.snd at hdir
      rw [heq, SimpleGraph.Dart.fst_symm, hdv] at hdir
      exact (h _ hdir).elim

/-- Sink probabilities, as products of all incoming edge-direction probabilities. -/
def biasedSinkWeight (law : OrientationLaw G) (v : V) : ℝ :=
  requestWeight (fun e (d : EdgeDirection G e) => law.prob d.1) (sinkRequest G) v

/-- The sink probability is the product of the incoming probabilities over all neighbours.
For an isolated vertex this is the empty product, hence one. -/
theorem biasedSinkWeight_eq_prod (law : OrientationLaw G) (v : V) :
    biasedSinkWeight G law v =
      ∏ u : G.neighborSet v, law.prob ⟨(u.1, v), u.2.symm⟩ := by
  let edge (u : G.neighborSet v) : G.edgeSet := ⟨s(u.1, v), u.2.symm⟩
  rw [← Finset.prod_fiberwise (s := univ) edge]
  unfold biasedSinkWeight requestWeight
  refine prod_congr rfl fun e _ => ?_
  cases hr : sinkRequest G v e with
  | none =>
    symm
    apply prod_eq_one
    intro u hu
    have he := (mem_filter.mp hu).2
    let d : EdgeDirection G e := ⟨⟨(u.1, v), u.2.symm⟩, congrArg Subtype.val he⟩
    have hd := (sinkRequest_eq_some G).mpr (show d.1.snd = v from rfl)
    rw [hr] at hd
    contradiction
  | some d =>
    have hdv := (sinkRequest_eq_some G).mp hr
    let u : G.neighborSet v := ⟨d.1.fst, by rw [← hdv]; exact d.1.adj.symm⟩
    have hu : edge u = e := by
      apply Subtype.ext
      change s(d.1.fst, v) = e.1
      rw [← hdv]
      exact d.2
    rw [prod_eq_single_of_mem u (by simp only [mem_filter, mem_univ, true_and, hu])]
    · change law.prob d.1 = law.prob ⟨(d.1.fst, v), _⟩
      congr 1
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl hdv
    · intro a ha hau
      have hea := (mem_filter.mp ha).2
      have had : (⟨(a.1, v), a.2.symm⟩ : G.Dart) = d.1 := by
        exact congrArg (Subtype.val : EdgeDirection G e → G.Dart)
          (direction_eq_of_snd G (a := ⟨⟨(a.1, v), a.2.symm⟩,
            congrArg Subtype.val hea⟩) (b := d) hdv.symm)
      exact (hau (Subtype.ext (congrArg (fun d : G.Dart => d.fst) had))).elim

/-- The incoming product can equivalently run over all vertices, ignoring nonedges. -/
theorem biasedSinkWeight_eq_prod_ite (law : OrientationLaw G) (v : V) :
    biasedSinkWeight G law v =
      ∏ u, if h : G.Adj u v then law.prob ⟨(u, v), h⟩ else 1 := by
  rw [biasedSinkWeight_eq_prod]
  let f (u : V) : ℝ := if h : G.Adj u v then law.prob ⟨(u, v), h⟩ else 1
  have hsub : (∏ u ∈ univ.filter (fun u => G.Adj v u), f u) =
      ∏ u : G.neighborSet v, law.prob ⟨(u.1, v), u.2.symm⟩ := by
    rw [Finset.prod_subtype (p := fun u => G.Adj v u) _ (by simp)]
    apply prod_congr rfl
    intro u _
    simp only [f, dite_eq_left u.2.symm]
  rw [← hsub]
  apply prod_subset (filter_subset _ _)
  intro u _ hu
  have hnot : ¬ G.Adj u v := by
    intro h
    exact hu (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
  exact dite_eq_right hnot

/-- The actual sink-count PGF with optional independent vertex retention. -/
def biasedSinkPolynomial (law : OrientationLaw G) (r : V → ℝ) : ℝ[X] :=
  thinnedIndicatorPolynomial (choiceMass (fun e (d : EdgeDirection G e) => law.prob d.1))
    (fun f => (directionOrientation G f).sinks) r

private theorem sink_jointWeight (law : OrientationLaw G) (S : Finset V) :
    indicatorJointWeight (choiceMass (fun e (d : EdgeDirection G e) => law.prob d.1))
        (fun f => (directionOrientation G f).sinks) S =
      if G.IsIndepSet (S : Set V) then ∏ v ∈ S, biasedSinkWeight G law v else 0 := by
  simp_rw [← requestEvents_sinkRequest]
  exact indicatorJointWeight_requestEvents G _ (sum_direction_prob G law) (sinkRequest G)
    (sinkRequest_separate G) (sinkRequest_conflict G) S

/-- The biased sink indicator identity, with arbitrary independent thinning. -/
theorem biasedSinkPolynomial_comp_X_add_one (law : OrientationLaw G) (r : V → ℝ) :
    (biasedSinkPolynomial G law r).comp (X + C 1) =
      weightedIndepPoly G (fun v => r v * biasedSinkWeight G law v) := by
  exact thinnedIndicatorPolynomial_comp_eq_weightedIndepPoly G _ _ _ r (sink_jointWeight G law)

/-- Claw-free graphs have real-rooted sink-count PGFs for every independent bias and thinning. -/
theorem biasedSinkPolynomial_splits (hG : ClawFree G) (law : OrientationLaw G)
    (r : V → ℝ) (hr : ∀ v, r v ∈ Set.Icc 0 1) :
    (biasedSinkPolynomial G law r).Splits := by
  apply thinnedIndicatorPolynomial_splits_of_clawFree G hG _ _ _ r
    (requestWeight_nonneg _ (fun e (d : EdgeDirection G e) => law.nonneg d.1) _) (fun v => (hr v).1)
  exact sink_jointWeight G law

/-- Every independently thinned biased-sink PGF is normalized. -/
theorem biasedSinkPolynomial_eval_one (law : OrientationLaw G) (r : V → ℝ) :
    (biasedSinkPolynomial G law r).eval 1 = 1 := by
  exact thinnedIndicatorPolynomial_eval_one _ _ r
    (sum_choiceMass _ (sum_direction_prob G law))

/-- The sink-count distribution is Poisson-binomial, including all deterministic boundary cases. -/
theorem biasedSinkPolynomial_bernoulli_factors (hG : ClawFree G) (law : OrientationLaw G)
    (r : V → ℝ) (hr : ∀ v, r v ∈ Set.Icc 0 1) :
    ∃ θ : Multiset ℝ, (∀ t ∈ θ, t ∈ Set.Ioc 0 1) ∧
      biasedSinkPolynomial G law r = (θ.map fun t => C (1 - t) + C t * X).prod := by
  apply exists_bernoulli_factors (biasedSinkPolynomial_splits G hG law r hr)
  · exact thinnedIndicatorPolynomial_coeff_nonneg _ _ r
      (choiceMass_nonneg _ (fun e (d : EdgeDirection G e) => law.nonneg d.1)) hr
  · exact thinnedIndicatorPolynomial_eval_one _ _ r
      (sum_choiceMass _ (sum_direction_prob G law))

end RealRooted.Graph
