module

public import RealRooted.Graph.IndicatorPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent finite choices with exclusive requests

A configuration independently selects an outcome at each resource. An event
requests specified outcomes at some resources. Nonadjacent events use disjoint
resources, and adjacent events have incompatible requests. This proves the
joint-event formula required by the indicator identity of issue #2694.

Source: [RealRooted issue #2694](https://github.com/PerAlexandersson/RealRooted/issues/2694).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Graph

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- The product mass of independent choices. -/
def choiceMass (w : ∀ i, A i → ℝ) (f : ∀ i, A i) : ℝ := ∏ i, w i (f i)

/-- Events requiring the indicated outcomes, with `none` meaning no request. -/
def requestEvents (request : V → ∀ i, Option (A i)) (f : ∀ i, A i) : Finset V := by
  classical
  exact univ.filter fun v => ∀ i a, request v i = some a → f i = a

/-- The single-event probability obtained by multiplying its requested probabilities. -/
def requestWeight (w : ∀ i, A i → ℝ) (request : V → ∀ i, Option (A i)) (v : V) : ℝ :=
  ∏ i, (request v i).elim 1 (w i)

omit [Fintype V] [DecidableEq V] in
/-- Normalized local laws give a normalized product law. -/
theorem sum_choiceMass (w : ∀ i, A i → ℝ) (hw : ∀ i, ∑ a, w i a = 1) :
    ∑ f, choiceMass w f = 1 := by
  simp only [choiceMass, ← Fintype.prod_sum, hw, prod_const_one]

omit [Fintype V] [DecidableEq V] [DecidableEq I] [∀ i, Fintype (A i)] in
/-- Product laws with nonnegative local masses have nonnegative masses. -/
theorem choiceMass_nonneg (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a) (f : ∀ i, A i) :
    0 ≤ choiceMass w f := prod_nonneg fun i _ => hw i (f i)

omit [Fintype V] [DecidableEq V] [DecidableEq I] [∀ i, Fintype (A i)] in
/-- Each request weight is nonnegative when the local masses are. -/
theorem requestWeight_nonneg (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (request : V → ∀ i, Option (A i)) (v : V) : 0 ≤ requestWeight w request v := by
  apply prod_nonneg
  intro i _
  cases request v i with
  | none => exact zero_le_one
  | some a => exact hw i a

private theorem jointWeight_eq_prod [∀ i, DecidableEq (A i)] (w : ∀ i, A i → ℝ)
    (request : V → ∀ i, Option (A i)) (S : Finset V) :
    indicatorJointWeight (choiceMass w) (requestEvents request) S =
      ∏ i, ∑ a, if ∀ v ∈ S, ∀ b, request v i = some b → a = b then w i a else 0 := by
  classical
  rw [indicatorJointWeight, Fintype.prod_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_ite_zero]
  simp only [choiceMass]
  congr 1
  simp only [requestEvents, subset_iff, mem_filter, mem_univ, true_and]
  apply propext
  exact ⟨fun h i v hv b hb => h hv i b hb,
    fun h v hv i b hb => h i v hv b hb⟩

private theorem jointWeight_of_disjoint (w : ∀ i, A i → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (request : V → ∀ i, Option (A i)) (S : Finset V)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ i a b,
      request u i = some a → request v i = some b → False) :
    indicatorJointWeight (choiceMass w) (requestEvents request) S =
      ∏ v ∈ S, requestWeight w request v := by
  classical
  rw [jointWeight_eq_prod]
  simp only [requestWeight]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  by_cases hex : ∃ v ∈ S, ∃ a, request v i = some a
  · obtain ⟨v, hv, a, ha⟩ := hex
    have hnone (u : V) (hu : u ∈ S) (hne : u ≠ v) : request u i = none := by
      cases hreq : request u i with
      | none => rfl
      | some b => exact (hsep u hu v hv hne i b a hreq ha).elim
    have hlocal (b : A i) :
        (∀ u ∈ S, ∀ c, request u i = some c → b = c) ↔ b = a := by
      constructor
      · intro h
        exact h v hv a ha
      · intro hb u hu c hc
        by_cases huv : u = v
        · subst u
          have hac := Option.some.inj (ha.symm.trans hc)
          exact hb.trans hac
        · rw [hnone u hu huv] at hc
          contradiction
    simp only [hlocal]
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ a),
      prod_eq_single_of_mem v hv (fun u hu huv => by rw [hnone u hu huv]; rfl)]
    rw [ha]
    rfl
  · have hnone (v : V) (hv : v ∈ S) : request v i = none := by
      cases hreq : request v i with
      | none => rfl
      | some a => exact (hex ⟨v, hv, a, hreq⟩).elim
    have hlocal (a : A i) : ∀ v ∈ S, ∀ b, request v i = some b → a = b := by
      intro v hv b hb
      rw [hnone v hv] at hb
      contradiction
    simp only [ite_eq_left (hlocal _), hw]
    symm
    apply prod_eq_one
    intro v hv
    rw [hnone v hv]
    rfl

/-- Independent requests have the joint probabilities of a weighted independence polynomial.
The two graph hypotheses express disjoint resources and incompatible shared requests. -/
theorem indicatorJointWeight_requestEvents (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ∀ i, A i → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (request : V → ∀ i, Option (A i))
    (hsep : ∀ u v, u ≠ v → ¬ G.Adj u v → ∀ i a b,
      request u i = some a → request v i = some b → False)
    (hconflict : ∀ u v, G.Adj u v → ∃ i a b,
      request u i = some a ∧ request v i = some b ∧ a ≠ b) (S : Finset V) :
    indicatorJointWeight (choiceMass w) (requestEvents request) S =
      if G.IsIndepSet (S : Set V) then ∏ v ∈ S, requestWeight w request v else 0 := by
  classical
  split_ifs with hS
  · apply jointWeight_of_disjoint w hw request S
    intro u hu v hv huv
    exact hsep u v huv (hS hu hv huv)
  · have hbad : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
      by_contra h
      push Not at h
      exact hS (fun u hu v hv _ => h u hu v hv)
    obtain ⟨u, hu, v, hv, huv⟩ := hbad
    obtain ⟨i, a, b, ha, hb, hab⟩ := hconflict u v huv
    apply sum_eq_zero
    intro f _
    rw [ite_eq_right]
    intro h
    have hfu := (mem_filter.mp (h hu)).2 i a ha
    have hfv := (mem_filter.mp (h hv)).2 i b hb
    exact hab (hfu.symm.trans hfv)

variable {B : I → Type*} [∀ i, Fintype (B i)]

omit [Fintype V] [DecidableEq V] in
/-- The marginal law after applying an arbitrary map to a local choice. -/
def choiceMarginal (w : ∀ i, A i → ℝ) (first : ∀ i, A i → B i) (i : I) (b : B i) : ℝ := by
  classical
  exact ∑ a, if first i a = b then w i a else 0

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [∀ i, Fintype (B i)] in
/-- Marginalization preserves nonnegativity. -/
theorem choiceMarginal_nonneg (w : ∀ i, A i → ℝ) (first : ∀ i, A i → B i)
    (hw : ∀ i a, 0 ≤ w i a) (i : I) (b : B i) : 0 ≤ choiceMarginal w first i b := by
  classical
  apply sum_nonneg
  intro a _
  split_ifs
  · exact hw i a
  · exact le_rfl

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
/-- Marginalization preserves normalization. -/
theorem sum_choiceMarginal (w : ∀ i, A i → ℝ) (first : ∀ i, A i → B i)
    (hw : ∀ i, ∑ a, w i a = 1) (i : I) : ∑ b, choiceMarginal w first i b = 1 := by
  classical
  unfold choiceMarginal
  rw [sum_comm]
  simpa only [sum_ite_eq, mem_univ, ite_true] using hw i

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (B i)] in
/-- Applying local maps to independent choices gives the product of the local marginals. -/
theorem choiceMass_choiceMarginal [∀ i, DecidableEq (B i)]
    (w : ∀ i, A i → ℝ) (first : ∀ i, A i → B i) (f : ∀ i, B i) :
    choiceMass (choiceMarginal w first) f =
      ∑ g, if (fun i => first i (g i)) = f then choiceMass w g else 0 := by
  classical
  simp only [choiceMass, choiceMarginal]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : (fun i => first i (g i)) = f
  · have hi (i : I) : first i (g i) = f i := congrFun h i
    simp only [ite_eq_left (hi _), ite_eq_left h]
  · rw [ite_eq_right h]
    have hex : ∃ i, first i (g i) ≠ f i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hex
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [Fintype V] [DecidableEq V] in
/-- Every independently thinned count depending only on the mapped choices depends
only on the local marginal laws, not on the unused parts of each local outcome. -/
theorem thinnedIndicatorPolynomial_choiceMarginal
    (w : ∀ i, A i → ℝ) (first : ∀ i, A i → B i)
    (events : (∀ i, B i) → Finset V) (r : V → ℝ) :
    thinnedIndicatorPolynomial (choiceMass w) (fun g => events (fun i => first i (g i))) r =
      thinnedIndicatorPolynomial (choiceMass (choiceMarginal w first)) events r := by
  classical
  symm
  unfold thinnedIndicatorPolynomial
  simp_rw [choiceMass_choiceMarginal, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single (fun i => first i (g i))]
  · simp
  · intro f _ hne
    rw [ite_eq_right (Ne.symm hne), C_0, zero_mul]
  · intro hnot
    exact (hnot (mem_univ _)).elim

end RealRooted.Graph
