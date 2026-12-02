module

public import RealRooted.Graph.BiasedSinks
import RealRooted.Graph.IndependencePolynomial.Recurrence
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Frozen orientations and the induced-claw obstruction

The exact induced-claw obstruction in issue #2694, equation (2).
Directions inside the selected induced subgraph are unbiased; all boundary
edges point into it, and all other edges follow a fixed orientation.

Source: [RealRooted issue #2694](https://github.com/PerAlexandersson/RealRooted/issues/2694).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Randomize inside `H`, freeze boundary edges into `H`, and follow `O` elsewhere. -/
def frozenOrientationLaw (H : Finset V) (O : Orientation G) : OrientationLaw G where
  prob d := if d.fst ∈ H then (if d.snd ∈ H then 1 / 2 else 0)
    else (if d.snd ∈ H then 1 else if O.Directed d.fst d.snd then 1 else 0)
  nonneg d := by split_ifs <;> norm_num
  add_symm d := by
    have hdir := O.directed_of_adj_iff_not_directed_reverse d.adj
    simp only [SimpleGraph.Dart.symm]
    by_cases ha : d.fst ∈ H <;> by_cases hb : d.snd ∈ H <;>
      by_cases hd : O.Directed d.fst d.snd <;> simp_all <;> norm_num

/-- The deterministic sinks outside the randomized subgraph. -/
def frozenOutsideSinks (H : Finset V) (O : Orientation G) : Finset V :=
  univ.filter fun v => v ∉ H ∧ ∀ u, G.Adj u v → u ∉ H ∧ O.Directed u v

private theorem frozenSinkWeight_inside (H : Finset V) (O : Orientation G) {v : V}
    (hv : v ∈ H) :
    biasedSinkWeight G (frozenOrientationLaw G H O) v =
      (1 / 2 : ℝ) ^ (H.filter (fun u => G.Adj u v)).card := by
  rw [biasedSinkWeight_eq_prod_ite]
  have heq (u : V) :
      (if h : G.Adj u v then (frozenOrientationLaw G H O).prob ⟨(u, v), h⟩ else 1) =
        if u ∈ H ∧ G.Adj u v then (1 / 2 : ℝ) else 1 := by
    by_cases hu : u ∈ H <;> by_cases hadj : G.Adj u v <;>
      simp [frozenOrientationLaw, hv, hu, hadj]
  simp_rw [heq]
  rw [← prod_filter, prod_const]
  congr 2
  ext u
  simp

private theorem frozenSinkWeight_outside (H : Finset V) (O : Orientation G) {v : V}
    (hv : v ∉ H) :
    biasedSinkWeight G (frozenOrientationLaw G H O) v =
      if v ∈ frozenOutsideSinks G H O then 1 else 0 := by
  rw [biasedSinkWeight_eq_prod_ite]
  have heq (u : V) :
      (if h : G.Adj u v then (frozenOrientationLaw G H O).prob ⟨(u, v), h⟩ else 1) =
        if G.Adj u v → u ∉ H ∧ O.Directed u v then (1 : ℝ) else 0 := by
    by_cases hu : u ∈ H <;> by_cases hadj : G.Adj u v <;>
      by_cases hd : O.Directed u v <;> simp [frozenOrientationLaw, hv, hu, hadj, hd]
  simp_rw [heq]
  rw [Fintype.prod_boole]
  simp only [frozenOutsideSinks, mem_filter, mem_univ, true_and, hv, not_false_eq_true, true_and]

private theorem frozenOutsideSinks_disjoint (H : Finset V) (O : Orientation G) :
    Disjoint H (frozenOutsideSinks G H O) := by
  rw [disjoint_left]
  intro v hv hd
  exact (mem_filter.mp hd).2.1 hv

private theorem frozenOutsideSinks_not_adj (H : Finset V) (O : Orientation G)
    {u v : V} (hu : u ∈ H) (hv : v ∈ frozenOutsideSinks G H O) : ¬ G.Adj u v := by
  intro h
  exact ((mem_filter.mp hv).2.2 u h).1 hu

private theorem frozenOutsideSinks_indep (H : Finset V) (O : Orientation G) :
    G.IsIndepSet (frozenOutsideSinks G H O : Set V) := by
  intro u hu v hv _ huv
  have hvu := ((mem_filter.mp hu).2.2 v huv.symm).2
  have huv' := ((mem_filter.mp hv).2.2 u huv).2
  exact (O.directed_of_adj_iff_not_directed_reverse huv).mp huv' hvu

omit [Fintype V] in
private theorem weightedIndepPolyOn_eq_of_zero {S T : Finset V} (hTS : T ⊆ S)
    (w : V → ℝ) (hw : ∀ v ∈ S, v ∉ T → w v = 0) :
    weightedIndepPolyOn G S w = weightedIndepPolyOn G T w := by
  unfold weightedIndepPolyOn
  symm
  apply sum_subset
  · intro U hU
    have h := mem_filter.mp hU
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp h.1).trans hTS), h.2⟩
  · intro U hUS hUT
    have hU := mem_filter.mp hUS
    have hsub : ¬ U ⊆ T := by
      intro h
      exact hUT (mem_filter.mpr ⟨mem_powerset.mpr h, hU.2⟩)
    obtain ⟨v, hv, hvT⟩ := Finset.not_subset.mp hsub
    have hv0 := hw v ((mem_powerset.mp hU.1) hv) hvT
    rw [prod_eq_zero hv (by simp [hv0]), zero_mul]

omit [Fintype V] in
private theorem weightedIndepPolyOn_indep (S : Finset V) (w : V → ℝ)
    (hS : G.IsIndepSet (S : Set V)) :
    weightedIndepPolyOn G S w = ∏ v ∈ S, (1 + C (w v) * X) := by
  induction S using Finset.induction_on with
  | empty => simp [weightedIndepPolyOn_empty]
  | @insert v S hv ih =>
    have hS' : G.IsIndepSet (S : Set V) := hS.mono (by intro u hu; exact mem_insert_of_mem hu)
    have hf : S.filter (fun u => ¬ G.Adj v u) = S := by
      apply filter_true_of_mem
      intro u hu
      exact hS (mem_insert_self _ _) (mem_insert_of_mem hu) ((ne_of_mem_of_not_mem hu hv).symm)
    rw [weightedIndepPolyOn_insert G w hv, hf, ih hS', prod_insert hv]
    ring

omit [Fintype V] in
private theorem weightedIndepPolyOn_frozen (H D : Finset V) (w : V → ℝ)
    (hHD : Disjoint H D) (hD : G.IsIndepSet (D : Set V))
    (hcross : ∀ u ∈ H, ∀ v ∈ D, ¬ G.Adj u v) (hw : ∀ v ∈ D, w v = 1) :
    weightedIndepPolyOn G (H ∪ D) w = (1 + X) ^ D.card * weightedIndepPolyOn G H w := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert v D hv ih =>
    have hvH : v ∉ H := fun h => (disjoint_left.mp hHD) h (mem_insert_self _ _)
    have hHD' : Disjoint H D := hHD.mono_right (subset_insert _ _)
    have hD' : G.IsIndepSet (D : Set V) := hD.mono (by intro u hu; exact mem_insert_of_mem hu)
    have hcross' : ∀ u ∈ H, ∀ d ∈ D, ¬ G.Adj u d :=
      fun u hu d hd => hcross u hu d (mem_insert_of_mem hd)
    have hw' : ∀ d ∈ D, w d = 1 := fun d hd => hw d (mem_insert_of_mem hd)
    have hf : (H ∪ D).filter (fun u => ¬ G.Adj v u) = H ∪ D := by
      apply filter_true_of_mem
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · exact fun h => hcross u hu v (mem_insert_self _ _) h.symm
      · exact hD (mem_insert_self _ _) (mem_insert_of_mem hu) ((ne_of_mem_of_not_mem hu hv).symm)
    rw [union_insert, weightedIndepPolyOn_insert G w (by simp [hvH, hv]), hf,
      ih hHD' hD' hcross' hw', hw v (mem_insert_self _ _), C_1, one_mul, card_insert_of_notMem hv,
      pow_succ]
    ring

private theorem frozenSinkWeight_center (c : V) (L : Finset V) (O : Orientation G)
    (hL : ∀ u ∈ L, G.Adj c u) :
    biasedSinkWeight G (frozenOrientationLaw G (insert c L) O) c = (1 / 2 : ℝ) ^ L.card := by
  rw [frozenSinkWeight_inside G _ _ (mem_insert_self _ _)]
  congr 2
  ext u
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hu, ha⟩
    · exact (G.ne_of_adj ha rfl).elim
    · exact hu
  · intro hu
    exact ⟨Or.inr hu, (hL u hu).symm⟩

private theorem frozenSinkWeight_leaf (c : V) (L : Finset V) (O : Orientation G)
    (hL : ∀ u ∈ L, G.Adj c u) (hI : G.IsIndepSet (L : Set V)) {v : V} (hv : v ∈ L) :
    biasedSinkWeight G (frozenOrientationLaw G (insert c L) O) v = 1 / 2 := by
  rw [frozenSinkWeight_inside G _ _ (mem_insert_of_mem hv)]
  have heq : (insert c L).filter (fun u => G.Adj u v) = {c} := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hu, ha⟩
      · rfl
      · exact (hI hu hv (G.ne_of_adj ha) ha).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hL v hv⟩
  rw [heq, card_singleton, pow_one]

private theorem frozenIndepPoly_star (c : V) (L : Finset V) (O : Orientation G)
    (hL : ∀ u ∈ L, G.Adj c u) (hI : G.IsIndepSet (L : Set V)) :
    weightedIndepPolyOn G (insert c L) (biasedSinkWeight G
        (frozenOrientationLaw G (insert c L) O)) =
      (1 + C (1 / 2 : ℝ) * X) ^ L.card + C ((1 / 2 : ℝ) ^ L.card) * X := by
  have hc : c ∉ L := fun hc => G.ne_of_adj (hL c hc) rfl
  have hf : L.filter (fun u => ¬ G.Adj c u) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro u hu
    exact not_not.mpr (hL u hu)
  rw [weightedIndepPolyOn_insert G _ hc, hf, weightedIndepPolyOn_empty,
    weightedIndepPolyOn_indep G L _ hI, frozenSinkWeight_center G c L O hL, mul_one]
  have hprod : (∏ v ∈ L, (1 + C (biasedSinkWeight G
      (frozenOrientationLaw G (insert c L) O) v) * X)) =
        (1 + C (1 / 2 : ℝ) * X) ^ L.card := by
    calc
      _ = ∏ _v ∈ L, (1 + C (1 / 2 : ℝ) * X) := by
        apply prod_congr rfl
        intro v hv
        rw [frozenSinkWeight_leaf G c L O hL hI hv]
      _ = _ := prod_const _
  rw [hprod]

/-- The frozen induced-star construction has an exact PGF for every number of leaves. -/
theorem biasedSinkPolynomial_frozen_star (c : V) (L : Finset V) (O : Orientation G)
    (hL : ∀ u ∈ L, G.Adj c u) (hI : G.IsIndepSet (L : Set V)) :
    biasedSinkPolynomial G (frozenOrientationLaw G (insert c L) O) (fun _ => 1) =
      X ^ (frozenOutsideSinks G (insert c L) O).card *
        ((C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X) ^ L.card +
          C ((1 / 2 : ℝ) ^ L.card) * (X - 1)) := by
  let H := insert c L
  let D := frozenOutsideSinks G H O
  let q := biasedSinkWeight G (frozenOrientationLaw G H O)
  have hz : weightedIndepPoly G q = weightedIndepPolyOn G (H ∪ D) q := by
    apply weightedIndepPolyOn_eq_of_zero G (subset_univ _) q
    intro v _ hv
    have hvH : v ∉ H := fun h => hv (mem_union_left _ h)
    have hvD : v ∉ D := fun h => hv (mem_union_right _ h)
    exact (frozenSinkWeight_outside G H O hvH).trans (ite_eq_right hvD)
  have hw : ∀ v ∈ D, q v = 1 := by
    intro v hv
    change biasedSinkWeight G (frozenOrientationLaw G H O) v = 1
    rw [frozenSinkWeight_outside G H O (mem_filter.mp hv).2.1, ite_eq_left hv]
  have hcomp := biasedSinkPolynomial_comp_X_add_one G
    (frozenOrientationLaw G H O) (fun _ => 1)
  simp only [one_mul] at hcomp
  rw [hz, weightedIndepPolyOn_frozen G H D q (frozenOutsideSinks_disjoint G H O)
    (frozenOutsideSinks_indep G H O) (fun u hu v hv => frozenOutsideSinks_not_adj G H O hu hv)
    hw, frozenIndepPoly_star G c L O hL hI] at hcomp
  have hback (p : ℝ[X]) : (p.comp (X + C 1)).comp (X - C 1) = p := by
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [← hback (biasedSinkPolynomial G (frozenOrientationLaw G H O) (fun _ => 1)), hcomp]
  simp only [mul_comp, pow_comp, add_comp, C_comp, X_comp, C_1, one_comp]
  have hshift : (1 + (X - 1) : ℝ[X]) = X := by ring
  have hhalf : (1 + C (1 / 2 : ℝ) * (X - 1) : ℝ[X]) =
      C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X := by
    have hh : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : ℝ[X]) := by
      rw [← C_add]
      norm_num
    linear_combination -hh
  rw [hshift, hhalf]

omit [DecidableRel G.Adj] in
omit [Fintype V] [DecidableEq V] in
private theorem orientation_nonempty : Nonempty (Orientation G) := by
  have hex (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩
  exact ⟨AllOrientationSinkIdentity.ofDartChoice (fun e => Classical.choose (hex e))
    (fun e => Classical.choose_spec (hex e))⟩

omit [DecidableRel G.Adj] in
omit [Fintype V] in
/-- Frozen directions use only the probabilities zero, one half, and one. -/
theorem frozenOrientationLaw_prob (H : Finset V) (O : Orientation G) (d : G.Dart) :
    (frozenOrientationLaw G H O).prob d = 0 ∨
      (frozenOrientationLaw G H O).prob d = 1 / 2 ∨
      (frozenOrientationLaw G H O).prob d = 1 := by
  dsimp only [frozenOrientationLaw]
  split_ifs <;> norm_num

/-- Every induced claw gives precisely the obstructing distribution in equation (2). -/
theorem exists_biasedSinkPolynomial_claw (hG : ¬ ClawFree G) :
    ∃ (law : OrientationLaw G) (k : ℕ),
      (∀ d, law.prob d = 0 ∨ law.prob d = 1 / 2 ∨ law.prob d = 1) ∧
      biasedSinkPolynomial G law (fun _ => 1) =
        C (1 / 8 : ℝ) * X ^ (k + 1) * (X ^ 2 + C 3 * X + C 4) := by
  unfold ClawFree at hG
  push Not at hG
  obtain ⟨c, L, hL, hI⟩ := hG
  obtain ⟨O⟩ := orientation_nonempty G
  refine ⟨frozenOrientationLaw G (insert c L) O,
    (frozenOutsideSinks G (insert c L) O).card, frozenOrientationLaw_prob G _ O, ?_⟩
  rw [biasedSinkPolynomial_frozen_star G c L O hL hI.isIndepSet, hI.card_eq, pow_succ]
  have hh : C (1 / 2 : ℝ) ^ 3 = C (1 / 8 : ℝ) := by rw [← C_pow]; norm_num
  simp only [map_ofNat]
  ring_nf
  rw [hh]
  ring

private theorem quadratic_not_splits : ¬ (X ^ 2 + C 3 * X + C 4 : ℝ[X]).Splits := by
  intro h
  have hdeg : (X ^ 2 + C 3 * X + C 4 : ℝ[X]).degree ≠ 0 := by
    have hn : (X ^ 2 + C 3 * X + C 4 : ℝ[X]).natDegree = 2 := by compute_degree <;> norm_num
    intro hz
    have : (X ^ 2 + C 3 * X + C 4 : ℝ[X]).natDegree = 0 := natDegree_eq_of_degree_eq_some hz
    lia
  obtain ⟨a, ha⟩ := h.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at ha
  nlinarith [sq_nonneg (2 * a + 3)]

/-- The nonreal quadratic pair survives any number of deterministic outside sinks. -/
theorem not_splits_claw_sink_polynomial (k : ℕ) :
    ¬ (C (1 / 8 : ℝ) * X ^ (k + 1) * (X ^ 2 + C 3 * X + C 4)).Splits := by
  intro h
  apply quadratic_not_splits
  apply h.of_dvd
  · apply mul_ne_zero
    · apply mul_ne_zero
      · exact C_ne_zero.mpr (by norm_num)
      · exact pow_ne_zero _ X_ne_zero
    · intro hz
      have he := congrArg (eval (0 : ℝ)) hz
      norm_num at he
  · exact dvd_mul_left _ _

/-- Testing only biases zero, one half and one already detects every induced claw. -/
theorem clawFree_of_biasedSinkPolynomial_splits
    (h : ∀ law : OrientationLaw G,
      (∀ d, law.prob d = 0 ∨ law.prob d = 1 / 2 ∨ law.prob d = 1) →
        (biasedSinkPolynomial G law (fun _ => 1)).Splits) : ClawFree G := by
  by_contra hG
  obtain ⟨law, k, hprob, heq⟩ := exists_biasedSinkPolynomial_claw G hG
  have hs := h law hprob
  rw [heq] at hs
  exact not_splits_claw_sink_polynomial k hs

/-- The sharp all-bias characterization of claw-free graphs. -/
theorem clawFree_iff_biasedSinkPolynomial_splits :
    ClawFree G ↔ ∀ law : OrientationLaw G,
      (biasedSinkPolynomial G law (fun _ => 1)).Splits := by
  constructor
  · intro hG law
    exact biasedSinkPolynomial_splits G hG law _ (by intro v; exact ⟨zero_le_one, le_rfl⟩)
  · intro h
    exact clawFree_of_biasedSinkPolynomial_splits G (fun law _ => h law)

/-- The ternary-bias characterization is equivalent to the unrestricted characterization. -/
theorem clawFree_iff_ternary_biasedSinkPolynomial_splits :
    ClawFree G ↔ ∀ law : OrientationLaw G,
      (∀ d, law.prob d = 0 ∨ law.prob d = 1 / 2 ∨ law.prob d = 1) →
        (biasedSinkPolynomial G law (fun _ => 1)).Splits := by
  constructor
  · intro hG law _
    exact (clawFree_iff_biasedSinkPolynomial_splits G).mp hG law
  · exact clawFree_of_biasedSinkPolynomial_splits G

/-- Mixing an arbitrary orientation law with unbiased orientations moves into the interior. -/
def mixedOrientationLaw (law : OrientationLaw G) (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) :
    OrientationLaw G where
  prob d := (1 - ε) * law.prob d + ε / 2
  nonneg d := add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (law.nonneg d))
    (div_nonneg hε.1 (by norm_num))
  add_symm d := by
    calc
      _ = (1 - ε) * (law.prob d + law.prob d.symm) + ε := by ring
      _ = 1 := by rw [law.add_symm]; ring

omit [DecidableRel G.Adj] in
omit [Fintype V] [DecidableEq V] in
private theorem mixedOrientationLaw_prob_interior (law : OrientationLaw G)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) (hpos : 0 < ε) (d : G.Dart) :
    (mixedOrientationLaw G law ε hε).prob d ∈ Set.Ioo 0 1 := by
  have hnonneg := mul_nonneg (sub_nonneg.mpr hε.2) (law.nonneg d)
  have hle : law.prob d ≤ 1 := by linarith [law.add_symm d, law.nonneg d.symm]
  have hrest := mul_nonneg (sub_nonneg.mpr hε.2) (sub_nonneg.mpr hle)
  dsimp only [mixedOrientationLaw]
  constructor <;> nlinarith

/-- Interior biases suffice: real-rootedness extends to all boundary assignments by closedness. -/
theorem biasedSinkPolynomial_splits_of_interior
    (h : ∀ law : OrientationLaw G, (∀ d, law.prob d ∈ Set.Ioo 0 1) →
      (biasedSinkPolynomial G law (fun _ => 1)).Splits) (law : OrientationLaw G) :
    (biasedSinkPolynomial G law (fun _ => 1)).Splits := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : ε n ∈ Set.Icc 0 1 := by
    dsimp only [ε]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
  let laws (n : ℕ) := mixedOrientationLaw G law (ε n) (hε n)
  let p (n : ℕ) := biasedSinkPolynomial G (laws n) (fun _ => 1)
  have hp (n : ℕ) : (p n).Splits := by
    apply h
    intro d
    exact mixedOrientationLaw_prob_interior G law (hε n) (by dsimp only [ε]; positivity) d
  have hdeg (n : ℕ) : (p n).natDegree ≤ Fintype.card V := by
    dsimp only [p, biasedSinkPolynomial]
    rw [thinnedIndicatorPolynomial_one]
    exact indicatorPolynomial_natDegree_le _ _
  have hlimε : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hprob (d : G.Dart) : Filter.Tendsto (fun n => (laws n).prob d) Filter.atTop
      (nhds (law.prob d)) := by
    dsimp only [laws, mixedOrientationLaw]
    have ht := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlimε).mul_const (law.prob d)).add
      (hlimε.div_const 2)
    simpa only [zero_div, sub_zero, one_mul, add_zero] using ht
  have hmass (f : ∀ e, EdgeDirection G e) : Filter.Tendsto
      (fun n => choiceMass (fun e (d : EdgeDirection G e) => (laws n).prob d.1) f)
      Filter.atTop (nhds (choiceMass (fun e (d : EdgeDirection G e) => law.prob d.1) f)) := by
    exact tendsto_finsetProd univ (fun e _ => hprob (f e).1)
  have heval (z : ℂ) : Filter.Tendsto (fun n => ((p n).map Complex.ofRealHom).eval z)
      Filter.atTop (nhds ((biasedSinkPolynomial G law (fun _ => 1)).map
        Complex.ofRealHom |>.eval z)) := by
    dsimp only [p, biasedSinkPolynomial]
    simp only [thinnedIndicatorPolynomial_one, indicatorPolynomial_eval_map]
    apply tendsto_finsetSum
    intro f _
    exact ((Complex.continuous_ofReal.tendsto _).comp (hmass f)).mul_const _
  rcases Polynomial.eq_zero_or_splits_of_tendsto_eval_of_natDegree_le hdeg
    (fun n => Or.inr (hp n)) heval with hz | hs
  · have h1 := biasedSinkPolynomial_eval_one G law (fun _ => 1)
    rw [hz, eval_zero] at h1
    norm_num at h1
  · exact hs

/-- The strictly interior-bias characterization completes all four equivalent conditions. -/
theorem clawFree_iff_interior_biasedSinkPolynomial_splits :
    ClawFree G ↔ ∀ law : OrientationLaw G, (∀ d, law.prob d ∈ Set.Ioo 0 1) →
      (biasedSinkPolynomial G law (fun _ => 1)).Splits := by
  constructor
  · intro hG law _
    exact (clawFree_iff_biasedSinkPolynomial_splits G).mp hG law
  · intro h
    apply (clawFree_iff_biasedSinkPolynomial_splits G).mpr
    exact biasedSinkPolynomial_splits_of_interior G h

end RealRooted.Graph
