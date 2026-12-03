module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Bornology
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.QuadraticLimit
public import RealRooted.RootLocation.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic
import TauCeti.Topology.Algebra.Polynomial.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.ProductPowerIntervals
import RealRooted.DerivativeProduct.ProductPowerLowDegree
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.QuadraticLimit.ThirdRow
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.RootContinuity.SimplePerturbation
import RealRooted.SimpleRoots

/-!
# Uniform small-parameter preservation for bounded source sets

For strict interior kernel parameters, the quadratic and cubic images have fixed simple
limits. Compactness makes their perturbation bounds uniform in all source levels. The
universal degree-three criterion then covers every source degree with the same bound.
Source: unpublished manuscript,
[RealRooted #2376](https://github.com/PerAlexandersson/RealRooted/issues/2376).
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology Set

namespace RealRooted.QuadraticProduct

/-- The nonsingular scaled image of three source factors. -/
def scaledTriple (β c r s t : ℝ) : ℝ[X] :=
  C β * ((kernel c - C t) * scaledPair β c r s) +
    2 * (X * (X + 1)) * (X + C c) * (scaledPair β c r s).derivative +
      C (1 / (β + 1)) * ((X * (X + 1)) ^ 2 *
        (scaledPair β c r s).derivative.derivative)

/-- The cubic limit is the third differential row and is independent of all source levels. -/
theorem scaledTriple_zero (c r s t : ℝ) :
    scaledTriple 0 c r s t = row (2 * c - 1) 2 := by
  simp only [scaledTriple, scaledPair_zero, map_zero, zero_mul, zero_add,
    zero_add, div_one, map_one, one_mul]
  change _ = differential (2 * c - 1) (row (2 * c - 1) 1)
  simp only [differential, map_add, map_sub, map_mul, C_1, map_ofNat]
  ring

/-- At nonzero parameter the continuation equals `β²` times the mixed cubic product. -/
theorem scaledTriple_eq {β : ℝ} (hβ : β ≠ 0) (c r s t : ℝ) :
    scaledTriple β c r s t = C (β ^ 2) *
      betaProduct β (kernel c - C t)
        (betaProduct β (kernel c - C r) (kernel c - C s)) := by
  have he : scaledTriple β c r s t =
      C β * betaProduct β (kernel c - C t) (scaledPair β c r s) := by
    rw [betaProduct_kernel_sub_C]
    apply Polynomial.funext
    intro x
    norm_num [scaledTriple]
    field_simp
  rw [he, scaledPair_eq hβ, betaProduct_C_mul_right, pow_two, map_mul]
  ring

/-- The continued cubic image has degree at most six, including at parameter zero. -/
theorem scaledTriple_natDegree_le (β c r s t : ℝ) :
    (scaledTriple β c r s t).natDegree ≤ 6 := by
  have hp := scaledPair_natDegree_le β c r s
  have hd : (scaledPair β c r s).derivative.natDegree ≤ 3 := by
    rw [natDegree_derivative]
    lia
  have hdd : (scaledPair β c r s).derivative.derivative.natDegree ≤ 2 := by
    rw [natDegree_derivative]
    lia
  unfold scaledTriple
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_mul_le_of_le (m := 2) (n := 4) _ hp
      unfold kernel
      compute_degree
    · apply natDegree_mul_le_of_le (m := 3) (n := 3) _ hd
      compute_degree
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le_of_le (m := 4) (n := 2) _ hdd
    compute_degree

private theorem continuousAt_coeff_pair (c r s : ℝ) (k : ℕ) :
    ContinuousAt (fun u : ℝ × (ℝ × ℝ) =>
      (scaledPair u.1 c u.2.1 u.2.2).coeff k) (0, (r, s)) := by
  have hf (v : ℝ × (ℝ × ℝ) → ℝ) (hv : Continuous v) (j : ℕ) :
      ContinuousAt (fun u => (kernel c - C (v u)).coeff j) (0, (r, s)) := by
    simp only [coeff_sub, coeff_C]
    split_ifs <;> fun_prop
  have hp := Polynomial.continuousAt_coeff_mul (i := k)
    (fun j _ => hf _ continuous_snd.fst j) (fun j _ => hf _ continuous_snd.snd j)
  simp only [scaledPair, coeff_add, coeff_C_mul]
  exact ((continuousAt_fst.mul hp).add continuousAt_const).add
    (by fun_prop (disch := norm_num))

/-- The continued mixed cubic has jointly continuous coefficients at parameter zero. -/
theorem continuousAt_coeff_scaledTriple (c r s t : ℝ) (k : ℕ) :
    ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) =>
      (scaledTriple u.1 c u.2.1 u.2.2.1 u.2.2.2).coeff k) (0, (r, s, t)) := by
  have hp (j : ℕ) : ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) =>
      (scaledPair u.1 c u.2.1 u.2.2.1).coeff j) (0, (r, s, t)) :=
    ContinuousAt.comp_of_eq
      (f := fun u : ℝ × (ℝ × ℝ × ℝ) => (u.1, (u.2.1, u.2.2.1)))
      (g := fun u : ℝ × (ℝ × ℝ) => (scaledPair u.1 c u.2.1 u.2.2).coeff j)
      (continuousAt_coeff_pair c r s j) (by fun_prop) rfl
  have hf (j : ℕ) : ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) =>
      (kernel c - C u.2.2.2).coeff j) (0, (r, s, t)) := by
    simp only [coeff_sub, coeff_C]
    split_ifs <;> fun_prop
  have hd (j : ℕ) : ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) =>
      (scaledPair u.1 c u.2.1 u.2.2.1).derivative.coeff j) (0, (r, s, t)) := by
    simp only [coeff_derivative]
    exact (hp _).mul_const _
  have hdd (j : ℕ) : ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) =>
      (scaledPair u.1 c u.2.1 u.2.2.1).derivative.derivative.coeff j) (0, (r, s, t)) := by
    simp only [coeff_derivative]
    exact ((hp _).mul_const _).mul_const _
  simp only [scaledTriple, coeff_add, coeff_C_mul]
  exact ((continuousAt_fst.mul (Polynomial.continuousAt_coeff_mul (i := k)
    (fun j _ => hf j) (fun j _ => hp j))).add
    (Polynomial.continuousAt_coeff_mul (i := k) (fun _ _ => continuousAt_const)
      (fun j _ => hd j))).add
    ((show ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) => 1 / (u.1 + 1))
      (0, (r, s, t)) from by fun_prop (disch := norm_num)).mul
      (Polynomial.continuousAt_coeff_mul (i := k) (fun _ _ => continuousAt_const)
        (fun j _ => hdd j)))

/-- Mixed quadratic tests pass uniformly on any compact set of source pairs. -/
theorem eventually_forall_scaledPair_splits {c : ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h0 : c ≠ 0) (h1 : c ≠ 1)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ K, (scaledPair β c z.1 z.2).Splits := by
  apply eventually_forall_splits_of_isCompact hK
    (fun u => scaledPair u.1 c u.2.1 u.2.2)
    (d := 4) (fun u => scaledPair_natDegree_le _ _ _ _)
  · intro z _
    rw [scaledPair_zero, (row_natDegree_leadingCoeff _ _).1]
  · intro z _
    rw [scaledPair_zero]
    exact (row_one_splits_iff _).mpr hc.le
  · intro z _
    rw [scaledPair_zero]
    exact row_one_hasSimpleRoots hc (by intro h; apply h0; linarith)
      (by intro h; apply h1; linarith)
  · intro z _ k
    exact continuousAt_coeff_pair c z.1 z.2 k

/-- Mixed cubic tests pass uniformly on any compact set of source triples. -/
theorem eventually_forall_scaledTriple_splits {c : ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h0 : c ≠ 0) (h1 : c ≠ 1)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ K, (scaledTriple β c z.1 z.2.1 z.2.2).Splits := by
  apply eventually_forall_splits_of_isCompact hK
    (fun u => scaledTriple u.1 c u.2.1 u.2.2.1 u.2.2.2)
    (d := 6) (fun u => scaledTriple_natDegree_le _ _ _ _ _)
  · intro z _
    rw [scaledTriple_zero, (row_natDegree_leadingCoeff _ _).1]
  · intro z _
    rw [scaledTriple_zero]
    exact (forall_row_splits_iff _).mpr hc.le 2
  · intro z _
    rw [scaledTriple_zero]
    exact row_two_hasSimpleRoots hc h0 h1
  · intro z _ k
    exact continuousAt_coeff_scaledTriple c z.1 z.2.1 z.2.2 k

private theorem splits_tests_through_three {β c M : ℝ} (hβ : 0 < β)
    (hpair : ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, (scaledPair β c r s).Splits)
    (htriple : ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M,
      (scaledTriple β c r s t).Splits) :
    ∀ p : ℝ[X], IsRealRootedIn (Icc 0 M) p → p.natDegree ≤ 3 →
      IsRealRootedIn univ (derivProductPowMap (X * (X + 1)) (betaCoeff β) (kernel c) p) := by
  apply (derivProductPowMap_degree_tests_iff 3).mpr
  intro m hm hcard
  have hn := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero β)
    (betaCoeff_nonneg hβ) (g := kernel c)
    (by rw [(kernel_monic_natDegree c).2]; norm_num)
    (IsRealRootedIn.multiset_prod_X_sub_C hm)
  apply IsRealRootedIn.univ_iff.mpr
  refine ⟨hn.1, ?_⟩
  rcases (show m.card = 0 ∨ m.card = 1 ∨ m.card = 2 ∨ m.card = 3 by lia) with
    h | h | h | h
  · have hm0 := Multiset.card_eq_zero.mp h
    subst m
    simp only [Multiset.map_zero, Multiset.prod_zero, derivProductPowMap_one]
    exact Splits.one
  · obtain ⟨r, rfl⟩ := Multiset.card_eq_one.mp h
    simp only [Multiset.map_singleton, Multiset.prod_singleton,
      derivProductPowMap_X_sub_C (betaCoeff_zero β)]
    exact (kernel_sub_C_splits_iff c r).mpr (hm r (by simp)).1
  · obtain ⟨r, s, rfl⟩ := Multiset.card_eq_two.mp h
    have hs := hpair r (hm r (by simp)) s (hm s (by simp))
    rw [scaledPair_eq hβ.ne'] at hs
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton,
      derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
      derivProductPowMap_X_sub_C (betaCoeff_zero β)]
    exact (splits_mul_iff_right (C_ne_zero.mpr hβ.ne') (Splits.C β)).mp hs
  · obtain ⟨r, s, t, rfl⟩ := Multiset.card_eq_three.mp h
    have hs := htriple s (hm s (by simp)) t (hm t (by simp)) r (hm r (by simp))
    rw [scaledTriple_eq hβ.ne'] at hs
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton,
      derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
      derivProductPowMap_X_sub_C (betaCoeff_zero β)]
    exact (splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero 2 hβ.ne')) (Splits.C _)).mp hs

/-- One positive parameter bound works in every source degree for any bounded nonnegative
source set, throughout the strict kernel range apart from `c = 0,1`. -/
theorem smallParameterPreserving_of_sq_lt {c : ℝ} {J : Set ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h0 : c ≠ 0) (h1 : c ≠ 1)
    (hJ : Bornology.IsBounded J) (hpos : J ⊆ Ici 0) :
    SmallParameterPreserving c J := by
  obtain ⟨M, hM⟩ := hJ.bddAbove
  have hsub : J ⊆ Icc 0 M := fun r hr => ⟨hpos hr, hM hr⟩
  have he2 := eventually_forall_scaledPair_splits hc h0 h1
    (K := Icc 0 M ×ˢ Icc 0 M) (isCompact_Icc.prod isCompact_Icc)
  have he3 := eventually_forall_scaledTriple_splits hc h0 h1
    (K := Icc 0 M ×ˢ (Icc 0 M ×ˢ Icc 0 M))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp (he2.and he3)
  refine ⟨δ, hδ, fun β hβ hsmall p hp => ?_⟩
  have hb := he (y := β) (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hβ] using hsmall)
  have htests := splits_tests_through_three hβ
    (fun r hr s hs => hb.1 (r, s) ⟨hr, hs⟩)
    (fun r hr s hs t ht => hb.2 (r, s, t) ⟨hr, hs, ht⟩)
  have hcoeff : assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2) = betaCoeff β := by
    funext k
    rw [coeff_two_X_mul_X_add_one, assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]
  have hcrit := derivProductPowMap_realRooted_iff_degree_three (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (g := kernel c) (by rw [(kernel_monic_natDegree c).2]; norm_num)
    (J := Icc 0 M) (u := -1) (v := 0) (ordConnected_Icc) (by norm_num)
    setOf_eval_X_mul_X_add_one_nonpos
  rw [hcoeff] at hcrit
  exact ((hcrit.mpr htests) p (hp.mono hsub)).splits

/-- The converse source-set classification for strict interior parameters, including the two
endpoint-degenerate kernels. The source set can be disconnected or nonclosed. -/
theorem smallParameterPreserving_iff_of_sq_lt {c : ℝ} {J : Set ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (hJ : J.Nonempty) :
    SmallParameterPreserving c J ↔ Bornology.IsBounded J ∧ J ⊆ Ici 0 ∧
      ((c = 0 ∨ c = 1) → J = {0}) := by
  refine ⟨fun h => ⟨h.isBounded, h.subset_nonneg, fun hd =>
    (smallParameterPreserving_iff_singleton_zero hd hJ).mp h⟩, ?_⟩
  rintro ⟨hb, hp, hd⟩
  by_cases h0 : c = 0
  · rw [hd (Or.inl h0)]
    exact smallParameterPreserving_singleton_zero (Or.inl h0)
  · by_cases h1 : c = 1
    · rw [hd (Or.inr h1)]
      exact smallParameterPreserving_singleton_zero (Or.inr h1)
    · exact smallParameterPreserving_of_sq_lt hc h0 h1 hb hp

/-- The strict-interior rows of the source-set classification, in the endpoint notation of
the manuscript's table. No interval or closedness assumption on `J` is required. -/
theorem smallParameterPreserving_iff_of_mem_Ioo {c : ℝ} {J : Set ℝ}
    (hc : c ∈ Ioo ((2 - Real.sqrt 6) / 4) ((2 + Real.sqrt 6) / 4))
    (hJ : J.Nonempty) :
    SmallParameterPreserving c J ↔ Bornology.IsBounded J ∧ J ⊆ Ici 0 ∧
      ((c = 0 ∨ c = 1) → J = {0}) := by
  apply smallParameterPreserving_iff_of_sq_lt _ hJ
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hp : 0 < (Real.sqrt 6 - (4 * c - 2)) * (Real.sqrt 6 + (4 * c - 2)) :=
    mul_pos (by linarith [hc.2]) (by linarith [hc.1])
  nlinarith only [hs, hp]

end RealRooted.QuadraticProduct
