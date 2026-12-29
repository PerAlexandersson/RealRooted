module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.OrderedBellLimit
public import RealRooted.RootLocation.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import RealRooted.Mathlib.Probability.CDFPolya
import RealRooted.DerivativeProduct.ProductPowerRootLawKolmogorov
import RealRooted.DerivativeProduct.ProductPowerRootLawLimit
import RealRooted.DerivativeProduct.OrderedBellLimitDensity
import RealRooted.DerivativeProduct.OrderedBellMelotti
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootCount
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.BetaVaryingMean
import RealRooted.DerivativeProduct.DiamondEndpointSimplicity
import RealRooted.DerivativeProduct.ProductPowerOddReference
import RealRooted.RootLocation.CommonInterlacerCounts
import RealRooted.RootLocation.Pairing
import RealRooted.RootPolynomial
import Mathlib.Tactic

/-!
# Kolmogorov convergence and parameter independence of the product-power root law

Let `S = S_g` be the product-power interval map of the generalized diamond product `⋆_β`,
`d = deg g`, and `N = d deg p`.

* **Parameter independence.**  For every fixed `β > 0` the generalized geometric root laws
  `G_{β,N}` converge weakly to the ordered Bell limit law, since `β / N → 0`. Hence the
  universal root law of the images `S(p)`, along every family of sources rooted in a
  preserving interval with degrees tending to infinity, is `orderedBellLimitLaw` for every
  `β > 0`, with density `1 / ((-x) (1 + x) (π ^ 2 + log ^ 2 (-x / (1 + x))))` on `(-1, 0)`.
* **Kolmogorov convergence.**  The limit law has a density, so its distribution function is
  continuous, and Pólya's theorem (`ProbabilityTheory.tendstoUniformly_cdf_of_tendsto`)
  upgrades the weak convergence to uniform convergence of the empirical root distribution
  functions, for every `β > 0`.
* **Odd refinement.**  For `0 < β ≤ 1`, if some level `b` of the source interval makes
  `g - b` rooted in `[-1, 0]`, then the odd-source Kolmogorov bound improves from
  `(3d + 1) / N` to the even bound `(2d + 1) / N`: the residual factor `g - b` of the odd
  reference is itself admissible, so the reference is a product of admissible factors of
  degree at most `2d`, and no root moves are needed.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 5, universal root law beyond interval-rooted outputs.
-/

public section

open Polynomial Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RealRooted

/-! ### Parameter independence of the limit law -/

/-- For every fixed `β > 0`, the empirical root laws of the generalized geometric polynomials
`G_{β,N}` converge weakly to `orderedBellLimitLaw`. -/
theorem tendsto_empiricalRootLaw_geometric_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => empiricalRootLaw (generalizedGeometricPolynomial β N)) atTop
      (𝓝 orderedBellLimitLaw) :=
  (tendsto_empiricalRootLaw_geometric_iff (β := fun _ => β) (N := id) (fun _ => hβ)
    tendsto_id).2 (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- **The universal root law of issue #2374 for every `β > 0`.**  Along any family of sources
rooted in a preserving interval whose degrees tend to infinity, the empirical root laws of the
product-power images converge weakly to `orderedBellLimitLaw`. The limit depends neither on
`β`, nor on `g`, nor on the source interval, and the images may leave `[-1, 0]`. -/
theorem tendsto_empiricalRootLaw_derivProductPowMap_beta_limit {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → ℝ[X]}
    (hp : ∀ i, IsRealRootedIn J (p i)) (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    Tendsto (fun i => empiricalRootLaw
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i))) l (𝓝 orderedBellLimitLaw) :=
  tendsto_empiricalRootLaw_derivProductPowMap hβ hg hJ hT
    (tendsto_empiricalRootLaw_geometric_limit hβ) hp hdeg

/-! ### Distribution functions -/

/-- The ordered Bell limit law has no point masses, since it has a density. -/
instance nullSingletonClass_orderedBellLimitLaw :
    NullSingletonClass (orderedBellLimitLaw : Measure ℝ) :=
  ⟨fun x => by
    rw [orderedBellLimitLaw_eq_withDensity]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left Real.volume_singleton⟩

/-- The distribution function of the ordered Bell limit law is continuous. -/
theorem continuous_cdf_orderedBellLimitLaw :
    Continuous (cdf (orderedBellLimitLaw : Measure ℝ)) :=
  continuous_cdf _

private theorem sum_dirac_Iic (s : Multiset ℝ) (t : ℝ) :
    (s.map Measure.dirac).sum (Iic t) = ((s.filter (· ≤ t)).card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, ih, Multiset.filter_cons,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : a ≤ t
    · simp [h, add_comm]
    · simp [h]

/-- The distribution function of the empirical root law of a split polynomial of positive
degree counts the roots up to the threshold, normalized by the degree. -/
theorem cdf_empiricalRootLaw {p : ℝ[X]} (hp : p.Splits) (hd : p.natDegree ≠ 0) (t : ℝ) :
    cdf (empiricalRootLaw p : Measure ℝ) t =
      ((p.roots.filter (· ≤ t)).card : ℝ) / p.natDegree := by
  rw [cdf_eq_real, measureReal_def, coe_empiricalRootLaw hp hd, empiricalRootMeasure,
    smul_apply, rootCountingMeasure, sum_dirac_Iic, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-! ### Kolmogorov convergence to the limit law -/

/-- **Kolmogorov convergence of the references.**  For every fixed `β > 0`, the empirical root
distribution functions of `G_{β,N}` converge to the distribution function of
`orderedBellLimitLaw` uniformly in the threshold. -/
theorem tendstoUniformly_rootCDF_geometric_limit {β : ℝ} (hβ : 0 < β) :
    TendstoUniformly (fun N t =>
      (((generalizedGeometricPolynomial β N).roots.filter (· ≤ t)).card : ℝ) / N)
      (cdf (orderedBellLimitLaw : Measure ℝ)) atTop := by
  refine (tendstoUniformly_congr ?_).1 (tendstoUniformly_cdf_of_tendsto
    (tendsto_empiricalRootLaw_geometric_limit hβ) continuous_cdf_orderedBellLimitLaw)
  filter_upwards [eventually_ne_atTop 0] with N hN
  funext t
  have hd := natDegree_generalizedGeometricPolynomial hβ N
  rw [cdf_empiricalRootLaw (isRealRootedIn_generalizedGeometricPolynomial hβ N).splits
    (hd.trans_ne hN), hd]

/-- **Kolmogorov convergence to the universal root law** (issue #2374, Section 5).  For every
`β > 0` and every family of sources rooted in a preserving interval whose degrees tend to
infinity, the empirical root distribution functions of the product-power images converge to
the distribution function of `orderedBellLimitLaw` uniformly in the threshold. -/
theorem tendstoUniformly_rootCDF_derivProductPowMap_limit {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → ℝ[X]}
    (hp : ∀ i, IsRealRootedIn J (p i)) (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    TendstoUniformly (fun i t =>
      (((derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i)).roots.filter
        (· ≤ t)).card : ℝ) / ((p i).natDegree * g.natDegree : ℕ))
      (cdf (orderedBellLimitLaw : Measure ℝ)) l := by
  refine (tendstoUniformly_congr ?_).1 (tendstoUniformly_cdf_of_tendsto
    (tendsto_empiricalRootLaw_derivProductPowMap_beta_limit hβ hg hJ hT hp hdeg)
    continuous_cdf_orderedBellLimitLaw)
  filter_upwards [hdeg.eventually (eventually_ge_atTop 1)] with i hi
  funext t
  have hd := (natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (coeff_two_X_mul_X_add_one ▸ zero_le_one) (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg
    (hp i)).2
  rw [cdf_empiricalRootLaw (hT _ (hp i)) (hd.trans_ne (Nat.mul_ne_zero (by lia) hg)), hd]

/-! ### The odd-source refinement for an admissible level -/

private theorem assocCoeff_inv_eq_betaCoeff {β : ℝ} (hβ : 0 < β) :
    assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2) = betaCoeff β := by
  funext k
  rw [coeff_two_X_mul_X_add_one, assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]

private theorem assocProduct_inv_eq_betaProduct {β : ℝ} (hβ : 0 < β) (f h : ℝ[X]) :
    assocProduct β⁻¹ (X * (X + 1)) f h = betaProduct β f h := by
  rw [assocProduct, assocCoeff_inv_eq_betaCoeff hβ]
  rfl

private theorem hasPosLeadingCoeff_generalizedGeometricPolynomial {β : ℝ} (hβ : 0 < β)
    (n : ℕ) : HasPosLeadingCoeff (generalizedGeometricPolynomial β n) := by
  rw [HasPosLeadingCoeff, ← betaTransform_X_pow,
    leadingCoeff_betaTransform hβ (pow_ne_zero _ X_ne_zero), leadingCoeff_X_pow, one_mul,
    natDegree_X_pow]
  exact ascPochhammer_pos n β hβ

private theorem betaProductList_replicate_geometric {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∀ k : ℕ, betaProductList β (List.replicate k (generalizedGeometricPolynomial β m)) =
      generalizedGeometricPolynomial β (k * m)
  | 0 => by simp [betaProductList]
  | k + 1 => by
    rw [List.replicate_succ, betaProductList, betaProductList_replicate_geometric hβ m k,
      betaProduct_generalizedGeometricPolynomial hβ, Nat.succ_mul, Nat.add_comm]

private theorem hasPosLeadingCoeff_betaProduct_self {β : ℝ} (hβ : 0 < β) {u : ℝ[X]}
    (hu : u ≠ 0) : HasPosLeadingCoeff (betaProduct β u u) := by
  rcases (leadingCoeff_ne_zero.mpr hu).lt_or_gt with h | h
  · have hn := hasPosLeadingCoeff_neg h
    have hs := hn.betaProduct hβ hn
    rwa [show -u = C (-1) * u by simp, betaProduct_C_mul_left, betaProduct_C_mul_right,
      ← mul_assoc, ← C_mul, show (-1 : ℝ) * -1 = 1 by norm_num, C_1, one_mul] at hs
  · exact HasPosLeadingCoeff.betaProduct hβ h h

/-- Upper root counts of two split polynomials of a common degree control their lower
counts, normalized by that degree. -/
private theorem abs_rootCDF_sub_le_of_card_gt {f h : ℝ[X]} {N K : ℕ} (hf : f.Splits)
    (hh : h.Splits) (hfd : f.natDegree = N) (hhd : h.natDegree = N) (t : ℝ)
    (hc : |((f.roots.filter (t < ·)).card : ℤ) - (h.roots.filter (t < ·)).card| ≤ K) :
    |((f.roots.filter (· ≤ t)).card : ℝ) / N - ((h.roots.filter (· ≤ t)).card : ℝ) / N| ≤
      (K : ℝ) / N := by
  have hcard {q : ℝ[X]} (hq : q.Splits) (hqd : q.natDegree = N) :
      (q.roots.filter (· ≤ t)).card + (q.roots.filter (t < ·)).card = N := by
    rw [← hqd, hq.natDegree_eq_card_roots, Multiset.card_eq_countP_add_countP (· ≤ t) q.roots]
    simp only [not_le, Multiset.countP_eq_card_filter]
  have h1 := hcard hf hfd
  have h2 := hcard hh hhd
  have hK : |((f.roots.filter (· ≤ t)).card : ℝ) - (h.roots.filter (· ≤ t)).card| ≤ K := by
    have hz : |((f.roots.filter (· ≤ t)).card : ℤ) - (h.roots.filter (· ≤ t)).card| ≤ K := by
      have := abs_le.mp hc
      exact abs_le.mpr ⟨by lia, by lia⟩
    exact_mod_cast hz
  rw [← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right hK (Nat.cast_nonneg N)

/-- A monic source with the same image roots: divide out the leading coefficient. -/
private theorem exists_monic_source {c : ℕ → ℝ} {g : ℝ[X]} {J : Set ℝ} {p : ℝ[X]}
    (hp : IsRealRootedIn J p) :
    ∃ p₀ : ℝ[X], p₀.Monic ∧ IsRealRootedIn J p₀ ∧ p₀.natDegree = p.natDegree ∧
      (derivProductPowMap (X * (X + 1)) c g p).roots =
        (derivProductPowMap (X * (X + 1)) c g p₀).roots := by
  refine ⟨rootPolynomial p.roots, rootPolynomial_monic _,
    IsRealRootedIn.multiset_prod_X_sub_C fun r hr => hp.mem_of_mem_roots hr,
    by rw [natDegree_rootPolynomial, ← hp.splits.natDegree_eq_card_roots], ?_⟩
  rw [show derivProductPowMap (X * (X + 1)) c g p =
    C p.leadingCoeff * derivProductPowMap (X * (X + 1)) c g (rootPolynomial p.roots) by
      rw [← linearMap_C_mul, ← hp.eq_C_mul_rootPolynomial],
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hp.ne_zero)]

/-- The image of a monic square rooted in a preserving source set is the generalized diamond
product of the admissible self-squares `(g - r) ⋆_β (g - r)` over its roots. -/
private theorem exists_selfSquares {β : ℝ} (hβ : 0 < β) {g : ℝ[X]} (hg : g.natDegree ≠ 0)
    {J : Set ℝ} (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    (m : Multiset ℝ) (hm : ∀ r ∈ m, r ∈ J) :
    ∃ fs : List ℝ[X], (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f ∧
        f.natDegree = 2 * g.natDegree) ∧ fs.length = Multiset.card m ∧
      derivProductPowMap (X * (X + 1)) (betaCoeff β) g (rootPolynomial m ^ 2) =
        betaProductList β fs := by
  induction m using Multiset.induction_on with
  | empty =>
    exact ⟨[], by simp, by simp, by simp [rootPolynomial, derivProductPowMap_one, betaProductList]⟩
  | cons a m ih =>
    obtain ⟨fs, hf, hl, he⟩ := ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    have ha := hm a (Multiset.mem_cons_self a m)
    have hga : g - C a ≠ 0 := fun h => hg (by simpa using congrArg natDegree h)
    have hs : (betaProduct β (g - C a) (g - C a)).Splits := by
      simpa only [derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
        derivProductPowMap_X_sub_C (betaCoeff_zero β), betaProduct] using
        hT _ ((IsRealRootedIn.X_sub_C ha).mul (IsRealRootedIn.X_sub_C ha))
    refine ⟨betaProduct β (g - C a) (g - C a) :: fs, List.forall_mem_cons.2
      ⟨⟨isRealRootedIn_betaProduct_self_of_splits hβ hga hs,
        hasPosLeadingCoeff_betaProduct_self hβ hga, ?_⟩, hf⟩, by simp [hl], ?_⟩
    · rw [natDegree_betaProduct hβ hga hga, natDegree_sub_C]
      ring
    · rw [rootPolynomial_cons, show ((X - C a) * rootPolynomial m) ^ 2 =
          (X - C a) * ((X - C a) * rootPolynomial m ^ 2) by ring,
        derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
        derivProductPowMap_X_sub_C_mul (betaCoeff_zero β), he, betaProductList,
        betaProduct_assoc hβ]
      rfl

/-- The self-square factor list has the degree profile of the geometric reference. -/
private theorem map_natDegree_selfSquares {fs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, f.natDegree = D) : fs.map natDegree = List.replicate fs.length D :=
  List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
    obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hx
    exact hf f hm⟩

/-- Normalizing an admissible level `g - b` to positive leading coefficient does not change
the roots of its product with a fixed kernel. -/
private theorem exists_admissible_level {β : ℝ} {g : ℝ[X]} {b : ℝ}
    (hgb : IsRealRootedIn (Icc (-1 : ℝ) 0) (g - C b)) (H : ℝ[X]) :
    ∃ R : ℝ[X], IsRealRootedIn (Icc (-1 : ℝ) 0) R ∧ HasPosLeadingCoeff R ∧
      R.natDegree = g.natDegree ∧
        (betaProduct β H (g - C b)).roots = (betaProduct β H R).roots := by
  have hc0 : (g - C b).leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hgb.ne_zero)
  refine ⟨C (g - C b).leadingCoeff⁻¹ * (g - C b), hgb.C_mul hc0, ?_, ?_, ?_⟩
  · rw [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hgb.ne_zero)]
    exact one_pos
  · rw [natDegree_C_mul hc0, natDegree_sub_C]
  · rw [betaProduct_C_mul_right, roots_C_mul _ hc0]

/-- **Odd-source root counts with an admissible level.**  For `0 < β ≤ 1`, if `b` lies in the
preserving interval and `g - b` is rooted in `[-1, 0]`, then for every odd-degree source the
upper root counts of the image and of the generalized geometric reference differ by at most
`2 deg g + 1` at every threshold, as in even degree. -/
theorem abs_card_gt_derivProductPowMap_odd_admissible_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {b : ℝ} (hb : b ∈ J) (hgb : IsRealRootedIn (Icc (-1 : ℝ) 0) (g - C b))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (ho : Odd p.natDegree) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (t < ·)).card : ℤ) -
      ((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (t < ·)).card| ≤ 2 * g.natDegree + 1 := by
  obtain ⟨p₀, hpm, hp₀, hpd, hroots⟩ := exists_monic_source (c := betaCoeff β) (g := g) hp
  rw [hroots, ← hpd]
  rw [← hpd] at ho
  have href := exists_odd_reference_derivProductPowMap (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) hg hJ
    (by rw [assocCoeff_inv_eq_betaCoeff hβ]; exact hT) hp₀ hpm ho hb
  simp only [assocProduct_inv_eq_betaProduct hβ, assocCoeff_inv_eq_betaCoeff hβ] at href
  obtain ⟨q, hqm, hq, hqd, -, hcommon, hrd⟩ := href
  have hqr : q = rootPolynomial q.roots := by
    simpa [hqm.leadingCoeff] using hq.eq_C_mul_rootPolynomial
  obtain ⟨fs, hf, hl, hfe⟩ := exists_selfSquares hβ hg hT q.roots fun r hr =>
    hq.mem_of_mem_roots hr
  rw [← hqr] at hfe
  rw [hfe] at hcommon hrd
  have h1 := hcommon.card_roots_filter_gt hrd t
  obtain ⟨R, hRa, hRp, hRd, hRroots⟩ :=
    exists_admissible_level (β := β) hgb (betaProductList β fs)
  rw [hRroots] at h1
  have hG := fun n => isRealRootedIn_generalizedGeometricPolynomial hβ n
  have hlq : fs.length = q.natDegree := by rw [hl, ← hq.splits.natDegree_eq_card_roots]
  have h3 := abs_rootCountAbove_betaProductList_sub_le hβ hβ1 (D := 2 * g.natDegree)
    (fs := R :: fs)
    (hs := generalizedGeometricPolynomial β g.natDegree ::
      List.replicate fs.length (generalizedGeometricPolynomial β (2 * g.natDegree)))
    (List.forall_mem_cons.2 ⟨⟨hRa, hRp⟩, fun f hm => ⟨(hf f hm).1, (hf f hm).2.1⟩⟩)
    (List.forall_mem_cons.2 ⟨⟨hG _, hasPosLeadingCoeff_generalizedGeometricPolynomial hβ _⟩,
      fun h hm => (List.eq_of_mem_replicate hm) ▸ ⟨hG _,
        hasPosLeadingCoeff_generalizedGeometricPolynomial hβ _⟩⟩)
    (by simp only [List.map_cons, map_natDegree_selfSquares fun f hm => (hf f hm).2.2,
      List.map_replicate, natDegree_generalizedGeometricPolynomial hβ, hRd])
    (List.forall_mem_cons.2 ⟨by rw [hRd]; lia, fun f hm => (hf f hm).2.2.le⟩) t
  rw [betaProductList, betaProductList, betaProductList_replicate_geometric hβ,
    betaProduct_generalizedGeometricPolynomial hβ, betaProduct_comm, hlq,
    show g.natDegree + q.natDegree * (2 * g.natDegree) = p₀.natDegree * g.natDegree by
      rw [← hqd, natDegree_pow]
      ring] at h3
  have h5 := abs_le.mp h3
  exact abs_le.mpr ⟨by lia, by lia⟩

private theorem natDegree_derivProductPowMap_beta {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ} {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).natDegree =
      p.natDegree * g.natDegree :=
  (natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (coeff_two_X_mul_X_add_one ▸ zero_le_one) (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg
    hp).2

/-- **Odd-source Kolmogorov bound with an admissible level** (issue #2374, Section 5).  For
`0 < β ≤ 1`, if `b` lies in the preserving interval and `g - b` is rooted in `[-1, 0]`, then
for odd source degree the empirical root distribution functions of the image and of the
generalized geometric reference of degree `N = deg p · deg g` differ by at most
`(2 deg g + 1) / N`. -/
theorem abs_rootCDF_derivProductPowMap_odd_admissible_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {b : ℝ} (hb : b ∈ J) (hgb : IsRealRootedIn (Icc (-1 : ℝ) 0) (g - C b))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (ho : Odd p.natDegree) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (· ≤ t)).card : ℝ) /
        (p.natDegree * g.natDegree : ℕ) -
      (((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (· ≤ t)).card : ℝ) / (p.natDegree * g.natDegree : ℕ)| ≤
      ((2 * g.natDegree + 1 : ℕ) : ℝ) / (p.natDegree * g.natDegree : ℕ) :=
  abs_rootCDF_sub_le_of_card_gt (hT p hp)
    (isRealRootedIn_generalizedGeometricPolynomial hβ _).splits
    (natDegree_derivProductPowMap_beta hβ hg hp)
    (natDegree_generalizedGeometricPolynomial hβ _) t
    (by exact_mod_cast abs_card_gt_derivProductPowMap_odd_admissible_le hβ hβ1 hg hJ hT hb
          hgb hp ho t)

/-- **Kolmogorov bound `(2d + 1) / N` in every source degree with an admissible level.**  For
`0 < β ≤ 1`, if some `b` in the preserving interval makes `g - b` rooted in `[-1, 0]`, then
every image and the generalized geometric reference of the same degree `N = deg p · deg g`
have empirical root distribution functions within `(2 deg g + 1) / N`. -/
theorem abs_rootCDF_derivProductPowMap_admissible_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {b : ℝ} (hb : b ∈ J) (hgb : IsRealRootedIn (Icc (-1 : ℝ) 0) (g - C b))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (· ≤ t)).card : ℝ) /
        (p.natDegree * g.natDegree : ℕ) -
      (((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (· ≤ t)).card : ℝ) / (p.natDegree * g.natDegree : ℕ)| ≤
      ((2 * g.natDegree + 1 : ℕ) : ℝ) / (p.natDegree * g.natDegree : ℕ) := by
  rcases Nat.even_or_odd p.natDegree with he | ho
  · exact abs_rootCDF_derivProductPowMap_even_sub_le hβ hβ1 hg hJ hT hp he t
  · exact abs_rootCDF_derivProductPowMap_odd_admissible_le hβ hβ1 hg hJ hT hb hgb hp ho t

end RealRooted
