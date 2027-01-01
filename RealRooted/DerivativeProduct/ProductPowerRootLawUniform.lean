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
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.ProductPowerRootLawKolmogorov
import RealRooted.DerivativeProduct.ProductPowerRootLawLimit
import RealRooted.DerivativeProduct.OrderedBellLimitDensity
import RealRooted.DerivativeProduct.OrderedBellMelotti
import RealRooted.DerivativeProduct.BetaVaryingMean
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
  have hd := natDegree_derivProductPowMap_beta hβ hg (hp i)
  rw [cdf_empiricalRootLaw (hT _ (hp i)) (hd.trans_ne (Nat.mul_ne_zero (by lia) hg)), hd]

/-! ### The odd-source refinement for an admissible level -/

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
  obtain ⟨fs, hf, hdeg, h1⟩ := exists_odd_selfSquares_derivProductPowMap hβ hg hJ hT hp ho hb
  obtain ⟨R, hRa, hRp, hRd, hRroots⟩ :=
    exists_admissible_level (β := β) hgb (betaProductList β fs)
  have h3 := abs_card_gt_betaProduct_admissible_head_sub_le hβ hβ1 hRa hRp hRd hf t
  rw [hdeg, ← hRroots] at h3
  have h4 := abs_le.mp (h1 t)
  have h5 := abs_le.mp h3
  exact abs_le.mpr ⟨by lia, by lia⟩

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
