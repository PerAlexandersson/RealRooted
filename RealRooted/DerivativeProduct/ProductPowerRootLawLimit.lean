module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.OrderedBellLimit
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerRootLaw
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.OrderedBellEmpirical
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.BetaVaryingMean
import RealRooted.DerivativeProduct.Diamond
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic

/-!
# Universal root law for product-power interval maps

For every positive generalized diamond parameter `β` and every preserving source interval,
the empirical root laws of the images `S_g(p)` have exactly the same weak limits as the
generalized geometric references `G_{β,N}`, `N = deg p · deg g`, along any family of sources
whose degrees tend to infinity. The outputs may leave the admissible interval `[-1, 0]`;
the finite Wasserstein comparison of `ProductPowerRootLaw` gives normalized root distance
tending to zero uniformly in the sources. Consequently a weak limit of the reference laws is
the universal root law of all such outputs, independently of `g` and the source interval.

At `β = 1` the references are the ordered Bell polynomials, and the limit law of the issue,
with density `1 / ((-x) (1 + x) (π ^ 2 + log ^ 2 (-x / (1 + x))))` on `(-1, 0)`, follows from
the ordered Bell root limit `OrderedBellRootLimit` (Melotti, arXiv:2507.15908, Theorem 1,
after Möbius transport), recorded here as a hypothesis and proved in `OrderedBellMelotti`.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 5, universal root law beyond interval-rooted outputs.
-/

public section

open Polynomial Set Filter Topology MeasureTheory

namespace RealRooted

/-- The normalized root distance between images and their generalized geometric references
tends to zero along every family of preserved sources whose degrees tend to infinity. -/
private theorem tendsto_rootDistance_div_derivProductPowMap {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {ι : Type*} {l : Filter ι} {p : ι → ℝ[X]} (hp : ∀ i, IsRealRootedIn J (p i))
    (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    Tendsto (fun i => rootDistance (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i))
        (generalizedGeometricPolynomial β ((p i).natDegree * g.natDegree)) /
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i)).natDegree) l (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_uniform_wasserstein_derivProductPowMap hβ hg hJ hT
  have hN : Tendsto (fun i => ((p i).natDegree : ℝ) * g.natDegree) l atTop := by
    simpa only [Function.comp_apply] using (tendsto_natCast_atTop_atTop.comp hdeg).atTop_mul_const
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg))
  have hden : Tendsto (fun i => β + (p i).natDegree * g.natDegree - 1) l atTop := by
    convert tendsto_atTop_add_const_right l (β - 1) hN using 2
    ring
  have hb := (tendsto_const_nhds (x := C).div_atTop (hN.atTop_mul_atTop₀ hden)).add
    (tendsto_const_nhds (x := β + 2 * g.natDegree - 1).div_atTop hden)
  rw [add_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (rootDistance_nonneg _ _) (Nat.cast_nonneg _)) ?_ hb
  filter_upwards [hdeg.eventually (eventually_ge_atTop 1)] with i hi
  have hpd := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (coeff_two_X_mul_X_add_one ▸ zero_le_one) (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg (hp i)
  have hNi : (p i).natDegree * g.natDegree ≠ 0 := Nat.mul_ne_zero (by lia) hg
  have hW := hC (p i) (hp i) (by lia)
  rw [wassersteinEDist_empiricalRootMeasure_toReal (hT _ (hp i))
    (isRealRootedIn_generalizedGeometricPolynomial hβ _).splits
    (hpd.2.trans (natDegree_generalizedGeometricPolynomial hβ _).symm) (hpd.2.trans_ne hNi)]
    at hW
  simpa only [Nat.cast_mul] using hW

/-- **Universality, equivalence form.**  Along any family of sources rooted in a preserving
interval whose degrees tend to infinity, the empirical root laws of the images converge weakly
to `μ` if and only if those of the generalized geometric references of the same degrees do.
The images may have roots outside `[-1, 0]`. -/
theorem tendsto_empiricalRootLaw_derivProductPowMap_iff {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → ℝ[X]}
    (hp : ∀ i, IsRealRootedIn J (p i)) (hdeg : Tendsto (fun i => (p i).natDegree) l atTop)
    {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun i => empiricalRootLaw
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i))) l (𝓝 μ) ↔
      Tendsto (fun i => empiricalRootLaw
        (generalizedGeometricPolynomial β ((p i).natDegree * g.natDegree))) l (𝓝 μ) := by
  have hpd := fun i => natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (coeff_two_X_mul_X_add_one ▸ zero_le_one) (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg (hp i)
  refine tendsto_empiricalRootLaw_iff_of_rootDistance (fun i => hT _ (hp i))
    (fun _ => (isRealRootedIn_generalizedGeometricPolynomial hβ _).splits)
    (fun i => (hpd i).2.trans (natDegree_generalizedGeometricPolynomial hβ _).symm) ?_
    (tendsto_rootDistance_div_derivProductPowMap hβ hg hJ hT hp hdeg)
  filter_upwards [hdeg.eventually (eventually_ge_atTop 1)] with i hi
  rw [(hpd i).2]
  exact Nat.mul_ne_zero (by lia) hg

/-- **Universal root law.**  If the generalized geometric root laws converge weakly to `μ`,
then so do the empirical root laws of all images of sources rooted in a preserving interval,
along any family whose source degrees tend to infinity. The limit does not depend on `g` or
on the source interval, and the images need not be rooted in `[-1, 0]`. -/
theorem tendsto_empiricalRootLaw_derivProductPowMap {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun N => empiricalRootLaw (generalizedGeometricPolynomial β N))
      atTop (𝓝 μ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → ℝ[X]}
    (hp : ∀ i, IsRealRootedIn J (p i)) (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    Tendsto (fun i => empiricalRootLaw
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i))) l (𝓝 μ) :=
  (tendsto_empiricalRootLaw_derivProductPowMap_iff hβ hg hJ hT hp hdeg).mpr
    (hlim.comp (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _
      (Nat.pos_of_ne_zero hg)) hdeg))

/-- **The limit law of issue #2374 at `β = 1`**, conditional on the ordered Bell root limit:
along any family of sources rooted in a preserving interval whose degrees tend to infinity,
the empirical root laws of the diamond product-power images converge weakly to
`orderedBellLimitLaw`, even when the images leave `[-1, 0]`. -/
theorem OrderedBellRootLimit.tendsto_derivProductPowMap (hB : OrderedBellRootLimit)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p).Splits)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → ℝ[X]}
    (hp : ∀ i, IsRealRootedIn J (p i)) (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    Tendsto (fun i => empiricalRootLaw
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g (p i))) l (𝓝 orderedBellLimitLaw) :=
  tendsto_empiricalRootLaw_derivProductPowMap one_pos hg hJ hT
    (by simpa only [generalizedGeometricPolynomial_one, OrderedBellRootLimit] using hB) hp hdeg

end RealRooted
