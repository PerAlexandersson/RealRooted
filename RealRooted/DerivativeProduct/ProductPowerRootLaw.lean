module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.RootLocation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import RealRooted.DerivativeProduct.ProductPowerContractionUniform
import RealRooted.DerivativeProduct.ProductPowerRootLawComparison
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.OrderedBellTransport
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic

/-!
# Uniform Wasserstein comparison for product-power interval maps

For every positive generalized diamond parameter and every preserving source interval,
all degree-`n` outputs approach the degree-`nd` generalized geometric reference with the
finite Wasserstein error of issue #2374. The constant is uniform over both the source
roots and the source degree, and the outputs may have roots outside `[-1,0]`.

The convergence proved here is to the finite reference family. Identifying its limiting
probability density requires the analytic reference-law theorem and is a separate step.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 5, finite Wasserstein comparison.
-/

public section

open Polynomial Set Filter Topology

namespace RealRooted

/-- The uniform finite Wasserstein estimate for compact product-power maps, including
outputs which leave the admissible interval. The reference is the generalized geometric
polynomial of total output degree, and the constant is independent of the source degree. -/
theorem exists_uniform_wasserstein_derivProductPowMap {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≠ 0 →
      (TauCeti.wassersteinEDist 1
        (empiricalRootMeasure (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p))
        (empiricalRootMeasure
          (generalizedGeometricPolynomial β (p.natDegree * g.natDegree)))).toReal ≤
      C / ((p.natDegree * g.natDegree : ℕ) * (β + p.natDegree * g.natDegree - 1)) +
        (β + 2 * g.natDegree - 1) / (β + p.natDegree * g.natDegree - 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_bounded_residual_derivProductPowMap hβ hg hJ hT
  refine ⟨C, hC0, ?_⟩
  intro p hp hpn
  obtain ⟨fs, r, hf, hD, hr, _, hsum, he, hcost⟩ := hC p hp
  have hN : (fs.map natDegree).sum + r.natDegree ≠ 0 := by
    rw [hsum]
    exact Nat.mul_ne_zero hpn hg
  have hcomp := rootDistance_betaProduct_residual_reference_div_le hβ hf hD
    (Nat.mul_ne_zero (by norm_num) hg) hr.ne_zero hr.splits hN
  have hsumr : ((fs.map natDegree).sum : ℝ) + r.natDegree =
      p.natDegree * g.natDegree := by exact_mod_cast hsum
  have hdeneq : β + (fs.map natDegree).sum + r.natDegree - 1 =
      β + p.natDegree * g.natDegree - 1 := by linarith
  rw [← he, hdeneq, hsum, Nat.cast_mul] at hcomp
  have hpd := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hp
  have hG := isRealRootedIn_generalizedGeometricPolynomial hβ (p.natDegree * g.natDegree)
  have hGd : (generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).natDegree =
      p.natDegree * g.natDegree := by
    rw [← betaTransform_X_pow, natDegree_betaTransform hβ (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow]
  rw [wassersteinEDist_empiricalRootMeasure_toReal (hT p hp) hG.splits
    (hpd.2.trans hGd.symm) (hpd.2.trans_ne (Nat.mul_ne_zero hpn hg)), hpd.2]
  have hNle : (1 : ℝ) ≤ p.natDegree * g.natDegree := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero hpn hg)
  have hden : 0 ≤ (p.natDegree * g.natDegree : ℕ) *
      (β + p.natDegree * g.natDegree - 1) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    linarith
  have hb := div_le_div_of_nonneg_right hcost hden
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hb hcomp
  simpa only [Nat.cast_mul] using hcomp.trans (add_le_add hb le_rfl)

/-- The empirical roots of any sequence of source polynomials rooted in the preserving
interval approach the finite generalized geometric references as their degrees tend to
infinity. This is a checked comparison limit, without an assumed limiting root law. -/
theorem tendsto_wasserstein_derivProductPowMap_reference {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℕ → ℝ[X]} (hp : ∀ n, IsRealRootedIn J (p n))
    (hdeg : Tendsto (fun n => (p n).natDegree) atTop atTop) :
    Tendsto (fun n => (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p n)))
      (empiricalRootMeasure
        (generalizedGeometricPolynomial β ((p n).natDegree * g.natDegree)))).toReal)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_uniform_wasserstein_derivProductPowMap hβ hg hJ hT
  have hdpos : (0 : ℝ) < g.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hg
  have hN : Tendsto (fun n => ((p n).natDegree : ℝ) * g.natDegree) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hdeg).atTop_mul_const hdpos
  have hden : Tendsto (fun n => β + (p n).natDegree * g.natDegree - 1) atTop atTop :=
    by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_atTop_add_const_left atTop β hN)
  have herr := (hN.const_div_atTop C).mul (hden.const_div_atTop (1 : ℝ))
  have herr2 := hden.const_div_atTop (β + 2 * g.natDegree - 1)
  have hbound : Tendsto (fun n =>
      C / (((p n).natDegree * g.natDegree : ℕ) *
          (β + (p n).natDegree * g.natDegree - 1)) +
        (β + 2 * g.natDegree - 1) / (β + (p n).natDegree * g.natDegree - 1))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, Nat.cast_mul, div_mul_div_comm, mul_one] using herr.add herr2
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_ hbound
  filter_upwards [hdeg.eventually (eventually_ge_atTop 1)] with n hn
  exact hC (p n) (hp n) (by lia)

end RealRooted
