module

public import RealRooted.BasisTransform.LimitingAppell
public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.TypeI
public import RealRooted.PFPolynomial
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import RealRooted.Mathlib.Algebra.Polynomial.LinearFactors
import RealRooted.Mathlib.Algebra.Order.BigOperators.Ring.Multiset
import RealRooted.Mathlib.Analysis.SpecialFunctions.Choose
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Tactic.Linarith

/-!
# The entire Type-I limit of limiting Appell coefficients

The reversed and rescaled even rows are products of normalized nonnegative
linear factors. Their coefficients converge to `d`, and the sharp coefficient
bounds give a summable majorant on every disk. Consequently `∑ dⱼ zʲ` is an
entire Type-I Laguerre–Pólya function.

This is the analytic limit step towards the canonical product in
[RealRooted issue #2181](https://github.com/PerAlexandersson/RealRooted/issues/2181).
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology

namespace RealRooted.LimitingAppell

/-- The ordinary generating function of the limiting Appell coefficients. -/
def generatingFunction (d : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j, (d j : ℂ) * z ^ j

/-- The product over the normalized squared roots of an even limiting Appell row.
The row index is `2(n + 1)` so that the rescaling denominator is positive. -/
def productPolynomial (d : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  (((limitingAppellSquarePolynomial d (n + 1)).roots).map
    (fun x => 1 + C ((((2 * (n + 1) : ℕ) : ℝ)⁻¹ ^ 2) * x) * X)).prod

private theorem coeff_multiset_prod (s : Multiset ℝ) (j : ℕ) :
    ((s.map fun x => 1 + C x * X).prod : ℝ[X]).coeff j = s.esymm j := by
  rw [← Multiset.map_univ_comp_coe, Finset.prod_map_val]
  have he := TauCeti.mk_multiset_esymm_eq_prod_one_add_X
    (fun x : s.ToType => (x : ℝ))
  rw [Multiset.map_univ_coe] at he
  have hp := Polynomial.coe_prod_one_add_C_mul_X Finset.univ
    (fun x : s.ToType => (x : ℝ))
  have h := congrArg (PowerSeries.coeff j) (hp.trans he.symm)
  simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk, Function.comp_def] using h

/-- The finite products are Pólya-frequency polynomials. -/
theorem isPFPolynomial_productPolynomial {d : ℕ → ℝ}
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) (n : ℕ) :
    IsPFPolynomial (productPolynomial d n) := by
  have hnonneg :=
    (limitingAppellSquarePolynomial_splits_and_roots_nonneg (hs (2 * (n + 1)))).2
  unfold productPolynomial
  rw [← Multiset.map_univ_comp_coe, Finset.prod_map_val]
  apply IsPFPolynomial.of_realRooted_nonneg
  · apply Polynomial.coeff_prod_one_add_C_mul_X_nonneg
    intro x hx
    exact mul_nonneg (sq_nonneg _) (hnonneg x Multiset.coe_mem)
  · exact Polynomial.splits_prod_one_add_C_mul_X _ _

/-- The coefficient of the reversed rescaled row is the corresponding
falling-factorial multiple of `dⱼ`. -/
theorem coeff_productPolynomial {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) (n j : ℕ) :
    (productPolynomial d n).coeff j =
      (((2 * (n + 1)).descFactorial (2 * j) : ℝ) /
        ((2 * (n + 1) : ℕ) : ℝ) ^ (2 * j)) * d j := by
  have heq : productPolynomial d n =
      ((((limitingAppellSquarePolynomial d (n + 1)).roots).map
        (fun x => (((2 * (n + 1) : ℕ) : ℝ)⁻¹ ^ 2) * x)).map
        (fun x => 1 + C x * X)).prod := by
    simp only [productPolynomial, Multiset.map_map, Function.comp_def]
  rw [heq, coeff_multiset_prod]
  have he := Multiset.pow_smul_esymm (((2 * (n + 1) : ℕ) : ℝ)⁻¹ ^ 2) j
    (limitingAppellSquarePolynomial d (n + 1)).roots
  simp only [smul_eq_mul] at he
  rw [← he]
  by_cases hj : j ≤ n + 1
  · rw [esymm_roots_limitingAppellSquarePolynomial hd hj (hs (2 * (n + 1)))]
    rw [← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  · have hcard : (limitingAppellSquarePolynomial d (n + 1)).roots.card = n + 1 := by
      rw [← (limitingAppellSquarePolynomial_splits_and_roots_nonneg
        (hs (2 * (n + 1)))).1.natDegree_eq_card_roots,
        limitingAppellSquarePolynomial_natDegree hd]
    rw [Multiset.esymm_of_card_lt (by lia), Nat.descFactorial_eq_zero_iff_lt.mpr (by lia)]
    simp

/-- Every coefficient of the finite products converges to the limiting datum. -/
theorem tendsto_coeff_productPolynomial {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) (j : ℕ) :
    Tendsto (fun n => (productPolynomial d n).coeff j) atTop (𝓝 (d j)) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    lia
  simpa only [coeff_productPolynomial hd hs, one_mul, Function.comp_apply] using
    ((Nat.tendsto_descFactorial_div_pow_atTop (2 * j)).comp ht).mul_const (d j)

/-- The sharp limiting bound also dominates every finite product coefficient. -/
theorem norm_coeff_productPolynomial_le {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) (n j : ℕ) :
    ‖(productPolynomial d n).coeff j‖ ≤ d 1 ^ j / (j.factorial : ℝ) := by
  rw [coeff_productPolynomial hd hs, Real.norm_of_nonneg (by
    exact mul_nonneg (by positivity) (limitingAppellCoefficient_nonneg hd hs j))]
  have hle : ((2 * (n + 1)).descFactorial (2 * j) : ℝ) /
      ((2 * (n + 1) : ℕ) : ℝ) ^ (2 * j) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.descFactorial_le_pow (2 * (n + 1)) (2 * j)
  exact (mul_le_of_le_one_left (limitingAppellCoefficient_nonneg hd hs j) hle).trans
    (limitingAppellCoefficient_le_pow_div_factorial hd hs j)

/-- The coefficient bound is summable on every complex disk. -/
theorem summable_generatingFunction_majorant {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun j => ‖d j‖ * R ^ j) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hR j))
    (fun j => ?_) (Real.summable_pow_div_factorial (d 1 * R))
  rw [mul_pow]
  calc
    ‖d j‖ * R ^ j ≤ (d 1 ^ j / (j.factorial : ℝ)) * R ^ j := by
      gcongr
      rw [Real.norm_of_nonneg (limitingAppellCoefficient_nonneg hd hs j)]
      exact limitingAppellCoefficient_le_pow_div_factorial hd hs j
    _ = _ := by ring

private theorem tsum_coeff_eval (p : ℝ[X]) (z : ℂ) :
    (∑' j, (p.coeff j : ℂ) * z ^ j) = (p.map Complex.ofRealHom).eval z := by
  rw [tsum_eq_sum (s := p.support) (fun j hj => by
    rw [Polynomial.notMem_support_iff.mp hj, Complex.ofReal_zero, zero_mul]),
    Polynomial.eval_map, Polynomial.eval₂_eq_sum]
  rfl

/-- The normalized finite products converge locally uniformly to the
ordinary generating function. -/
theorem tendstoLocallyUniformly_productPolynomial {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    TendstoLocallyUniformly
      (fun n (z : ℂ) => (productPolynomial d n).map Complex.ofRealHom |>.eval z)
      (generatingFunction d) atTop := by
  have hnonneg : 0 ≤ d 1 := limitingAppellCoefficient_nonneg hd hs 1
  have hsum (z : ℂ) : Summable (fun j => ‖(d j : ℂ) * z ^ j‖) := by
    simpa only [norm_mul, Complex.norm_real, norm_pow] using
      summable_generatingFunction_majorant hd hs ‖z‖ (norm_nonneg z)
  rw [tendstoLocallyUniformly_iff_filter]
  intro z
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  let R := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ ≤ R := by
    exact ((continuous_norm.tendsto z).eventually
      (gt_mem_nhds (lt_add_one ‖z‖))).mono (fun _ h => h.le)
  have hterm (n j : ℕ) {w : ℂ} (hw : ‖w‖ ≤ R) :
      ‖((productPolynomial d n).coeff j : ℂ) * w ^ j - (d j : ℂ) * w ^ j‖ ≤
        2 * ((d 1 * R) ^ j / (j.factorial : ℝ)) := by
    have hb₁ := norm_coeff_productPolynomial_le hd hs n j
    have hb₂ := limitingAppellCoefficient_le_pow_div_factorial hd hs j
    have hdj := limitingAppellCoefficient_nonneg hd hs j
    calc
      _ ≤ ‖((productPolynomial d n).coeff j : ℂ) * w ^ j‖ +
          ‖(d j : ℂ) * w ^ j‖ := norm_sub_le _ _
      _ = (‖(productPolynomial d n).coeff j‖ + ‖d j‖) * ‖w‖ ^ j := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow]
        ring
      _ ≤ ((d 1 ^ j / (j.factorial : ℝ)) + (d 1 ^ j / (j.factorial : ℝ))) *
          R ^ j := by
        gcongr
        rwa [Real.norm_of_nonneg hdj]
      _ = _ := by rw [mul_pow]; ring
  have ht : Tendsto (fun q : ℕ × ℂ => ∑' j,
      (((productPolynomial d q.1).coeff j : ℂ) * q.2 ^ j - (d j : ℂ) * q.2 ^ j))
      (atTop ×ˢ 𝓝 z) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop ×ˢ 𝓝 z)
      (f := fun (q : ℕ × ℂ) j =>
        ((productPolynomial d q.1).coeff j : ℂ) * q.2 ^ j - (d j : ℂ) * q.2 ^ j)
      (g := fun _ => (0 : ℂ))
      (bound := fun j => 2 * ((d 1 * R) ^ j / (j.factorial : ℝ)))
      ((Real.summable_pow_div_factorial (d 1 * R)).mul_left 2) ?_ ?_
    · simpa only [tsum_zero] using h
    · intro j
      have hc := (Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_coeff_productPolynomial hd hs j).sub_const (d j))
      have hc' : Tendsto (fun q : ℕ × ℂ =>
          ((productPolynomial d q.1).coeff j : ℂ) - (d j : ℂ))
          (atTop ×ˢ 𝓝 z) (𝓝 0) := by
        simpa only [sub_self, Complex.ofReal_zero, Complex.ofReal_sub,
          Function.comp_def] using hc.comp tendsto_fst
      have hp : Tendsto (fun q : ℕ × ℂ => q.2 ^ j)
          (atTop ×ˢ 𝓝 z) (𝓝 (z ^ j)) := tendsto_snd.pow j
      simpa only [sub_mul, zero_mul] using hc'.mul hp
    · filter_upwards [tendsto_snd.eventually hnear] with q hq j
      exact hterm q.1 j hq
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  have hn := ht.norm
  rw [norm_zero] at hn
  refine hn.congr (fun q => ?_)
  have hp : Summable (fun j => ((productPolynomial d q.1).coeff j : ℂ) * q.2 ^ j) := by
    apply summable_of_ne_finset_zero (s := (productPolynomial d q.1).support)
    intro j hj
    rw [Polynomial.notMem_support_iff.mp hj, Complex.ofReal_zero, zero_mul]
  rw [hp.tsum_sub (hsum q.2).of_norm, tsum_coeff_eval, generatingFunction,
    dist_comm, dist_eq_norm]

/-- The ordinary generating function belongs to the Type-I Laguerre–Pólya class. -/
theorem isLaguerrePolyaTypeI_generatingFunction {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    IsLaguerrePolyaTypeI (generatingFunction d) := by
  exact ⟨productPolynomial d, isPFPolynomial_productPolynomial hs,
    tendstoLocallyUniformly_productPolynomial hd hs⟩

/-- The ordinary generating function of the limiting coefficients is entire. -/
theorem analyticOnNhd_generatingFunction {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    AnalyticOnNhd ℂ (generatingFunction d) Set.univ :=
  (isLaguerrePolyaTypeI_generatingFunction hd hs).toLaguerrePolya.analyticOnNhd

end RealRooted.LimitingAppell
