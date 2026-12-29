module

public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.Transforms.BrandenE.OrderedBell
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.ProductPower
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Cauchy
import RealRooted.DerivativeProduct.OrderedBellWasserstein
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.DerivativeProduct.OrderedBellComparison
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.DerivativeProduct.BetaVaryingMean
import RealRooted.DerivativeProduct.Diamond
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Weak limits of diamond-product root laws and the ordered Bell limit

This file continues the empirical root-measure estimates of RealRooted issue #2367.
For an `L`-Lipschitz test function, the ordered root matching bounds the difference
of its averages over two equal-degree root lists by `L * d₁ / degree`, which is `L`
times the first Wasserstein distance of the empirical root measures. Since bounded
Lipschitz functions determine weak convergence, normalized root distance tending to
zero does not change weak limits of empirical root laws. Combined with the finite
comparison with the ordered Bell polynomials `B_N`, every triangular array of
diamond products of `[-1, 0]`-rooted factors whose largest factor degree is `o(N)`
has exactly the same weak limits of empirical root laws as `B_N`. In particular a
weak limit of the ordered Bell root laws is inherited by all such arrays, and by all
diamond powers of a fixed positive-degree interval kernel.

We define the limit law of the issue, the image of the Cauchy law of scale `π` under
`u ↦ -1 / (1 + exp (-u))`, show that it is carried by the open interval `(-1, 0)`,
and check that the means of the ordered Bell root laws converge to its mean `-1/2`.
The analytic identification of the limit of the ordered Bell root laws (Melotti,
*Distribution of the roots of Eulerian polynomials*, arXiv:2507.15908, Theorem 1,
pushed forward by `t ↦ -t / (1 + t)`) is recorded here as the proposition
`OrderedBellRootLimit`, from which the universality statement of the issue follows.
It is proved in `OrderedBellMelotti` (`orderedBellRootLimit`).
-/

@[expose] public section

noncomputable section

open Polynomial Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RealRooted

open Classical in
/-- The empirical root law of a real polynomial as a probability measure: the uniform
law on its roots counted with multiplicity whenever this is a probability measure, for
example for split polynomials of positive degree (`coe_empiricalRootLaw`). Otherwise it
takes the junk value `δ₀`. -/
def empiricalRootLaw (p : ℝ[X]) : ProbabilityMeasure ℝ :=
  if h : IsProbabilityMeasure (empiricalRootMeasure p) then
    (⟨empiricalRootMeasure p, h⟩ : ProbabilityMeasure ℝ)
  else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ)

/-- For a split polynomial of positive degree the empirical root law is the empirical
root measure. -/
theorem coe_empiricalRootLaw {p : ℝ[X]} (hp : p.Splits) (hd : p.natDegree ≠ 0) :
    (empiricalRootLaw p : Measure ℝ) = empiricalRootMeasure p := by
  have h := isProbabilityMeasure_empiricalRootMeasure hp hd
  simp [empiricalRootLaw, h]

private theorem integrable_sum_dirac (f : ℝ → ℝ) (s : Multiset ℝ) :
    Integrable f (s.map Measure.dirac).sum ∧
      ∫ x, f x ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Integrable f (Measure.dirac a) := integrable_dirac eNorm_lt_top
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨ha.add_measure ih.1, by rw [integral_add_measure ha ih.1, integral_dirac, ih.2]⟩

/-- Integrals against the empirical root measure are averages over the roots, counted
with multiplicity. Constants give the value zero on both sides. -/
theorem integral_empiricalRootMeasure (p : ℝ[X]) (f : ℝ → ℝ) :
    ∫ x, f x ∂empiricalRootMeasure p = (p.roots.map f).sum / p.natDegree := by
  rw [empiricalRootMeasure, integral_smul_measure, rootCountingMeasure,
    (integrable_sum_dirac f _).2, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    inv_mul_eq_div]

private theorem abs_sum_map_sub_le {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (xs ys : List ℝ) (hlen : xs.length = ys.length) :
    |(xs.map f).sum - (ys.map f).sum| ≤ L * (xs.zipWith (fun x y => |x - y|) ys).sum := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hlen.symm
    simp
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · simp at hlen
    · have hxy := hf.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at hxy
      have ht := ih ys (by simpa using hlen)
      simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
      calc |f x + (xs.map f).sum - (f y + (ys.map f).sum)|
          ≤ |f x - f y| + |(xs.map f).sum - (ys.map f).sum| := by
            rw [show f x + (xs.map f).sum - (f y + (ys.map f).sum) =
              (f x - f y) + ((xs.map f).sum - (ys.map f).sum) by ring]
            exact abs_add_le _ _
        _ ≤ L * |x - y| + L * (xs.zipWith (fun x y => |x - y|) ys).sum := add_le_add hxy ht
        _ = L * (|x - y| + (xs.zipWith (fun x y => |x - y|) ys).sum) := by ring

/-- Ordered root matching bounds the difference of integrals of an `L`-Lipschitz function
against two equal-degree empirical root measures by `L * d₁ / degree`. -/
theorem abs_integral_empiricalRootMeasure_sub_le {p q : ℝ[X]} (hp : p.Splits)
    (hq : q.Splits) (hd : p.natDegree = q.natDegree) {f : ℝ → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) :
    |∫ x, f x ∂empiricalRootMeasure p - ∫ x, f x ∂empiricalRootMeasure q| ≤
      L * (rootDistance p q / p.natDegree) := by
  have hlen : (p.roots.sort (· ≤ ·)).length = (q.roots.sort (· ≤ ·)).length := by
    simp only [Multiset.length_sort, ← hp.natDegree_eq_card_roots,
      ← hq.natDegree_eq_card_roots, hd]
  have h := abs_sum_map_sub_le hf _ _ hlen
  simp only [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq] at h
  rw [integral_empiricalRootMeasure, integral_empiricalRootMeasure, ← hd, ← sub_div,
    abs_div, Nat.abs_cast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

private theorem tendsto_integral_sub_empiricalRootLaw {ι : Type*} {l : Filter ι}
    {P Q : ι → ℝ[X]} (hP : ∀ i, (P i).Splits) (hQ : ∀ i, (Q i).Splits)
    (hd : ∀ i, (P i).natDegree = (Q i).natDegree) (hpos : ∀ᶠ i in l, (P i).natDegree ≠ 0)
    (hdist : Tendsto (fun i => rootDistance (P i) (Q i) / (P i).natDegree) l (𝓝 0))
    {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) :
    Tendsto (fun i => ∫ x, f x ∂(empiricalRootLaw (P i) : Measure ℝ) -
      ∫ x, f x ∂(empiricalRootLaw (Q i) : Measure ℝ)) l (𝓝 0) := by
  have h := hdist.const_mul (L : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hpos] with i hi
  rw [coe_empiricalRootLaw (hP i) hi, coe_empiricalRootLaw (hQ i) ((hd i) ▸ hi),
    Real.norm_eq_abs]
  exact abs_integral_empiricalRootMeasure_sub_le (hP i) (hQ i) (hd i) hf

/-- Two families of split polynomials of equal, eventually positive degrees whose
normalized root distance tends to zero have the same weak limits of empirical root laws. -/
theorem tendsto_empiricalRootLaw_iff_of_rootDistance {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {P Q : ι → ℝ[X]} (hP : ∀ i, (P i).Splits) (hQ : ∀ i, (Q i).Splits)
    (hd : ∀ i, (P i).natDegree = (Q i).natDegree) (hpos : ∀ᶠ i in l, (P i).natDegree ≠ 0)
    (hdist : Tendsto (fun i => rootDistance (P i) (Q i) / (P i).natDegree) l (𝓝 0))
    {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun i => empiricalRootLaw (P i)) l (𝓝 μ) ↔
      Tendsto (fun i => empiricalRootLaw (Q i)) l (𝓝 μ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto,
    tendsto_iff_forall_lipschitz_integral_tendsto]
  refine ⟨fun h f hb hL => ?_, fun h f hb hL => ?_⟩
  · obtain ⟨L, hL'⟩ := hL
    have ht := (h f hb ⟨L, hL'⟩).sub
      (tendsto_integral_sub_empiricalRootLaw hP hQ hd hpos hdist hL')
    rw [sub_zero] at ht
    exact ht.congr fun i => by ring
  · obtain ⟨L, hL'⟩ := hL
    have ht := (h f hb ⟨L, hL'⟩).add
      (tendsto_integral_sub_empiricalRootLaw hP hQ hd hpos hdist hL')
    rw [add_zero] at ht
    exact ht.congr fun i => by ring

/-- **Ordered Bell universality, equivalence form.** For a triangular array of diamond
products of `[-1, 0]`-rooted factors whose largest factor degree is `o(N)`, the empirical
root laws converge weakly to `μ` if and only if those of `B_N` do, at the same total
degrees `N`. Constant factors are allowed. -/
theorem tendsto_empiricalRootLaw_diamondProductList_iff {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {fs : ι → List ℝ[X]} {D : ι → ℕ}
    (hf : ∀ n f, f ∈ fs n → IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Tendsto (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) l (𝓝 0))
    {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun n => empiricalRootLaw (diamondProductList (fs n))) l (𝓝 μ) ↔
      Tendsto (fun n => empiricalRootLaw (orderedBellPolynomial ((fs n).map natDegree).sum))
        l (𝓝 μ) := by
  have hdeg n : (diamondProductList (fs n)).natDegree = ((fs n).map natDegree).sum :=
    natDegree_diamondProductList fun f hm => (hf n f hm).ne_zero
  refine tendsto_empiricalRootLaw_iff_of_rootDistance
    (fun n => (isRealRootedIn_diamondProductList (hf n)).splits)
    (fun n => (isRealRootedIn_orderedBellPolynomial _).splits)
    (fun n => (hdeg n).trans (orderedBellPolynomial_natDegree _).symm)
    (Eventually.of_forall fun n => (hdeg n).trans_ne (hN n)) ?_
  refine squeeze_zero (fun n => div_nonneg (rootDistance_nonneg _ _) (Nat.cast_nonneg _))
    (fun n => ?_) hsmall
  rw [hdeg n]
  exact (rootDistance_diamondProductList_orderedBell_div_le (hf n) (hN n)).trans
    (sum_degree_sq_div_le (hD n) (hN n))

private theorem one_le_of_degree_le {fs : List ℝ[X]} {D : ℕ}
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (hN : (fs.map natDegree).sum ≠ 0) : 1 ≤ D := by
  by_contra h
  refine hN (List.sum_eq_zero fun d hd => ?_)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
  have := hD f hf
  lia

/-- Under the hypotheses of the universality theorem the total degree tends to infinity. -/
theorem tendsto_sum_natDegree_atTop {ι : Type*} {l : Filter ι}
    {fs : ι → List ℝ[X]} {D : ι → ℕ}
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Tendsto (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) l (𝓝 0)) :
    Tendsto (fun n => ((fs n).map natDegree).sum) l atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hM : (0 : ℝ) < 1 / (M + 1) := by positivity
  filter_upwards [hsmall.eventually (gt_mem_nhds hM)] with n hn
  have hpos : (0 : ℝ) < ((fs n).map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero (hN n)
  have hD1 : (1 : ℝ) ≤ D n := by exact_mod_cast one_le_of_degree_le (hD n) (hN n)
  rw [div_lt_div_iff₀ hpos (by positivity)] at hn
  have : (M : ℝ) ≤ ((fs n).map natDegree).sum := by nlinarith
  exact_mod_cast this

/-- **Ordered Bell universality.** If the empirical root laws of the ordered Bell
polynomials converge weakly to `μ`, then so do those of every triangular array of diamond
products of `[-1, 0]`-rooted factors whose largest factor degree is `o(N)`. -/
theorem tendsto_empiricalRootLaw_diamondProductList {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {fs : ι → List ℝ[X]} {D : ι → ℕ} {μ : ProbabilityMeasure ℝ}
    (hB : Tendsto (fun N => empiricalRootLaw (orderedBellPolynomial N)) atTop (𝓝 μ))
    (hf : ∀ n f, f ∈ fs n → IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Tendsto (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) l (𝓝 0)) :
    Tendsto (fun n => empiricalRootLaw (diamondProductList (fs n))) l (𝓝 μ) :=
  (tendsto_empiricalRootLaw_diamondProductList_iff hf hD hN hsmall).2
    (hB.comp (tendsto_sum_natDegree_atTop hD hN hsmall))

/-- Diamond powers of a fixed positive-degree interval kernel have the same weak limits
of empirical root laws as the ordered Bell polynomials of degrees `n * deg f`. -/
theorem tendsto_empiricalRootLaw_derivProductPow_iff {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hpos : f.natDegree ≠ 0)
    {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun n => empiricalRootLaw (derivProductPow (X * (X + 1)) (betaCoeff 1) f n))
        atTop (𝓝 μ) ↔
      Tendsto (fun n => empiricalRootLaw (orderedBellPolynomial (n * f.natDegree)))
        atTop (𝓝 μ) := by
  have hdeg n := natDegree_derivProductPow_betaCoeff_one hf.ne_zero n
  refine tendsto_empiricalRootLaw_iff_of_rootDistance
    (fun n => (isRealRootedIn_derivProductPow_betaCoeff_one hf n).splits)
    (fun n => (isRealRootedIn_orderedBellPolynomial _).splits)
    (fun n => (hdeg n).trans (orderedBellPolynomial_natDegree _).symm)
    ((eventually_ne_atTop 0).mono fun n hn => (hdeg n).trans_ne (Nat.mul_ne_zero hn hpos)) ?_
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (rootDistance_nonneg _ _) (Nat.cast_nonneg _)) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h := wasserstein_derivProductPow_orderedBell_le hf hpos hn
  rwa [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_derivProductPow_betaCoeff_one hf n).splits
    (isRealRootedIn_orderedBellPolynomial _).splits
    ((hdeg n).trans (orderedBellPolynomial_natDegree _).symm)
    ((hdeg n).trans_ne (Nat.mul_ne_zero hn hpos))] at h

/-- A weak limit of the ordered Bell root laws is inherited by the diamond powers of every
fixed positive-degree interval kernel. -/
theorem tendsto_empiricalRootLaw_derivProductPow {f : ℝ[X]} {μ : ProbabilityMeasure ℝ}
    (hB : Tendsto (fun N => empiricalRootLaw (orderedBellPolynomial N)) atTop (𝓝 μ))
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hpos : f.natDegree ≠ 0) :
    Tendsto (fun n => empiricalRootLaw (derivProductPow (X * (X + 1)) (betaCoeff 1) f n))
      atTop (𝓝 μ) :=
  (tendsto_empiricalRootLaw_derivProductPow_iff hf hpos).2 (hB.comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hpos))
      tendsto_id))

/-! ### The limit law -/

/-- The map `u ↦ -1 / (1 + exp (-u))`, inverse to `x ↦ log (-x / (1 + x))` on `(-1, 0)`. -/
def orderedBellLimitMap (u : ℝ) : ℝ :=
  -(1 + Real.exp (-u))⁻¹

/-- The limit law of issue #2367: the image of the Cauchy law with center `0` and scale `π`
under `orderedBellLimitMap`. By the change of variables `u = log (-x / (1 + x))` it has
density `1 / ((-x) (1 + x) (π ^ 2 + log (-x / (1 + x)) ^ 2))` on `(-1, 0)`; see
`orderedBellLimitLaw_eq_withDensity` in `OrderedBellLimitDensity`. -/
def orderedBellLimitLaw : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map ⟨cauchyMeasure 0 NNReal.pi, inferInstance⟩ orderedBellLimitMap

/-- The limit map takes values in the open interval `(-1, 0)`. -/
theorem orderedBellLimitMap_mem_Ioo (u : ℝ) : orderedBellLimitMap u ∈ Ioo (-1 : ℝ) 0 := by
  have h1 : 1 < 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  have h2 : (1 + Real.exp (-u))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have h3 : 0 < (1 + Real.exp (-u))⁻¹ := by positivity
  simp only [orderedBellLimitMap, mem_Ioo]
  constructor <;> linarith

/-- The limit map is continuous. -/
theorem continuous_orderedBellLimitMap : Continuous orderedBellLimitMap := by
  unfold orderedBellLimitMap
  exact ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
    fun u => (show (0 : ℝ) < 1 + Real.exp (-u) by positivity).ne').neg

/-- The limit law is carried by the open interval `(-1, 0)`; it has no endpoint atoms. -/
theorem orderedBellLimitLaw_Ioo :
    (orderedBellLimitLaw : Measure ℝ) (Ioo (-1) 0) = 1 := by
  change (cauchyMeasure 0 NNReal.pi).map orderedBellLimitMap (Ioo (-1) 0) = 1
  rw [Measure.map_apply continuous_orderedBellLimitMap.measurable measurableSet_Ioo,
    Set.preimage_eq_univ_iff.mpr (by
      rintro _ ⟨u, rfl⟩
      exact orderedBellLimitMap_mem_Ioo u)]
  exact measure_univ

private theorem orderedBellLimitMap_neg (u : ℝ) :
    orderedBellLimitMap (-u) = -1 - orderedBellLimitMap u := by
  unfold orderedBellLimitMap
  rw [neg_neg, Real.exp_neg]
  have := Real.exp_pos u
  field_simp
  ring

private theorem integral_comp_neg_cauchyMeasure_pi (f : ℝ → ℝ) :
    ∫ u, f (-u) ∂cauchyMeasure 0 NNReal.pi = ∫ u, f u ∂cauchyMeasure 0 NNReal.pi := by
  have key (h : ℝ → ℝ) : ∫ u, h u ∂cauchyMeasure 0 NNReal.pi =
      ∫ u, cauchyPDFReal 0 NNReal.pi u • h u := by
    rw [cauchyMeasure_of_scale_ne_zero _ NNReal.pi_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 NNReal.pi_ne_zero u).le]
  rw [key, key, ← integral_neg_eq_self (fun u => cauchyPDFReal 0 NNReal.pi u • f u)]
  simp only [cauchyPDFReal_def, sub_zero, even_two.neg_pow]

/-- The limit law has mean `-1/2`: it is invariant under the reflection `x ↦ -1 - x`. -/
theorem integral_id_orderedBellLimitLaw :
    ∫ x, x ∂(orderedBellLimitLaw : Measure ℝ) = -1 / 2 := by
  change ∫ x, x ∂(cauchyMeasure 0 NNReal.pi).map orderedBellLimitMap = _
  rw [integral_map (f := fun x : ℝ => x) continuous_orderedBellLimitMap.aemeasurable
    continuous_id.aestronglyMeasurable]
  have hint : Integrable orderedBellLimitMap (cauchyMeasure 0 NNReal.pi) :=
    Integrable.of_bound continuous_orderedBellLimitMap.aestronglyMeasurable 1
      (ae_of_all _ fun u => by
        have hu := orderedBellLimitMap_mem_Ioo u
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hu.1, hu.2])
  have h := integral_comp_neg_cauchyMeasure_pi orderedBellLimitMap
  simp only [orderedBellLimitMap_neg] at h
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul] at h
  linarith

/-- The exact mean of the empirical roots of `B_N` is `-(N - 1) / (2N)`. -/
theorem integral_id_empiricalRootLaw_orderedBell {N : ℕ} (hN : N ≠ 0) :
    ∫ x, x ∂(empiricalRootLaw (orderedBellPolynomial N) : Measure ℝ) =
      -((N : ℝ) - 1) / (2 * N) := by
  rw [coe_empiricalRootLaw (isRealRootedIn_orderedBellPolynomial N).splits
      ((orderedBellPolynomial_natDegree N).trans_ne hN), integral_empiricalRootMeasure,
    Multiset.map_id', orderedBellPolynomial_natDegree, ← generalizedGeometricPolynomial_one,
    roots_sum_generalizedGeometricPolynomial_div one_pos hN, add_sub_cancel_left]

/-- The first moments of the ordered Bell root laws converge to the mean `-1/2` of the
limit law. -/
theorem tendsto_integral_id_empiricalRootLaw_orderedBell :
    Tendsto (fun N => ∫ x, x ∂(empiricalRootLaw (orderedBellPolynomial N) : Measure ℝ))
      atTop (𝓝 (∫ x, x ∂(orderedBellLimitLaw : Measure ℝ))) := by
  rw [integral_id_orderedBellLimitLaw]
  have h := (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).const_add (-1 / 2 : ℝ)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [integral_id_empiricalRootLaw_orderedBell hN]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp
  ring

/-- The ordered Bell root-limit statement of issue #2367: the empirical root laws of the
ordered Bell polynomials converge weakly to `orderedBellLimitLaw`. This is Melotti's
Theorem 1 on Eulerian roots transported by `t ↦ -t / (1 + t)`; it is proved in
`OrderedBellMelotti` as `orderedBellRootLimit`. -/
def OrderedBellRootLimit : Prop :=
  Tendsto (fun N => empiricalRootLaw (orderedBellPolynomial N)) atTop (𝓝 orderedBellLimitLaw)

/-- The limiting statement of issue #2367, conditional on the ordered Bell root limit:
every triangular array of diamond products of `[-1, 0]`-rooted factors whose largest factor
degree is `o(N)` has empirical root laws converging weakly to `orderedBellLimitLaw`. -/
theorem OrderedBellRootLimit.tendsto_diamondProductList (hB : OrderedBellRootLimit)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {fs : ι → List ℝ[X]} {D : ι → ℕ}
    (hf : ∀ n f, f ∈ fs n → IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Tendsto (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) l (𝓝 0)) :
    Tendsto (fun n => empiricalRootLaw (diamondProductList (fs n))) l
      (𝓝 orderedBellLimitLaw) :=
  tendsto_empiricalRootLaw_diamondProductList hB hf hD hN hsmall

/-- Conditional on the ordered Bell root limit, the diamond powers of every fixed
positive-degree interval kernel have empirical root laws converging to the limit law. -/
theorem OrderedBellRootLimit.tendsto_derivProductPow (hB : OrderedBellRootLimit) {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hpos : f.natDegree ≠ 0) :
    Tendsto (fun n => empiricalRootLaw (derivProductPow (X * (X + 1)) (betaCoeff 1) f n))
      atTop (𝓝 orderedBellLimitLaw) :=
  tendsto_empiricalRootLaw_derivProductPow hB hf hpos

end RealRooted
