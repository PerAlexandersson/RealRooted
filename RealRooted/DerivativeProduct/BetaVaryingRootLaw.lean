module

public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.BetaVaryingDiameter
public import RealRooted.DerivativeProduct.DiamondFinite
public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.DerivativeProduct.OrderedBellLimit
public import RealRooted.FiniteFreeRootCount
public import RealRooted.RootDistance
public import RealRooted.RootLocation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Defs.Filter
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaDiameter
import RealRooted.DerivativeProduct.BetaVaryingMean
import RealRooted.DerivativeProduct.BetaVaryingLimits
import RealRooted.DerivativeProduct.BetaVaryingReferenceLimits
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.Diamond
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.MaWang.DerivativeStep
import RealRooted.WagnerX.AffineFactors
import RealRooted.Wagner.LeftSum
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Varying-parameter root laws of generalized diamond products

The roots of the generalized geometric polynomials `G_{β,n}` increase coordinatewise with
the parameter `β`. Since these root lists are then comparable, their ordered root distance is
the difference of the root sums, and the Wasserstein distance between the empirical root
measures of `G_{β,n}` and `G_{γ,n}` is exactly `(n - 1) |β - γ| / (2 (β + n - 1) (γ + n - 1))`.
This gives a finite proof of Theorem 2 of the unpublished root-distribution note in
RealRooted #2370 (Wasserstein convergence to the ordered Bell references if and only if
`β_n / n → 0`), without the logarithmic-potential comparison lemma of the note.

We also restate the sharp finite diameter (Theorem 3, equation (9)) for the Wasserstein
distance of empirical root measures, prove the uniform comparison of all admissible products
with the ordered Bell references, and derive the varying-parameter limit laws: equation (8)
and the universal product-limit equivalence of Theorem 4, preserving the quantifier over every
choice of factors. The weak convergence of the ordered Bell root laws to the explicit law
(Melotti, arXiv:2507.15908, Theorem 1) enters the sufficiency directions as the
hypothesis `OrderedBellRootLimit`, proved in `OrderedBellMelotti`. The necessity directions
are unconditional, and so is the statement that a common limit for all factor choices forces
`β = o(N)` and `D = o(N)`.

The large-parameter comparison with ordinary multiplication (Theorem 5) is in
`BetaLargeParameter`, and the logarithmic-potential comparison (Lemma 1) is in
`LogPotentialComparison`.
-/

public section

open Polynomial Set Filter Topology MeasureTheory

namespace RealRooted

private theorem rootwiseLE_of_roots_eq {f f' g g' : ℝ[X]} (hf : f.roots = f'.roots)
    (hg : g.roots = g'.roots) (h : RootwiseLE f g) : RootwiseLE f' g' := by
  unfold RootwiseLE at h ⊢
  rwa [← hf, ← hg]

private theorem geometric_step_eq {β : ℝ} (hβ : β ≠ 0) (p : ℝ[X]) :
    C β * X * p + X * (1 + X) * derivative p = C β * betaProduct β X p := by
  rw [betaProduct_X_left]
  have h : C β * C β⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hβ, C_1]
  linear_combination (-(X * (X + 1) * derivative p)) * h

/-- For a fixed interval-rooted input, the roots of `X *_β p` move to the right as the
parameter `β` increases. -/
theorem rootwiseLE_betaProduct_X_of_le {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) {p : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hpos : HasPosLeadingCoeff p) :
    RootwiseLE (betaProduct β X p) (betaProduct γ X p) := by
  have hγ : 0 < γ := hβ.trans_le hβγ
  have hX : IsRealRootedIn (Icc (-1 : ℝ) 0) (X : ℝ[X]) := IsRealRootedIn.X (by norm_num)
  have hXpos : HasPosLeadingCoeff (X : ℝ[X]) := by simp [HasPosLeadingCoeff]
  have hroots (δ : ℝ) (hδ : 0 < δ) :
      (C δ * X * p + X * (1 + X) * derivative p).roots = (betaProduct δ X p).roots := by
    rw [geometric_step_eq hδ.ne', roots_C_mul _ hδ.ne']
  have hdeg (δ : ℝ) (hδ : 0 < δ) :
      (C δ * X * p + X * (1 + X) * derivative p).natDegree = p.natDegree + 1 := by
    rw [geometric_step_eq hδ.ne', natDegree_C_mul hδ.ne',
      natDegree_betaProduct hδ X_ne_zero hp.ne_zero, natDegree_X, add_comm]
  have hlc (δ : ℝ) (hδ : 0 < δ) :
      HasPosLeadingCoeff (C δ * X * p + X * (1 + X) * derivative p) := by
    rw [geometric_step_eq hδ.ne', HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_C]
    exact mul_pos hδ (hXpos.betaProduct hδ hpos)
  have hrooted (δ : ℝ) (hδ : 0 < δ) :
      IsRealRootedIn (Icc (-1 : ℝ) 0) (C δ * X * p + X * (1 + X) * derivative p) := by
    rw [geometric_step_eq hδ.ne']
    exact (betaProduct_isRealRootedIn_Icc hδ hX hp).C_mul hδ.ne'
  set F := C β * X * p + X * (1 + X) * derivative p with hF
  have h1 : StrictInterl p F :=
    MaWang.strictInterl_derivative_X_mul_one_add_X_of_roots_in_Icc_of_splits hp.splits
      (by rw [hdeg β hβ]; lia) (by rw [hdeg β hβ]) (hlc β hβ) hpos
      (fun r hr => (hp.mem_of_isRoot hr).1) (fun r hr => (hp.mem_of_isRoot hr).2)
  have h2 : StrictInterl F (X * p) := by
    simpa using (strictInterl_iff_strictInterl_mul_X_sub_C_of_roots_le 0 hp.splits
      (hrooted β hβ).splits hpos (hlc β hβ) (fun s hs => (hp.mem_of_mem_roots hs).2)
      (fun s hs => ((hrooted β hβ).mem_of_mem_roots hs).2) (hdeg β hβ).symm).1 h1
  have h3 : C γ * X * p + X * (1 + X) * derivative p = F + C (γ - β) * (X * p) := by
    rw [hF, C_sub]
    ring
  have h4 : StrictInterl F (C γ * X * p + X * (1 + X) * derivative p) := by
    rcases hβγ.eq_or_lt with rfl | hlt
    · exact StrictInterl.refl (hrooted β hβ).ne_zero (hrooted β hβ).splits
    · rw [h3]
      refine StrictInterl.add_of_left (StrictInterl.refl (hrooted β hβ).ne_zero
        (hrooted β hβ).splits) (h2.C_mul_right (sub_pos.mpr hlt).ne') (hlc β hβ) ?_
      rw [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
        leadingCoeff_X, one_mul]
      exact mul_pos (sub_pos.mpr hlt) hpos
  exact rootwiseLE_of_roots_eq (hroots β hβ) (hroots γ hγ)
    (RootwiseLE.of_strictInterl_sameDegree h4 ((hdeg β hβ).trans (hdeg γ hγ).symm))

private theorem hasPosLeadingCoeff_geometric {β : ℝ} (hβ : 0 < β)
    (n : ℕ) : HasPosLeadingCoeff (generalizedGeometricPolynomial β n) := by
  rw [HasPosLeadingCoeff, ← betaTransform_X_pow,
    leadingCoeff_betaTransform hβ (pow_ne_zero _ X_ne_zero), leadingCoeff_X_pow, one_mul,
    natDegree_X_pow]
  exact ascPochhammer_pos n β hβ

private theorem geometric_succ_roots {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (betaProduct β X (generalizedGeometricPolynomial β n)).roots =
      (generalizedGeometricPolynomial β (n + 1)).roots := by
  have he := betaTransform_X_mul_eq hβ.ne' (X ^ n)
  rw [← pow_succ', betaTransform_X_pow, betaTransform_X_pow] at he
  rw [he, roots_C_mul _ hβ.ne']

/-- The roots of the generalized geometric polynomials increase coordinatewise with the
parameter: `G_{β,n}` lies below `G_{γ,n}` in root order whenever `0 < β ≤ γ`. -/
theorem rootwiseLE_generalizedGeometricPolynomial {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ)
    (n : ℕ) :
    RootwiseLE (generalizedGeometricPolynomial β n) (generalizedGeometricPolynomial γ n) := by
  have hγ : 0 < γ := hβ.trans_le hβγ
  induction n with
  | zero => exact RootwiseLE.refl _
  | succ n ih =>
    have hb := isRealRootedIn_generalizedGeometricPolynomial hβ n
    have hg := isRealRootedIn_generalizedGeometricPolynomial hγ n
    refine rootwiseLE_of_roots_eq (geometric_succ_roots hβ n) (geometric_succ_roots hγ n)
      ((rootwiseLE_betaProduct_X_of_le hβ hβγ hb (hasPosLeadingCoeff_geometric hβ n)).trans ?_)
    exact ih.betaProduct hγ (IsRealRootedIn.X (by norm_num)) hb.ne_zero hg.ne_zero hb.splits
      hg.splits

/-- The exact ordered root distance between two generalized geometric polynomials of the
same degree: `n (n - 1) |β - γ| / (2 (β + n - 1) (γ + n - 1))`. -/
theorem rootDistance_generalizedGeometricPolynomial {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {n : ℕ} (hn : n ≠ 0) :
    rootDistance (generalizedGeometricPolynomial β n) (generalizedGeometricPolynomial γ n) =
      n * (n - 1) * |β - γ| / (2 * (β + n - 1) * (γ + n - 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : 0 < β + n - 1 := by linarith
  have hc : 0 < γ + n - 1 := by linarith
  have sb := roots_sum_generalizedGeometricPolynomial hβ n
  have sc := roots_sum_generalizedGeometricPolynomial hγ n
  have hnn : 0 ≤ (n : ℝ) * (n - 1) := mul_nonneg (by positivity) (by linarith)
  rw [eq_div_iff (by positivity)]
  rcases le_total β γ with hle | hle
  · rw [(rootwiseLE_generalizedGeometricPolynomial hβ hle n).rootDistance_eq,
      abs_of_nonpos (sub_nonpos.mpr hle)]
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hle)]
  · rw [rootDistance_comm, (rootwiseLE_generalizedGeometricPolynomial hγ hle n).rootDistance_eq,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hle)]

/-- The exact Wasserstein distance between the empirical root measures of two generalized
geometric polynomials of the same positive degree. -/
theorem wasserstein_generalizedGeometricPolynomial {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (generalizedGeometricPolynomial β n))
      (empiricalRootMeasure (generalizedGeometricPolynomial γ n))).toReal =
      (n - 1) * |β - γ| / (2 * (β + n - 1) * (γ + n - 1)) := by
  have hd := natDegree_generalizedGeometricPolynomial hβ n
  rw [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_generalizedGeometricPolynomial hβ n).splits
    (isRealRootedIn_generalizedGeometricPolynomial hγ n).splits
    (hd.trans (natDegree_generalizedGeometricPolynomial hγ n).symm) (hd.trans_ne hn), hd,
    rootDistance_generalizedGeometricPolynomial hβ hγ hn]
  have hr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

private theorem geometric_one_distance_div_le {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n ≠ 0) :
    rootDistance (generalizedGeometricPolynomial β n) (generalizedGeometricPolynomial 1 n) / n ≤
      (β / n + 1 / n) / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : 0 < β + n - 1 := by linarith
  rw [rootDistance_generalizedGeometricPolynomial hβ one_pos hn, add_sub_cancel_left, div_div,
    div_le_iff₀ (by positivity)]
  have key : (β / n + 1 / n) / 2 * (2 * (β + n - 1) * n * n) = (β + 1) * (β + n - 1) * n := by
    field_simp
  have habs : |β - 1| ≤ β + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (n - 1) * |β - 1| ≤ (β + n - 1) * (β + 1) :=
    mul_le_mul (by linarith) habs (abs_nonneg _) hb.le
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ n)]

private theorem tendsto_geometric_one_distance {β : ℕ → ℝ} {N : ℕ → ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop)
    (hb : Tendsto (fun n => β n / N n) atTop (𝓝 0)) :
    Tendsto (fun n => rootDistance (generalizedGeometricPolynomial (β n) (N n))
      (generalizedGeometricPolynomial 1 (N n)) / N n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (rootDistance_nonneg _ _) (Nat.cast_nonneg _)) ?_
    (by simpa using (hb.add hi).div_const 2)
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  simpa using geometric_one_distance_div_le (hβ n) (show N n ≠ 0 by lia)

/-- **Theorem 2 of issue #2370.** The empirical root measures of `G_{β_n,N_n}` approach
those of the ordered Bell polynomials `G_{1,N_n}` in Wasserstein distance if and only if
`β_n / N_n → 0`. Parameters may tend to zero arbitrarily fast. -/
theorem tendsto_wasserstein_geometric_one_iff {β : ℕ → ℝ} {N : ℕ → ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (generalizedGeometricPolynomial (β n) (N n)))
      (empiricalRootMeasure (generalizedGeometricPolynomial 1 (N n)))).toReal)
      atTop (𝓝 0) ↔ Tendsto (fun n => β n / N n) atTop (𝓝 0) := by
  refine ⟨tendsto_parameter_div_of_geometric_reference hβ hN, fun hb => ?_⟩
  refine (tendsto_geometric_one_distance hβ hN hb).congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  have hd := natDegree_generalizedGeometricPolynomial (hβ n) (N n)
  rw [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_generalizedGeometricPolynomial (hβ n) _).splits
    (isRealRootedIn_generalizedGeometricPolynomial one_pos _).splits
    (hd.trans (natDegree_generalizedGeometricPolynomial one_pos _).symm) (hd.trans_ne (by lia)),
    hd]

/-! ### Means from weak limits -/

private def unitClamp (x : ℝ) : ℝ := max (-1) (min x 0)

private theorem unitClamp_of_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) : unitClamp x = x := by
  rw [unitClamp, min_eq_left hx.2, max_eq_right hx.1]

private theorem tendsto_mean_of_tendsto_law {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {P : ι → ℝ[X]} (hP : ∀ i, IsRealRootedIn (Icc (-1 : ℝ) 0) (P i))
    (hd : ∀ᶠ i in l, (P i).natDegree ≠ 0) {μ : ProbabilityMeasure ℝ}
    (h : Tendsto (fun i => empiricalRootLaw (P i)) l (𝓝 μ)) :
    Tendsto (fun i => (P i).roots.sum / (P i).natDegree) l
      (𝓝 (∫ x, unitClamp x ∂(μ : Measure ℝ))) := by
  have hb : ∃ C : ℝ, ∀ x y, dist (unitClamp x) (unitClamp y) ≤ C := ⟨1, fun x y => by
    rw [Real.dist_eq, abs_le]
    simp only [unitClamp]
    constructor <;> linarith [le_max_left (-1 : ℝ) (min x 0), le_max_left (-1 : ℝ) (min y 0),
      max_le (by norm_num : (-1 : ℝ) ≤ 0) (min_le_right x 0),
      max_le (by norm_num : (-1 : ℝ) ≤ 0) (min_le_right y 0)]⟩
  have hL : LipschitzWith 1 unitClamp := (LipschitzWith.id.min_const 0).const_max (-1)
  refine (tendsto_iff_forall_lipschitz_integral_tendsto.1 h unitClamp hb ⟨1, hL⟩).congr' ?_
  filter_upwards [hd] with i hi
  rw [coe_empiricalRootLaw (hP i).splits hi, integral_empiricalRootMeasure,
    Multiset.map_congr rfl fun x hx => unitClamp_of_mem ((hP i).mem_of_mem_roots hx),
    Multiset.map_id']

private theorem integral_unitClamp_orderedBellLimitLaw :
    ∫ x, unitClamp x ∂(orderedBellLimitLaw : Measure ℝ) = -1 / 2 := by
  rw [← integral_id_orderedBellLimitLaw]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂(orderedBellLimitLaw : Measure ℝ), x ∈ Ioo (-1 : ℝ) 0 := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff measurableSet_Ioo).2 orderedBellLimitLaw_Ioo
  filter_upwards [hae] with x hx
  exact unitClamp_of_mem (Ioo_subset_Icc_self hx)

/-- Weak convergence of the generalized geometric root laws to the explicit law of
equation (7) forces `β_n / N_n → 0`. No analytic reference limit is assumed. -/
theorem tendsto_parameter_div_of_tendsto_geometric_law {β : ℕ → ℝ} {N : ℕ → ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop)
    (h : Tendsto (fun n => empiricalRootLaw (generalizedGeometricPolynomial (β n) (N n)))
      atTop (𝓝 orderedBellLimitLaw)) :
    Tendsto (fun n => β n / N n) atTop (𝓝 0) := by
  have hm := tendsto_mean_of_tendsto_law
    (fun n => isRealRootedIn_generalizedGeometricPolynomial (hβ n) (N n))
    ((hN.eventually (eventually_ge_atTop 1)).mono fun n hn => by
      rw [natDegree_generalizedGeometricPolynomial (hβ n)]
      lia) h
  rw [integral_unitClamp_orderedBellLimitLaw] at hm
  refine (tendsto_geometric_mean_iff hβ hN).1 ?_
  simp only [natDegree_generalizedGeometricPolynomial (hβ _)] at hm
  simpa [neg_div] using hm

/-- **Equation (8) of issue #2370**, conditional on the ordered Bell root limit: the root
laws of `G_{β_n,N_n}` converge weakly to the explicit law if and only if `β_n = o(N_n)`. -/
theorem OrderedBellRootLimit.tendsto_geometric_iff (hB : OrderedBellRootLimit)
    {β : ℕ → ℝ} {N : ℕ → ℕ} (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => empiricalRootLaw (generalizedGeometricPolynomial (β n) (N n)))
      atTop (𝓝 orderedBellLimitLaw) ↔ Tendsto (fun n => β n / N n) atTop (𝓝 0) := by
  refine ⟨tendsto_parameter_div_of_tendsto_geometric_law hβ hN, fun hb => ?_⟩
  have hd n := natDegree_generalizedGeometricPolynomial (hβ n) (N n)
  refine (tendsto_empiricalRootLaw_iff_of_rootDistance
    (fun n => (isRealRootedIn_generalizedGeometricPolynomial (hβ n) (N n)).splits)
    (fun n => (isRealRootedIn_generalizedGeometricPolynomial one_pos (N n)).splits)
    (fun n => (hd n).trans (natDegree_generalizedGeometricPolynomial one_pos _).symm)
    ((hN.eventually (eventually_ge_atTop 1)).mono fun n hn => by rw [hd n]; lia)
    (by simpa only [hd] using tendsto_geometric_one_distance hβ hN hb)).2 ?_
  exact (hB.comp hN).congr fun n => by simp [generalizedGeometricPolynomial_one]

/-! ### The sharp Wasserstein diameter -/

private theorem product_wasserstein_eq {β : ℝ} (hβ : 0 < β)
    {fs hs : List ℝ[X]} {ds : List ℕ} (hfd : fs.map natDegree = ds)
    (hhd : hs.map natDegree = ds)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hN : ds.sum ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList β fs))
      (empiricalRootMeasure (betaProductList β hs))).toReal =
      rootDistance (betaProductList β fs) (betaProductList β hs) / ds.sum := by
  have hdf : (betaProductList β fs).natDegree = ds.sum := by
    rw [natDegree_betaProductList hβ (fun f hm => (hf f hm).ne_zero), hfd]
  have hdh : (betaProductList β hs).natDegree = ds.sum := by
    rw [natDegree_betaProductList hβ (fun h hm => (hh h hm).ne_zero), hhd]
  rw [wassersteinEDist_empiricalRootMeasure_toReal
    (isRealRootedIn_betaProductList hβ hf).splits (isRealRootedIn_betaProductList hβ hh).splits
    (hdf.trans hdh.symm) (hdf.trans_ne hN), hdf]

private theorem wasserstein_set_eq {β : ℝ} (hβ : 0 < β) {ds : List ℕ} (hN : ds.sum ≠ 0) :
    {r : ℝ | ∃ fs hs : List ℝ[X], fs.map natDegree = ds ∧
      hs.map natDegree = ds ∧ (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) ∧
      r = (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList β fs))
        (empiricalRootMeasure (betaProductList β hs))).toReal} =
    {r : ℝ | ∃ fs hs : List ℝ[X], fs.map natDegree = ds ∧
      hs.map natDegree = ds ∧ (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) ∧
      r = rootDistance (betaProductList β fs) (betaProductList β hs) / ds.sum} := by
  ext r
  refine exists₂_congr fun fs hs => ?_
  constructor
  · rintro ⟨hfd, hhd, hf, hh, rfl⟩
    exact ⟨hfd, hhd, hf, hh, product_wasserstein_eq hβ hfd hhd hf hh hN⟩
  · rintro ⟨hfd, hhd, hf, hh, rfl⟩
    exact ⟨hfd, hhd, hf, hh, (product_wasserstein_eq hβ hfd hhd hf hh hN).symm⟩

/-- **Theorem 3 of issue #2370, Wasserstein form.** Over all choices of `[-1, 0]`-rooted
factors with prescribed degrees, the greatest Wasserstein distance between the empirical
root measures of two generalized products is `betaDegreeDiameter β ds`, that is,
`(N (β - 1) + ∑ dᵢ²) / (N (β + N - 1))`. It is attained by the endpoint products. -/
theorem isGreatest_wasserstein_betaProductList {β : ℝ} (hβ : 0 < β) (ds : List ℕ)
    (hN : ds.sum ≠ 0) :
    IsGreatest {r : ℝ | ∃ fs hs : List ℝ[X], fs.map natDegree = ds ∧
      hs.map natDegree = ds ∧ (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) ∧
      r = (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList β fs))
        (empiricalRootMeasure (betaProductList β hs))).toReal}
      (betaDegreeDiameter β ds) := by
  rw [wasserstein_set_eq hβ hN]
  exact isGreatest_rootDistance_betaProductList hβ ds hN

/-- **Equation (9) of issue #2370.** The Wasserstein diameter of the generalized product
root measures equals `1 - 2 Q / (N (β + N - 1))`, where `Q = ∑ i < j, dᵢ dⱼ`. -/
theorem sSup_wasserstein_betaProductList {β : ℝ} (hβ : 0 < β) (ds : List ℕ)
    (hN : ds.sum ≠ 0) :
    sSup {r : ℝ | ∃ fs hs : List ℝ[X], fs.map natDegree = ds ∧
      hs.map natDegree = ds ∧ (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) ∧
      r = (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList β fs))
        (empiricalRootMeasure (betaProductList β hs))).toReal} =
      1 - 2 * degreePairSum (ds.map fun d => (X : ℝ[X]) ^ d) /
        (ds.sum * (β + ds.sum - 1)) := by
  rw [wasserstein_set_eq hβ hN]
  exact sSup_rootDistance_betaProductList hβ ds hN

/-! ### Universal limiting law for varying parameters -/

private theorem endpoint_degree_list (ds : List ℕ) (a : ℝ) :
    (ds.map fun d => (X + C a : ℝ[X]) ^ d).map natDegree = ds := by
  simp only [List.map_map, Function.comp_def, natDegree_pow, natDegree_X_add_C, mul_one]
  change ds.map id = ds
  exact List.map_id ds

private theorem endpoint_root_location (ds : List ℕ) (a : ℝ)
    (ha : -a ∈ Icc (-1 : ℝ) 0) :
    ∀ f ∈ ds.map (fun d => (X + C a : ℝ[X]) ^ d),
      IsRealRootedIn (Icc (-1 : ℝ) 0) f := by
  intro f hf
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hf
  simpa only [map_neg, sub_neg_eq_add] using (IsRealRootedIn.X_sub_C ha).pow d

/-- The difference of the empirical means of the two endpoint products is exactly the
sharp diameter `betaDegreeDiameter β ds`. -/
private theorem endpoint_mean_sub {β : ℝ} (hβ : 0 < β) {ds : List ℕ} (hN : ds.sum ≠ 0) :
    (betaProductList β (ds.map fun d => (X + C 0 : ℝ[X]) ^ d)).roots.sum / ds.sum -
      (betaProductList β (ds.map fun d => (X + C 1 : ℝ[X]) ^ d)).roots.sum / ds.sum =
      betaDegreeDiameter β ds := by
  have hu := endpoint_degree_list ds 0
  have hl := endpoint_degree_list ds 1
  simp only [C_0, C_1, add_zero] at hu hl ⊢
  have ho := (rootwiseLE_betaProductList_endpoints hβ hu
    (by simpa only [C_0, add_zero] using endpoint_root_location ds 0 (by norm_num))).1
  rw [← sub_div, ← ho.rootDistance_eq, rootDistance_betaProductList_endpoints hβ ds hN]
  rfl

/-- If every admissible choice of factors with the prescribed degrees has product root
laws converging to one common probability measure, then both the parameter and the largest
factor degree are sublinear in the total degree. This is the last assertion of Theorem 4. -/
theorem tendsto_div_of_forall_tendsto_betaProductList {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto (fun n => (ds n).sum) atTop atTop)
    {μ : ProbabilityMeasure ℝ}
    (h : ∀ fs : ℕ → List ℝ[X], (∀ n, (fs n).map natDegree = ds n) →
      (∀ n, ∀ f ∈ fs n, IsRealRootedIn (Icc (-1 : ℝ) 0) f) →
      Tendsto (fun n => empiricalRootLaw (betaProductList (β n) (fs n))) atTop (𝓝 μ)) :
    Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0) ∧
      Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0) := by
  have hpos := hN.eventually (eventually_ge_atTop 1)
  have hmean (a : ℝ) (ha : -a ∈ Icc (-1 : ℝ) 0) := by
    refine tendsto_mean_of_tendsto_law
      (P := fun n => betaProductList (β n) ((ds n).map fun d => (X + C a : ℝ[X]) ^ d))
      (fun n => isRealRootedIn_betaProductList (hβ n) (endpoint_root_location _ a ha))
      (hpos.mono fun n hn => ?_)
      (h _ (fun n => endpoint_degree_list _ a) (fun n => endpoint_root_location _ a ha))
    rw [natDegree_betaProductList (hβ n)
      (fun f hm => (endpoint_root_location _ a ha f hm).ne_zero), endpoint_degree_list]
    lia
  have hdeg (a : ℝ) (ha : -a ∈ Icc (-1 : ℝ) 0) (n : ℕ) :
      (betaProductList (β n) ((ds n).map fun d => (X + C a : ℝ[X]) ^ d)).natDegree =
        (ds n).sum := by
    rw [natDegree_betaProductList (hβ n)
      (fun f hm => (endpoint_root_location _ a ha f hm).ne_zero), endpoint_degree_list]
  have hd := (hmean 0 (by norm_num)).sub (hmean 1 (by norm_num))
  simp only [hdeg 0 (by norm_num), hdeg 1 (by norm_num), sub_self] at hd
  refine (tendsto_betaDegreeDiameter_zero_iff hβ hN).1 (hd.congr' ?_)
  filter_upwards [hpos] with n hn
  exact endpoint_mean_sub (hβ n) (by lia)

private theorem tendsto_reference_error {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hN : Tendsto (fun n => (ds n).sum) atTop atTop)
    (hb : Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0))
    (hD : Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0)) :
    Tendsto (fun n => (β n + (((ds n).foldr max 0 : ℕ) : ℝ) - 1) / (β n + (ds n).sum - 1) +
      (β n / (ds n).sum + 1 / (ds n).sum) / 2) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / ((ds n).sum : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  have hc := (((hb.add hD).sub hi).div ((tendsto_const_nhds.add hb).sub hi)
    (by norm_num : (1 : ℝ) + 0 - 0 ≠ 0)).add ((hb.add hi).div_const 2)
  rw [show ((0 : ℝ) + 0 - 0) / (1 + 0 - 0) + (0 + 0) / 2 = 0 by norm_num] at hc
  refine hc.congr' ((hN.eventually (eventually_ge_atTop 1)).mono fun n hn => ?_)
  have hnr : ((ds n).sum : ℝ) ≠ 0 := by exact_mod_cast (show (ds n).sum ≠ 0 by lia)
  simp only [Pi.div_apply]
  congr 1
  field_simp
  ring_nf

/-- Uniformly over all admissible factor choices, the generalized products approach the
ordered Bell references in Wasserstein distance when `β_N = o(N)` and `D_N = o(N)`. This is
the finite uniform part of Theorem 4 of issue #2370; no limiting law is assumed. -/
theorem tendsto_uniform_wasserstein_betaProductList_orderedBell {β : ℕ → ℝ}
    {ds : ℕ → List ℕ} (hβ : ∀ n, 0 < β n) (hN : Tendsto (fun n => (ds n).sum) atTop atTop)
    (hb : Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0))
    (hD : Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ fs : List ℝ[X], fs.map natDegree = ds n →
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) →
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList (β n) fs))
        (empiricalRootMeasure (orderedBellPolynomial (ds n).sum))).toReal < ε := by
  intro ε hε
  filter_upwards [(tendsto_reference_error hN hb hD).eventually (gt_mem_nhds hε),
    hN.eventually (eventually_ge_atTop 1)] with n hlt hn fs hfd hf
  have hN0 : (ds n).sum ≠ 0 := by lia
  have hP := isRealRootedIn_betaProductList (hβ n) hf
  have hG := isRealRootedIn_generalizedGeometricPolynomial (hβ n) (ds n).sum
  have hB := isRealRootedIn_generalizedGeometricPolynomial one_pos (ds n).sum
  have hdP : (betaProductList (β n) fs).natDegree = (ds n).sum := by
    rw [natDegree_betaProductList (hβ n) (fun f hm => (hf f hm).ne_zero), hfd]
  have hdG := natDegree_generalizedGeometricPolynomial (hβ n) (ds n).sum
  have hdB := natDegree_generalizedGeometricPolynomial one_pos (ds n).sum
  have href := wasserstein_betaProductList_reference_le (hβ n) hf
    (fun f hm => List.le_max_of_le (List.mem_map.mpr ⟨f, hm, rfl⟩) le_rfl)
    (by rwa [hfd])
  rw [wassersteinEDist_empiricalRootMeasure_toReal hP.splits (by simpa only [hfd] using hG.splits)
    (by rw [hdP, hfd, natDegree_generalizedGeometricPolynomial (hβ n)]) (by rwa [hdP]), hdP,
    hfd] at href
  rw [← generalizedGeometricPolynomial_one, wassersteinEDist_empiricalRootMeasure_toReal
    hP.splits hB.splits (hdP.trans hdB.symm) (by rwa [hdP]), hdP]
  have htri := rootDistance_triangle (g := generalizedGeometricPolynomial (β n) (ds n).sum)
    (by rw [← hP.splits.natDegree_eq_card_roots, ← hG.splits.natDegree_eq_card_roots, hdP, hdG])
    (by rw [← hG.splits.natDegree_eq_card_roots, ← hB.splits.natDegree_eq_card_roots, hdG, hdB])
    (f := betaProductList (β n) fs) (h := generalizedGeometricPolynomial 1 (ds n).sum)
  have h2 := geometric_one_distance_div_le (hβ n) hN0
  have hpos : (0 : ℝ) < (ds n).sum := by exact_mod_cast Nat.pos_of_ne_zero hN0
  calc _ ≤ rootDistance (betaProductList (β n) fs)
          (generalizedGeometricPolynomial (β n) (ds n).sum) / (ds n).sum +
        rootDistance (generalizedGeometricPolynomial (β n) (ds n).sum)
          (generalizedGeometricPolynomial 1 (ds n).sum) / (ds n).sum := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right htri hpos.le
    _ ≤ _ := add_le_add (by simpa only [hfd, Nat.bot_eq_zero] using href) h2
    _ < ε := hlt

/-- **Theorem 4 of issue #2370**, conditional on the ordered Bell root limit. For prescribed
degree lists with total degree tending to infinity and positive parameters, every choice of
`[-1, 0]`-rooted factors has product root laws converging weakly to the explicit law of
equation (7) if and only if `β_N = o(N)` and `D_N = o(N)`. -/
theorem OrderedBellRootLimit.tendsto_betaProductList_iff (hB : OrderedBellRootLimit)
    {β : ℕ → ℝ} {ds : ℕ → List ℕ} (hβ : ∀ n, 0 < β n)
    (hN : Tendsto (fun n => (ds n).sum) atTop atTop) :
    (∀ fs : ℕ → List ℝ[X], (∀ n, (fs n).map natDegree = ds n) →
      (∀ n, ∀ f ∈ fs n, IsRealRootedIn (Icc (-1 : ℝ) 0) f) →
      Tendsto (fun n => empiricalRootLaw (betaProductList (β n) (fs n))) atTop
        (𝓝 orderedBellLimitLaw)) ↔
      Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0) ∧
      Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0) := by
  refine ⟨tendsto_div_of_forall_tendsto_betaProductList hβ hN, fun ⟨hb, hD⟩ fs hfd hf => ?_⟩
  have hpos := hN.eventually (eventually_ge_atTop 1)
  have hdeg n : (betaProductList (β n) (fs n)).natDegree = (ds n).sum := by
    rw [natDegree_betaProductList (hβ n) (fun f hm => (hf n f hm).ne_zero), hfd]
  have hgd n := natDegree_generalizedGeometricPolynomial (hβ n) (ds n).sum
  have href := tendsto_wasserstein_betaProductList_reference hβ hf
    (by simpa only [hfd] using hN) (by simpa only [hfd] using hb)
    (by simpa only [hfd] using hD)
  simp only [hfd] at href
  have hstep := tendsto_empiricalRootLaw_iff_of_rootDistance
    (fun n => (isRealRootedIn_betaProductList (hβ n) (hf n)).splits)
    (fun n => (isRealRootedIn_generalizedGeometricPolynomial (hβ n) (ds n).sum).splits)
    (fun n => (hdeg n).trans (hgd n).symm)
    (hpos.mono fun n hn => by rw [hdeg n]; lia)
    (P := fun n => betaProductList (β n) (fs n))
    (Q := fun n => generalizedGeometricPolynomial (β n) (ds n).sum)
    (μ := orderedBellLimitLaw) (href.congr' (hpos.mono fun n hn => by
      rw [wassersteinEDist_empiricalRootMeasure_toReal
        (isRealRootedIn_betaProductList (hβ n) (hf n)).splits
        (isRealRootedIn_generalizedGeometricPolynomial (hβ n) _).splits
        ((hdeg n).trans (hgd n).symm) (by rw [hdeg n]; lia)]))
  exact hstep.2 ((hB.tendsto_geometric_iff hβ hN).2 hb)

end RealRooted
