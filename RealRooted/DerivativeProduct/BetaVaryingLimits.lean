module

public import RealRooted.DerivativeProduct.BetaVaryingDiameter
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.RootDistance
public import RealRooted.RootLocation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Mathlib.Topology.Defs.Filter
import RealRooted.DerivativeProduct.BetaDiameter
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.DerivativeProduct.BetaVaryingMean
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.ProductPowerRootLawComparison
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Data.List.MinMax
import Mathlib.Tactic

/-!
# Vanishing factor dependence with varying parameters

For degree arrays with total degree tending to infinity, the sharp product diameter
tends to zero exactly when both the parameter and the largest factor degree are
sublinear in the total degree. Equivalently, every pair of choices of admissible
factors approaches one another, uniformly over both choices. This proves the
factor-independence criterion; identifying a common limiting density additionally
requires the analytic generalized-geometric reference law.

Source: the unpublished root-distribution note in RealRooted #2370, Theorem 4,
equation (10) and the inequalities preceding it. No limiting density is assumed.
-/

public section

open Polynomial Set Filter Topology

namespace RealRooted

/-- The sharp product diameter vanishes if and only if the positive parameter and the
largest prescribed factor degree are both sublinear in the total degree. -/
theorem tendsto_betaDegreeDiameter_zero_iff {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto (fun n => (ds n).sum) atTop atTop) :
    Tendsto (fun n => betaDegreeDiameter (β n) (ds n)) atTop (𝓝 0) ↔
      Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0) ∧
      Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0) := by
  have hn : ∀ᶠ n in atTop, (ds n).sum ≠ 0 :=
    (hN.eventually (eventually_ge_atTop 1)).mono (fun n hn => by lia)
  have hi : Tendsto (fun n => 1 / ((ds n).sum : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  have hq0 (n : ℕ) : 0 ≤
      ((ds n).map fun d : ℕ => (d : ℝ) ^ 2).sum / ((ds n).sum : ℝ) ^ 2 := by
    apply div_nonneg _ (sq_nonneg _)
    exact List.sum_nonneg (fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      positivity)
  constructor
  · intro hδ
    have hq : Tendsto (fun n =>
        ((ds n).map fun d : ℕ => (d : ℝ) ^ 2).sum / ((ds n).sum : ℝ) ^ 2)
        atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall hq0)
        (hn.mono (fun n hn => sum_sq_div_le_betaDegreeDiameter (hβ n) hn))
      simpa only [zero_add] using hδ.add hi
    have hsq : Tendsto (fun n =>
        ((((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun n => sq_nonneg _))
        (Eventually.of_forall (fun n => sq_max_div_le_sum_sq_div (ds n))) hq
    have hD : Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum)
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sqrt_zero] using hsq.sqrt
    refine ⟨?_, hD⟩
    have hbnd : Tendsto (fun n =>
        (betaDegreeDiameter (β n) (ds n) + 1 / (ds n).sum) /
          (1 - betaDegreeDiameter (β n) (ds n))) atTop (𝓝 0) := by
      convert (hδ.add hi).div (tendsto_const_nhds.sub hδ)
        (by norm_num : (1 : ℝ) - 0 ≠ 0) using 1
      norm_num
    apply squeeze_zero' (Eventually.of_forall (fun n =>
      div_nonneg (hβ n).le (Nat.cast_nonneg _))) ?_ hbnd
    filter_upwards [hn, hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hlt
    exact div_total_le_betaDegreeDiameter (hβ n) hn hlt
  · rintro ⟨hb, hD⟩
    have hq : Tendsto (fun n =>
        ((ds n).map fun d : ℕ => (d : ℝ) ^ 2).sum / ((ds n).sum : ℝ) ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall hq0)
        (hn.mono (fun n hn => sum_sq_div_le_max_div hn)) hD
    have hc := ((hb.add hq).sub hi).div ((tendsto_const_nhds.add hb).sub hi)
      (by norm_num : (1 : ℝ) + 0 - 0 ≠ 0)
    apply Tendsto.congr' (hn.mono (fun n hn =>
      (betaDegreeDiameter_eq_normalized (β := β n) hn).symm))
    convert hc using 1
    norm_num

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

/-- The exact universal factor-independence criterion, with uniformity over every pair
of factor choices at each index. It does not assert existence of an absolute limiting law. -/
theorem tendsto_uniform_rootDistance_betaProductList_iff {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto (fun n => (ds n).sum) atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ fs hs : List ℝ[X],
      fs.map natDegree = ds n → hs.map natDegree = ds n →
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) →
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) →
      rootDistance (betaProductList (β n) fs) (betaProductList (β n) hs) / (ds n).sum < ε) ↔
      Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0) ∧
      Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0) := by
  rw [← tendsto_betaDegreeDiameter_zero_iff hβ hN]
  have hn : ∀ᶠ n in atTop, (ds n).sum ≠ 0 :=
    (hN.eventually (eventually_ge_atTop 1)).mono (fun n hn => by lia)
  constructor
  · intro hu
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact hn.mono (fun n hn => ha.trans_le (betaDegreeDiameter_nonneg (hβ n) hn))
    · intro ε hε
      filter_upwards [hn, hu ε hε] with n hn hu
      have he := hu ((ds n).map fun d => (X + C 1) ^ d)
        ((ds n).map fun d => (X + C 0) ^ d)
        (endpoint_degree_list _ _) (endpoint_degree_list _ _)
        (endpoint_root_location _ _ (by norm_num)) (endpoint_root_location _ _ (by norm_num))
      simpa only [C_1, C_0, add_zero, rootDistance_betaProductList_endpoints (hβ n) _ hn,
        betaDegreeDiameter] using he
  · intro hδ ε hε
    filter_upwards [hn, hδ.eventually (gt_mem_nhds hε)] with n hn hlt
    intro fs hs hfd hhd hf hh
    exact (rootDistance_betaProductList_le_betaDegreeDiameter (hβ n)
      hfd hhd hf hh hn).trans_lt hlt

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

/-- Uniform Wasserstein factor independence is equivalent to sublinear parameter and
largest degree. Both factor choices are universally quantified at each index. -/
theorem tendsto_uniform_wasserstein_betaProductList_iff {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto (fun n => (ds n).sum) atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ fs hs : List ℝ[X],
      fs.map natDegree = ds n → hs.map natDegree = ds n →
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) →
      (∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) →
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList (β n) fs))
        (empiricalRootMeasure (betaProductList (β n) hs))).toReal < ε) ↔
      Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0) ∧
      Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0) := by
  rw [← tendsto_uniform_rootDistance_betaProductList_iff hβ hN]
  have hn : ∀ᶠ n in atTop, (ds n).sum ≠ 0 :=
    (hN.eventually (eventually_ge_atTop 1)).mono (fun n hn => by lia)
  constructor
  · intro hu ε hε
    filter_upwards [hn, hu ε hε] with n hn hu
    intro fs hs hfd hhd hf hh
    rw [← product_wasserstein_eq (hβ n) hfd hhd hf hh hn]
    exact hu fs hs hfd hhd hf hh
  · intro hu ε hε
    filter_upwards [hn, hu ε hε] with n hn hu
    intro fs hs hfd hhd hf hh
    rw [product_wasserstein_eq (hβ n) hfd hhd hf hh hn]
    exact hu fs hs hfd hhd hf hh

/-- Every admissible finite product is uniformly close to its generalized geometric
reference with error at most `(β + D - 1) / (β + N - 1)`. Constants may be retained. -/
theorem wasserstein_betaProductList_reference_le {β : ℝ} (hβ : 0 < β)
    {fs : List ℝ[X]} {D : ℕ} (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (hN : (fs.map natDegree).sum ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList β fs))
      (empiricalRootMeasure
        (generalizedGeometricPolynomial β (fs.map natDegree).sum))).toReal ≤
      (β + D - 1) / (β + (fs.map natDegree).sum - 1) := by
  have hp := isRealRootedIn_betaProductList hβ hf
  have hg := isRealRootedIn_generalizedGeometricPolynomial hβ (fs.map natDegree).sum
  have hd := natDegree_betaProductList hβ (fun f hm => (hf f hm).ne_zero)
  rw [wassersteinEDist_empiricalRootMeasure_toReal hp.splits hg.splits
    (hd.trans (natDegree_generalizedGeometricPolynomial hβ _).symm) (hd.trans_ne hN), hd]
  have hn : (0 : ℝ) < (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hden : 0 < β + (fs.map natDegree).sum - 1 := by
    have : (1 : ℝ) ≤ (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  rw [div_le_div_iff₀ hn hden]
  nlinarith [rootDistance_betaProductList_reference_mul_le_of_degree_le hβ hf hD]

/-- Under sublinear parameter and largest degree, every sequence of admissible products
approaches its varying generalized geometric reference in Wasserstein distance.
The reference density is not assumed or asserted. -/
theorem tendsto_wasserstein_betaProductList_reference {β : ℕ → ℝ}
    {fs : ℕ → List ℝ[X]} (hβ : ∀ n, 0 < β n)
    (hf : ∀ n, ∀ f ∈ fs n, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hN : Tendsto (fun n => ((fs n).map natDegree).sum) atTop atTop)
    (hb : Tendsto (fun n => β n / ((fs n).map natDegree).sum) atTop (𝓝 0))
    (hD : Tendsto (fun n =>
      (((((fs n).map natDegree).foldr max 0 : ℕ) : ℝ)) / ((fs n).map natDegree).sum)
      atTop (𝓝 0)) :
    Tendsto (fun n => (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (betaProductList (β n) (fs n)))
      (empiricalRootMeasure (generalizedGeometricPolynomial (β n)
        ((fs n).map natDegree).sum))).toReal) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / (((fs n).map natDegree).sum : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  have hc := ((hb.add hD).sub hi).div ((tendsto_const_nhds.add hb).sub hi)
    (by norm_num : (1 : ℝ) + 0 - 0 ≠ 0)
  have he : Tendsto (fun n =>
      (β n / ((fs n).map natDegree).sum +
        (((((fs n).map natDegree).foldr max 0 : ℕ) : ℝ)) / ((fs n).map natDegree).sum -
          1 / ((fs n).map natDegree).sum) /
        (1 + β n / ((fs n).map natDegree).sum - 1 / ((fs n).map natDegree).sum))
      atTop (𝓝 0) := by
    convert hc using 1
    norm_num
  apply squeeze_zero' (Eventually.of_forall (fun n => ENNReal.toReal_nonneg)) ?_ he
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  have hnn : ((fs n).map natDegree).sum ≠ 0 := by lia
  have hnr : (((fs n).map natDegree).sum : ℝ) ≠ 0 := by exact_mod_cast hnn
  have hbound := wasserstein_betaProductList_reference_le (hβ n) (hf n)
    (fun f hm => List.le_max_of_le (List.mem_map.mpr ⟨f, hm, rfl⟩) le_rfl) hnn
  convert hbound using 1
  change _ = (β n + (((((fs n).map natDegree).foldr max 0 : ℕ) : ℝ)) - 1) /
    (β n + ((fs n).map natDegree).sum - 1)
  field_simp
  ring

end RealRooted
