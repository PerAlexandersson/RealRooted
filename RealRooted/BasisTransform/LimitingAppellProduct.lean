module

public import RealRooted.BasisTransform.LimitingAppellTypeI
public import RealRooted.BasisTransform.LimitingAppellMoments
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RealRooted.EdreiThoma.Converse
import RealRooted.EdreiThoma.CoeffRepresentation
import RealRooted.EdreiThoma.CanonicalProduct
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.CanonicalProduct
import RealRooted.PFPolynomial.Closure
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Canonical product and moment measure of the limiting Appell function

Let `d` be limiting Appell data: `d 0 = 1` and every limiting Appell polynomial
`limitingAppellPolynomial d N` splits. Then

`A(s) = ∑ⱼ dⱼ sʲ = e^{cs} ∏ᵢ (1 + γᵢ s)`, with `c, γᵢ ≥ 0` and `∑ᵢ γᵢ < ∞`,

both as formal power series and as entire functions on `ℂ`
(`exists_generatingFunction_eq_exp_mul_tprod`). Consequently the signed logarithmic
coefficients `mₖ = (-1)^(k-1) k [sᵏ] log A(s)` are the moments
`mₖ = ∫ t^(k-1) dμ(t)` of the atomic positive measure `μ = c δ₀ + ∑ᵢ γᵢ δ_{γᵢ}`
(`exists_canonicalProduct_and_momentMeasure`).

The proof is coefficientwise. The reversed rescaled even rows are Pólya-frequency
polynomials whose coefficients converge to `d`, so `d` is a Pólya-frequency sequence. The
Edrei–Thoma converse writes `A` as `e^{cs} ∏ (1 + αᵢ s) / ∏ (1 - βᵢ s)`. Every coefficient of
this product dominates `βᵢⁿ`, while the sharp bound `dₙ ≤ d₁ⁿ / n!` holds; hence all `βᵢ`
vanish. The identity theorem extends the germ at zero to all of `ℂ`. The moments are limits
of the power sums of the finite Edrei–Thoma approximations, by Newton's identities.

This completes the canonical-product and positive-measure items of
[RealRooted issue #2181](https://github.com/PerAlexandersson/RealRooted/issues/2181).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Polynomial
open scoped PowerSeries.WithPiTopology

namespace RealRooted.LimitingAppell

open RealRooted.EdreiThoma

/-! ### Coefficient comparisons for the Edrei–Thoma product -/

private theorem coeff_zero_mul_coeff_le_coeff_mul {F G : PowerSeries ℝ}
    (hF : ∀ k, 0 ≤ PowerSeries.coeff k F) (hG : ∀ k, 0 ≤ PowerSeries.coeff k G) (n : ℕ) :
    PowerSeries.coeff 0 F * PowerSeries.coeff n G ≤ PowerSeries.coeff n (F * G) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G)
    (s := Finset.HasAntidiagonal.antidiagonal n) (fun p _ => mul_nonneg (hF _) (hG _))
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n) :
      ((0, n) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n)

private theorem pow_le_coeff_canonicalPrefixProduct {c : ℝ} (hc : 0 ≤ c) {α β : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) {i M : ℕ} (hi : i < M) (n : ℕ) :
    β i ^ n ≤ PowerSeries.coeff n (canonicalPrefixProduct 1 0 c α β M) := by
  set A : PowerSeries ℝ := PowerSeries.C (1 : ℝ) * PowerSeries.X ^ 0 *
    BrandenVecchi.exponentialTruncation c M *
      ∏ j ∈ Finset.range M, (1 + PowerSeries.C (α j) * PowerSeries.X) with hAdef
  set R : PowerSeries ℝ := ∏ j ∈ (Finset.range M).erase i, geometricFactor (β j) with hRdef
  have hA : IsPolyaFreqSeries A :=
    ((isPolyaFreqSeries_C_mul_X_pow zero_le_one 0).mul
      ((isPolyaFreqSeries_one_add_C_mul_X
        (mul_nonneg hc (inv_nonneg.mpr (Nat.cast_nonneg M)))).pow M)).mul
      (isPolyaFreqSeries_prod_one_add hα M)
  have hR : IsPolyaFreqSeries R :=
    Finset.prod_induction _ IsPolyaFreqSeries (fun _ _ => IsPolyaFreqSeries.mul)
      IsPolyaFreqSeries.one fun j _ => isPolyaFreqSeries_geometricFactor (hβ j)
  have hG := isPolyaFreqSeries_geometricFactor (hβ i)
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    simp [hAdef, BrandenVecchi.exponentialTruncation, map_prod]
  have hR0 : PowerSeries.coeff 0 R = 1 := by
    simp [hRdef, map_prod, geometricFactor]
  have heq : canonicalPrefixProduct 1 0 c α β M = A * (R * geometricFactor (β i)) := by
    rw [canonicalPrefixProduct, hRdef, Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hi)]
  calc β i ^ n = PowerSeries.coeff 0 R * PowerSeries.coeff n (geometricFactor (β i)) := by
        rw [hR0, coeff_geometricFactor, one_mul]
    _ ≤ PowerSeries.coeff n (R * geometricFactor (β i)) :=
        coeff_zero_mul_coeff_le_coeff_mul (IsPolyaFreqSeq.nonneg hR)
          (IsPolyaFreqSeq.nonneg hG) n
    _ = PowerSeries.coeff 0 A * PowerSeries.coeff n (R * geometricFactor (β i)) := by
        rw [hA0, one_mul]
    _ ≤ PowerSeries.coeff n (A * (R * geometricFactor (β i))) :=
        coeff_zero_mul_coeff_le_coeff_mul (IsPolyaFreqSeq.nonneg hA)
          (IsPolyaFreqSeq.nonneg (hR.mul hG)) n
    _ = PowerSeries.coeff n (canonicalPrefixProduct 1 0 c α β M) := by rw [heq]

/-- Every coefficient of the Edrei–Thoma product dominates the corresponding power of each
denominator parameter. -/
private theorem pow_le_coeff_canonicalProduct {c : ℝ} (hc : 0 ≤ c) {α β : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hsum : Summable fun i => α i + β i)
    (i n : ℕ) :
    β i ^ n ≤ PowerSeries.coeff n (canonicalProduct 1 0 c α β) := by
  have hp := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℝ _ _ _).mp
    (tendsto_canonicalPrefixProduct (c := 1) (m := 0) (γ := c) hα hβ hsum) n
  refine ge_of_tendsto hp ?_
  filter_upwards [eventually_gt_atTop i] with M hM
  exact pow_le_coeff_canonicalPrefixProduct hc hα hβ hM n

private theorem eq_zero_of_pow_le_pow_div_factorial {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, b ^ n ≤ a ^ n / (n.factorial : ℝ)) : b = 0 := by
  by_contra hne
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (a / b)).eventually
    (gt_mem_nhds one_pos)).exists
  have hbn : 0 < b ^ n := pow_pos hbpos n
  rw [div_pow, div_div, div_lt_one (by positivity)] at hn
  have hle := h n
  rw [le_div_iff₀ (by positivity)] at hle
  linarith

private theorem geometricFactor_zero : geometricFactor 0 = 1 := by
  ext n
  cases n <;> simp [PowerSeries.coeff_one]

private theorem canonicalProduct_one_zero_zero (c : ℝ) (γ : ℕ → ℝ) :
    canonicalProduct 1 0 c γ 0 = PowerSeries.rescale c (PowerSeries.exp ℝ) *
      ∏' i, (1 + PowerSeries.C (γ i) * PowerSeries.X) := by
  simp [canonicalProduct]

/-! ### The canonical product -/

/-- Edrei–Thoma parameters of the limiting data with no denominator, together with the
analytic germ at zero. -/
private theorem exists_params_hasSum {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    ∃ (c : ℝ) (γ : ℕ → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ γ i) ∧ Summable γ ∧
      PowerSeries.mk d = PowerSeries.rescale c (PowerSeries.exp ℝ) *
        ∏' i, (1 + PowerSeries.C (γ i) * PowerSeries.X) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => (d n : ℂ) * z ^ n)
        (Complex.exp (c * z) * ∏' i, (1 + (γ i : ℂ) * z)) := by
  have hpf : IsPolyaFreqSeq d := IsPolyaFreqSeq.of_tendsto
    (fun n => (isPFPolynomial_productPolynomial hs n).to_sequence)
    (tendsto_coeff_productPolynomial hd hs)
  obtain ⟨c, α, β, hc, hα, hβ, sα, sβ, hrep⟩ := exists_hasSum_edreiFunction hpf hd
  have hcoeff := eq_coeff_canonicalProduct_of_hasSum hc hα hβ (sα.add sβ) hrep
  have hβ0 : β = 0 := funext fun i => eq_zero_of_pow_le_pow_div_factorial (hβ i) fun n =>
    ((pow_le_coeff_canonicalProduct hc hα hβ (sα.add sβ) i n).trans_eq (hcoeff n).symm).trans
      (limitingAppellCoefficient_le_pow_div_factorial hd hs n)
  subst hβ0
  refine ⟨c, α, hc, hα, sα, ?_, ?_⟩
  · ext n
    rw [PowerSeries.coeff_mk, hcoeff n, canonicalProduct_one_zero_zero]
  · filter_upwards [hrep] with z hz
    simpa [Complex.EdreiThoma.edreiFunction] using hz

/-- **Type-I canonical product of the limiting Appell function.** The limiting data are
`A(s) = e^{cs} ∏ᵢ (1 + γᵢ s)` with `c, γᵢ ≥ 0` and `∑ᵢ γᵢ < ∞`, both as a formal power series
and as an identity of entire functions on `ℂ`. -/
theorem exists_generatingFunction_eq_exp_mul_tprod {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    ∃ (c : ℝ) (γ : ℕ → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ γ i) ∧ Summable γ ∧
      PowerSeries.mk d = PowerSeries.rescale c (PowerSeries.exp ℝ) *
        ∏' i, (1 + PowerSeries.C (γ i) * PowerSeries.X) ∧
      ∀ z : ℂ, generatingFunction d z = Complex.exp (c * z) * ∏' i, (1 + (γ i : ℂ) * z) := by
  obtain ⟨c, γ, hc, hγ, hsum, hmk, hrep⟩ := exists_params_hasSum hd hs
  refine ⟨c, γ, hc, hγ, hsum, hmk, fun z => ?_⟩
  have hg : AnalyticOnNhd ℂ
      (fun z : ℂ => Complex.exp (c * z) * ∏' i, (1 + (γ i : ℂ) * z)) Set.univ := by
    simpa only [Complex.ofReal_one, pow_zero, one_mul] using
      IsLaguerrePolya.analyticOnNhd (IsLaguerrePolyaTypeI.toLaguerrePolya
        (isLaguerrePolyaTypeI_product (c := 1) zero_le_one 0 hc hγ hsum))
  refine (analyticOnNhd_generatingFunction hd hs).eqOn_of_preconnected_of_eventuallyEq hg
    isPreconnected_univ (Set.mem_univ 0) ?_ (Set.mem_univ z)
  filter_upwards [hrep] with w hw
  exact hw.tsum_eq

/-! ### Moments -/

/-- The roots of the `M`th finite Edrei–Thoma approximation without denominator. -/
private def prefixRoots (c : ℝ) (γ : ℕ → ℝ) (M : ℕ) : Multiset ℝ :=
  Multiset.replicate M (c * (M : ℝ)⁻¹) + (Finset.range M).val.map γ

private theorem mk_esymm_eq_prod (s : Multiset ℝ) :
    PowerSeries.mk s.esymm = (s.map fun x => 1 + PowerSeries.C x * PowerSeries.X).prod := by
  have he := TauCeti.mk_multiset_esymm_eq_prod_one_add_X (fun x : s.ToType => (x : ℝ))
  rw [Multiset.map_univ_coe] at he
  rw [← Multiset.map_univ_comp_coe, Finset.prod_map_val]
  exact he

private theorem canonicalPrefixProduct_eq_mk_esymm (c : ℝ) (γ : ℕ → ℝ) (M : ℕ) :
    canonicalPrefixProduct 1 0 c γ 0 M = PowerSeries.mk (prefixRoots c γ M).esymm := by
  rw [mk_esymm_eq_prod, prefixRoots, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_map, Finset.prod_map_val]
  simp [canonicalPrefixProduct, BrandenVecchi.exponentialTruncation, geometricFactor_zero]

private theorem newtonSum_canonicalPrefixProduct (c : ℝ) (γ : ℕ → ℝ) (M : ℕ) {k : ℕ}
    (hk : 0 < k) :
    PowerSeries.newtonSum (canonicalPrefixProduct 1 0 c γ 0 M) k =
      M * (c * (M : ℝ)⁻¹) ^ k + ∑ i ∈ Finset.range M, γ i ^ k := by
  rw [canonicalPrefixProduct_eq_mk_esymm, PowerSeries.newtonSum_mk_esymm _ hk, prefixRoots,
    Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    Multiset.map_map, nsmul_eq_mul]
  rfl

private theorem summable_pow_succ {γ : ℕ → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hsum : Summable γ)
    (j : ℕ) : Summable fun i => γ i ^ (j + 1) := by
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hγ i) _) (fun i => ?_)
    (hsum.mul_right ((∑' i, γ i) ^ j))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hγ i) (hsum.le_tsum i fun k _ => hγ k) j) (hγ i)

private theorem tendsto_natCast_mul_pow_inv (c : ℝ) (j : ℕ) :
    Tendsto (fun M : ℕ => (M : ℝ) * (c * (M : ℝ)⁻¹) ^ (j + 1)) atTop
      (𝓝 (c ^ (j + 1) * 0 ^ j)) := by
  have h := ((tendsto_inv_atTop_nhds_zero_nat :
    Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0)).pow j).const_mul (c ^ (j + 1))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hMM : (M : ℝ) * (M : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hM0
  linear_combination (-(c ^ (j + 1) * ((M : ℝ)⁻¹) ^ j)) * hMM

/-- **Moments of the canonical product.** If the limiting data are the coefficients of
`e^{cs} ∏ᵢ (1 + γᵢ s)` with `γᵢ ≥ 0` summable, then the positive limiting Newton moments are
`m₁ = c + ∑ᵢ γᵢ` and `mₖ = ∑ᵢ γᵢᵏ` for `k ≥ 2`. -/
theorem limitingAppellMoment_eq_of_mk_eq {d : ℕ → ℝ} {c : ℝ} {γ : ℕ → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hsum : Summable γ)
    (h : PowerSeries.mk d = PowerSeries.rescale c (PowerSeries.exp ℝ) *
      ∏' i, (1 + PowerSeries.C (γ i) * PowerSeries.X)) {k : ℕ} (hk : 0 < k) :
    limitingAppellMoment d k = (if k = 1 then c else 0) + ∑' i, γ i ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  have hconv := tendsto_canonicalPrefixProduct (c := 1) (m := 0) (γ := c) (α := γ) (β := 0)
    hγ (fun _ => le_rfl) (by simpa using hsum)
  rw [canonicalProduct_one_zero_zero, ← h] at hconv
  have ht := PowerSeries.tendsto_newtonSum_of_coeff_tendsto
    ((PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℝ _ _ _).mp hconv) (j + 1)
  have ht' : Tendsto (fun M => PowerSeries.newtonSum (canonicalPrefixProduct 1 0 c γ 0 M)
      (j + 1)) atTop (𝓝 (c ^ (j + 1) * 0 ^ j + ∑' i, γ i ^ (j + 1))) :=
    Tendsto.congr (fun M => (newtonSum_canonicalPrefixProduct c γ M (Nat.succ_pos j)).symm)
      ((tendsto_natCast_mul_pow_inv c j).add
        (summable_pow_succ hγ hsum j).hasSum.tendsto_sum_nat)
  rw [limitingAppellMoment, tendsto_nhds_unique ht ht']
  congr 1
  cases j <;> simp

/-! ### The atomic moment measure -/

/-- The atomic positive measure `c δ₀ + ∑ᵢ γᵢ δ_{γᵢ}` on `ℝ` attached to the parameters of
the canonical product `e^{cs} ∏ᵢ (1 + γᵢ s)`. -/
def momentMeasure (c : ℝ) (γ : ℕ → ℝ) : Measure ℝ :=
  ENNReal.ofReal c • Measure.dirac 0 +
    Measure.sum fun i => ENNReal.ofReal (γ i) • Measure.dirac (γ i)

/-- The moments of the atomic measure: `∫ t^(k-1) dμ` is `c + ∑ᵢ γᵢ` for `k = 1` and
`∑ᵢ γᵢᵏ` for `k ≥ 2`. -/
theorem integral_pow_momentMeasure {c : ℝ} (hc : 0 ≤ c) {γ : ℕ → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (hsum : Summable γ) {k : ℕ} (hk : 0 < k) :
    ∫ t, t ^ (k - 1) ∂momentMeasure c γ = (if k = 1 then c else 0) + ∑' i, γ i ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  have hterm (i : ℕ) : (ENNReal.ofReal (γ i)).toReal * ‖γ i ^ j‖ = γ i ^ (j + 1) := by
    rw [ENNReal.toReal_ofReal (hγ i), Real.norm_of_nonneg (pow_nonneg (hγ i) j), pow_succ']
  have h0 : Integrable (fun t : ℝ => t ^ j) (ENNReal.ofReal c • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable (fun t : ℝ => t ^ j)
      (Measure.sum fun i => ENNReal.ofReal (γ i) • Measure.dirac (γ i)) :=
    integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
      (by simpa only [hterm] using summable_pow_succ hγ hsum j)
  rw [Nat.add_sub_cancel, momentMeasure, integral_add_measure h0 h1, integral_smul_measure,
    integral_dirac, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal hc]
  congr 1
  · cases j <;> simp
  · refine tsum_congr fun i => ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hγ i), pow_succ']

/-- **Atomic moment representation.** The limiting data have a Type-I canonical product
`A(s) = e^{cs} ∏ᵢ (1 + γᵢ s)`, and the signed logarithmic coefficients
`mₖ = (-1)^(k-1) k [sᵏ] log A(s)` are the moments `∫ t^(k-1) dμ(t)` of the atomic positive
measure `μ = c δ₀ + ∑ᵢ γᵢ δ_{γᵢ}`. -/
theorem exists_canonicalProduct_and_momentMeasure {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    ∃ (c : ℝ) (γ : ℕ → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ γ i) ∧ Summable γ ∧
      (∀ z : ℂ, generatingFunction d z = Complex.exp (c * z) * ∏' i, (1 + (γ i : ℂ) * z)) ∧
      ∀ k, 0 < k → (-1 : ℝ) ^ (k + 1) * k *
        PowerSeries.coeff k (PowerSeries.logOf (PowerSeries.mk d)) =
          ∫ t, t ^ (k - 1) ∂momentMeasure c γ := by
  obtain ⟨c, γ, hc, hγ, hsum, hmk, hgf⟩ := exists_generatingFunction_eq_exp_mul_tprod hd hs
  refine ⟨c, γ, hc, hγ, hsum, hgf, fun k hk => ?_⟩
  rw [← limitingAppellMoment_eq_signed_coeff_logOf hd hs hk,
    limitingAppellMoment_eq_of_mk_eq hγ hsum hmk hk, integral_pow_momentMeasure hc hγ hsum hk]

/-- The canonical product and atomic moment representation for the coefficient data
`dⱼ = [xʲ] Q₂ⱼ` of a monic degree-preserving basis transform that sends polynomials with
nonpositive roots to real-rooted polynomials. -/
theorem exists_canonicalProduct_appellCoefficient
    {P : ℕ → ℝ[X]} (hdeg : ∀ n, (P n).natDegree = n) (hmonic : ∀ n, (P n).Monic)
    (hpres : ∀ p : ℝ[X], p.Splits →
      (∀ r ∈ p.roots, r ≤ 0) → (basisTransform P p).Splits) :
    ∃ (c : ℝ) (γ : ℕ → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ γ i) ∧ Summable γ ∧
      (∀ z : ℂ, generatingFunction (fun j => (appellCoefficient P (2 * j)).coeff j) z =
        Complex.exp (c * z) * ∏' i, (1 + (γ i : ℂ) * z)) ∧
      ∀ k, 0 < k → (-1 : ℝ) ^ (k + 1) * k * PowerSeries.coeff k
        (PowerSeries.logOf (PowerSeries.mk fun j => (appellCoefficient P (2 * j)).coeff j)) =
          ∫ t, t ^ (k - 1) ∂momentMeasure c γ :=
  exists_canonicalProduct_and_momentMeasure
    (coeff_zero_appellCoefficient_zero_eq_one hdeg hmonic)
    (limitingAppellPolynomial_splits_of_basisTransform hdeg hmonic hpres)

end RealRooted.LimitingAppell
