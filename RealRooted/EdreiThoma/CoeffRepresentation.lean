module

public import RealRooted.EdreiThoma.CanonicalProduct
public import RealRooted.Mathlib.Analysis.Complex.EdreiUniqueness
import RealRooted.EdreiThoma.Converse
import RealRooted.EdreiThoma.PFSeries
import RealRooted.PolyaFrequencyConvolution.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Formal coefficients of the Edrei--Thoma product

The converse Edrei--Thoma theorem (`exists_hasSum_edreiFunction`) identifies the generating
function of a normalized Pólya-frequency sequence `a` with the analytic canonical product
`e^{γ z} ∏ᵢ (1 + αᵢ z) / ∏ᵢ (1 - βᵢ z)` near `0`. This file identifies `a` with the
coefficient sequence of the *formal* canonical product `canonicalProduct 1 0 γ α β`
(`RealRooted.IsPolyaFreqSeq.exists_eq_coeff_canonicalProduct`), as needed for
coefficient-limit arguments (issue #2485).

The finite approximations `canonicalPrefixProduct` converge coefficientwise to the formal
product. Their coefficient series converge absolutely near `0` to the finite analytic products
(Cauchy products), which converge to the analytic canonical product. Since the approximations
are normalized Pólya-frequency sequences with bounded first coefficients, `p_n ≤ p_1 ^ n` gives
a uniform geometric bound, and Tannery's theorem passes the sums to the limit. Uniqueness of
power-series coefficients finishes.
-/

@[expose] public section

open Filter Topology
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace RealRooted.EdreiThoma

/-! ### Absolutely convergent coefficient series -/

/-- The coefficient series `∑ₙ Fₙ zⁿ` converges absolutely, with sum `f`. -/
private def SumsAt (F : PowerSeries ℝ) (z f : ℂ) : Prop :=
  Summable (fun n => ‖((PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n‖) ∧
    HasSum (fun n => ((PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n) f

private lemma sumsAt_mul {F G : PowerSeries ℝ} {z f g : ℂ} (hF : SumsAt F z f)
    (hG : SumsAt G z g) : SumsAt (F * G) z (f * g) := by
  have key : (fun n => ((PowerSeries.coeff n (F * G) : ℝ) : ℂ) * z ^ n) = fun n =>
      ∑ k ∈ Finset.range (n + 1), (((PowerSeries.coeff k F : ℝ) : ℂ) * z ^ k) *
        (((PowerSeries.coeff (n - k) G : ℝ) : ℂ) * z ^ (n - k)) := by
    funext n
    simp only [coeff_mul_eq_natCauchyConvolution, natCauchyConvolution, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← pow_mul_pow_sub z (Finset.mem_range_succ_iff.1 hk)]
    ring
  have hs := summable_norm_sum_mul_range_of_summable_norm hF.1 hG.1
  refine ⟨hs.congr fun n => (congrArg norm (congrFun key n)).symm, ?_⟩
  rw [key, ← hF.2.tsum_eq, ← hG.2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF.1 hG.1]
  exact hs.of_norm.hasSum

private lemma sumsAt_of_coeff_eq_zero {F : PowerSeries ℝ} (z : ℂ) (d : ℕ)
    (hF : ∀ n, d ≤ n → PowerSeries.coeff n F = 0) :
    SumsAt F z (∑ n ∈ Finset.range d, ((PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n) := by
  have hf : ∀ n ∉ Finset.range d, ((PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n = 0 :=
    fun n hn => by rw [hF n (by simpa using hn), Complex.ofReal_zero, zero_mul]
  have hfn : ∀ n ∉ Finset.range d, ‖((PowerSeries.coeff n F : ℝ) : ℂ) * z ^ n‖ = 0 :=
    fun n hn => by rw [hf n hn, norm_zero]
  exact ⟨(hasSum_sum_of_ne_finset_zero hfn).summable, hasSum_sum_of_ne_finset_zero hf⟩

private lemma sumsAt_one (z : ℂ) : SumsAt 1 z 1 := by
  simpa using sumsAt_of_coeff_eq_zero (F := 1) z 1 fun n hn => by
    rw [PowerSeries.coeff_one, ite_eq_right (by lia)]

private lemma sumsAt_prod {ι : Type*} (s : Finset ι) {F : ι → PowerSeries ℝ} {z : ℂ}
    {f : ι → ℂ} (hF : ∀ i ∈ s, SumsAt (F i) z (f i)) :
    SumsAt (∏ i ∈ s, F i) z (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumsAt_one z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact sumsAt_mul (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private lemma coeff_one_add_C_mul_X (b : ℝ) (n : ℕ) :
    PowerSeries.coeff n (1 + PowerSeries.C b * PowerSeries.X) =
      if n = 0 then 1 else if n = 1 then b else 0 := by
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases n with _ | _ | n <;> simp

private lemma sumsAt_one_add_C_mul_X (b : ℝ) (z : ℂ) :
    SumsAt (1 + PowerSeries.C b * PowerSeries.X) z (1 + b * z) := by
  have h := sumsAt_of_coeff_eq_zero (F := 1 + PowerSeries.C b * PowerSeries.X) z 2
    fun n hn => by rw [coeff_one_add_C_mul_X, ite_eq_right (by lia), ite_eq_right (by lia)]
  simpa [Finset.sum_range_succ, coeff_one_add_C_mul_X] using h

private lemma sumsAt_geometricFactor {b : ℝ} {z : ℂ} (h : ‖(b : ℂ) * z‖ < 1) :
    SumsAt (geometricFactor b) z (1 - b * z)⁻¹ := by
  have e : (fun n => ((PowerSeries.coeff n (geometricFactor b) : ℝ) : ℂ) * z ^ n) =
      fun n => ((b : ℂ) * z) ^ n := by
    funext n
    simp [mul_pow]
  refine ⟨(summable_geometric_of_lt_one (norm_nonneg _) h).congr fun n => ?_, ?_⟩
  · rw [← norm_pow, ← congrFun e n]
  · rw [e]
    exact hasSum_geometric_of_norm_lt_one h

/-! ### The prefix products -/

/-- The value of the `M`th finite approximation to the canonical product. -/
private def prefixValue (γ : ℝ) (α β : ℕ → ℝ) (M : ℕ) (z : ℂ) : ℂ :=
  (1 + ((γ * (M : ℝ)⁻¹ : ℝ) : ℂ) * z) ^ M * (∏ i ∈ Finset.range M, (1 + (α i : ℂ) * z)) *
    ∏ i ∈ Finset.range M, (1 - (β i : ℂ) * z)⁻¹

private lemma sumsAt_canonicalPrefixProduct (γ : ℝ) {α β : ℕ → ℝ} {z : ℂ}
    (hβ : ∀ i, ‖(β i : ℂ) * z‖ < 1) (M : ℕ) :
    SumsAt (canonicalPrefixProduct 1 0 γ α β M) z (prefixValue γ α β M z) := by
  simp only [canonicalPrefixProduct, BrandenVecchi.exponentialTruncation, map_one, pow_zero,
    one_mul, prefixValue]
  refine sumsAt_mul (sumsAt_mul ?_ (sumsAt_prod _ fun i _ => sumsAt_one_add_C_mul_X _ z))
    (sumsAt_prod _ fun i _ => sumsAt_geometricFactor (hβ i))
  simpa using sumsAt_prod (Finset.range M) fun _ _ => sumsAt_one_add_C_mul_X (γ * (M : ℝ)⁻¹) z

private lemma tendsto_prefixValue {γ : ℝ} {α β : ℕ → ℝ} (sα : Summable α) (sβ : Summable β)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) {z : ℂ} (hβz : ∀ i, ‖(β i : ℂ) * z‖ < 1) :
    Tendsto (fun M => prefixValue γ α β M z) atTop
      (𝓝 (Complex.EdreiThoma.edreiFunction 1 γ 0 α β z)) := by
  have hnα : Summable fun i => ‖(α i : ℂ) * z‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα _)] using sα.mul_right ‖z‖
  have hnβ : Summable fun i => ‖-((β i : ℂ) * z)‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ _)] using sβ.mul_right ‖z‖
  have hexp : Tendsto (fun M : ℕ => (1 + ((γ * (M : ℝ)⁻¹ : ℝ) : ℂ) * z) ^ M) atTop
      (𝓝 (Complex.exp (γ * z))) :=
    (Complex.tendsto_one_add_div_pow_exp (γ * z)).congr fun M => by
      push_cast
      ring
  have hnum := (multipliable_one_add_of_summable hnα).hasProd.tendsto_prod_nat
  have hden := (multipliable_one_add_of_summable hnβ).hasProd.tendsto_prod_nat
  have hne : ∏' i, (1 + -((β i : ℂ) * z)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun i h => by
      have h1 : (β i : ℂ) * z = 1 := by linear_combination -h
      simpa [h1] using hβz i) hnβ
  have hlim := (hexp.mul hnum).mul (hden.inv₀ hne)
  simp only [← sub_eq_add_neg, ← Finset.prod_inv_distrib] at hlim
  simpa [prefixValue, Complex.EdreiThoma.edreiFunction, div_eq_mul_inv] using hlim

/-! ### Uniqueness of coefficients -/

private lemma hasFPowerSeriesAt_ofScalars {b : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => b n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hz : dist ((ε / 2 : ℝ) : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨C, hC⟩ := ((hball hz).summable.tendsto_atTop_zero.norm).bddAbove_range
  set r : NNReal := ⟨ε / 2, by positivity⟩ with hr
  have hr0 : (0 : ℝ) < r := half_pos hε
  refine ⟨(r : ENNReal), ?_, ENNReal.coe_pos.2 (NNReal.coe_pos.1 hr0), fun {y} hy => ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have h1 := hC ⟨n, rfl⟩
    simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ ε / 2 by positivity)] at h1
    exact h1
  · have hy' : ‖y‖ < r := by
      have := NNReal.coe_lt_coe.2 (by
        simpa only [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hy)
      simpa using this
    have hrε : (r : ℝ) = ε / 2 := rfl
    have hd : dist y 0 < ε := by
      rw [dist_zero_right]
      linarith
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hball hd

/-! ### The identification -/

/-- `p_n ≤ p_1 ^ n` for a normalized Pólya-frequency sequence. -/
private theorem le_pow_one_of_isPolyaFreqSeq {a : ℕ → ℝ} (h : IsPolyaFreqSeq a)
    (h0 : a 0 = 1) (n : ℕ) : a n ≤ a 1 ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have := h.minor2 (p := 1) (q := n + 1) (s := 1) (by lia) le_rfl one_pos
    simp [h0] at this
    rw [pow_succ]
    nlinarith [h.nonneg 1, h.nonneg n]

private lemma coeff_zero_canonicalPrefixProduct (γ : ℝ) (α β : ℕ → ℝ) (M : ℕ) :
    PowerSeries.coeff 0 (canonicalPrefixProduct 1 0 γ α β M) = 1 := by
  have hg (b : ℝ) : PowerSeries.constantCoeff (geometricFactor b) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geometricFactor, pow_zero]
  simp [canonicalPrefixProduct, BrandenVecchi.exponentialTruncation, map_prod, hg]

/-- **Formal coefficients of the canonical product.** If `∑ₙ aₙ zⁿ` is the analytic
Edrei--Thoma product `e^{γ z} ∏ᵢ (1 + αᵢ z) / ∏ᵢ (1 - βᵢ z)` near `0`, with `γ, αᵢ, βᵢ ≥ 0`
and `∑ᵢ (αᵢ + βᵢ) < ∞`, then `aₙ` is the `n`th coefficient of the formal product
`canonicalProduct 1 0 γ α β`. -/
theorem eq_coeff_canonicalProduct_of_hasSum {a : ℕ → ℝ} {γ : ℝ} {α β : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (hsum : Summable fun i => α i + β i)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => (a n : ℂ) * z ^ n)
      (Complex.EdreiThoma.edreiFunction 1 γ 0 α β z)) (n : ℕ) :
    a n = PowerSeries.coeff n (canonicalProduct 1 0 γ α β) := by
  obtain ⟨sα, sβ⟩ := BrandenVecchi.summable_abs_of_summable_add hα hβ hsum
  replace sα : Summable α := sα.congr fun i => abs_of_nonneg (hα i)
  replace sβ : Summable β := sβ.congr fun i => abs_of_nonneg (hβ i)
  set p := fun M k => PowerSeries.coeff k (canonicalPrefixProduct 1 0 γ α β M) with hpdef
  set c := fun k => PowerSeries.coeff k (canonicalProduct 1 0 γ α β) with hcdef
  have hp : ∀ k, Tendsto (fun M => p M k) atTop (𝓝 (c k)) :=
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℝ _ _ _).mp
      (tendsto_canonicalPrefixProduct (c := 1) (m := 0) (γ := γ) hα hβ hsum)
  have hpf (M : ℕ) : IsPolyaFreqSeq (p M) :=
    isPolyaFreqSeries_canonicalPrefixProduct zero_le_one hγ hα hβ 0 M
  have hp0 (M : ℕ) : p M 0 = 1 := coeff_zero_canonicalPrefixProduct γ α β M
  have hc1 : 0 ≤ c 1 := ge_of_tendsto' (hp 1) fun M => (hpf M).nonneg 1
  set K := c 1 + 1 with hK
  have hpK : ∀ᶠ M in atTop, ∀ k, p M k ≤ K ^ k := by
    filter_upwards [(hp 1).eventually (Iic_mem_nhds (lt_add_one (c 1)))] with M hM k
    exact (le_pow_one_of_isPolyaFreqSeq (hpf M) (hp0 M) k).trans
      (pow_le_pow_left₀ ((hpf M).nonneg 1) hM k)
  set B := ∑' i, β i
  have hB : 0 ≤ B := tsum_nonneg hβ
  have hρ : 0 < 1 / (K + B + 1) := by positivity
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => (c n : ℂ) * z ^ n)
      (Complex.EdreiThoma.edreiFunction 1 γ 0 α β z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hz
    have hKz : K * ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    have hβz (i : ℕ) : ‖(β i : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ i)]
      nlinarith [sβ.le_tsum i fun j _ => hβ j, norm_nonneg z]
    have hbound : Summable fun k => (K * ‖z‖) ^ k :=
      summable_geometric_of_lt_one (by positivity) hKz
    have hnorm (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ K ^ k) :
        ‖(x : ℂ) * z ^ k‖ ≤ (K * ‖z‖) ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0, mul_pow]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    have hT := tendsto_tsum_of_dominated_convergence hbound
      (f := fun M k => (p M k : ℂ) * z ^ k) (g := fun k => (c k : ℂ) * z ^ k)
      (fun k => ((Complex.continuous_ofReal.tendsto _).comp (hp k)).mul_const _)
      (hpK.mono fun M hM k => hnorm k ((hpf M).nonneg k) (hM k))
    have hval : (fun M => ∑' k, (p M k : ℂ) * z ^ k) = fun M => prefixValue γ α β M z :=
      funext fun M => (sumsAt_canonicalPrefixProduct γ hβz M).2.tsum_eq
    rw [hval] at hT
    have hcK (k : ℕ) : c k ≤ K ^ k := le_of_tendsto (hp k) (hpK.mono fun M hM => hM k)
    have hc0 (k : ℕ) : 0 ≤ c k := ge_of_tendsto' (hp k) fun M => (hpf M).nonneg k
    have hcs : Summable fun k => (c k : ℂ) * z ^ k :=
      Summable.of_norm_bounded hbound fun k => hnorm k (hc0 k) (hcK k)
    rw [← tendsto_nhds_unique hT (tendsto_prefixValue sα sβ hα hβ hβz)]
    exact hcs.hasSum
  have hpq := (hasFPowerSeriesAt_ofScalars h).eq_formalMultilinearSeries
    (hasFPowerSeriesAt_ofScalars hc)
  exact_mod_cast congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hpq) n

/-- **Normalized Pólya-frequency sequences are formal Edrei--Thoma coefficients.** A
Pólya-frequency sequence with `a 0 = 1` is the coefficient sequence of
`canonicalProduct 1 0 γ α β = e^{γ X} ∏ᵢ (1 + αᵢ X) / ∏ᵢ (1 - βᵢ X)` for some `γ, αᵢ, βᵢ ≥ 0`
with `∑ᵢ (αᵢ + βᵢ) < ∞`. -/
theorem _root_.RealRooted.IsPolyaFreqSeq.exists_eq_coeff_canonicalProduct {a : ℕ → ℝ}
    (h : IsPolyaFreqSeq a) (h0 : a 0 = 1) :
    ∃ (γ : ℝ) (α β : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      Summable (fun i => α i + β i) ∧
      ∀ n, a n = PowerSeries.coeff n (canonicalProduct 1 0 γ α β) := by
  obtain ⟨γ, α, β, hγ, hα, hβ, sα, sβ, hrep⟩ := exists_hasSum_edreiFunction h h0
  exact ⟨γ, α, β, hγ, hα, hβ, sα.add sβ,
    eq_coeff_canonicalProduct_of_hasSum hγ hα hβ (sα.add sβ) hrep⟩

end RealRooted.EdreiThoma
