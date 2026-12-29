/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CombClusteringSchur
public import RealRooted.CombinatorialExamples.CombClusteringQuotient
import RealRooted.CombinatorialExamples.CombClusteringFiveBase
public import RealRooted.SimpleRoots.NegativeRootSigns
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Cap-five comb clustering: the phase count

This file carries out the pole-separation argument of RealRooted issue #2648 for the cap-five
comb rows `B_n = polynomial 5 n`, generating function `1 / (1 - z - t z K(z))` with
`K = 1 + 4z + 8z² + 11z³ + 6z⁴ + z⁵`.

The analytic input is packaged as `FiveBranch r`: a continuous radius `r(θ) > 0` on `[0, π]`
such that, with `c = cos θ` and `a₀ = (fiveQuotient r c).coeff 0 > 0`, the branch equation
holds (so `1 - ru - t W(ru) = (1 - 2cu + u²) Q(u)` with `t = -1/a₀`), the normalized quartic
`Q` passes the Schur test at radius `3/2`, and `Re (1 / Q(e^{-iθ})) ≥ 1/100`.

From such a branch we prove, for `n ≥ 100`:

* the sine identity `r^n B_n(t(θ)) sin θ = Im(e^{i(n+1)θ} S_n(θ))` with
  `S_n(θ) = ∑_{j ≤ n} h_j(θ) e^{-ijθ}`, `∑ h_j u^j = 1/Q(u)` (`FiveBranch.eval_mul_sin`);
* `Re S_n > 0`, so the phase `φ_n = (n+1)θ + arg S_n` is continuous, runs from `0` to
  `(n+1)π`, and its levels `π, …, nπ` are the zeros (`FiveBranch.levels`);
* injectivity of `θ ↦ t(θ)` on `(0, π)` from the two roots of smallest modulus
  (`FiveBranch.injOn_fiveParam`);
* `0 < φ_{n+1} - φ_n < π` (`FiveBranch.fivePhase_gap`), hence strict interlacing.

Together with the exact base cases of `CombClusteringFiveBase` this gives every row
(`FiveBranch.polynomial_five_roots`).

## Deviation from the issue

The issue fixes the winding of `S_n` by a homotopy. We instead assume
`Re (1 / Q(e^{-iθ})) ≥ 1/100` along the branch (numerically its minimum is about `0.416`),
which keeps `S_n` in the right half-plane, so the principal argument is a continuous phase.
The existence of a branch, i.e. the 3,185-box interval certificate of the issue together with
this real-part bound, is not formalized here; it is the hypothesis `FiveBranch r`.
-/

@[expose] public section

open Polynomial Real

noncomputable section

namespace RealRooted.CombClustering

/-- A cap-five pole-separation branch over the closed angle interval `[0, π]`. -/
structure FiveBranch (r : ℝ → ℝ) : Prop where
  /-- The radius depends continuously on the angle. -/
  continuousOn : ContinuousOn r (Set.Icc 0 π)
  /-- The radius is positive. -/
  pos : ∀ θ ∈ Set.Icc 0 π, 0 < r θ
  /-- The constant quotient coefficient `a₀` is positive, so `t(θ) = -1/a₀ < 0`. -/
  coeff_pos : ∀ θ ∈ Set.Icc 0 π, 0 < (fiveQuotient (r θ) (cos θ)).coeff 0
  /-- The scalar branch equation: the division by `1 - 2cu + u²` has no remainder. -/
  branch : ∀ θ ∈ Set.Icc 0 π, r θ + (2 * cos θ - r θ) * (fiveQuotient (r θ) (cos θ)).coeff 0 -
    (fiveQuotient (r θ) (cos θ)).coeff 1 = 0
  /-- The normalized quartic passes the Schur test at radius `3/2`. -/
  schur : ∀ θ ∈ Set.Icc 0 π, SchurCertificate 4
    fun j => (fiveNormalizedQuotient (r θ) (cos θ)).coeff j * (3 / 2 : ℝ) ^ j
  /-- The reciprocal of the quartic at `e^{-iθ}` has real part at least `1/100`. -/
  re_inv : ∀ θ ∈ Set.Icc 0 π, 1 / 100 ≤ ((((fiveNormalizedQuotient (r θ) (cos θ)).map
    Complex.ofRealHom).eval (Complex.exp (↑(-θ) * Complex.I)))⁻¹).re

/-- The parameter `t(θ) = -1 / a₀` at which the branch factors the denominator. -/
def fiveParam (r : ℝ → ℝ) (θ : ℝ) : ℝ := -((fiveQuotient (r θ) (cos θ)).coeff 0)⁻¹

/-- The coefficients `h_j(θ)` of the reciprocal of the normalized quartic. -/
def fiveInvCoeff (r : ℝ → ℝ) (θ : ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j ((fiveNormalizedQuotient (r θ) (cos θ) : PowerSeries ℝ)⁻¹)

/-- The partial sum `S_n(θ) = ∑_{j ≤ n} h_j(θ) e^{-ijθ}`. -/
def fivePartial (r : ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (fiveInvCoeff r θ j : ℂ) * Complex.exp (↑(-(j * θ)) * Complex.I)

/-- The phase `φ_n(θ) = (n + 1)θ + arg S_n(θ)`. -/
def fivePhase (r : ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (n + 1) * θ + Complex.arg (fivePartial r n θ)

/-! ### Continuity along the branch -/

/-- Every quotient coefficient is a polynomial function of the two parameters. -/
theorem continuous_coeff_fiveQuotient (k : ℕ) :
    Continuous fun p : ℝ × ℝ => (fiveQuotient p.1 p.2).coeff k := by
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp only [fiveQuotient, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C] <;>
    norm_num <;> fun_prop

private theorem continuousOn_coeff_inv {φ : ℝ → PowerSeries ℝ} {s : Set ℝ}
    (hφ : ∀ k, ContinuousOn (fun θ => PowerSeries.coeff k (φ θ)) s)
    (h0 : ∀ θ ∈ s, PowerSeries.constantCoeff (φ θ) ≠ 0) (n : ℕ) :
    ContinuousOn (fun θ => PowerSeries.coeff n (φ θ)⁻¹) s := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc : ContinuousOn (fun θ => (PowerSeries.constantCoeff (φ θ))⁻¹) s := by
      refine ContinuousOn.inv₀ ?_ h0
      simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hφ 0
    by_cases hn : n = 0
    · refine hc.congr fun θ _ => ?_
      rw [PowerSeries.coeff_inv]
      simp only [hn, ↓reduceIte]
    · have hsum : ContinuousOn (fun θ => ∑ x ∈ Finset.antidiagonal n,
          if x.2 < n then PowerSeries.coeff x.1 (φ θ) * PowerSeries.coeff x.2 (φ θ)⁻¹
          else 0) s := by
        refine continuousOn_finsetSum _ fun x _ => ?_
        by_cases hx2 : x.2 < n
        · simpa only [hx2, ↓reduceIte] using (hφ x.1).fun_mul (ih x.2 hx2)
        · simpa only [hx2, ↓reduceIte] using continuousOn_const
      refine (hc.fun_neg.fun_mul hsum).congr fun θ _ => ?_
      rw [PowerSeries.coeff_inv]
      simp only [hn, ↓reduceIte]

variable {r : ℝ → ℝ}

private theorem continuousOn_coeff_fiveQuotient (hB : FiveBranch r) (k : ℕ) :
    ContinuousOn (fun θ => (fiveQuotient (r θ) (cos θ)).coeff k) (Set.Icc 0 π) := by
  have h := (continuous_coeff_fiveQuotient k).comp_continuousOn
    (hB.continuousOn.prodMk continuous_cos.continuousOn)
  exact h

/-- The branch parameter is continuous. -/
theorem FiveBranch.continuousOn_fiveParam (hB : FiveBranch r) :
    ContinuousOn (fiveParam r) (Set.Icc 0 π) :=
  ((continuousOn_coeff_fiveQuotient hB 0).inv₀ fun θ hθ => (hB.coeff_pos θ hθ).ne').neg

/-- Each reciprocal coefficient is continuous along the branch. -/
theorem FiveBranch.continuousOn_fiveInvCoeff (hB : FiveBranch r) (j : ℕ) :
    ContinuousOn (fun θ => fiveInvCoeff r θ j) (Set.Icc 0 π) := by
  refine continuousOn_coeff_inv (fun k => ?_) (fun θ hθ => ?_) j
  · simp only [Polynomial.coeff_coe, fiveNormalizedQuotient, coeff_C_mul]
    exact ((continuousOn_coeff_fiveQuotient hB 0).inv₀ fun θ hθ =>
      (hB.coeff_pos θ hθ).ne').mul (continuousOn_coeff_fiveQuotient hB k)
  · rw [Polynomial.constantCoeff_coe, coeff_zero_fiveNormalizedQuotient (hB.coeff_pos θ hθ).ne']
    exact one_ne_zero

/-- The partial sums are continuous along the branch. -/
theorem FiveBranch.continuousOn_fivePartial (hB : FiveBranch r) (n : ℕ) :
    ContinuousOn (fivePartial r n) (Set.Icc 0 π) := by
  unfold fivePartial
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp_continuousOn (hB.continuousOn_fiveInvCoeff j)).mul
    (by fun_prop)

/-! ### The sine expansion and the size of the partial sums -/

private theorem coeff_inv_map {q : ℝ[X]} (hzero : q.coeff 0 = 1) (j : ℕ) :
    PowerSeries.coeff j ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹) =
      ((PowerSeries.coeff j ((q : PowerSeries ℝ)⁻¹) : ℝ) : ℂ) := by
  have hinv : PowerSeries.map Complex.ofRealHom ((q : PowerSeries ℝ)⁻¹) =
      (q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by
      rw [Polynomial.constantCoeff_coe, coeff_map, hzero, map_one]
      norm_num)).2
    rw [Polynomial.polynomial_map_coe, ← map_mul,
      PowerSeries.inv_mul_cancel _ (by rw [Polynomial.constantCoeff_coe, hzero]; norm_num),
      map_one]
  rw [← hinv, PowerSeries.coeff_map]
  rfl

private theorem FiveBranch.coeff_zero (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    (fiveNormalizedQuotient (r θ) (cos θ)).coeff 0 = 1 :=
  coeff_zero_fiveNormalizedQuotient (hB.coeff_pos θ hθ).ne'

private theorem norm_exp_neg_mul_I (θ : ℝ) : ‖Complex.exp (↑(-θ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The partial sum is the truncated power series of `1 / Q` at `e^{-iθ}`. -/
theorem FiveBranch.fivePartial_eq (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) (n : ℕ) :
    fivePartial r n θ = ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j
      (((fiveNormalizedQuotient (r θ) (cos θ)).map Complex.ofRealHom : PowerSeries ℂ)⁻¹) *
        Complex.exp (↑(-θ) * Complex.I) ^ j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_inv_map (hB.coeff_zero hθ), ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The rescaled row times `sin θ` is the imaginary part of `e^{i(n+1)θ} S_n(θ)`. -/
theorem FiveBranch.eval_mul_sin (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) (n : ℕ) :
    r θ ^ n * (polynomial 5 n).eval (fiveParam r θ) * sin θ =
      (Complex.exp (↑((n + 1) * θ) * Complex.I) * fivePartial r n θ).im := by
  rw [fiveParam, polynomial_five_eval_mul_sin (hB.coeff_pos θ hθ).ne' (hB.branch θ hθ),
    fivePartial, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Complex.exp (↑((n + 1) * θ) * Complex.I) * ((fiveInvCoeff r θ j : ℂ) *
      Complex.exp (↑(-(j * θ)) * Complex.I)) = (fiveInvCoeff r θ j : ℂ) *
        Complex.exp (↑(((n : ℝ) + 1 - j) * θ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 4
    ring
  rw [he, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The imaginary part in polar form, with the phase `φ_n`. -/
theorem im_exp_mul_fivePartial (n : ℕ) (θ : ℝ) :
    (Complex.exp (↑((n + 1) * θ) * Complex.I) * fivePartial r n θ).im =
      ‖fivePartial r n θ‖ * sin (fivePhase r n θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (fivePartial r n θ)]
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, fivePhase]

/-- For `n ≥ 100` the partial sums stay away from zero. -/
theorem FiveBranch.norm_fivePartial (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π)
    {n : ℕ} (hn : 100 ≤ n) : 1 / 10 < ‖fivePartial r n θ‖ := by
  rw [hB.fivePartial_eq hθ]
  exact (hB.schur θ hθ).norm_sum_coeff_inv_quartic (natDegree_fiveNormalizedQuotient_le _ _)
    (hB.coeff_zero hθ) (norm_exp_neg_mul_I θ).le hn

/-- For `n ≥ 100` the partial sums lie in the open right half-plane. -/
theorem FiveBranch.re_fivePartial_pos (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π)
    {n : ℕ} (hn : 100 ≤ n) : 0 < (fivePartial r n θ).re := by
  set q := fiveNormalizedQuotient (r θ) (cos θ)
  set z := Complex.exp (↑(-θ) * Complex.I)
  set f : ℕ → ℂ := fun j =>
    PowerSeries.coeff j ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹) * z ^ j
  have hq : q.natDegree ≤ 4 := natDegree_fiveNormalizedQuotient_le (r θ) (cos θ)
  have hz : q.coeff 0 = 1 := hB.coeff_zero hθ
  have hf : HasSum f ((q.map Complex.ofRealHom).eval z)⁻¹ :=
    (hB.schur θ hθ).hasSum_coeff_inv_quartic hq hz (norm_exp_neg_mul_I θ).le
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr hf
  have hnorm (j : ℕ) : ‖f (j + (n + 1))‖ =
      |PowerSeries.coeff (n + 1 + j) ((q : PowerSeries ℝ)⁻¹)| := by
    simp only [f, norm_mul, norm_pow, z, norm_exp_neg_mul_I, one_pow, mul_one, add_comm j]
    rw [coeff_inv_map hz, Complex.norm_real, Real.norm_eq_abs]
  have hbound := (hB.schur θ hθ).abs_coeff_inv_tail hq hz hn
  have hs : Summable fun j => |PowerSeries.coeff (n + 1 + j) ((q : PowerSeries ℝ)⁻¹)| := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hbound
    exact hns (by
      have hb (j : ℕ) := (hB.schur θ hθ).abs_coeff_inv_quartic hq hz (n + 1 + j)
      have hm : Summable fun j => quarticMajorant (n + 1 + j) := by
        simpa only [Nat.add_comm (n + 1)] using
          (summable_nat_add_iff (n + 1)).mpr hasSum_quarticMajorant.summable
      exact Summable.of_nonneg_of_le (fun j => abs_nonneg _) hb hm)
  have hle := htail.norm_le_of_bounded hs.hasSum fun j => (hnorm j).le
  have hS : fivePartial r n θ = ∑ j ∈ Finset.range (n + 1), f j := hB.fivePartial_eq hθ n
  have hre := Complex.abs_re_le_norm (((q.map Complex.ofRealHom).eval z)⁻¹ -
    ∑ j ∈ Finset.range (n + 1), f j)
  have hR := hB.re_inv θ hθ
  rw [Complex.sub_re] at hre
  rw [hS]
  have := abs_le.mp (hre.trans hle)
  linarith [this.2]

/-! ### The phase and the zeros of a row -/

/-- The phase is continuous for `n ≥ 100`. -/
theorem FiveBranch.continuousOn_fivePhase (hB : FiveBranch r) {n : ℕ} (hn : 100 ≤ n) :
    ContinuousOn (fivePhase r n) (Set.Icc 0 π) := by
  refine (continuousOn_const.mul continuousOn_id).add fun θ hθ => ?_
  exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
    (Or.inl (hB.re_fivePartial_pos hθ hn)))).comp_continuousWithinAt
      (hB.continuousOn_fivePartial n θ hθ)

private theorem im_fivePartial (n : ℕ) (θ : ℝ) :
    (fivePartial r n θ).im = ∑ j ∈ Finset.range (n + 1), fiveInvCoeff r θ j * sin (-(j * θ)) := by
  rw [fivePartial, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The phase starts at zero. -/
theorem FiveBranch.fivePhase_zero (hB : FiveBranch r) {n : ℕ} (hn : 100 ≤ n) :
    fivePhase r n 0 = 0 := by
  have hθ : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have him : (fivePartial r n 0).im = 0 := by simp [im_fivePartial]
  rw [fivePhase, Complex.arg_eq_zero_iff.2 ⟨(hB.re_fivePartial_pos hθ hn).le, him⟩]
  simp

/-- The phase ends at `(n + 1)π`. -/
theorem FiveBranch.fivePhase_pi (hB : FiveBranch r) {n : ℕ} (hn : 100 ≤ n) :
    fivePhase r n π = (n + 1) * π := by
  have hθ : π ∈ Set.Icc 0 π := ⟨pi_pos.le, le_rfl⟩
  have him : (fivePartial r n π).im = 0 := by
    simp [im_fivePartial, sin_nat_mul_pi]
  rw [fivePhase, Complex.arg_eq_zero_iff.2 ⟨(hB.re_fivePartial_pos hθ hn).le, him⟩, add_zero]

/-- The argument part of the phase has modulus below `π / 2`. -/
theorem FiveBranch.abs_fivePhase_sub (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π)
    {n : ℕ} (hn : 100 ≤ n) : |fivePhase r n θ - (n + 1) * θ| < π / 2 := by
  rw [fivePhase, add_sub_cancel_left]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hB.re_fivePartial_pos hθ hn))

/-- Inside `(0, π)` the row vanishes at `t(θ)` exactly when the phase is a multiple of `π`. -/
theorem FiveBranch.eval_eq_zero_iff (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    {n : ℕ} (hn : 100 ≤ n) :
    (polynomial 5 n).eval (fiveParam r θ) = 0 ↔ sin (fivePhase r n θ) = 0 := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h := hB.eval_mul_sin hθ' n
  rw [im_exp_mul_fivePartial] at h
  have hr : 0 < r θ ^ n := pow_pos (hB.pos θ hθ') n
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hS : 0 < ‖fivePartial r n θ‖ := lt_trans (by norm_num) (hB.norm_fivePartial hθ' hn)
  constructor
  · intro he
    rw [he, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hS.ne'
  · intro he
    rw [he, mul_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hs.ne')).resolve_left hr.ne'

/-! ### Injectivity of the parameter -/

/-- The complex cap-five denominator `1 - z - t z K(z)`. -/
def fiveDenom (t : ℝ) (z : ℂ) : ℂ :=
  1 - z - t * z * ((kernel 5).map Complex.ofRealHom).eval z

private theorem FiveBranch.fiveDenom_factor (hB : FiveBranch r) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 π) (u : ℂ) :
    fiveDenom (fiveParam r θ) (r θ * u) = (1 - 2 * cos θ * u + u ^ 2) *
      ((fiveNormalizedQuotient (r θ) (cos θ)).map Complex.ofRealHom).eval u := by
  have h := congrArg (fun p : ℝ[X] => (p.map Complex.ofRealHom).eval u)
    (five_denominator_factorization (hB.coeff_pos θ hθ).ne' (hB.branch θ hθ))
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_pow, map_C, map_X, Polynomial.map_comp, eval_sub, eval_add, eval_mul,
    eval_one, eval_C, eval_X, eval_pow, eval_comp, Complex.ofRealHom_eq_coe] at h
  rw [fiveDenom, fiveParam]
  push_cast at h ⊢
  linear_combination h

private theorem quadratic_eq_zero {θ : ℝ} {u : ℂ} (h : 1 - 2 * cos θ * u + u ^ 2 = 0) :
    u = Complex.exp (θ * Complex.I) ∨ u = Complex.exp (↑(-θ) * Complex.I) := by
  have hc : (2 * cos θ : ℂ) = Complex.exp (θ * Complex.I) + Complex.exp (↑(-θ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.two_cos, Complex.ofReal_neg, neg_mul]
  have hp : Complex.exp (θ * Complex.I) * Complex.exp (↑(-θ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hf : (u - Complex.exp (θ * Complex.I)) * (u - Complex.exp (↑(-θ) * Complex.I)) = 0 := by
    linear_combination h + u * hc + hp
  rcases mul_eq_zero.mp hf with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The two conjugate roots on the circle of radius `r(θ)`. -/
theorem FiveBranch.fiveDenom_exp (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π)
    (s : ℝ) (hs : s = θ ∨ s = -θ) :
    fiveDenom (fiveParam r θ) (r θ * Complex.exp (s * Complex.I)) = 0 := by
  rw [hB.fiveDenom_factor hθ]
  have hc : (2 * cos θ : ℂ) = Complex.exp (s * Complex.I) + Complex.exp (↑(-s) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.two_cos]
    rcases hs with rfl | rfl <;> push_cast <;> ring_nf
  have hp : Complex.exp (s * Complex.I) * Complex.exp (↑(-s) * Complex.I) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hq : 1 - 2 * cos θ * Complex.exp (s * Complex.I) + Complex.exp (s * Complex.I) ^ 2 = 0 := by
    rw [hc]
    linear_combination -hp
  rw [hq, zero_mul]

/-- Every root of `1 - z - t(θ) z K(z)` is one of the two conjugate roots or lies outside
the disk of radius `3 r(θ) / 2`. -/
theorem FiveBranch.fiveDenom_root_cases (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π)
    {z : ℂ} (hz : fiveDenom (fiveParam r θ) z = 0) :
    z = r θ * Complex.exp (θ * Complex.I) ∨ z = r θ * Complex.exp (↑(-θ) * Complex.I) ∨
      3 / 2 * r θ < ‖z‖ := by
  have hr := hB.pos θ hθ
  have hr' : (r θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hzu : z = r θ * (z / r θ) := by field_simp
  rw [hzu, hB.fiveDenom_factor hθ] at hz
  rcases mul_eq_zero.mp hz with h | h
  · rcases quadratic_eq_zero h with h | h
    · exact Or.inl (by rw [hzu, h])
    · exact Or.inr (Or.inl (by rw [hzu, h]))
  · have hlt := (hB.schur θ hθ).lt_norm_of_isRoot (natDegree_fiveNormalizedQuotient_le _ _)
      (by norm_num) h
    refine Or.inr (Or.inr ?_)
    rw [hzu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith

private theorem norm_ofReal_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (s * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem FiveBranch.injOn_aux (hB : FiveBranch r) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo 0 π) (h₂ : θ₂ ∈ Set.Ioo 0 π)
    (ht : fiveParam r θ₁ = fiveParam r θ₂) (hr : r θ₁ ≤ r θ₂) : θ₁ = θ₂ := by
  have h₁' := Set.Ioo_subset_Icc_self h₁
  have h₂' := Set.Ioo_subset_Icc_self h₂
  have hr₁ := hB.pos θ₁ h₁'
  have hr₂ := hB.pos θ₂ h₂'
  have hs₁ := sin_pos_of_pos_of_lt_pi h₁.1 h₁.2
  have hs₂ := sin_pos_of_pos_of_lt_pi h₂.1 h₂.2
  have hz := hB.fiveDenom_exp h₂' θ₂ (Or.inl rfl)
  rw [← ht] at hz
  rcases hB.fiveDenom_root_cases h₁' hz with h | h | h
  · have hn := congrArg norm h
    rw [norm_ofReal_mul_exp hr₂, norm_ofReal_mul_exp hr₁] at hn
    have hre := congrArg Complex.re h
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, hn] at hre
    exact (injOn_cos h₁' h₂' (mul_left_cancel₀ hr₁.ne' hre).symm)
  · have him := congrArg Complex.im h
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, sin_neg] at him
    nlinarith
  · rw [norm_ofReal_mul_exp hr₂] at h
    have hz' := hB.fiveDenom_exp h₁' θ₁ (Or.inl rfl)
    rw [ht] at hz'
    rcases hB.fiveDenom_root_cases h₂' hz' with h' | h' | h'
    · have hn := congrArg norm h'
      rw [norm_ofReal_mul_exp hr₁, norm_ofReal_mul_exp hr₂] at hn
      linarith
    · have hn := congrArg norm h'
      rw [norm_ofReal_mul_exp hr₁, norm_ofReal_mul_exp hr₂] at hn
      linarith
    · rw [norm_ofReal_mul_exp hr₁] at h'
      linarith

/-- The branch parameter is injective on `(0, π)`. -/
theorem FiveBranch.injOn_fiveParam (hB : FiveBranch r) :
    Set.InjOn (fiveParam r) (Set.Ioo 0 π) := by
  intro θ₁ h₁ θ₂ h₂ ht
  rcases le_total (r θ₁) (r θ₂) with hr | hr
  · exact hB.injOn_aux h₁ h₂ ht hr
  · exact (hB.injOn_aux h₂ h₁ ht.symm hr).symm

/-! ### Level points of the phase -/

private theorem exists_level {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 π)) {a b c : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ π) (hca : φ a ≤ c) (hcb : c ≤ φ b) :
    ∃ θ ∈ Set.Icc a b, φ θ = c :=
  intermediate_value_Icc hab (hφ.mono (Set.Icc_subset_Icc ha hb)) ⟨hca, hcb⟩

private theorem sin_level (k : ℕ) : sin ((k : ℝ) * π) = 0 := sin_nat_mul_pi k

/-- For `n ≥ 100` the phase attains each level `jπ`, `1 ≤ j ≤ n`, at exactly one angle in
`(0, π)`; these angles increase with `j` and give zeros of the row. -/
theorem FiveBranch.levels (hB : FiveBranch r) {n : ℕ} (hn : 100 ≤ n) :
    ∃ θs : Fin n → ℝ, StrictMono θs ∧ (∀ i, θs i ∈ Set.Ioo 0 π) ∧
      (∀ i : Fin n, fivePhase r n (θs i) = ((i : ℕ) + 1 : ℕ) * π) ∧
      (∀ θ ∈ Set.Ioo 0 π, ∀ k : ℕ, fivePhase r n θ = k * π → ∃ i, θ = θs i) ∧
      ∀ i, (polynomial 5 n).eval (fiveParam r (θs i)) = 0 := by
  have hφ := hB.continuousOn_fivePhase hn
  have h0 := hB.fivePhase_zero hn
  have hπ := hB.fivePhase_pi hn
  have hex : ∀ i : Fin n, ∃ θ ∈ Set.Ioo 0 π, fivePhase r n θ = ((i : ℕ) + 1 : ℕ) * π := by
    intro i
    have hi : ((i : ℕ) + 1 : ℕ) ≤ n := i.isLt
    have hle : (((i : ℕ) + 1 : ℕ) : ℝ) * π ≤ (n + 1) * π := by
      gcongr
      exact_mod_cast hi.trans (Nat.le_succ n)
    obtain ⟨θ, hθ, he⟩ := exists_level (c := (((i : ℕ) + 1 : ℕ) : ℝ) * π) hφ pi_pos.le le_rfl
      le_rfl (by rw [h0]; positivity) (by rw [hπ]; exact hle)
    refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, he⟩
    · rintro rfl
      rw [h0] at he
      have : (0 : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) * π := by positivity
      linarith
    · rintro rfl
      rw [hπ] at he
      have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hi
      nlinarith [pi_pos]
  choose θs hθs hφs using hex
  have hroot (i : Fin n) : (polynomial 5 n).eval (fiveParam r (θs i)) = 0 :=
    (hB.eval_eq_zero_iff (hθs i) hn).2 (by rw [hφs i]; exact sin_level _)
  have hinj : Function.Injective θs := by
    intro i j hij
    have h := hφs i
    rw [hij, hφs j] at h
    have h' := mul_right_cancel₀ pi_pos.ne' h
    exact Fin.ext (by exact_mod_cast (Nat.add_right_cancel (by exact_mod_cast h')).symm)
  have htinj : Function.Injective fun i => fiveParam r (θs i) :=
    fun i j hij => hinj (hB.injOn_fiveParam (hθs i) (hθs j) hij)
  have hexhaust : ∀ x, (polynomial 5 n).eval x = 0 → ∃ i, x = fiveParam r (θs i) := by
    intro x hx
    by_contra hne
    push Not at hne
    have hP : polynomial 5 n ≠ 0 := row_ne_zero _ _
    set T := Finset.univ.image fun i => fiveParam r (θs i)
    have hT : T.card = n := by
      rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
    have hxT : x ∉ T := by
      simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hne i h.symm
    have hsub : insert x T ⊆ (polynomial 5 n).roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, IsRoot.def]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact hroot i
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' _))
    rw [Finset.card_insert_of_notMem hxT, hT,
      (polynomial_five_monic_natDegree_roots n).2.1] at hc
    lia
  have huniq : ∀ θ ∈ Set.Ioo 0 π, ∀ k : ℕ, fivePhase r n θ = k * π → ∃ i, θ = θs i := by
    intro θ hθ k hk
    have he := (hB.eval_eq_zero_iff hθ hn).2 (by rw [hk]; exact sin_level k)
    obtain ⟨i, hi⟩ := hexhaust _ he
    exact ⟨i, hB.injOn_fiveParam hθ (hθs i) hi⟩
  refine ⟨θs, ?_, hθs, hφs, huniq, hroot⟩
  intro i j hij
  by_contra hle
  push Not at hle
  have hφj : fivePhase r n 0 ≤ (((i : ℕ) + 1 : ℕ) : ℝ) * π := by rw [h0]; positivity
  have hφi : (((i : ℕ) + 1 : ℕ) : ℝ) * π ≤ fivePhase r n (θs j) := by
    rw [hφs j]
    gcongr
    exact hij.le
  obtain ⟨θ, hθ, he⟩ := exists_level hφ (hθs j).1.le le_rfl (hθs j).2.le hφj hφi
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [h0] at he
    have : (0 : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) * π := by positivity
    linarith
  obtain ⟨m, rfl⟩ := huniq θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), hθ.2.trans_lt (hθs j).2⟩ _ he
  have hm : m = i := by
    rw [hφs m] at he
    have h' := mul_right_cancel₀ pi_pos.ne' he
    exact Fin.ext (by exact_mod_cast Nat.add_right_cancel (by exact_mod_cast h'))
  rw [hm] at hθ
  exact absurd (hinj (le_antisymm hθ.2 hle).symm) hij.ne'

/-! ### Consecutive phases -/

open ComplexConjugate in
private theorem conj_exp_mul_I (x : ℝ) :
    conj (Complex.exp (↑x * Complex.I)) = Complex.exp (↑(-x) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

open ComplexConjugate in
private theorem im_exp_mul_fivePartial_conj (n : ℕ) (θ : ℝ) :
    (Complex.exp (↑θ * Complex.I) * fivePartial r (n + 1) θ * conj (fivePartial r n θ)).im =
      ‖fivePartial r n θ‖ ^ 2 * sin θ + fiveInvCoeff r θ (n + 1) *
        ∑ j ∈ Finset.range (n + 1), fiveInvCoeff r θ j * sin (((j : ℝ) - n) * θ) := by
  set S := fivePartial r n θ with hSdef
  have hS' : fivePartial r (n + 1) θ = S + (fiveInvCoeff r θ (n + 1) : ℂ) *
      Complex.exp (↑(-(((n : ℝ) + 1) * θ)) * Complex.I) := by
    rw [fivePartial, Finset.sum_range_succ]
    congr 1
    congr 3
    push_cast
    ring
  have hconj : conj S = ∑ j ∈ Finset.range (n + 1),
      (fiveInvCoeff r θ j : ℂ) * Complex.exp (↑((j : ℝ) * θ) * Complex.I) := by
    rw [hSdef, fivePartial, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_exp_mul_I, neg_neg]
  have key : Complex.exp (↑θ * Complex.I) * fivePartial r (n + 1) θ * conj S =
      (Complex.normSq S : ℂ) * Complex.exp (↑θ * Complex.I) +
        (fiveInvCoeff r θ (n + 1) : ℂ) * ∑ j ∈ Finset.range (n + 1),
          (fiveInvCoeff r θ j : ℂ) * Complex.exp (↑(((j : ℝ) - n) * θ) * Complex.I) := by
    rw [hS']
    calc _ = Complex.exp (↑θ * Complex.I) * (S * conj S) + (fiveInvCoeff r θ (n + 1) : ℂ) *
          (Complex.exp (↑θ * Complex.I) *
            Complex.exp (↑(-(((n : ℝ) + 1) * θ)) * Complex.I) * conj S) := by ring
      _ = _ := by
        rw [Complex.mul_conj, hconj, Finset.mul_sum]
        congr 1
        · ring
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show ∀ a b c d : ℂ, a * b * (c * d) = c * (a * b * d) by intros; ring,
            ← Complex.exp_add, ← Complex.exp_add]
          congr 3
          push_cast
          ring
  rw [key, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    Complex.im_ofReal_mul, Complex.im_sum, Complex.normSq_eq_norm_sq]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

open ComplexConjugate in
private theorem im_exp_mul_fivePartial_conj_polar (n : ℕ) (θ : ℝ) :
    (Complex.exp (↑θ * Complex.I) * fivePartial r (n + 1) θ * conj (fivePartial r n θ)).im =
      ‖fivePartial r (n + 1) θ‖ * ‖fivePartial r n θ‖ *
        sin (fivePhase r (n + 1) θ - fivePhase r n θ) := by
  set S := fivePartial r n θ
  set S' := fivePartial r (n + 1) θ
  have hSc : conj S = ‖S‖ * Complex.exp (↑(-Complex.arg S) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I S]
    rw [map_mul, Complex.conj_ofReal, conj_exp_mul_I]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I S', hSc]
  rw [show ∀ a b c d e : ℂ, a * (b * c) * (d * e) = b * d * (a * c * e) by intros; ring,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
    show (θ : ℂ) * Complex.I + Complex.arg S' * Complex.I + ↑(-Complex.arg S) * Complex.I =
      ↑(fivePhase r (n + 1) θ - fivePhase r n θ) * Complex.I by
        simp only [fivePhase]
        push_cast
        ring,
    Complex.exp_ofReal_mul_I_im]

/-- Consecutive phases differ by an angle in `(0, π)` inside the open interval. -/
theorem FiveBranch.fivePhase_gap (hB : FiveBranch r) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    {n : ℕ} (hn : 100 ≤ n) :
    0 < fivePhase r (n + 1) θ - fivePhase r n θ ∧
      fivePhase r (n + 1) θ - fivePhase r n θ < π := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hS := hB.norm_fivePartial hθ' hn
  have hS' := hB.norm_fivePartial hθ' (n := n + 1) (by lia)
  have hcorr := (hB.schur θ hθ').abs_sine_correction (natDegree_fiveNormalizedQuotient_le _ _)
    (hB.coeff_zero hθ') hθ' n
  have htail := (quarticMajorant_tail hn).2
  have him : 0 < (Complex.exp (↑θ * Complex.I) * fivePartial r (n + 1) θ *
      (starRingEnd ℂ) (fivePartial r n θ)).im := by
    rw [im_exp_mul_fivePartial_conj]
    have hsq : 1 / 100 < ‖fivePartial r n θ‖ ^ 2 := by nlinarith
    have hc := neg_abs_le (fiveInvCoeff r θ (n + 1) * ∑ j ∈ Finset.range (n + 1),
      fiveInvCoeff r θ j * sin (((j : ℝ) - n) * θ))
    have hcorr' : |fiveInvCoeff r θ (n + 1) * ∑ j ∈ Finset.range (n + 1),
        fiveInvCoeff r θ j * sin (((j : ℝ) - n) * θ)| ≤
          81 * n * quarticMajorant (n + 1) * sin θ := hcorr
    nlinarith
  rw [im_exp_mul_fivePartial_conj_polar] at him
  have hsin : 0 < sin (fivePhase r (n + 1) θ - fivePhase r n θ) :=
    pos_of_mul_pos_right him (by positivity)
  have h1 := abs_lt.mp (hB.abs_fivePhase_sub hθ' hn)
  have h2 := abs_lt.mp (hB.abs_fivePhase_sub hθ' (n := n + 1) (by lia))
  push_cast at h2
  constructor
  · by_contra hle
    push Not at hle
    have := sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [hθ.1])
    linarith
  · by_contra hle
    push Not at hle
    have h3 := sin_nonneg_of_nonneg_of_le_pi (x := fivePhase r (n + 1) θ - fivePhase r n θ - π)
      (by linarith) (by linarith [hθ.2])
    rw [sin_sub_pi] at h3
    linarith

/-! ### Strict interlacing for `n ≥ 100` -/

private theorem strictInterlaces_of_angles {f g : ℝ[X]} {n : ℕ} (hf : f.natDegree = n)
    (hg : g.natDegree = n + 1) (hfl : 0 < f.leadingCoeff) (hgl : 0 < g.leadingCoeff)
    {τ : ℝ → ℝ} {s : Set ℝ} (hτ : StrictMonoOn τ s ∨ StrictAntiOn τ s)
    {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (has : ∀ i, a i ∈ s) (hbs : ∀ i, b i ∈ s)
    (hfa : ∀ i, f.eval (τ (a i)) = 0) (hgb : ∀ i, g.eval (τ (b i)) = 0)
    (h₁ : ∀ i : Fin n, b i.castSucc < a i) (h₂ : ∀ i : Fin n, a i < b i.succ) :
    StrictInterlaces f g := by
  subst hf
  refine ⟨hfl, hgl, ?_⟩
  rcases hτ with hτ | hτ
  · refine ⟨fun i => τ (a i), fun j => τ (b (j.cast hg)),
      fun i j hij => hτ (has i) (has j) (ha hij),
      fun i j hij => hτ (hbs _) (hbs _) (hb hij), hfa, fun j => hgb _,
      Or.inl ⟨hg, fun i => hτ (hbs _) (has i) (h₁ i), fun i => hτ (has i) (hbs _) (h₂ i)⟩⟩
  · refine ⟨fun i => τ (a i.rev), fun j => τ (b (j.cast hg).rev),
      fun i j hij => hτ (has _) (has _) (ha (Fin.rev_lt_rev.2 hij)),
      fun i j hij => hτ (hbs _) (hbs _) (hb (Fin.rev_lt_rev.2 hij)), fun i => hfa _,
      fun j => hgb _, Or.inl ⟨hg, fun i => ?_, fun i => ?_⟩⟩
    · change τ (b i.castSucc.rev) < τ (a i.rev)
      rw [Fin.rev_castSucc]
      exact hτ (has _) (hbs _) (h₂ _)
    · change τ (a i.rev) < τ (b i.succ.rev)
      rw [Fin.rev_succ]
      exact hτ (hbs _) (has _) (h₁ _)

/-- For `n ≥ 100`, a pole-separation branch gives `B_n` exactly `n` simple negative zeros,
strictly alternating with those of `B_{n+1}` (issue #2648, cap five, large rows). -/
theorem FiveBranch.polynomial_five_roots_of_ge (hB : FiveBranch r) {n : ℕ} (hn : 100 ≤ n) :
    HasSimpleNegativeRoots (polynomial 5 n) ∧
      StrictInterlaces (polynomial 5 n) (polynomial 5 (n + 1)) := by
  obtain ⟨θs, hmono, hin, hlev, -, hroot⟩ := hB.levels hn
  obtain ⟨θs', hmono', hin', hlev', huniq', hroot'⟩ := hB.levels (n := n + 1) (by lia)
  have hφ' := hB.continuousOn_fivePhase (n := n + 1) (by lia)
  have h0' := hB.fivePhase_zero (n := n + 1) (by lia)
  have hπ' := hB.fivePhase_pi (n := n + 1) (by lia)
  have hlevel (m : Fin (n + 1)) (k : ℕ) (h : fivePhase r (n + 1) (θs' m) = k * π) :
      (m : ℕ) + 1 = k := by
    rw [hlev' m] at h
    exact_mod_cast mul_right_cancel₀ pi_pos.ne' h
  have h₁ (i : Fin n) : θs' i.castSucc < θs i := by
    have hgap := hB.fivePhase_gap (hin i) hn
    rw [hlev i] at hgap
    obtain ⟨θ, hθ, he⟩ := exists_level (c := (((i : ℕ) + 1 : ℕ) : ℝ) * π) hφ' (hin i).1.le
      le_rfl (hin i).2.le (by rw [h0']; positivity) (by linarith [hgap.1])
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      rw [h0'] at he
      have : (0 : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) * π := by positivity
      linarith
    have hθi : θ ≠ θs i := by
      rintro rfl
      linarith [hgap.1]
    obtain ⟨m, rfl⟩ := huniq' θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0),
      hθ.2.trans_lt (hin i).2⟩ _ he
    have hm : m = i.castSucc := Fin.ext (by simpa using hlevel m _ he)
    rw [← hm]
    exact lt_of_le_of_ne hθ.2 hθi
  have h₂ (i : Fin n) : θs i < θs' i.succ := by
    have hgap := hB.fivePhase_gap (hin i) hn
    rw [hlev i] at hgap
    have hi : (i : ℕ) + 1 < n + 1 := by lia
    have hc : (((i : ℕ) + 1 + 1 : ℕ) : ℝ) * π ≤ fivePhase r (n + 1) π := by
      rw [hπ']
      gcongr
      push_cast
      exact_mod_cast (show (i : ℕ) + 1 + 1 ≤ n + 1 + 1 by lia)
    obtain ⟨θ, hθ, he⟩ := exists_level (c := (((i : ℕ) + 1 + 1 : ℕ) : ℝ) * π) hφ' (hin i).2.le
      (hin i).1.le le_rfl (by push_cast at hgap ⊢; linarith [hgap.2]) hc
    have hθi : θ ≠ θs i := by
      rintro rfl
      push_cast at hgap he
      linarith [hgap.2]
    have hθπ : θ ≠ π := by
      rintro rfl
      rw [hπ'] at he
      have h' := mul_right_cancel₀ pi_pos.ne' he
      push_cast at h'
      have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.isLt
      linarith
    obtain ⟨m, rfl⟩ := huniq' θ ⟨(hin i).1.trans_le hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩ _ he
    have hm : m = i.succ := Fin.ext (by simpa using hlevel m _ he)
    rw [← hm]
    exact lt_of_le_of_ne hθ.1 (Ne.symm hθi)
  have hτ := ContinuousOn.strictMonoOn_of_injOn_Ioo pi_pos
    (hB.continuousOn_fiveParam.mono Set.Ioo_subset_Icc_self) hB.injOn_fiveParam
  obtain ⟨hm, hd, hneg⟩ := polynomial_five_monic_natDegree_roots n
  obtain ⟨hm', hd', -⟩ := polynomial_five_monic_natDegree_roots (n + 1)
  have hSI := strictInterlaces_of_angles hd hd' (by rw [hm.leadingCoeff]; norm_num)
    (by rw [hm'.leadingCoeff]; norm_num) hτ hmono hmono' hin hin' hroot hroot' h₁ h₂
  refine ⟨?_, hSI⟩
  obtain ⟨hfl, -, rf, -, hrf, -, hrfroot, -, -⟩ := hSI
  exact ⟨hfl, rf, hrf, fun i => ⟨hneg _ ((mem_roots (row_ne_zero _ _)).2 (hrfroot i)),
    hrfroot i⟩⟩

/-- Cap five, every row: a pole-separation branch gives each `B_n` exactly `n` simple negative
zeros, strictly alternating with those of `B_{n+1}` (issue #2648). Rows `n < 100` use the
exact base cases. -/
theorem FiveBranch.polynomial_five_roots (hB : FiveBranch r) (n : ℕ) :
    HasSimpleNegativeRoots (polynomial 5 n) ∧
      StrictInterlaces (polynomial 5 n) (polynomial 5 (n + 1)) := by
  rcases lt_or_ge n 100 with h | h
  · rcases n with _ | n
    · exact ⟨polynomial_five_zero_one.1, polynomial_five_zero_one.2.2⟩
    · obtain ⟨h1, -, h3⟩ := polynomial_five_base (n := n + 1) (by lia) (by lia)
      exact ⟨h1, h3⟩
  · exact hB.polynomial_five_roots_of_ge h

end RealRooted.CombClustering
