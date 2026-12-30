/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.ComparisonNodes
import RealRooted.CombinatorialExamples.CaoFu.Numerator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.CombinatorialExamples.CaoFu.BinomialBound
import RealRooted.IntervalDifferential.CenteredBasis
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The dominant-eigenvalue comparison for the Cao–Fu pencil

We formalize the dominant-eigenvalue part of Cao–Fu, *Real-rooted Ehrhart
h*-polynomials of crown posets and wheel and whirl matroids*, arXiv:2610.40496v1,
Section 4 (issue #2189):

* the Ehrhart series of the crown numerator, `Σ_q tr(K_(q+1)^r) t^q = H_r(t)/(1-t)^(2r+1)`
  (`hasSum_transferTrace_mul_pow`, Cao–Fu, equation (wh:alternating-ehrhart));
* the spectral formula (Lemma 3.1, (eq:trace-spectrum)): the eigenvalues of the
  minimum-entry matrix `K_(q+1)` are `Λ_(q,m) = 1/(4 sin²((2m+1)π/(4q+6)))`
  (`transferTrace_eq_sum_spectralEigenvalue_pow`);
* the spectral error bound (wh:spectral-error), the log-concavity of the
  dominant eigenvalues (wh:lambda-derivatives) and the two neighbour ratio bounds of Lemma 4.2;
* Lemma 4.2 itself (`interior_comparison`): for `j ≥ 1` and `r ≥ (j+1)(j+2)`, the crown
  numerator dominates the correction at `t_j = -((j+1)/(j+2))^(2r)`.

Combined with the node ordering of `CaoFu/ComparisonNodes.lean`, this reduces the
general-rank pencil theorem to the conjugate-pole comparison of Lemma 4.5
(`pencil_rank_roots_of_central_comparisons`). Lemmas 4.3–4.5 are proved in
`CaoFu/CentralCoefficients.lean` and `CaoFu/CentralComparison.lean`, which give the
unconditional `pencil_rank_roots`.

We use the paper's constants: neighbour ratios below `12/25` (via `exp(-4/5) ≤ 12/25`)
and the relative spectral error `2·3^(-r)`; the comparison point satisfies `x ≤ 1/25`.
-/

public section

noncomputable section

open Finset Polynomial Real Matrix RealRooted.IntervalDifferential

namespace RealRooted.CaoFu

-- ## The Ehrhart series

/-- Copied from `CaoFu/CrownRoots.lean` (private there): the even quotient of the
centered trace polynomial by `X^2 - 1`. -/
private theorem exists_centered_quotient (n : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree = 2 * (n + 1) ∧ Q.comp (-X) = Q ∧
      (X ^ 2 - 1) * Q =
        C ((4 : ℝ) ^ (n + 2) * ((2 * (n + 2)).factorial : ℝ)) *
          centeredTracePolynomial (n + 1) := by
  set E := centeredTracePolynomial (n + 1)
  obtain ⟨U, hU⟩ : X - C (1 : ℝ) ∣ E := dvd_iff_isRoot.mpr (centeredTracePolynomial_eval_one _)
  obtain ⟨V, hV⟩ : X - C (-1 : ℝ) ∣ U := dvd_iff_isRoot.mpr (by
    have h := congrArg (Polynomial.eval (-1)) hU
    simp only [E, centeredTracePolynomial_eval_neg_one, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (by nlinarith : U.eval (-1) = 0))
  have hE : E = (X ^ 2 - 1) * V := by rw [hU, hV]; norm_num; ring
  have hEdeg : E.natDegree = 2 * (n + 2) := centeredTracePolynomial_natDegree (n + 1)
  have hE0 : E ≠ 0 := fun h => by rw [h, natDegree_zero] at hEdeg; lia
  rw [hE] at hE0
  have hF0 := left_ne_zero_of_mul hE0
  have hVdeg : V.natDegree = 2 * (n + 1) := by
    have h := congrArg natDegree hE
    rw [hEdeg, natDegree_mul hF0 (right_ne_zero_of_mul hE0),
      show (X ^ 2 - 1 : ℝ[X]).natDegree = 2 by compute_degree!] at h
    lia
  let a : ℝ := (4 : ℝ) ^ (n + 2) * ((2 * (n + 2)).factorial : ℝ)
  have hfactor : (X ^ 2 - 1) * (C a * V) = C a * E := by rw [hE]; ring
  refine ⟨C a * V, by rw [natDegree_C_mul (by dsimp [a]; positivity), hVdeg], ?_, hfactor⟩
  apply mul_left_cancel₀ hF0
  have h := congrArg (fun P : Polynomial ℝ => P.comp (-X)) hfactor
  simp only [mul_comp, sub_comp, pow_comp, X_comp, one_comp, neg_sq, C_comp,
    show E.comp (-X) = E from centeredTracePolynomial_comp_neg_X _] at h ⊢
  exact h.trans hfactor.symm

/-- The transfer traces are the coefficients of `H_r(t)/(1-t)^(2r+1)`, Cao–Fu,
equation (eq:ehrhart-series): `tr(K_(q+1)^r) = Σ_i h_i binom(q + 2r - i, 2r)`. -/
theorem transferTrace_eq_sum_coeff_mul_choose (n q : ℕ) :
    transferTrace (n + 2) q = ∑ i ∈ range (2 * (n + 1) + 1),
      (crownPolynomial n).coeff i *
        (Nat.choose (q + (2 * (n + 1) - i) + 2) (2 * (n + 2)) : ℝ) := by
  obtain ⟨Q, hdeg, hpar, hfactor⟩ := exists_centered_quotient n
  have hQ := crownPolynomial_centered_coeff_sum_eq n Q hdeg.le hpar hfactor
  have h := congrArg (Polynomial.eval (2 * (q : ℝ) + 3)) hfactor
  have ht := transferTrace_eq_centeredTracePolynomial (n + 2) q (by lia)
  rw [show n + 2 - 1 = n + 1 by lia] at ht
  rw [← hQ, mul_sum, eval_finsetSum, eval_mul, eval_C, ← ht] at h
  have hterm (i : ℕ) (hi : i ∈ range (2 * (n + 1) + 1)) :
      ((X ^ 2 - 1) * (C ((crownPolynomial n).coeff i) * zigzagBasis i (2 * (n + 1) - i))).eval
        (2 * (q : ℝ) + 3) =
      ((4 : ℝ) ^ (n + 2) * ((2 * (n + 2)).factorial : ℝ)) *
        ((crownPolynomial n).coeff i *
          (Nat.choose (q + (2 * (n + 1) - i) + 2) (2 * (n + 2)) : ℝ)) := by
    have hi' := mem_range.mp hi
    have hb := zigzagBasis_mul_eval_odd i (2 * (n + 1) - i) (q + 1)
    rw [show i + (2 * (n + 1) - i) + 2 = 2 * (n + 2) by lia,
      show (q + 1) + (2 * (n + 1) - i) + 1 = q + (2 * (n + 1) - i) + 2 by lia,
      show ((2 * (q + 1) + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 3 by push_cast; ring, pow_mul] at hb
    rw [mul_left_comm, eval_mul, eval_C, hb, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  rw [sum_congr rfl hterm, ← mul_sum] at h
  exact (mul_left_cancel₀ (by positivity) h).symm

/-- The Ehrhart series of the crown numerator, Cao–Fu, equation (eq:ehrhart-series):
`Σ_q tr(K_(q+1)^r) t^q = H_r(t)/(1-t)^(2r+1)` for `|t| < 1`, with `r = n + 2`. -/
theorem hasSum_transferTrace_mul_pow (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun q => transferTrace (n + 2) q * t ^ q)
      ((crownPolynomial n).eval t / (1 - t) ^ (2 * (n + 2) + 1)) := by
  set D := 2 * (n + 1) with hD
  have hterm (i : ℕ) (hi : i ∈ range (D + 1)) :
      HasSum (fun q => (crownPolynomial n).coeff i *
          (Nat.choose (q + (D - i) + 2) (2 * (n + 2)) : ℝ) * t ^ q)
        ((crownPolynomial n).coeff i * t ^ i / (1 - t) ^ (2 * (n + 2) + 1)) := by
    have hi' := mem_range.mp hi
    rw [← hasSum_nat_add_iff' i]
    have hzero : ∑ k ∈ range i, (crownPolynomial n).coeff i *
        (Nat.choose (k + (D - i) + 2) (2 * (n + 2)) : ℝ) * t ^ k = 0 :=
      sum_eq_zero fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hk; lia)]
        simp
    rw [hzero, sub_zero]
    have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (2 * (n + 2))
      (show ‖t‖ < 1 from ht)).mul_left ((crownPolynomial n).coeff i * t ^ i)
    convert hg using 1
    · ext m
      rw [show m + i + (D - i) + 2 = m + 2 * (n + 2) by lia, pow_add]
      ring
    · ring
  have hsum := hasSum_sum hterm
  convert hsum using 1
  · ext q
    rw [transferTrace_eq_sum_coeff_mul_choose, sum_mul]
  · rw [← sum_div, eval_eq_sum_range' (n := D + 1)
      (by have := (crownPolynomial_monic_natDegree n).2; lia)]

-- ## The spectrum of the minimum-entry matrix

/-- Telescoping of an indicator-restricted difference. -/
private theorem sum_range_ite_sub (c : ℕ → ℝ) {a m : ℕ} (h : a ≤ m) :
    ∑ k ∈ range m, (if a ≤ k then c k - c (k + 1) else 0) = c a - c m := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact sum_eq_zero fun k hk => by rw [ite_eq_right (by have := mem_range.mp hk; lia)]
  | succ m hm ih =>
    rw [sum_range_succ, ih, ite_eq_left hm]
    ring

/-- `2 sin(θ/2) sin((k+1)θ) = cos((k+1/2)θ) - cos((k+3/2)θ)`. -/
private theorem two_sin_half_mul_sin (θ : ℝ) (k : ℕ) :
    2 * Real.sin (θ / 2) * Real.sin ((k + 1) * θ) =
      Real.cos ((k + 1 / 2) * θ) - Real.cos (((k + 1 : ℕ) + 1 / 2) * θ) := by
  have h1 : ((k : ℝ) + 1 / 2) * θ = (k + 1) * θ - θ / 2 := by ring
  have h2 : (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ = (k + 1) * θ + θ / 2 := by push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

/-- `2 sin(θ/2) Σ_(l ≤ i) cos((l+1/2)θ) = sin((i+1)θ)`. -/
private theorem two_sin_half_mul_sum_cos (θ : ℝ) (i : ℕ) :
    2 * Real.sin (θ / 2) * ∑ l ∈ range i, Real.cos ((l + 1 / 2) * θ) =
      Real.sin (i * θ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : ((i : ℝ) + 1 / 2) * θ = i * θ + θ / 2 := by ring
    have h2 : ((i + 1 : ℕ) : ℝ) * θ = i * θ + θ / 2 + θ / 2 := by push_cast; ring
    have key (a : ℝ) :
        Real.sin (a - θ / 2) + 2 * Real.sin (θ / 2) * Real.cos a = Real.sin (a + θ / 2) := by
      rw [Real.sin_sub, Real.sin_add]
      ring
    have h3 := key (i * θ + θ / 2)
    rw [add_sub_cancel_right] at h3
    rw [h1, h2, h3]

/-- The minimum-entry matrix applied to a sine vector, Cao–Fu, proof of Lemma 3.1. -/
private theorem sum_min_mul_sin (q : ℕ) {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0)
    (hc : Real.cos (((q + 1 : ℕ) + 1 / 2) * θ) = 0) (i : ℕ) (hi : i ≤ q) :
    ∑ k ∈ range (q + 1), ((min i k : ℕ) + 1 : ℝ) * Real.sin ((k + 1) * θ) =
      Real.sin ((i + 1) * θ) / (4 * Real.sin (θ / 2) ^ 2) := by
  set c : ℕ → ℝ := fun k => Real.cos ((k + 1 / 2) * θ) with hcdef
  have hstep (a : ℕ) (ha : a ≤ q + 1) :
      2 * Real.sin (θ / 2) *
        ∑ k ∈ range (q + 1), (if a ≤ k then Real.sin ((k + 1) * θ) else 0) = c a := by
    rw [mul_sum]
    have : ∀ k ∈ range (q + 1), 2 * Real.sin (θ / 2) *
        (if a ≤ k then Real.sin ((k + 1) * θ) else 0) =
        (if a ≤ k then c k - c (k + 1) else 0) := fun k _ => by
      split_ifs
      · exact two_sin_half_mul_sin θ k
      · ring
    rw [sum_congr rfl this, sum_range_ite_sub c ha]
    simp only [hcdef, hc, sub_zero]
  have hF : 2 * Real.sin (θ / 2) *
      ∑ k ∈ range (q + 1), ((min i k : ℕ) + 1 : ℝ) * Real.sin ((k + 1) * θ) =
        ∑ l ∈ range (i + 1), c l := by
    induction i with
    | zero =>
      rw [sum_range_one, ← hstep 0 (by lia)]
      congr 1
      exact sum_congr rfl fun k _ => by simp
    | succ i ih =>
      rw [Finset.sum_range_succ c (i + 1), ← ih (by lia), ← hstep (i + 1) (by lia), ← mul_add,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : i + 1 ≤ k
      · rw [ite_eq_left hk, min_eq_left hk, min_eq_left (by lia)]
        push_cast
        ring
      · rw [ite_eq_right hk, min_eq_right (by lia), min_eq_right (by lia)]
        ring
  have hsum := two_sin_half_mul_sum_cos θ (i + 1)
  push_cast at hsum
  have h2 : (2 * Real.sin (θ / 2)) ≠ 0 := mul_ne_zero two_ne_zero hs
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ h2
  calc 2 * Real.sin (θ / 2) * ((∑ k ∈ range (q + 1),
        ((min i k : ℕ) + 1 : ℝ) * Real.sin ((k + 1) * θ)) * (4 * Real.sin (θ / 2) ^ 2))
      = (2 * Real.sin (θ / 2) * ∑ k ∈ range (q + 1),
        ((min i k : ℕ) + 1 : ℝ) * Real.sin ((k + 1) * θ)) * (2 * Real.sin (θ / 2)) *
          (2 * Real.sin (θ / 2)) := by ring
    _ = 2 * Real.sin (θ / 2) * Real.sin ((i + 1) * θ) := by
      rw [hF]
      simp only [hcdef]
      rw [mul_comm (∑ l ∈ range (i + 1), _), hsum]
      ring

/-- The angle `(2m+1)π/(4q+6)` of the `m`-th eigenvalue of the minimum-entry matrix. -/
def spectralAngle (q m : ℕ) : ℝ := (2 * m + 1) * π / (4 * q + 6)

/-- The `m`-th eigenvalue `1/(4 sin^2((2m+1)π/(4q+6)))` of the minimum-entry matrix. -/
def spectralEigenvalue (q m : ℕ) : ℝ := 1 / (4 * Real.sin (spectralAngle q m) ^ 2)

private theorem spectralAngle_pos (q m : ℕ) : 0 < spectralAngle q m := by
  unfold spectralAngle
  have := Real.pi_pos
  positivity

private theorem spectralAngle_lt {q m : ℕ} (hm : m ≤ q) : spectralAngle q m < π / 2 := by
  unfold spectralAngle
  have := Real.pi_pos
  have hm' : (m : ℝ) ≤ q := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private theorem sin_spectralAngle_pos {q m : ℕ} (hm : m ≤ q) :
    0 < Real.sin (spectralAngle q m) :=
  Real.sin_pos_of_pos_of_lt_pi (spectralAngle_pos q m)
    (by linarith [spectralAngle_lt hm, Real.pi_pos])

/-- The transfer matrix and its sine eigenvectors. -/
private theorem transferMatrix_mul_sine (q : ℕ) (m i : Fin (q + 1)) :
    ∑ k : Fin (q + 1), (min i.val k.val + 1 : ℝ) *
        Real.sin ((k.val + 1) * (2 * spectralAngle q m)) =
      spectralEigenvalue q m * Real.sin ((i.val + 1) * (2 * spectralAngle q m)) := by
  have hs : Real.sin (2 * spectralAngle q m / 2) ≠ 0 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (sin_spectralAngle_pos (Nat.lt_succ_iff.mp m.isLt)).ne'
  have hc : Real.cos (((q + 1 : ℕ) + 1 / 2) * (2 * spectralAngle q m)) = 0 := by
    have h : (((q + 1 : ℕ) : ℝ) + 1 / 2) * (2 * spectralAngle q m) =
        ((m : ℕ) : ℝ) * π + π / 2 := by
      unfold spectralAngle
      field_simp
      push_cast
      ring
    rw [h, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have h := sum_min_mul_sin q hs hc i.val (Nat.lt_succ_iff.mp i.isLt)
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((min i.val k : ℕ) + 1 : ℝ) * Real.sin ((k + 1) * (2 * spectralAngle q m))),
    h, mul_div_cancel_left₀ _ two_ne_zero, spectralEigenvalue]
  ring

/-- Distinct indices give distinct eigenvalues. -/
private theorem spectralEigenvalue_injective {q m m' : ℕ} (hm : m ≤ q) (hm' : m' ≤ q)
    (h : spectralEigenvalue q m = spectralEigenvalue q m') : m = m' := by
  have hs := sin_spectralAngle_pos hm
  have hs' := sin_spectralAngle_pos hm'
  unfold spectralEigenvalue at h
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h
  have h2 : Real.sin (spectralAngle q m') = Real.sin (spectralAngle q m) := by
    exact (pow_left_inj₀ hs'.le hs.le two_ne_zero).mp (by linarith)
  have hpi := Real.pi_pos
  have hmem (k : ℕ) (hk : k ≤ q) : spectralAngle q k ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [spectralAngle_pos q k], (spectralAngle_lt hk).le⟩
  have := Real.injOn_sin (hmem m' hm') (hmem m hm) h2
  unfold spectralAngle at this
  rw [div_left_inj₀ (by positivity), mul_left_inj' hpi.ne'] at this
  exact_mod_cast (by linarith : (m : ℝ) = m')

/-- Cao–Fu, equation (eq:trace-spectrum): the transfer trace is the power sum of the
eigenvalues `1/(4 sin^2((2m+1)π/(4q+6)))`, `0 ≤ m ≤ q`, of the minimum-entry matrix. -/
theorem transferTrace_eq_sum_spectralEigenvalue_pow (r q : ℕ) :
    transferTrace r q = ∑ m ∈ range (q + 1), spectralEigenvalue q m ^ r := by
  let K : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
    Matrix.of fun i j => (min i.val j.val + 1 : ℝ)
  let V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
    Matrix.of fun i m => Real.sin ((i.val + 1) * (2 * spectralAngle q m.val))
  let lam : Fin (q + 1) → ℝ := fun m => spectralEigenvalue q m.val
  have hKV : K * V = V * Matrix.diagonal lam := by
    ext i m
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, K, V, Matrix.of_apply, lam]
    rw [transferMatrix_mul_sine q m i]
    ring
  have hKt : Kᵀ = K := by
    ext i j
    simp [K, min_comm]
  have hG : Matrix.diagonal lam * (Vᵀ * V) = (Vᵀ * V) * Matrix.diagonal lam := by
    calc Matrix.diagonal lam * (Vᵀ * V) = (V * Matrix.diagonal lam)ᵀ * V := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (K * V)ᵀ * V := by rw [hKV]
      _ = Vᵀ * (K * V) := by rw [Matrix.transpose_mul, hKt, Matrix.mul_assoc]
      _ = _ := by rw [hKV, Matrix.mul_assoc]
  have hoff (m m' : Fin (q + 1)) (h : m ≠ m') : (Vᵀ * V) m m' = 0 := by
    have hmm := congrFun (congrFun hG m) m'
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hmm
    have hne : lam m ≠ lam m' := fun e => h (Fin.ext (spectralEigenvalue_injective
      (Nat.lt_succ_iff.mp m.isLt) (Nat.lt_succ_iff.mp m'.isLt) e))
    have h0 : (lam m - lam m') * (Vᵀ * V) m m' = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  have hdiag (m : Fin (q + 1)) : 0 < (Vᵀ * V) m m := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hpos : 0 < V 0 m * V 0 m := by
      have ha := spectralAngle_lt (Nat.lt_succ_iff.mp m.isLt)
      have hs : 0 < Real.sin ((((0 : Fin (q + 1)) : ℕ) + 1) * (2 * spectralAngle q m.val)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have := spectralAngle_pos q m.val
          simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
          linarith
        · simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
          linarith
      exact mul_pos hs hs
    exact hpos.trans_le (Finset.single_le_sum (f := fun i => V i m * V i m)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ 0))
  have hGd : Vᵀ * V = Matrix.diagonal (fun m => (Vᵀ * V) m m) := by
    ext m m'
    by_cases h : m = m'
    · subst h
      simp
    · rw [hoff m m' h, Matrix.diagonal_apply_ne _ h]
  have hdet : IsUnit V.det := by
    have h := congrArg Matrix.det hGd
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at h
    exact (Finset.prod_pos fun m _ => hdiag m).ne' h.symm
  have hpow : K ^ r * V = V * Matrix.diagonal lam ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Matrix.mul_assoc, hKV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hK : K ^ r = V * Matrix.diagonal lam ^ r * V⁻¹ := by
    calc K ^ r = K ^ r * V * V⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = _ := by rw [hpow]
  change Matrix.trace (K ^ r) = _
  rw [hK, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.diagonal_pow, Matrix.trace_diagonal,
    ← Fin.sum_univ_eq_sum_range (fun m => spectralEigenvalue q m ^ r)]
  rfl

-- ## The dominant eigenvalue

private theorem spectralEigenvalue_pos {q m : ℕ} (hm : m ≤ q) : 0 < spectralEigenvalue q m := by
  have := sin_spectralAngle_pos hm
  unfold spectralEigenvalue
  positivity

private theorem spectralAngle_zero (q : ℕ) : spectralAngle q 0 = π / (4 * q + 6) := by
  simp [spectralAngle]

/-- Telescoping bound for the odd inverse squares `Σ_(m<q) 1/(2m+3)^2 ≤ 1/4`. -/
private theorem sum_inv_odd_sq_le (q : ℕ) :
    ∑ m ∈ range q, 1 / (2 * (m : ℝ) + 3) ^ 2 ≤ 1 / 4 - 1 / (4 * ((q : ℝ) + 1)) := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [sum_range_succ]
    have h : 1 / (2 * (q : ℝ) + 3) ^ 2 ≤
        1 / (4 * ((q : ℝ) + 1)) - 1 / (4 * (((q + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Each subdominant eigenvalue is at most `Λ_q π^2/(4(2m+3)^2)`, by the sine chord bound. -/
private theorem spectralEigenvalue_succ_le {q m : ℕ} (hm : m + 1 ≤ q) :
    spectralEigenvalue q (m + 1) ≤
      spectralEigenvalue q 0 * (π ^ 2 / (4 * (2 * (m : ℝ) + 3) ^ 2)) := by
  have hpi := Real.pi_pos
  set θ := spectralAngle q 0 with hθdef
  have hθ : spectralAngle q (m + 1) = (2 * (m : ℝ) + 3) * θ := by
    simp only [hθdef, spectralAngle]
    push_cast
    ring
  have hθpos : 0 < θ := spectralAngle_pos q 0
  have hs0 : 0 < Real.sin θ := sin_spectralAngle_pos (Nat.zero_le q)
  have hsm : 0 < Real.sin ((2 * (m : ℝ) + 3) * θ) := hθ ▸ sin_spectralAngle_pos hm
  have hjordan : 2 / π * ((2 * (m : ℝ) + 3) * θ) ≤ Real.sin ((2 * (m : ℝ) + 3) * θ) :=
    Real.mul_le_sin (by positivity) (by rw [← hθ]; exact (spectralAngle_lt hm).le)
  have hsin : Real.sin θ ≤ θ := Real.sin_le hθpos.le
  have h1 : 2 * (2 * (m : ℝ) + 3) * Real.sin θ ≤ π * Real.sin ((2 * (m : ℝ) + 3) * θ) := by
    have := mul_le_mul_of_nonneg_left hjordan hpi.le
    rw [← mul_assoc, mul_div_cancel₀ _ hpi.ne'] at this
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  unfold spectralEigenvalue
  rw [hθ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Cao–Fu, equation (wh:spectral-error): `0 ≤ tr(K_(q+1)^r) - Λ_q^r ≤ 2·3^(-r) Λ_q^r`,
where `Λ_q = spectralEigenvalue q 0` is the largest eigenvalue. -/
theorem transferTrace_sub_dominant_le (r q : ℕ) (hr : 1 ≤ r) :
    spectralEigenvalue q 0 ^ r ≤ transferTrace r q ∧
      transferTrace r q - spectralEigenvalue q 0 ^ r ≤
        2 * (1 / 3) ^ r * spectralEigenvalue q 0 ^ r := by
  have hpi := Real.pi_pos
  have hpi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  rw [transferTrace_eq_sum_spectralEigenvalue_pow, sum_range_succ']
  have hnn : ∀ m ∈ range q, 0 ≤ spectralEigenvalue q (m + 1) ^ r := fun m hm =>
    pow_nonneg (spectralEigenvalue_pos (by have := mem_range.mp hm; lia)).le r
  refine ⟨by linarith [sum_nonneg hnn], ?_⟩
  rw [add_sub_cancel_right]
  set L := spectralEigenvalue q 0 with hLdef
  have hL : 0 < L := spectralEigenvalue_pos (Nat.zero_le q)
  have hterm : ∀ m ∈ range q, spectralEigenvalue q (m + 1) ^ r ≤
      L ^ r * (π ^ 2 / 36) ^ r * (9 * (1 / (2 * (m : ℝ) + 3) ^ 2)) := by
    intro m hm
    have hm' := mem_range.mp hm
    have hc : (9 : ℝ) ≤ (2 * (m : ℝ) + 3) ^ 2 := by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hq : 9 / (2 * (m : ℝ) + 3) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hc
    calc spectralEigenvalue q (m + 1) ^ r
        ≤ (L * (π ^ 2 / (4 * (2 * (m : ℝ) + 3) ^ 2))) ^ r :=
          pow_le_pow_left₀ (spectralEigenvalue_pos (by lia)).le
            (spectralEigenvalue_succ_le (by lia)) r
      _ = L ^ r * (π ^ 2 / 36) ^ r * (9 / (2 * (m : ℝ) + 3) ^ 2) ^ r := by
          rw [← mul_pow, ← mul_pow, mul_assoc]
          congr 2
          field_simp
          ring
      _ ≤ L ^ r * (π ^ 2 / 36) ^ r * (9 / (2 * (m : ℝ) + 3) ^ 2) := by
          gcongr
          exact pow_le_of_le_one (by positivity) hq (by lia)
      _ = _ := by ring
  have hsum := sum_le_sum hterm
  rw [← mul_sum] at hsum
  have hodd := sum_inv_odd_sq_le q
  have hodd' : ∑ m ∈ range q, 9 * (1 / (2 * (m : ℝ) + 3) ^ 2) ≤ 9 / 4 := by
    rw [← mul_sum]
    have : 0 ≤ 1 / (4 * ((q : ℝ) + 1)) := by positivity
    linarith
  have hpow : (π ^ 2 / 36) ^ r ≤ π ^ 2 / 12 * (1 / 3) ^ r := by
    rw [show π ^ 2 / 36 = π ^ 2 / 12 * (1 / 3) by ring, mul_pow]
    gcongr
    exact pow_le_of_le_one (by positivity) (by linarith) (by lia)
  calc ∑ m ∈ range q, spectralEigenvalue q (m + 1) ^ r
      ≤ L ^ r * (π ^ 2 / 36) ^ r * (9 / 4) := hsum.trans (by gcongr)
    _ ≤ L ^ r * (π ^ 2 / 12 * (1 / 3) ^ r) * (9 / 4) := by gcongr
    _ ≤ 2 * (1 / 3) ^ r * L ^ r := by
        have : 0 ≤ L ^ r * (1 / 3) ^ r := by positivity
        nlinarith

/-- `sin(s+d) sin(s-d) = sin^2 s - sin^2 d`. -/
private theorem sin_add_mul_sin_sub (s d : ℝ) :
    Real.sin (s + d) * Real.sin (s - d) = Real.sin s ^ 2 - Real.sin d ^ 2 := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (Real.sin s ^ 2) * Real.sin_sq_add_cos_sq d -
    (Real.sin d ^ 2) * Real.sin_sq_add_cos_sq s

/-- The cubic lower bound gives `sin u ≥ 5u/6` on `[0,1]`. -/
private theorem five_sixths_mul_le_sin {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    5 / 6 * u ≤ Real.sin u := by
  have := Real.sin_ge_sub_cube hu
  have h2 : u ^ 2 ≤ 1 := by nlinarith
  have h3 : u ^ 3 ≤ u := by nlinarith
  linarith

/-- Log-concavity of the dominant eigenvalue in sine form:
`sin^2(π/(4q+10)) ≤ sin(π/(4q+6)) sin(π/(4q+14))`. -/
private theorem sin_sq_le_sin_mul_sin (q : ℕ) :
    Real.sin (π / (4 * q + 10)) ^ 2 ≤
      Real.sin (π / (4 * q + 6)) * Real.sin (π / (4 * q + 14)) := by
  have hpi := Real.pi_pos
  have hpi4 : π ≤ 3.15 := Real.pi_lt_d2.le
  set N : ℝ := 4 * q + 10 with hN
  have hN10 : 10 ≤ N := by rw [hN]; linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]
  rw [show (4 * (q : ℝ) + 6) = N - 4 by rw [hN]; ring,
    show (4 * (q : ℝ) + 14) = N + 4 by rw [hN]; ring]
  set x := π / (N - 4) with hx
  set y := π / N with hy
  set z := π / (N + 4) with hz
  set s := (x + z) / 2 with hs
  set d := (x - z) / 2 with hd
  have hxz : Real.sin x * Real.sin z = Real.sin s ^ 2 - Real.sin d ^ 2 := by
    rw [← sin_add_mul_sin_sub]
    congr 2 <;> ring
  have hsy := sin_add_mul_sin_sub s y
  have hd0 : 0 ≤ d := by
    rw [hd, hx, hz]
    have : π / (N + 4) ≤ π / (N - 4) :=
      div_le_div_of_nonneg_left hpi.le (by linarith) (by linarith)
    linarith
  have hsy0 : 0 ≤ s - y := by
    have e : s - y = 16 * π / (N * ((N - 4) * (N + 4))) := by
      rw [hs, hx, hy, hz]
      field_simp [show N - 4 ≠ 0 by linarith]
      ring
    rw [e]
    have : 0 < N - 4 := by linarith
    positivity
  have hsy1 : s + y ≤ 1 := by
    have hx6 : x ≤ π / 6 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
    have hzx : z ≤ x := div_le_div_of_nonneg_left hpi.le (by linarith) (by linarith)
    have hy10 : y ≤ π / 10 := div_le_div_of_nonneg_left hpi.le (by norm_num) hN10
    rw [hs]
    norm_num at hpi4
    linarith
  have hkey : 36 / 25 * d ^ 2 ≤ (s + y) * (s - y) := by
    have e : (s + y) * (s - y) - 36 / 25 * d ^ 2 =
        π ^ 2 * (224 * N ^ 2 - 6400) / (25 * N ^ 2 * ((N - 4) * (N + 4)) ^ 2) := by
      rw [hs, hd, hx, hy, hz]
      field_simp [show N - 4 ≠ 0 by linarith]
      ring
    have : 0 ≤ π ^ 2 * (224 * N ^ 2 - 6400) / (25 * N ^ 2 * ((N - 4) * (N + 4)) ^ 2) := by
      apply div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by positivity)
    linarith
  have hy0 : 0 ≤ y := by positivity
  have h1 := five_sixths_mul_le_sin (by linarith) hsy1
  have h2 := five_sixths_mul_le_sin hsy0 (by linarith)
  have h3 : Real.sin d ^ 2 ≤ d ^ 2 := Real.sin_sq_le_sq
  have h4 : 25 / 36 * ((s + y) * (s - y)) ≤ Real.sin (s + y) * Real.sin (s - y) := by
    have := mul_le_mul h1 h2 (by linarith) (by linarith)
    linarith
  linarith

/-- Cao–Fu, equation (wh:lambda-derivatives), discrete form: the dominant eigenvalues
are log-concave, `Λ_q Λ_(q+2) ≤ Λ_(q+1)^2`. -/
theorem spectralEigenvalue_mul_le_sq (q : ℕ) :
    spectralEigenvalue q 0 * spectralEigenvalue (q + 2) 0 ≤ spectralEigenvalue (q + 1) 0 ^ 2 := by
  have h := sin_sq_le_sin_mul_sin q
  have hx := sin_spectralAngle_pos (Nat.zero_le q)
  have hz := sin_spectralAngle_pos (Nat.zero_le (q + 2))
  have hy := sin_spectralAngle_pos (Nat.zero_le (q + 1))
  simp only [spectralAngle_zero] at hx hy hz
  unfold spectralEigenvalue
  simp only [spectralAngle_zero]
  push_cast at hx hy hz ⊢
  simp only [show 4 * ((q : ℝ) + 1) + 6 = 4 * q + 10 by ring,
    show 4 * ((q : ℝ) + 2) + 6 = 4 * q + 14 by ring] at hy hz ⊢
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- The chord bound for the concave sine: `(b/a) sin a ≤ sin b` for `0 < b ≤ a ≤ π`. -/
private theorem div_mul_sin_le_sin {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ π) :
    b / a * Real.sin a ≤ Real.sin b := by
  have ha0 : 0 < a := hb.trans_le hba
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)
    (show a ∈ Set.Icc 0 π from ⟨ha0.le, ha⟩)
    (show 0 ≤ 1 - b / a by rw [sub_nonneg, div_le_one ha0]; exact hba)
    (show 0 ≤ b / a by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  rwa [div_mul_cancel₀ b ha0.ne'] at h

/-- The right-neighbour ratio at the interior node: with `β = 1 - 1/((2j+3)(j+2))`,
`Λ_(j+1) (j+1)^2 ≤ β^2 Λ_j (j+2)^2`. -/
private theorem dominant_ratio_succ_le (j : ℕ) :
    spectralEigenvalue (j + 1) 0 * ((j : ℝ) + 1) ^ 2 ≤
      (1 - 1 / ((2 * (j : ℝ) + 3) * (j + 2))) ^ 2 *
        (spectralEigenvalue j 0 * ((j : ℝ) + 2) ^ 2) := by
  have hpi := Real.pi_pos
  have ha := sin_spectralAngle_pos (Nat.zero_le j)
  have hb := sin_spectralAngle_pos (Nat.zero_le (j + 1))
  simp only [spectralAngle_zero] at ha hb
  push_cast at hb
  rw [show 4 * ((j : ℝ) + 1) + 6 = 4 * j + 10 by ring] at hb
  have hchord := div_mul_sin_le_sin (a := π / (4 * j + 6)) (b := π / (4 * j + 10))
    (by positivity) (div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith))
    (div_le_self hpi.le (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]))
  have hratio : π / (4 * (j : ℝ) + 10) / (π / (4 * j + 6)) = (2 * j + 3) / (2 * j + 5) := by
    field_simp
    ring
  rw [hratio] at hchord
  have hkey : ((j : ℝ) + 1) * Real.sin (π / (4 * j + 6)) ≤
      (1 - 1 / ((2 * (j : ℝ) + 3) * (j + 2))) * ((j + 2) * Real.sin (π / (4 * j + 10))) := by
    have e : (1 - 1 / ((2 * (j : ℝ) + 3) * (j + 2))) * (j + 2) =
        (j + 1) * ((2 * j + 5) / (2 * j + 3)) := by
      field_simp
      ring
    rw [← mul_assoc, e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hchord
    linarith
  have hβ : 0 ≤ 1 - 1 / ((2 * (j : ℝ) + 3) * (j + 2)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  unfold spectralEigenvalue
  simp only [spectralAngle_zero]
  push_cast
  rw [show 4 * ((j : ℝ) + 1) + 6 = 4 * j + 10 by ring]
  rw [show (1 - 1 / ((2 * (j : ℝ) + 3) * (j + 2))) ^ 2 *
      (1 / (4 * Real.sin (π / (4 * j + 6)) ^ 2) * ((j : ℝ) + 2) ^ 2) =
      (1 - 1 / ((2 * (j : ℝ) + 3) * (j + 2))) ^ 2 * ((j : ℝ) + 2) ^ 2 /
        (4 * Real.sin (π / (4 * j + 6)) ^ 2) by ring, one_div_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) hkey 2
  nlinarith

/-- The rational inequality behind `dominant_ratio_pred_le`, with `π` replaced by
`3.14` on the left and `3.15` on the right; the numerator has positive coefficients. -/
private theorem ratio_pred_rational (k : ℝ) (hk : 0 ≤ k) :
    (k + 3) * (1 / (4 * k + 10) - (314 / 100) ^ 2 / (6 * (4 * k + 10) ^ 3) +
        (314 / 100) ^ 4 / (100 * (4 * k + 10) ^ 5)) ≤
      (1 - 2 / (5 * (k + 2) * (k + 3))) * ((k + 2) *
        (1 / (4 * k + 6) - (315 / 100) ^ 2 / (6 * (4 * k + 6) ^ 3))) := by
  rw [← sub_nonneg]
  have e : (1 - 2 / (5 * (k + 2) * (k + 3))) * ((k + 2) *
        (1 / (4 * k + 6) - (315 / 100) ^ 2 / (6 * (4 * k + 6) ^ 3))) -
      (k + 3) * (1 / (4 * k + 10) - (314 / 100) ^ 2 / (6 * (4 * k + 10) ^ 3) +
        (314 / 100) ^ 4 / (100 * (4 * k + 10) ^ 5)) =
      (381484000000 * k ^ 7 + 6079202000000 * k ^ 6 + 39924254243176 * k ^ 5 +
        139234196553348 * k ^ 4 + 275164302645774 * k ^ 3 + 300805613892975 * k ^ 2 +
        159214644572256 * k + 26123729136471) /
      (60000000000 * (k + 3) * (2 * k + 3) ^ 3 * (2 * k + 5) ^ 5) := by
    field_simp
    ring
  rw [e]
  positivity

/-- The left-neighbour ratio at the interior node: with `α = 1 - 2/(5(k+2)(k+3))`,
`Λ_k (k+3)^2 ≤ α^2 Λ_(k+1) (k+2)^2`. This is the sharp step of Cao–Fu, Lemma 4.2. -/
private theorem dominant_ratio_pred_le (k : ℕ) :
    spectralEigenvalue k 0 * ((k : ℝ) + 3) ^ 2 ≤
      (1 - 2 / (5 * ((k : ℝ) + 2) * (k + 3))) ^ 2 *
        (spectralEigenvalue (k + 1) 0 * ((k : ℝ) + 2) ^ 2) := by
  have hpi := Real.pi_pos
  have hpilo : (314 / 100 : ℝ) < π := by
    have h := Real.pi_gt_d2
    norm_num at h ⊢
    exact h
  have hpihi : π < (315 / 100 : ℝ) := by
    have h := Real.pi_lt_d2
    norm_num at h ⊢
    exact h
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  set A : ℝ := 4 * k + 10 with hA
  set B : ℝ := 4 * k + 6 with hB
  have hA10 : 10 ≤ A := by rw [hA]; linarith
  have hB6 : 6 ≤ B := by rw [hB]; linarith
  have hsa := sin_spectralAngle_pos (Nat.zero_le (k + 1))
  have hsb := sin_spectralAngle_pos (Nat.zero_le k)
  simp only [spectralAngle_zero] at hsa hsb
  push_cast at hsa
  rw [show 4 * ((k : ℝ) + 1) + 6 = A by rw [hA]; ring] at hsa
  set α : ℝ := 1 - 2 / (5 * ((k : ℝ) + 2) * (k + 3)) with hα
  have hα0 : 0 ≤ α := by
    rw [hα, sub_nonneg, div_le_one (by positivity)]
    nlinarith
  -- upper bound for `sin(π/A)` and lower bound for `sin(π/B)`
  have hupper : Real.sin (π / A) ≤ π / A - (π / A) ^ 3 / 6 + (π / A) ^ 5 / 100 := by
    have h1 : |π / A| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith
    have h := Real.sin_bound h1
    rw [abs_of_pos (by positivity : 0 < π / A)] at h
    linarith [le_abs_self (Real.sin (π / A) - (π / A - (π / A) ^ 3 / 6))]
  have hlower : π / B - (π / B) ^ 3 / 6 ≤ Real.sin (π / B) :=
    Real.sin_ge_sub_cube (by positivity)
  -- monotonicity in `π`
  have hL : π / A - (π / A) ^ 3 / 6 + (π / A) ^ 5 / 100 ≤
      π * (1 / A - (314 / 100) ^ 2 / (6 * A ^ 3) + (314 / 100) ^ 4 / (100 * A ^ 5)) := by
    have e : π / A - (π / A) ^ 3 / 6 + (π / A) ^ 5 / 100 =
        π * (1 / A - π ^ 2 / (6 * A ^ 3) + π ^ 4 / (100 * A ^ 5)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hpi.le
    have hp : (314 / 100 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hpilo.le 2
    have hp' : π ^ 2 ≤ 10 := by nlinarith
    have hA2 : 100 ≤ A ^ 2 := by nlinarith
    rw [← sub_nonneg]
    have e2 : 1 / A - (314 / 100) ^ 2 / (6 * A ^ 3) + (314 / 100) ^ 4 / (100 * A ^ 5) -
        (1 / A - π ^ 2 / (6 * A ^ 3) + π ^ 4 / (100 * A ^ 5)) =
        (π ^ 2 - (314 / 100) ^ 2) * (100 * A ^ 2 - 6 * (π ^ 2 + (314 / 100) ^ 2)) /
          (600 * A ^ 5) := by
      field_simp
      ring
    rw [e2]
    apply div_nonneg (mul_nonneg (sub_nonneg.mpr hp) (by nlinarith)) (by positivity)
  have hR : π * (1 / B - (315 / 100) ^ 2 / (6 * B ^ 3)) ≤ π / B - (π / B) ^ 3 / 6 := by
    have e : π / B - (π / B) ^ 3 / 6 = π * (1 / B - π ^ 2 / (6 * B ^ 3)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hpi.le
    have hp : π ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hpi.le hpihi.le 2
    gcongr
  have hrat := ratio_pred_rational k hk
  rw [← hA, ← hB] at hrat
  have hkey : ((k : ℝ) + 3) * Real.sin (π / A) ≤ α * (((k : ℝ) + 2) * Real.sin (π / B)) := by
    calc ((k : ℝ) + 3) * Real.sin (π / A)
        ≤ ((k : ℝ) + 3) * (π * (1 / A - (314 / 100) ^ 2 / (6 * A ^ 3) +
            (314 / 100) ^ 4 / (100 * A ^ 5))) := by
          apply mul_le_mul_of_nonneg_left (hupper.trans hL) (by positivity)
      _ = π * (((k : ℝ) + 3) * (1 / A - (314 / 100) ^ 2 / (6 * A ^ 3) +
            (314 / 100) ^ 4 / (100 * A ^ 5))) := by ring
      _ ≤ π * (α * (((k : ℝ) + 2) * (1 / B - (315 / 100) ^ 2 / (6 * B ^ 3)))) :=
          mul_le_mul_of_nonneg_left hrat hpi.le
      _ = α * (((k : ℝ) + 2) * (π * (1 / B - (315 / 100) ^ 2 / (6 * B ^ 3)))) := by ring
      _ ≤ α * (((k : ℝ) + 2) * Real.sin (π / B)) := by
          gcongr
          exact hR.trans hlower
  unfold spectralEigenvalue
  simp only [spectralAngle_zero]
  push_cast
  rw [show 4 * ((k : ℝ) + 1) + 6 = A by rw [hA]; ring, show 4 * (k : ℝ) + 6 = B by rw [hB]]
  rw [show α ^ 2 * (1 / (4 * Real.sin (π / A) ^ 2) * ((k : ℝ) + 2) ^ 2) =
      α ^ 2 * ((k : ℝ) + 2) ^ 2 / (4 * Real.sin (π / A) ^ 2) by ring, one_div_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) hkey 2
  nlinarith

-- ## Lemma 4.2

/-- `(1-c)^N ≤ exp(-M)` whenever `M ≤ cN`. -/
private theorem one_sub_pow_le_exp {c : ℝ} (hc1 : c ≤ 1) {N : ℕ} {M : ℝ}
    (hM : M ≤ c * N) : (1 - c) ^ N ≤ Real.exp (-M) := by
  calc (1 - c) ^ N ≤ Real.exp (-c) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) N
    _ = Real.exp (-(c * N)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (by linarith)

private theorem exp_neg_four_fifths_le : Real.exp (-(4 / 5)) ≤ 12 / 25 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

/-- For a positive log-concave sequence the ratios `w(b+1)/w(b)` decrease. -/
private theorem ratio_antitone {w : ℕ → ℝ} (hpos : ∀ q, 0 < w q)
    (hlc : ∀ q, w q * w (q + 2) ≤ w (q + 1) ^ 2) {a b : ℕ} (hab : a ≤ b) :
    w (b + 1) * w a ≤ w (a + 1) * w b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have h2 : w (b + 1 + 1) * w a * w b ≤ w (a + 1) * w (b + 1) * w b := by
      calc w (b + 1 + 1) * w a * w b = (w b * w (b + 2)) * w a := by ring
        _ ≤ w (b + 1) ^ 2 * w a := mul_le_mul_of_nonneg_right (hlc b) (hpos a).le
        _ = w (b + 1) * (w (b + 1) * w a) := by ring
        _ ≤ w (b + 1) * (w (a + 1) * w b) :=
            mul_le_mul_of_nonneg_left ih (hpos _).le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (hpos b)

/-- A finite alternating sum of increasing nonnegative terms, read from its last term,
lies between zero and that last term. -/
private theorem alternating_sum_monotone (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) (m : ℕ)
    (hmono : ∀ q < m, g q ≤ g (q + 1)) :
    0 ≤ (-1) ^ (m + 1) * ∑ q ∈ range m, (-1) ^ q * g q ∧
      (-1) ^ (m + 1) * ∑ q ∈ range m, (-1) ^ q * g q ≤ g (m - 1) := by
  induction m with
  | zero => simp [hg0 0]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hmono q (by lia))
    have hm : g (m - 1) ≤ g m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        exact le_rfl
      · have := hmono (m - 1) (by lia)
        rwa [Nat.sub_add_cancel h] at this
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have e : (-1 : ℝ) ^ (m + 1 + 1) * ∑ q ∈ range (m + 1), (-1) ^ q * g q =
        g m - (-1) ^ (m + 1) * ∑ q ∈ range m, (-1) ^ q * g q := by
      rw [sum_range_succ]
      linear_combination (g m) * hsq
    rw [e, Nat.add_sub_cancel]
    constructor <;> linarith

/-- Two-sided geometric control of a positive log-concave sequence peaking at `j`: the
alternating sum is dominated by its `j`-th term, as in the proof of Cao–Fu, Lemma 4.2. -/
private theorem logConcave_bounds {w : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j) (hwpos : ∀ q, 0 < w q)
    (hlc : ∀ q, w q * w (q + 2) ≤ w (q + 1) ^ 2) (hwsum : Summable w)
    (hright : w (j + 1) ≤ 12 / 25 * w j) (hleft : w (j - 1) ≤ 12 / 25 * w j)
    (hw0 : w 0 = 1) :
    25 / 12 ≤ w j ∧ ∑' q, w q ≤ 3 * w j ∧
      1 / 25 * w j ≤ (-1) ^ j * ∑' q, (-1 : ℝ) ^ q * w q := by
  -- geometric decay on both sides of `j`
  have hstep_right (i : ℕ) : w (j + i + 1) ≤ 12 / 25 * w (j + i) := by
    have h := ratio_antitone hwpos hlc (a := j) (b := j + i) (by lia)
    have h' : w (j + i + 1) * w j ≤ 12 / 25 * w (j + i) * w j := by
      calc w (j + i + 1) * w j ≤ w (j + 1) * w (j + i) := h
        _ ≤ 12 / 25 * w j * w (j + i) := mul_le_mul_of_nonneg_right hright (hwpos _).le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' (hwpos j)
  have hgeo_right (i : ℕ) : w (j + i) ≤ (12 / 25) ^ i * w j := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc w (j + (i + 1)) = w (j + i + 1) := rfl
        _ ≤ 12 / 25 * w (j + i) := hstep_right i
        _ ≤ 12 / 25 * ((12 / 25) ^ i * w j) := by gcongr
        _ = _ := by ring
  have hstep_left (q : ℕ) (hq : q < j) : w q ≤ 12 / 25 * w (q + 1) := by
    have h := ratio_antitone hwpos hlc (a := q) (b := j - 1) (by lia)
    rw [Nat.sub_add_cancel hj] at h
    have h' : w q * w j ≤ 12 / 25 * w (q + 1) * w j := by
      calc w q * w j = w j * w q := by ring
        _ ≤ w (q + 1) * w (j - 1) := h
        _ ≤ w (q + 1) * (12 / 25 * w j) := mul_le_mul_of_nonneg_left hleft (hwpos _).le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' (hwpos j)
  have hmono_left (q : ℕ) (hq : q < j) : w q ≤ w (q + 1) := by
    have := hstep_left q hq
    have := hwpos (q + 1)
    linarith
  have hwj : 25 / 12 ≤ w j := by
    have hup : ∀ q, q ≤ j - 1 → w 0 ≤ w q := by
      intro q hq
      induction q with
      | zero => exact le_rfl
      | succ q ih => exact (ih (by lia)).trans (hmono_left q (by lia))
    have := hup (j - 1) le_rfl
    rw [hw0] at this
    linarith
  have hwsum' : Summable (fun q => (-1 : ℝ) ^ q * w q) :=
    hwsum.of_norm_bounded (fun q => by simp [abs_of_pos (hwpos q)])
  -- the total of the approximating terms
  have hwtot : ∑' q, w q ≤ 3 * w j := by
    rw [← hwsum.sum_add_tsum_nat_add j]
    have hhead : ∀ m ≤ j, ∑ q ∈ range m, w q ≤ 12 / 13 * w m := by
      intro m hm
      induction m with
      | zero =>
        rw [range_zero, sum_empty]
        have := hwpos 0
        linarith
      | succ m ih =>
        rw [sum_range_succ]
        have := ih (by lia)
        have := hstep_left m (by lia)
        linarith
    have htail : ∑' i, w (i + j) ≤ 25 / 13 * w j := by
      have hg : Summable (fun i : ℕ => (12 / 25 : ℝ) ^ i * w j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
      calc ∑' i, w (i + j) ≤ ∑' i : ℕ, (12 / 25 : ℝ) ^ i * w j :=
            ((summable_nat_add_iff j).mpr hwsum).tsum_le_tsum
              (fun i => by rw [add_comm]; exact hgeo_right i) hg
        _ = 25 / 13 * w j := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
    have := hhead j le_rfl
    linarith
  -- the alternating sum of the approximating terms
  have halt : 1 / 25 * w j ≤ (-1) ^ j * ∑' q, (-1 : ℝ) ^ q * w q := by
    rw [← hwsum'.sum_add_tsum_nat_add j]
    obtain ⟨hL0, hL1⟩ := alternating_sum_monotone w (fun q => (hwpos q).le) j hmono_left
    have htail := (summable_nat_add_iff j).mpr hwsum'
    rw [htail.tsum_eq_zero_add]
    set f : ℕ → ℝ := fun i => w (i + 1 + j) with hf
    have hfanti : Antitone f := antitone_nat_of_succ_le fun i => by
      simp only [hf]
      have := hstep_right (i + 1)
      have := hwpos (j + (i + 1))
      rw [show i + 1 + 1 + j = j + (i + 1) + 1 by ring, show i + 1 + j = j + (i + 1) by ring]
      linarith
    have hfsum : Summable f := by
      simp only [hf]
      exact (summable_nat_add_iff (1 + j)).mpr hwsum |>.congr fun i => by
        rw [show i + (1 + j) = i + 1 + j by ring]
    have hR := alternating_series_error_bound f hfanti hfsum 0
    simp only [range_zero, sum_empty, sub_zero, hf, zero_add] at hR
    have heq : ∑' i, (-1 : ℝ) ^ (i + 1 + j) * w (i + 1 + j) =
        -((-1) ^ j * ∑' i, (-1 : ℝ) ^ i * w (i + 1 + j)) := by
      rw [← tsum_mul_left, ← tsum_neg]
      congr 1
      ext i
      ring
    rw [zero_add, heq]
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hR' := abs_le.mp hR
    have e1 : (-1 : ℝ) ^ j * (∑ q ∈ range j, (-1) ^ q * w q +
        ((-1) ^ j * w j + -((-1) ^ j * ∑' i, (-1) ^ i * w (i + 1 + j)))) =
        -((-1) ^ (j + 1) * ∑ q ∈ range j, (-1) ^ q * w q) + w j -
          ∑' i, (-1 : ℝ) ^ i * w (i + 1 + j) := by
      linear_combination (w j - ∑' i, (-1 : ℝ) ^ i * w (i + 1 + j)) * hsq
    rw [e1]
    obtain ⟨_, hR2⟩ := hR'
    rw [add_comm 1 j] at hR2
    linarith
  exact ⟨hwj, hwtot, halt⟩

/-- The interior comparison point `((j+1)/(j+2))^(2r)` is at most `1/25`. -/
private theorem interior_point_le {n j : ℕ} (hj : 1 ≤ j) (hr : (j + 1) * (j + 2) ≤ n + 2) :
    (((j : ℝ) + 1) / (j + 2)) ^ (2 * (n + 2)) ≤ 1 / 25 := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hrR : ((j : ℝ) + 1) * (j + 2) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hr
  have h1 : ((j : ℝ) + 1) / (j + 2) = 1 - 1 / ((j : ℝ) + 2) := by field_simp; ring
  have h2 : (((j : ℝ) + 1) / (j + 2)) ^ (2 * (n + 2)) ≤ Real.exp (-4) := by
    rw [h1]
    apply one_sub_pow_le_exp (by rw [div_le_one (by positivity)]; linarith)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast at hrR ⊢
    nlinarith
  have h3 : (25 : ℝ) ≤ Real.exp 4 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg] at h2
  refine h2.trans ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

/-- The right-neighbour comparison `w_(j+1) ≤ (12/25) w_j` for `w_q = Λ_q^r x^q`. -/
private theorem interior_ratio_right {n j : ℕ} (hj : 1 ≤ j) (hr : (j + 1) * (j + 2) ≤ n + 2) :
    spectralEigenvalue (j + 1) 0 ^ (n + 2) *
        ((((j : ℝ) + 1) / (j + 2)) ^ (2 * (n + 2))) ^ (j + 1) ≤
      12 / 25 * (spectralEigenvalue j 0 ^ (n + 2) *
        ((((j : ℝ) + 1) / (j + 2)) ^ (2 * (n + 2))) ^ j) := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hrR : ((j : ℝ) + 1) * (j + 2) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hr
  set y : ℝ := ((j : ℝ) + 1) / (j + 2) with hy
  set x : ℝ := y ^ (2 * (n + 2)) with hx
  have hxy : (y ^ 2) ^ (n + 2) = x := by rw [hx, ← pow_mul]
  have hΛ0 := spectralEigenvalue_pos (Nat.zero_le j)
  have hΛ1 := spectralEigenvalue_pos (Nat.zero_le (j + 1))
  have hβ := dominant_ratio_succ_le j
  set c : ℝ := 1 / ((2 * (j : ℝ) + 3) * (j + 2)) with hc
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; nlinarith
  have h1 : spectralEigenvalue (j + 1) 0 * y ^ 2 ≤ (1 - c) ^ 2 * spectralEigenvalue j 0 := by
    have : spectralEigenvalue (j + 1) 0 * y ^ 2 * ((j : ℝ) + 2) ^ 2 ≤
        (1 - c) ^ 2 * spectralEigenvalue j 0 * ((j : ℝ) + 2) ^ 2 := by
      calc spectralEigenvalue (j + 1) 0 * y ^ 2 * ((j : ℝ) + 2) ^ 2 =
            spectralEigenvalue (j + 1) 0 * ((j : ℝ) + 1) ^ 2 := by
            rw [hy]
            field_simp
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hpow : (1 - c) ^ (2 * (n + 2)) ≤ 12 / 25 := by
    refine (one_sub_pow_le_exp hc1 ?_).trans exp_neg_four_fifths_le
    rw [hc, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast at hrR ⊢
    nlinarith
  calc spectralEigenvalue (j + 1) 0 ^ (n + 2) * x ^ (j + 1) =
        (spectralEigenvalue (j + 1) 0 * y ^ 2) ^ (n + 2) * x ^ j := by
        rw [mul_pow, hxy]
        ring
    _ ≤ ((1 - c) ^ 2 * spectralEigenvalue j 0) ^ (n + 2) * x ^ j := by gcongr
    _ = (1 - c) ^ (2 * (n + 2)) * (spectralEigenvalue j 0 ^ (n + 2) * x ^ j) := by
        rw [mul_pow, ← pow_mul]
        ring
    _ ≤ _ := by gcongr

/-- The left-neighbour comparison `w_(k) ≤ (12/25) w_(k+1)` for `w_q = Λ_q^r x^q`. -/
private theorem interior_ratio_left {n k : ℕ} (hr : (k + 2) * (k + 3) ≤ n + 2) :
    spectralEigenvalue k 0 ^ (n + 2) * ((((k : ℝ) + 2) / (k + 3)) ^ (2 * (n + 2))) ^ k ≤
      12 / 25 * (spectralEigenvalue (k + 1) 0 ^ (n + 2) *
        ((((k : ℝ) + 2) / (k + 3)) ^ (2 * (n + 2))) ^ (k + 1)) := by
  have hrR : ((k : ℝ) + 2) * (k + 3) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hr
  set y : ℝ := ((k : ℝ) + 2) / (k + 3) with hy
  set x : ℝ := y ^ (2 * (n + 2)) with hx
  have hxy : (y ^ 2) ^ (n + 2) = x := by rw [hx, ← pow_mul]
  have hΛ0 := spectralEigenvalue_pos (Nat.zero_le k)
  have hΛ1 := spectralEigenvalue_pos (Nat.zero_le (k + 1))
  have hα := dominant_ratio_pred_le k
  set c : ℝ := 2 / (5 * ((k : ℝ) + 2) * (k + 3)) with hc
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; nlinarith
  have h1 : spectralEigenvalue k 0 ≤ (1 - c) ^ 2 * spectralEigenvalue (k + 1) 0 * y ^ 2 := by
    have : spectralEigenvalue k 0 * ((k : ℝ) + 3) ^ 2 ≤
        (1 - c) ^ 2 * spectralEigenvalue (k + 1) 0 * y ^ 2 * ((k : ℝ) + 3) ^ 2 := by
      calc spectralEigenvalue k 0 * ((k : ℝ) + 3) ^ 2 ≤
            (1 - c) ^ 2 * (spectralEigenvalue (k + 1) 0 * ((k : ℝ) + 2) ^ 2) := hα
        _ = _ := by
            rw [hy]
            field_simp
    exact le_of_mul_le_mul_right this (by positivity)
  have hpow : (1 - c) ^ (2 * (n + 2)) ≤ 12 / 25 := by
    refine (one_sub_pow_le_exp hc1 ?_).trans exp_neg_four_fifths_le
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    push_cast at hrR ⊢
    nlinarith
  calc spectralEigenvalue k 0 ^ (n + 2) * x ^ k ≤
        ((1 - c) ^ 2 * spectralEigenvalue (k + 1) 0 * y ^ 2) ^ (n + 2) * x ^ k := by gcongr
    _ = (1 - c) ^ (2 * (n + 2)) * (spectralEigenvalue (k + 1) 0 ^ (n + 2) * x ^ (k + 1)) := by
        rw [mul_pow, hxy, mul_pow, ← pow_mul]
        ring
    _ ≤ _ := by gcongr

/-- The spectral error in the alternating Ehrhart series, Cao–Fu, equation (wh:series-error):
with `w_q = Λ_q^r x^q`, the series `H_r(-x)/(1+x)^(2r+1) = Σ (-1)^q tr(K_(q+1)^r) x^q`
differs from `Σ (-1)^q w_q` by at most `2·3^(-r) Σ w_q`. -/
private theorem interior_series_error (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun q => spectralEigenvalue q 0 ^ (n + 2) * x ^ q) ∧
      |(crownPolynomial n).eval (-x) / (1 + x) ^ (2 * (n + 2) + 1) -
          ∑' q, (-1 : ℝ) ^ q * (spectralEigenvalue q 0 ^ (n + 2) * x ^ q)| ≤
        2 * (1 / 3) ^ (n + 2) * ∑' q, spectralEigenvalue q 0 ^ (n + 2) * x ^ q := by
  set w : ℕ → ℝ := fun q => spectralEigenvalue q 0 ^ (n + 2) * x ^ q with hw
  have hser := hasSum_transferTrace_mul_pow n (t := -x)
    (by rw [abs_neg, abs_of_pos hx0]; exact hx1)
  rw [sub_neg_eq_add, add_comm (1 : ℝ) x] at hser
  have hserx := (hasSum_transferTrace_mul_pow n (t := x)
    (by rw [abs_of_pos hx0]; exact hx1)).summable
  have hspec (q : ℕ) := transferTrace_sub_dominant_le (n + 2) q (by lia)
  have hw0 (q : ℕ) : 0 ≤ w q := by
    have := spectralEigenvalue_pos (Nat.zero_le q)
    simp only [hw]
    positivity
  set e : ℕ → ℝ := fun q => (transferTrace (n + 2) q - spectralEigenvalue q 0 ^ (n + 2)) * x ^ q
    with he
  have he0 (q : ℕ) : 0 ≤ e q := mul_nonneg (by linarith [(hspec q).1]) (by positivity)
  have hele (q : ℕ) : e q ≤ 2 * (1 / 3) ^ (n + 2) * w q := by
    simp only [he, hw]
    have := (hspec q).2
    calc (transferTrace (n + 2) q - spectralEigenvalue q 0 ^ (n + 2)) * x ^ q
        ≤ (2 * (1 / 3) ^ (n + 2) * spectralEigenvalue q 0 ^ (n + 2)) * x ^ q := by gcongr
      _ = _ := by ring
  have hwsum : Summable w := Summable.of_nonneg_of_le hw0
    (fun q => by
      simp only [hw]
      exact mul_le_mul_of_nonneg_right (hspec q).1 (by positivity)) hserx
  have hesum : Summable e := Summable.of_nonneg_of_le he0
    (fun q => (hele q).trans (by
      have := hw0 q
      have : (1 / 3 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith)) (hwsum.mul_left 3)
  have hwsum' : Summable (fun q => (-1 : ℝ) ^ q * w q) :=
    hwsum.of_norm_bounded (fun q => by simp [abs_of_nonneg (hw0 q)])
  have hesum' : Summable (fun q => (-1 : ℝ) ^ q * e q) :=
    hesum.of_norm_bounded (fun q => by simp [abs_of_nonneg (he0 q)])
  have hsplit : (crownPolynomial n).eval (-x) / (x + 1) ^ (2 * (n + 2) + 1) =
      (∑' q, (-1 : ℝ) ^ q * w q) + ∑' q, (-1 : ℝ) ^ q * e q := by
    rw [← hser.tsum_eq, ← hwsum'.tsum_add hesum']
    congr 1
    ext q
    simp only [hw, he, neg_pow x]
    ring
  refine ⟨hwsum, ?_⟩
  rw [add_comm (1 : ℝ) x, hsplit, add_sub_cancel_left]
  have h1 : |∑' q, (-1 : ℝ) ^ q * e q| ≤ ∑' q, e q := by
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact hesum.neg.tsum_le_tsum (fun q => by
        rcases neg_one_pow_eq_or ℝ q with h | h <;> rw [h] <;> linarith [he0 q]) hesum'
    · exact hesum'.tsum_le_tsum (fun q => by
        rcases neg_one_pow_eq_or ℝ q with h | h <;> rw [h] <;> linarith [he0 q]) hesum
  have h2 : ∑' q, e q ≤ 2 * (1 / 3) ^ (n + 2) * ∑' q, w q := by
    rw [← tsum_mul_left]
    exact hesum.tsum_le_tsum hele (hwsum.mul_left _)
  exact h1.trans h2

/-- Cao–Fu, Lemma 4.2 (wh:interior-endpoint, the dominant-eigenvalue comparison): for `j ≥ 1` and
`r ≥ (j+1)(j+2)`, at `x = ((j+1)/(j+2))^(2r)` we have `(-1)^j H_r(-x) > |x B_(r-1)(-x)|`. -/
theorem interior_comparison {r j : ℕ} (hj : 1 ≤ j) (hr : (j + 1) * (j + 2) ≤ r) :
    |(correction (r - 2)).eval (-((((j : ℝ) + 1) / (j + 2)) ^ (2 * r)))| <
      (-1) ^ j * (crownPolynomial (r - 2)).eval (-((((j : ℝ) + 1) / (j + 2)) ^ (2 * r))) := by
  have hr6 : 6 ≤ r := le_trans (by nlinarith) hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by lia⟩
  rw [Nat.add_sub_cancel]
  set x : ℝ := (((j : ℝ) + 1) / (j + 2)) ^ (2 * (n + 2)) with hx
  have hx0 : 0 < x := by positivity
  have hx25 : x ≤ 1 / 25 := interior_point_le hj hr
  set w : ℕ → ℝ := fun q => spectralEigenvalue q 0 ^ (n + 2) * x ^ q with hw
  have hΛpos (q : ℕ) : 0 < spectralEigenvalue q 0 := spectralEigenvalue_pos (Nat.zero_le q)
  have hwpos (q : ℕ) : 0 < w q := by
    have := hΛpos q
    simp only [hw]
    positivity
  have hlc (q : ℕ) : w q * w (q + 2) ≤ w (q + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_pos (hΛpos q) (hΛpos (q + 2))).le
      (spectralEigenvalue_mul_le_sq q) (n + 2)
    calc w q * w (q + 2) =
          (spectralEigenvalue q 0 * spectralEigenvalue (q + 2) 0) ^ (n + 2) *
            x ^ (2 * q + 2) := by
          simp only [hw]
          ring
      _ ≤ (spectralEigenvalue (q + 1) 0 ^ 2) ^ (n + 2) * x ^ (2 * q + 2) := by gcongr
      _ = w (q + 1) ^ 2 := by
          simp only [hw]
          ring
  have hright : w (j + 1) ≤ 12 / 25 * w j := interior_ratio_right hj hr
  have hleft : w (j - 1) ≤ 12 / 25 * w j := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by lia⟩
    have h := interior_ratio_left (n := n) (k := k) (by nlinarith)
    have e : (((k : ℝ) + 2) / (k + 3)) = (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) + 2) := by
      push_cast
      ring
    rw [e] at h
    simpa only [hw, Nat.add_sub_cancel] using h
  have hw0 : w 0 = 1 := by
    simp only [hw, spectralEigenvalue, spectralAngle]
    norm_num [Real.sin_pi_div_six]
  obtain ⟨hwsum, herr⟩ := interior_series_error n hx0 (by linarith)
  obtain ⟨hwj, hwtot, halt⟩ := logConcave_bounds hj hwpos hlc hwsum hright hleft hw0
  have hthird : (1 / 3 : ℝ) ^ (n + 2) ≤ 1 / 729 := by
    calc (1 / 3 : ℝ) ^ (n + 2) ≤ (1 / 3) ^ 6 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
      _ = 1 / 729 := by norm_num
  set T := (crownPolynomial n).eval (-x) / (1 + x) ^ (2 * (n + 2) + 1) with hT
  have hTlow : x < (-1) ^ j * T := by
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have habs := abs_le.mp herr
    have hjT : (-1) ^ j * T = (-1) ^ j * ∑' q, (-1 : ℝ) ^ q * w q +
        (-1) ^ j * (T - ∑' q, (-1 : ℝ) ^ q * w q) := by ring
    have hbd : -(2 * (1 / 3) ^ (n + 2) * ∑' q, w q) ≤
        (-1) ^ j * (T - ∑' q, (-1 : ℝ) ^ q * w q) := by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith [habs.1, habs.2]
    have h3 : 0 ≤ (1 / 3 : ℝ) ^ (n + 2) := by positivity
    nlinarith
  have hpos : 0 < (1 + x) ^ (2 * (n + 2) + 1) := by positivity
  have hmain : x * (1 + x) ^ (2 * (n + 2) + 1) <
      (-1) ^ j * (crownPolynomial n).eval (-x) := by
    have := mul_lt_mul_of_pos_right hTlow hpos
    rw [hT, mul_assoc, div_mul_cancel₀ _ hpos.ne'] at this
    exact this
  have hcorr := abs_correction_eval_le n (t := -x) (by linarith)
  rw [abs_neg, abs_of_pos hx0] at hcorr
  have hpow : (1 + x) ^ (n + 1) ≤ (1 + x) ^ (2 * (n + 2) + 1) :=
    pow_le_pow_right₀ (by linarith) (by lia)
  calc |(correction n).eval (-x)| ≤ x * (1 + x) ^ (n + 1) := hcorr
    _ ≤ x * (1 + x) ^ (2 * (n + 2) + 1) := by gcongr
    _ < _ := hmain

-- ## The general-rank pencil theorem up to the conjugate-pole range

/-- Cao–Fu, Theorem 1.2 (thm:wheel-whirl) reduced to the conjugate-pole range: for rank `r ≥ 4` and
`0 ≤ λ ≤ 1`, the pencil `H_r - λ t B_(r-1)` has `2r - 2` distinct negative roots, provided
the comparison of Lemma 4.5 holds at the central nodes satisfying (wh:pole-range). The
dominant-eigenvalue range is discharged by Lemma 4.2 (`interior_comparison`). -/
theorem pencil_rank_roots_of_central_comparisons {r : ℕ} (hr : 4 ≤ r)
    (hcentral : ∀ j, 1 ≤ j → j ≤ r - 1 → centralNode r j ^ 2 + π ^ 2 ≤ 5 * r →
      |(correction (r - 2)).eval (-Real.exp (-centralNode r j))| <
        (-1) ^ j * (crownPolynomial (r - 2)).eval (-Real.exp (-centralNode r j)))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil (r - 2) lam).natDegree = 2 * r - 2 ∧ (pencil (r - 2) lam).Splits ∧
      (pencil (r - 2) lam).roots.Nodup ∧ ∀ z ∈ (pencil (r - 2) lam).roots, z < 0 :=
  pencil_rank_roots_of_comparisons hr (fun _ hj hjr => interior_comparison hj hjr) hcentral
    hlam hlam₁

end RealRooted.CaoFu
