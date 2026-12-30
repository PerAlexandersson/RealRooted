/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.TracePolynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The normalized coefficients of the Cao–Fu conjugate-pole estimate

We formalize Lemma 4.3 (wh:coefficients) of Cao–Fu, *Real-rooted Ehrhart
h*-polynomials of crown posets and wheel and whirl matroids*, arXiv:2610.40496v1,
RealRooted issue #2189. Write `r = n + 1`, `a_(r,j)` for the cosecant principal-part
coefficients (`principalCoeff n (j-1)`), `w_j` for the tangent weights and
`σ_k = Σ_(i ≥ 0) (2i+1)^(-2k)` for the odd moments (`oddMoment`). The normalized
coefficients (wh:coefficient-normalization) are
`c_(r,i) = a_(r,r-i) w_(r-i) (2r-2i)! / (4^i w_r (2r)!)` (`centralCoeff n i`).

We prove `c_(r,0) = 1`, `c_(r,i) ≥ 0`, `c_(r,1) ≤ 1/(16r)` and
`(5r)^i c_(r,i) ≤ (1/6)(3/8)^(i-2)` for `2 ≤ i < r`, collected in
`pow_mul_centralCoeff_le` with the weights `centralWeight`.

The proof follows the paper: the principal coefficients satisfy
`a_(r,r-i) ≤ 4^i binom(r,i) 2(i!)^2/(2i+2)!` (the paper's bound (wh:symmetric-bound)
`e_(r,i) ≤ d_(r,i)` in our normalization, proved by the same induction), the odd
moments satisfy `1 ≤ σ_k ≤ 1 + 9^(1-k)/4`, and the resulting product is bounded as in
(wh:coefficient-majorant). The constants differ slightly from the paper: we use
`1/(16r)` instead of `1/(17r)` and `1/6` instead of `5/32`, which avoids the
Cauchy–Schwarz monotonicity of `σ_k/σ_(k+1)` and the exact tangent numbers.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace RealRooted.CaoFu

-- ## Odd moments

/-- The odd moment `σ_k = Σ_(i ≥ 0) (2i+1)^(-2k)` of Cao–Fu, equation (wh:odd-moments). -/
def oddMoment (k : ℕ) : ℝ := ∑' i : ℕ, (1 / (2 * (i : ℝ) + 1)) ^ (2 * k)

private theorem oddMoment_term_le (k i : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * (i : ℝ) + 1)) ^ (2 * k) ≤ 1 / ((i : ℝ) + 1) ^ 2 := by
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have h1 : 1 / (2 * (i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine (pow_le_pow_of_le_one (by positivity) h1 (by lia : 2 ≤ 2 * k)).trans ?_
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The odd-moment series converges for `k ≥ 1`. -/
theorem summable_oddMoment {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i : ℕ => (1 / (2 * (i : ℝ) + 1)) ^ (2 * k) := by
  have hs : Summable fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  exact Summable.of_nonneg_of_le (fun i => by positivity) (fun i => oddMoment_term_le k i hk) hs

/-- The odd moments are at least one. -/
theorem one_le_oddMoment {k : ℕ} (hk : 1 ≤ k) : 1 ≤ oddMoment k := by
  have h := (summable_oddMoment hk).le_tsum 0 (fun i _ => by positivity)
  simpa [oddMoment] using h

/-- The odd moments are at most `1 + 9^(-k)/4` (index shifted by one). -/
theorem oddMoment_succ_le (k : ℕ) : oddMoment (k + 1) ≤ 1 + (1 / 9) ^ k / 4 := by
  have hs := summable_oddMoment (k := k + 1) (by lia)
  rw [oddMoment, hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, one_pow, Nat.cast_add, Nat.cast_one]
  gcongr
  refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun N => ?_
  have hterm (i : ℕ) : (1 / (2 * ((i : ℝ) + 1) + 1)) ^ (2 * (k + 1)) ≤
      (1 / 9) ^ k / 4 * (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    set a : ℝ := 1 / (2 * ((i : ℝ) + 1) + 1) with ha
    have ha2 : a ^ 2 ≤ 1 / 9 := by
      rw [ha, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hdiff : 1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1) =
        1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      push_cast
      field_simp
      ring
    have ha2' : a ^ 2 ≤ 1 / 4 * (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
      rw [hdiff, ha, div_pow, one_pow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc a ^ (2 * (k + 1)) = (a ^ 2) ^ k * a ^ 2 := by rw [pow_mul, pow_succ]
      _ ≤ (1 / 9) ^ k * (1 / 4 * (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (sq_nonneg a) ha2 k) ha2' (sq_nonneg a) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ range N,
        (1 / 9) ^ k / 4 * (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) :=
        sum_le_sum fun i _ => hterm i
    _ = (1 / 9) ^ k / 4 * (1 - 1 / ((N : ℝ) + 1)) := by
        rw [← mul_sum, sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1)) N]
        norm_num
    _ ≤ (1 / 9) ^ k / 4 := by
        have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        nlinarith [show (0 : ℝ) ≤ (1 / 9) ^ k / 4 by positivity]

/-- The tangent weights in terms of the odd moments: `w_j = 2 (2/π)^(2j+2) σ_(j+1)`. -/
theorem tangentWeight_eq_oddMoment (j : ℕ) :
    tangentWeight j = 2 * (2 / π) ^ (2 * (j + 1)) * oddMoment (j + 1) := by
  rw [tangentWeight_eq_odd_poles, oddMoment, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [← mul_pow]; congr 1; field_simp

/-- The tangent weights are at least `2 (2/π)^(2j+2)`. -/
theorem two_mul_pow_le_tangentWeight (j : ℕ) :
    2 * (2 / π) ^ (2 * (j + 1)) ≤ tangentWeight j := by
  rw [tangentWeight_eq_oddMoment]
  have := one_le_oddMoment (k := j + 1) (by lia)
  have : 0 < 2 * (2 / π) ^ (2 * (j + 1)) := by positivity
  nlinarith

-- ## Principal coefficients

/-- The principal coefficient next to the top: `a_(r,r-1) = r/3`. -/
theorem principalCoeff_succ_self (n : ℕ) : principalCoeff (n + 1) n = (n + 2) / 3 := by
  induction n with
  | zero => norm_num [principalCoeff]
  | succ n ih =>
    rw [principalCoeff, Nat.add_sub_cancel, ih, principalCoeff_self]
    push_cast
    field_simp
    ring

/-- The majorant `4^i binom(r,i) 2 (i!)^2/(2i+2)!` of the principal coefficient
`a_(r,r-i)`, written as a product. -/
def principalBound (r : ℝ) (i : ℕ) : ℝ :=
  ∏ k ∈ range i, 2 * (r - k) * (k + 1) / ((2 * k + 3) * (k + 2))

private theorem principalBound_succ (r : ℝ) (i : ℕ) :
    principalBound r (i + 1) =
      principalBound r i * (2 * (r - i) * (i + 1) / ((2 * i + 3) * (i + 2))) := by
  rw [principalBound, prod_range_succ, principalBound]

private theorem principalBound_succ_succ (r : ℝ) (i : ℕ) :
    principalBound (r + 1) (i + 1) =
      principalBound r i * (2 * (r + 1) * (i + 1) / ((2 * i + 3) * (i + 2))) := by
  induction i with
  | zero => simp [principalBound]
  | succ i ih =>
    rw [principalBound_succ, ih, principalBound_succ]
    push_cast
    field_simp
    ring

private theorem principalBound_nonneg {r : ℝ} {i : ℕ} (hi : (i : ℝ) ≤ r) :
    0 ≤ principalBound r i := by
  refine prod_nonneg fun k hk => ?_
  have hk' : (k : ℝ) < i := by exact_mod_cast mem_range.mp hk
  have : 0 ≤ r - k := by linarith
  positivity

/-- The bound (wh:symmetric-bound) of Cao–Fu in our normalization:
`a_(r,r-i) ≤ 4^i binom(r,i) 2 (i!)^2/(2i+2)!` for `r = n + 1` and `i ≤ n`. -/
theorem principalCoeff_le_principalBound (n : ℕ) :
    ∀ i ≤ n, principalCoeff n (n - i) ≤ principalBound (n + 1) i := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by lia
    simp [principalBound, principalCoeff]
  | succ n ih =>
    intro i hi
    rcases i with _ | i
    · simp [principalBound]
    have hin : i ≤ n := by lia
    rw [show n + 1 - (i + 1) = n - i by lia, principalCoeff,
      show n - i - 1 = n - (i + 1) by lia]
    have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := by rw [Nat.cast_sub hin]
    rw [hcast]
    set Q := principalBound (n + 1) i with hQ
    have hQ0 : 0 ≤ Q := principalBound_nonneg (by linarith [(by exact_mod_cast hin :
      (i : ℝ) ≤ n)])
    have hn : (i : ℝ) ≤ n := by exact_mod_cast hin
    -- the first term
    have h1 : 2 * ((n : ℝ) - i) * (2 * ((n : ℝ) - i) + 1) * principalCoeff n (n - (i + 1)) ≤
        2 * ((n : ℝ) - i) * (2 * ((n : ℝ) - i) + 1) *
          (Q * (2 * ((n + 1 : ℝ) - i) * (i + 1) / ((2 * i + 3) * (i + 2)))) := by
      by_cases hlt : i + 1 ≤ n
      · have h := ih (i + 1) hlt
        rw [principalBound_succ] at h
        exact mul_le_mul_of_nonneg_left (by simpa using h) (by nlinarith)
      · have : (n : ℝ) = i := by exact_mod_cast (show n = i by lia)
        rw [this]
        simp
    have h2 : principalCoeff n (n - i) ≤ Q := ih i hin
    have hgoal : principalBound ((n + 1 : ℕ) + 1) (i + 1) =
        Q * (2 * ((n + 1 : ℝ) + 1) * (i + 1) / ((2 * i + 3) * (i + 2))) := by
      rw [show (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 by push_cast; ring,
        principalBound_succ_succ]
    rw [hgoal]
    have hden : 0 < 2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) := by positivity
    rw [div_le_iff₀ hden]
    have h2' : 4 * ((n : ℝ) + 1) ^ 2 * principalCoeff n (n - i) ≤ 4 * ((n : ℝ) + 1) ^ 2 * Q :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hkey : 2 * ((n : ℝ) - i) * (2 * ((n : ℝ) - i) + 1) *
          (Q * (2 * ((n + 1 : ℝ) - i) * (i + 1) / ((2 * i + 3) * (i + 2)))) +
        4 * ((n : ℝ) + 1) ^ 2 * Q =
        Q * (2 * ((n + 1 : ℝ) + 1) * (i + 1) / ((2 * i + 3) * (i + 2))) *
            (2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1)) -
          Q * (4 * ((n : ℝ) - i) * i *
            (4 * (i + 1) * (n + 1) - 2 * (i + 1) ^ 2 + (i + 1) + (n + 1)) /
              ((2 * i + 3) * (i + 2))) := by
      field_simp
      ring
    have hrest : 0 ≤ Q * (4 * ((n : ℝ) - i) * i *
        (4 * (i + 1) * (n + 1) - 2 * (i + 1) ^ 2 + (i + 1) + (n + 1)) /
          ((2 * i + 3) * (i + 2))) := by
      have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
      have : 0 ≤ 4 * (i + 1) * (n + 1) - 2 * ((i : ℝ) + 1) ^ 2 + (i + 1) + (n + 1) := by
        nlinarith
      have : 0 ≤ 4 * ((n : ℝ) - i) * i := by nlinarith
      positivity
    linarith

-- ## The normalized coefficients

/-- The normalized coefficient `c_(r,i)` of Cao–Fu, (wh:coefficient-normalization), for
rank `r = n + 1`: `a_(r,r-i) w_(r-i) (2r-2i)! / (4^i w_r (2r)!)`, where `w_j` are the
tangent weights. -/
def centralCoeff (n i : ℕ) : ℝ :=
  principalCoeff n (n - i) * tangentWeight (n - i) * ((2 * (n - i) + 2).factorial : ℝ) /
    (4 ^ i * tangentWeight n * ((2 * n + 2).factorial : ℝ))

/-- The leading normalized coefficient is one, `c_(r,0) = 1`. -/
@[simp] theorem centralCoeff_zero (n : ℕ) : centralCoeff n 0 = 1 := by
  have := tangentWeight_pos n
  simp only [centralCoeff, Nat.sub_zero, principalCoeff_self, pow_zero, one_mul]
  field_simp

/-- The normalized coefficients are nonnegative. -/
theorem centralCoeff_nonneg (n i : ℕ) : 0 ≤ centralCoeff n i := by
  have := tangentWeight_pos (n - i)
  have := tangentWeight_pos n
  have := principalCoeff_nonneg n (n - i)
  unfold centralCoeff
  positivity

/-- The factorial quotient as a product: `(2r)! = (2r-2i)! ∏_(k<i) (2r-2k)(2r-2k-1)`. -/
private theorem factorial_eq_mul_prod (n : ℕ) :
    ∀ i ≤ n, ((2 * n + 2).factorial : ℝ) = ((2 * (n - i) + 2).factorial : ℝ) *
      ∏ k ∈ range i, ((2 * ((n : ℝ) + 1) - 2 * k) * (2 * ((n : ℝ) + 1) - 2 * k - 1)) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hstep : ((2 * (n - i) + 2).factorial : ℝ) = ((2 * (n - (i + 1)) + 2).factorial : ℝ) *
        ((2 * ((n : ℝ) + 1) - 2 * i) * (2 * ((n : ℝ) + 1) - 2 * i - 1)) := by
      rw [show 2 * (n - i) + 2 = (2 * (n - (i + 1)) + 2) + 1 + 1 by lia, Nat.factorial_succ,
        Nat.factorial_succ]
      have : ((n - (i + 1) : ℕ) : ℝ) = (n : ℝ) - i - 1 := by
        rw [Nat.cast_sub (by lia)]
        push_cast
        ring
      push_cast
      rw [this]
      ring
    rw [ih (by lia), hstep, prod_range_succ]
    ring

/-- The `i`-th term of the majorant of `(5r)^i c_(r,i)`, a product evaluated at the
extremal rank `r = i + 1` as in (wh:coefficient-majorant). -/
def centralMajorant (i : ℕ) : ℝ :=
  ∏ k ∈ range i, 5 * π ^ 2 / 16 * ((k + 1) / ((2 * k + 3) * (k + 2))) *
    ((i + 1) / (2 * k + 3))

private theorem centralMajorant_nonneg (i : ℕ) : 0 ≤ centralMajorant i :=
  prod_nonneg fun k _ => by positivity

/-- The ratio of consecutive terms of the majorant. -/
private theorem centralMajorant_succ (i : ℕ) :
    centralMajorant (i + 1) = centralMajorant i * (((i : ℝ) + 2) / (i + 1)) ^ i *
      (5 * π ^ 2 / 16 * (i + 1) / (2 * i + 3) ^ 2) := by
  have hsplit : ∀ k ∈ range i, 5 * π ^ 2 / 16 * (((k : ℝ) + 1) / ((2 * k + 3) * (k + 2))) *
      ((((i + 1 : ℕ) : ℝ) + 1) / (2 * k + 3)) =
      (5 * π ^ 2 / 16 * (((k : ℝ) + 1) / ((2 * k + 3) * (k + 2))) *
        (((i : ℝ) + 1) / (2 * k + 3))) * (((i : ℝ) + 2) / (i + 1)) := by
    intro k _
    push_cast
    field_simp
    ring
  have hdef : centralMajorant i = ∏ k ∈ range i, 5 * π ^ 2 / 16 *
      (((k : ℝ) + 1) / ((2 * k + 3) * (k + 2))) * (((i : ℝ) + 1) / (2 * k + 3)) := rfl
  rw [centralMajorant, prod_range_succ, prod_congr rfl hsplit, prod_mul_distrib, prod_const,
    card_range, ← hdef]
  congr 1
  push_cast
  field_simp
  ring

/-- The bound `(5r)^i c_(r,i) ≤ (5/4) κ_i` of (wh:coefficient-majorant), for `1 ≤ i < r`. -/
theorem pow_mul_centralCoeff_le_majorant {n i : ℕ} (hi : i ≤ n) :
    (5 * ((n : ℝ) + 1)) ^ i * centralCoeff n i ≤ 5 / 4 * centralMajorant i := by
  have hpi := Real.pi_pos
  set r : ℝ := (n : ℝ) + 1 with hr
  have hin : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hwn := tangentWeight_pos n
  -- the tangent-weight ratio
  have hratio : tangentWeight (n - i) / tangentWeight n ≤ (π / 2) ^ (2 * i) * (5 / 4) := by
    have hs1 := one_le_oddMoment (k := n + 1) (by lia)
    have hs2 : oddMoment (n - i + 1) ≤ 5 / 4 := by
      have h := oddMoment_succ_le (n - i)
      have : (1 / 9 : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hpow : (2 / π) ^ (2 * (n - i + 1)) = (2 / π) ^ (2 * (n + 1)) * (π / 2) ^ (2 * i) := by
      rw [show 2 * (n + 1) = 2 * (n - i + 1) + 2 * i by lia, pow_add, mul_assoc, ← mul_pow,
        show 2 / π * (π / 2) = 1 by field_simp, one_pow, mul_one]
    rw [tangentWeight_eq_oddMoment, tangentWeight_eq_oddMoment, hpow]
    set A := (2 / π) ^ (2 * (n + 1)) with hA
    set B := (π / 2) ^ (2 * i) with hB
    have hA0 : 0 < A := by positivity
    have hB0 : 0 < B := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc 2 * (A * B) * oddMoment (n - i + 1) ≤ 2 * (A * B) * (5 / 4) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ ≤ 2 * (A * B) * (5 / 4) * oddMoment (n + 1) :=
          le_mul_of_one_le_right (by positivity) hs1
      _ = B * (5 / 4) * (2 * A * oddMoment (n + 1)) := by ring
  -- the factorial quotient
  have hfact := factorial_eq_mul_prod n i hi
  set Pr := ∏ k ∈ range i, ((2 * r - 2 * k) * (2 * r - 2 * k - 1)) with hPr
  have hPr0 : 0 < Pr := prod_pos fun k hk => by
    have : (k : ℝ) < i := by exact_mod_cast mem_range.mp hk
    nlinarith
  have hc : centralCoeff n i ≤ principalBound r i * ((π / 2) ^ (2 * i) * (5 / 4)) /
      (4 ^ i * Pr) := by
    unfold centralCoeff
    rw [hfact]
    have hP := principalCoeff_le_principalBound n i hi
    have hF : (0 : ℝ) < ((2 * (n - i) + 2).factorial : ℝ) := by positivity
    have hw0 := tangentWeight_pos (n - i)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr' : tangentWeight (n - i) ≤ (π / 2) ^ (2 * i) * (5 / 4) * tangentWeight n := by
      rwa [div_le_iff₀ hwn] at hratio
    have hPB : 0 ≤ principalBound r i := principalBound_nonneg (by rw [hr]; linarith)
    calc principalCoeff n (n - i) * tangentWeight (n - i) *
          ((2 * (n - i) + 2).factorial : ℝ) * (4 ^ i * Pr)
        ≤ principalBound r i * ((π / 2) ^ (2 * i) * (5 / 4) * tangentWeight n) *
          ((2 * (n - i) + 2).factorial : ℝ) * (4 ^ i * Pr) := by
          gcongr
      _ = _ := by ring
  -- rewrite the bound as a product over `k < i`
  have hprod : (5 * r) ^ i * (principalBound r i * ((π / 2) ^ (2 * i) * (5 / 4)) /
      (4 ^ i * Pr)) = 5 / 4 * ∏ k ∈ range i, (5 * π ^ 2 / 16 *
        ((k + 1) / ((2 * k + 3) * (k + 2))) * (r / (2 * r - 2 * k - 1))) := by
    have e2 : (π / 2) ^ (2 * i) = ∏ _k ∈ range i, (π / 2) ^ 2 := by
      rw [pow_mul, pow_eq_prod_const]
    rw [pow_eq_prod_const (5 * r), e2, pow_eq_prod_const (4 : ℝ), principalBound, hPr]
    calc _ = 5 / 4 * (((∏ _k ∈ range i, 5 * r) *
          (∏ k ∈ range i, 2 * (r - k) * (k + 1) / ((2 * k + 3) * (k + 2))) *
          (∏ _k ∈ range i, (π / 2) ^ 2)) /
          ((∏ _k ∈ range i, (4 : ℝ)) *
            ∏ k ∈ range i, ((2 * r - 2 * k) * (2 * r - 2 * k - 1)))) := by ring
      _ = 5 / 4 * ∏ k ∈ range i, ((5 * r) * (2 * (r - k) * (k + 1) / ((2 * k + 3) * (k + 2))) *
          (π / 2) ^ 2 / (4 * ((2 * r - 2 * k) * (2 * r - 2 * k - 1)))) := by
        simp only [prod_div_distrib, prod_mul_distrib]
      _ = _ := by
        congr 1
        refine prod_congr rfl fun k hk => ?_
        have hk : (k : ℝ) < i := by exact_mod_cast mem_range.mp hk
        have h1 : 2 * r - 2 * k - 1 ≠ 0 := by intro h; nlinarith
        have h2 : r - k ≠ 0 := by intro h; nlinarith
        field_simp
        ring
  -- the reflection bound `r/(2r-2k-1) ≤ (i+1)/(2(i-1-k)+3)`
  have hrefl : ∏ k ∈ range i, (5 * π ^ 2 / 16 * (((k : ℝ) + 1) / ((2 * k + 3) * (k + 2))) *
      (r / (2 * r - 2 * k - 1))) ≤ centralMajorant i := by
    simp only [centralMajorant, prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    · rw [← prod_range_reflect (fun k : ℕ => ((i : ℝ) + 1) / (2 * k + 3)) i]
      refine prod_le_prod₀ (fun k hk => ?_) fun k hk => ?_
      · have : (k : ℝ) < i := by exact_mod_cast mem_range.mp hk
        apply div_nonneg (by linarith)
        nlinarith
      · have hk' := mem_range.mp hk
        have hk'' : (k : ℝ) + 1 ≤ i := by exact_mod_cast hk'
        have hcast : ((i - 1 - k : ℕ) : ℝ) = (i : ℝ) - 1 - k := by
          rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia)]
          push_cast
          ring
        rw [hcast, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
  calc (5 * r) ^ i * centralCoeff n i
      ≤ (5 * r) ^ i * (principalBound r i * ((π / 2) ^ (2 * i) * (5 / 4)) / (4 ^ i * Pr)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 5 / 4 * centralMajorant i := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left hrefl (by norm_num)

private theorem pi_sq_le_ten : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- The majorant at `i = 2`: `(5/4) κ_2 ≤ 1/6`. -/
private theorem centralMajorant_two_le : 5 / 4 * centralMajorant 2 ≤ 1 / 6 := by
  have h := pi_sq_le_ten
  have h0 : 0 ≤ π ^ 2 := sq_nonneg π
  simp only [centralMajorant, prod_range_succ, range_zero, prod_empty]
  norm_num
  nlinarith [mul_le_mul h h h0 (by norm_num)]

/-- `((i+2)/(i+1))^i ≤ e`. -/
private theorem succ_div_pow_le_exp_one (i : ℕ) :
    (((i : ℝ) + 2) / (i + 1)) ^ i ≤ Real.exp 1 := by
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have h1 : ((i : ℝ) + 2) / (i + 1) ≤ Real.exp (1 / (i + 1)) := by
    have := Real.add_one_le_exp (1 / ((i : ℝ) + 1))
    have heq : ((i : ℝ) + 2) / (i + 1) = 1 / (i + 1) + 1 := by field_simp; ring
    rw [heq]
    exact this
  calc (((i : ℝ) + 2) / (i + 1)) ^ i ≤ Real.exp (1 / (i + 1)) ^ i :=
        pow_le_pow_left₀ (by positivity) h1 i
    _ = Real.exp (i * (1 / (i + 1))) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one (by positivity)]
        linarith

/-- The majorant decreases geometrically: `κ_(i+1) ≤ (3/8) κ_i` for `i ≥ 2`. -/
private theorem centralMajorant_succ_le {i : ℕ} (hi : 2 ≤ i) :
    centralMajorant (i + 1) ≤ 3 / 8 * centralMajorant i := by
  rw [centralMajorant_succ]
  have hM := centralMajorant_nonneg i
  have hpi := pi_sq_le_ten
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  -- the ratio is at most `3/8`
  have hratio : (((i : ℝ) + 2) / (i + 1)) ^ i * (5 * π ^ 2 / 16 * (i + 1) / (2 * i + 3) ^ 2) ≤
      3 / 8 := by
    have hpow0 : 0 ≤ (((i : ℝ) + 2) / (i + 1)) ^ i := by positivity
    have hc : 5 * π ^ 2 / 16 ≤ 25 / 8 := by linarith
    have hstep : 5 * π ^ 2 / 16 * ((i : ℝ) + 1) / (2 * i + 3) ^ 2 ≤
        25 / 8 * ((i : ℝ) + 1) / (2 * i + 3) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hstep hpow0).trans ?_
    rcases (show i = 2 ∨ i = 3 ∨ 4 ≤ i by lia) with rfl | rfl | h4
    · norm_num
    · norm_num
    · have he := succ_div_pow_le_exp_one i
      have he' := Real.exp_one_lt_d9
      have h4' : (4 : ℝ) ≤ i := by exact_mod_cast h4
      have hpos : 0 < (2 * (i : ℝ) + 3) ^ 2 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      have : 25 / 8 * ((i : ℝ) + 1) * (((i : ℝ) + 2) / (i + 1)) ^ i ≤
          25 / 8 * ((i : ℝ) + 1) * 2.7182818286 :=
        mul_le_mul_of_nonneg_left (he.trans he'.le) (by positivity)
      nlinarith
  calc centralMajorant i * (((i : ℝ) + 2) / (i + 1)) ^ i *
        (5 * π ^ 2 / 16 * (i + 1) / (2 * i + 3) ^ 2)
      = centralMajorant i * ((((i : ℝ) + 2) / (i + 1)) ^ i *
        (5 * π ^ 2 / 16 * (i + 1) / (2 * i + 3) ^ 2)) := by ring
    _ ≤ centralMajorant i * (3 / 8) := mul_le_mul_of_nonneg_left hratio hM
    _ = 3 / 8 * centralMajorant i := by ring

/-- The geometric bound on the majorant: `(5/4) κ_i ≤ (1/6)(3/8)^(i-2)` for `i ≥ 2`. -/
private theorem centralMajorant_le {i : ℕ} (hi : 2 ≤ i) :
    5 / 4 * centralMajorant i ≤ 1 / 6 * (3 / 8) ^ (i - 2) := by
  induction i, hi using Nat.le_induction with
  | base => simpa using centralMajorant_two_le
  | succ i hi ih =>
    rw [show i + 1 - 2 = (i - 2) + 1 by lia, pow_succ]
    have := centralMajorant_succ_le hi
    nlinarith

/-- Lemma 4.3 of Cao–Fu, first inequality (wh:coefficient-bounds), with the constant
`1/16` in place of `1/17`: `c_(r,1) ≤ 1/(16r)` for `r = n + 1 ≥ 4`. -/
theorem centralCoeff_one_le {n : ℕ} (hn : 3 ≤ n) :
    centralCoeff n 1 ≤ 1 / (16 * ((n : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by lia)
  have hpi := Real.pi_pos
  have hpi2 := pi_sq_le_ten
  unfold centralCoeff
  have hfac : (2 * (m + 1) + 2).factorial =
      (2 * m + 2 + 1 + 1) * ((2 * m + 2 + 1) * (2 * m + 2).factorial) := by
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by lia, Nat.factorial_succ, Nat.factorial_succ]
  rw [show m + 1 - 1 = m by lia, principalCoeff_succ_self, tangentWeight_eq_oddMoment,
    tangentWeight_eq_oddMoment, hfac]
  have hs1 : oddMoment (m + 1) ≤ 1 + 1 / 324 := by
    have h := oddMoment_succ_le m
    have : (1 / 9 : ℝ) ^ m ≤ (1 / 9) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by lia)
    linarith
  have hs1' := one_le_oddMoment (k := m + 1) (by lia)
  have hs2 := one_le_oddMoment (k := m + 1 + 1) (by lia)
  have hpow : (2 / π) ^ (2 * (m + 1 + 1)) = (2 / π) ^ (2 * (m + 1)) * (4 / π ^ 2) := by
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by lia, pow_add]
    congr 1
    field_simp
    ring
  rw [hpow]
  set A := (2 / π) ^ (2 * (m + 1)) with hA
  have hA0 : 0 < A := by positivity
  set F : ℝ := ((2 * m + 2).factorial : ℝ) with hF
  have hF0 : 0 < F := by positivity
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- clear the common positive factor `A F`
  have key : ((m : ℝ) + 2) * π ^ 2 * oddMoment (m + 1) ≤
      6 * oddMoment (m + 1 + 1) * (2 * m + 3) := by
    have : π ^ 2 * oddMoment (m + 1) ≤ 10 * (1 + 1 / 324) :=
      mul_le_mul hpi2 hs1 (by linarith) (by norm_num)
    nlinarith
  have hAF : 0 < A * F := mul_pos hA0 hF0
  have hgoal : (m + 2) / 3 * (2 * A * oddMoment (m + 1)) * F * (16 * ((m : ℝ) + 1 + 1)) ≤
      1 * (4 ^ 1 * (2 * (A * (4 / π ^ 2)) * oddMoment (m + 1 + 1)) *
        ((2 * m + 2 + 1 + 1) * ((2 * m + 2 + 1) * F))) := by
    have hpi2' : 0 < π ^ 2 := by positivity
    rw [show (4 : ℝ) / π ^ 2 = 4 * (1 / π ^ 2) by ring]
    have e : (m + 2) / 3 * (2 * A * oddMoment (m + 1)) * F * (16 * ((m : ℝ) + 1 + 1)) =
        (A * F) * (1 / π ^ 2) * (32 / 3 * ((m : ℝ) + 2) ^ 2 * (π ^ 2 * oddMoment (m + 1))) := by
      field_simp
      ring
    have e' : 1 * (4 ^ 1 * (2 * (A * (4 * (1 / π ^ 2))) * oddMoment (m + 1 + 1)) *
        ((2 * m + 2 + 1 + 1) * ((2 * m + 2 + 1) * F))) =
        (A * F) * (1 / π ^ 2) * (64 * ((m : ℝ) + 2) * (2 * m + 3) * oddMoment (m + 1 + 1)) := by
      ring
    rw [e, e']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  exact hgoal

/-- The weights `b_0 = 1`, `b_1 = 5/16` and `b_i = (1/6)(3/8)^(i-2)` for `i ≥ 2`, which
bound `(5r)^i c_(r,i)` (Cao–Fu, (wh:coefficient-bounds) and the proof of Lemma 4.4). -/
def centralWeight (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = 1 then 5 / 16 else 1 / 6 * (3 / 8) ^ (i - 2)

/-- Lemma 4.3 of Cao–Fu (wh:coefficient-bounds): for `r = n + 1 ≥ 4` and `i < r`,
`(5r)^i c_(r,i) ≤ b_i` with `b_1 = 5/16` and `b_i = (1/6)(3/8)^(i-2)` for `i ≥ 2`. -/
theorem pow_mul_centralCoeff_le {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n) :
    (5 * ((n : ℝ) + 1)) ^ i * centralCoeff n i ≤ centralWeight i := by
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by lia) with rfl | rfl | h2
  · simp [centralWeight]
  · have h := centralCoeff_one_le hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [centralWeight, pow_one, one_ne_zero, ite_false, ite_true]
    calc 5 * ((n : ℝ) + 1) * centralCoeff n 1 ≤ 5 * ((n : ℝ) + 1) * (1 / (16 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 5 / 16 := by field_simp
  · have h0 : i ≠ 0 := by lia
    have h1 : i ≠ 1 := by lia
    simp only [centralWeight, h0, h1, ↓reduceIte]
    exact (pow_mul_centralCoeff_le_majorant hi).trans (centralMajorant_le h2)

private theorem geom_sum_le_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ m ∈ range K, q ^ m ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := by linarith
  rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
    rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 K]) h1q.le

/-- The weights beyond the first two are geometric: `b_i = (1/6)(3/8)^(i-2)` for `i ≥ 2`. -/
theorem centralWeight_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    centralWeight i = 1 / 6 * (3 / 8) ^ (i - 2) := by
  have h0 : i ≠ 0 := by lia
  have h1 : i ≠ 1 := by lia
  simp only [centralWeight, h0, h1, ↓reduceIte]

/-- The tail of the weights: `Σ_(2 ≤ i < N) b_i x^i ≤ (4/15) x^2` for `0 ≤ x ≤ 1`. -/
theorem sum_centralWeight_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    ∑ i ∈ Ico 2 N, centralWeight i * x ^ i ≤ 4 / 15 * x ^ 2 := by
  have hterm : ∀ i ∈ Ico 2 N, centralWeight i * x ^ i ≤ x ^ 2 * (1 / 6) * (3 / 8) ^ (i - 2) := by
    intro i hi
    have h2 := (mem_Ico.mp hi).1
    rw [centralWeight_of_two_le h2]
    have := pow_le_pow_of_le_one hx0 hx1 h2
    have : (0 : ℝ) ≤ 1 / 6 * (3 / 8) ^ (i - 2) := by positivity
    nlinarith
  calc _ ≤ ∑ i ∈ Ico 2 N, x ^ 2 * (1 / 6) * (3 / 8) ^ (i - 2) := sum_le_sum hterm
    _ = x ^ 2 * (1 / 6) * ∑ k ∈ range (N - 2), (3 / 8 : ℝ) ^ k := by
        rw [← mul_sum, sum_Ico_eq_sum_range]
        simp
    _ ≤ x ^ 2 * (1 / 6) * (1 / (1 - 3 / 8)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one (by norm_num) (by norm_num) _)
          (by positivity)
    _ = 4 / 15 * x ^ 2 := by ring

private theorem pow_mul_sq_le (m : ℕ) :
    (3 / 8 : ℝ) ^ m * ((m : ℝ) + 3) ^ 2 ≤ 9 * (2 / 3) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hq : 9 * ((m : ℝ) + 1 + 3) ^ 2 ≤ 16 * ((m : ℝ) + 3) ^ 2 := by nlinarith
    push_cast
    rw [pow_succ (3 / 8 : ℝ), pow_succ (2 / 3 : ℝ)]
    have h0 : (0 : ℝ) ≤ (3 / 8) ^ m := by positivity
    have h1 := mul_le_mul_of_nonneg_left hq h0
    nlinarith

/-- The weighted sum `Σ_(2 ≤ i < N) b_i (i+1)^2 ≤ 9/2` used for the remaining poles. -/
theorem sum_centralWeight_mul_sq_le (N : ℕ) :
    ∑ i ∈ Ico 2 N, centralWeight i * ((i : ℝ) + 1) ^ 2 ≤ 9 / 2 := by
  have hterm : ∀ k ∈ range (N - 2), centralWeight (2 + k) * (((2 + k : ℕ) : ℝ) + 1) ^ 2 ≤
      3 / 2 * (2 / 3) ^ k := by
    intro k _
    rw [centralWeight_of_two_le (by lia), show 2 + k - 2 = k by lia]
    have := pow_mul_sq_le k
    push_cast
    nlinarith
  calc _ = ∑ k ∈ range (N - 2), centralWeight (2 + k) * (((2 + k : ℕ) : ℝ) + 1) ^ 2 :=
        sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑ k ∈ range (N - 2), 3 / 2 * (2 / 3 : ℝ) ^ k := sum_le_sum hterm
    _ = 3 / 2 * ∑ k ∈ range (N - 2), (2 / 3 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ 3 / 2 * (1 / (1 - 2 / 3)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one (by norm_num) (by norm_num) _)
          (by norm_num)
    _ = 9 / 2 := by norm_num

end RealRooted.CaoFu
