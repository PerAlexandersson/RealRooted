/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.ComparisonNodes
public import RealRooted.CombinatorialExamples.CaoFu.TracePolynomial
import RealRooted.CombinatorialExamples.CaoFu.CentralCoefficients
import RealRooted.CombinatorialExamples.CaoFu.InteriorComparison
import RealRooted.CombinatorialExamples.CaoFu.TraceComparison
import RealRooted.CombinatorialExamples.CaoFu.BinomialBound
import RealRooted.CombinatorialExamples.CaoFu.SmallRanks
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The conjugate-pole comparison for the Cao–Fu pencil

We formalize Lemmas 4.4 (wh:error-bounds) and 4.5 (wh:central) of Cao–Fu, *Real-rooted
Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*, arXiv:2610.40496v1,
RealRooted issue #2189, and deduce Theorem 1.2 (thm:wheel-whirl) for the pencil
`H_r - λ t B_(r-1)` in every rank `r ≥ 3`.

The proof follows Section 4 of the paper. The Lipschitz summation formula
(`EisensteinSeries.qExpansion_identity`) expresses the alternating odd moments of the hyperbolic
secant through the pole sums `P_M(s) = Σ_l (s-(4l+1)πi)^(-M)` (`secantPoleSum`), which gives
the pole representation `crown_eval_neg_exp` of the crown numerator on the negative axis
(paper, (wh:logistic) and (wh:real-pf)). At a central node the leading pole `s - πi` has the
phase `(s-πi)^(2r+1) = ρ^(2r+1)(-1)^j i` (`pole_pow_centralNode`); the remaining poles are
bounded in `secantPole_error_le_one` and `secantPole_error_le_two` (Lemma 4.4); and the
coefficient bounds of Lemma 4.3 from `CentralCoefficients` finish the comparison
`central_comparison` (Lemma 4.5).

The numerical constants differ from the paper: the leading part is bounded below by `11/15`,
the remaining poles by `225/(16π⁴) + 5/(16π²)`, the secant term by `19/100` and the
two-term error by `17/50`; the large ranks are reduced to rank four through
`(2r)! ≥ 8! (18r)^(r-4)` instead of a separate monotonicity argument.
-/

public section

noncomputable section

open Finset Polynomial Real

namespace RealRooted.CaoFu

-- ## Pole sums of the hyperbolic secant

/-- The pole sum `P_M(s) = Σ_(l ∈ ℤ) (s - (4l+1)πi)^(-M)`. Its imaginary part gives the
derivatives of the hyperbolic secant `1/(2 cosh(s/2))` through the pairs of conjugate
poles `±(2k+1)πi`, as in Cao–Fu, equation (wh:real-pf). -/
def secantPoleSum (M : ℕ) (s : ℝ) : ℂ :=
  ∑' l : ℤ, 1 / ((s : ℂ) - (4 * l + 1) * π * Complex.I) ^ M

private theorem one_le_abs_four_mul_add_one (l : ℤ) : 1 ≤ |4 * (l : ℝ) + 1| := by
  have h : (1 : ℤ) ≤ |4 * l + 1| := Int.one_le_abs (by lia)
  exact_mod_cast h

private theorem sq_norm_pole (s : ℝ) (l : ℤ) :
    ‖(s : ℂ) - (4 * l + 1) * π * Complex.I‖ ^ 2 = s ^ 2 + ((4 * l + 1) * π) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem abs_le_norm_pole (s : ℝ) (l : ℤ) :
    |4 * (l : ℝ) + 1| ≤ ‖(s : ℂ) - (4 * l + 1) * π * Complex.I‖ := by
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero, sq_abs, sq_norm_pole]
  nlinarith [sq_nonneg s, sq_nonneg (4 * (l : ℝ) + 1)]

private theorem pole_ne_zero (s : ℝ) (l : ℤ) : (s : ℂ) - (4 * l + 1) * π * Complex.I ≠ 0 := by
  intro h
  have := (one_le_abs_four_mul_add_one l).trans (abs_le_norm_pole s l)
  rw [h, norm_zero] at this
  linarith

private theorem summable_one_div_sq_succ : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem summable_one_div_sq_four_mul_add_one :
    Summable fun l : ℤ => 1 / (4 * (l : ℝ) + 1) ^ 2 := by
  apply Summable.of_nat_of_neg_add_one
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      summable_one_div_sq_succ
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      summable_one_div_sq_succ
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem norm_pole_term_le {M : ℕ} (hM : 2 ≤ M) (s : ℝ) (l : ℤ) :
    ‖1 / ((s : ℂ) - (4 * l + 1) * π * Complex.I) ^ M‖ ≤ 1 / (4 * (l : ℝ) + 1) ^ 2 := by
  have h1 := one_le_abs_four_mul_add_one l
  have h2 := abs_le_norm_pole s l
  rw [norm_div, norm_one, norm_pow]
  apply one_div_le_one_div_of_le (by rw [← sq_abs]; nlinarith)
  calc (4 * (l : ℝ) + 1) ^ 2 = |4 * (l : ℝ) + 1| ^ 2 := (sq_abs _).symm
    _ ≤ ‖(s : ℂ) - (4 * l + 1) * π * Complex.I‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ ≤ _ := pow_le_pow_right₀ (h1.trans h2) hM

/-- The pole sums converge absolutely for `M ≥ 2`. -/
theorem summable_secantPoleSum {M : ℕ} (hM : 2 ≤ M) (s : ℝ) :
    Summable fun l : ℤ => 1 / ((s : ℂ) - (4 * l + 1) * π * Complex.I) ^ M :=
  Summable.of_norm_bounded summable_one_div_sq_four_mul_add_one (norm_pole_term_le hM s)

/-- The pole sums are continuous on the whole real line for `M ≥ 2`. -/
theorem continuous_secantPoleSum {M : ℕ} (hM : 2 ≤ M) : Continuous (secantPoleSum M) :=
  continuous_tsum (fun l => continuous_const.div
    ((Complex.continuous_ofReal.sub continuous_const).pow M)
    fun s => pow_ne_zero _ (pole_ne_zero s l))
    summable_one_div_sq_four_mul_add_one fun l s => norm_pole_term_le hM s l

-- ## The partial-fraction identity

private theorem exp_two_pi_I_mul (s : ℝ) : Complex.exp (2 * π * Complex.I *
    ((1 / 4 : ℂ) + ((s / (4 * π) : ℝ) : ℂ) * Complex.I)) =
    Complex.I * (Real.exp (-(s / 2)) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have : 2 * (π : ℂ) * Complex.I * ((1 / 4 : ℂ) + ((s / (4 * π) : ℝ) : ℂ) * Complex.I) =
      π / 2 * Complex.I + ((-(s / 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]

private theorem one_div_add_int_pow (s : ℝ) (M : ℕ) (l : ℤ) :
    1 / (((1 / 4 : ℂ) + ((s / (4 * π) : ℝ) : ℂ) * Complex.I) + l) ^ M =
      (-4 * π * Complex.I) ^ M * (1 / ((s : ℂ) - (4 * l + 1) * π * Complex.I) ^ M) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : ((1 / 4 : ℂ) + ((s / (4 * π) : ℝ) : ℂ) * Complex.I) + l =
      Complex.I / (4 * (π : ℂ)) * ((s : ℂ) - (4 * l + 1) * π * Complex.I) := by
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have ha : 1 / (Complex.I / (4 * (π : ℂ))) = -4 * π * Complex.I := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hz, mul_pow, ← one_div_mul_one_div, ← one_div_pow (Complex.I / (4 * (π : ℂ))) M, ha]

/-- The imaginary part of the `n`-th term of the `q`-expansion at `q = i e`. -/
private theorem im_pow_mul_I_pow (m n : ℕ) (e : ℝ) :
    ((n : ℂ) ^ (2 * m) * (Complex.I * (e : ℂ)) ^ n).im =
      if Even n then 0 else (-1) ^ (n / 2) * (n : ℝ) ^ (2 * m) * e ^ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    simp only [even_two_mul k, ↓reduceIte]
    have : ((2 * k : ℕ) : ℂ) ^ (2 * m) * ((-1) ^ k * (e : ℂ) ^ (2 * k)) =
        ((((2 * k : ℕ) : ℝ) ^ (2 * m) * ((-1) ^ k * e ^ (2 * k)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_im]
  · rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
    simp only [Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k), ↓reduceIte,
      show (2 * k + 1) / 2 = k by lia]
    have : ((2 * k + 1 : ℕ) : ℂ) ^ (2 * m) * ((-1) ^ k * Complex.I * (e : ℂ) ^ (2 * k + 1)) =
        ((((-1) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m) * e ^ (2 * k + 1)) : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]

/-- The alternating odd moments of the hyperbolic secant as a pole sum, Cao–Fu (wh:logistic)
and (wh:real-pf): for `s > 0` and `m ≥ 1`,
`Σ_q (-1)^q (2q+3)^(2m) e^(-qs) = e^(3s/2) (e^(-s/2) - 2^(2m+1) (2m)! Im P_(2m+1)(s))`.
The proof uses the Lipschitz summation formula (`EisensteinSeries.qExpansion_identity`). -/
theorem hasSum_alternating_odd_pow {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun q : ℕ => (-1 : ℝ) ^ q * (2 * (q : ℝ) + 3) ^ (2 * m) * Real.exp (-(q * s)))
      (Real.exp (3 * s / 2) * (Real.exp (-(s / 2)) -
        2 ^ (2 * m + 1) * ((2 * m).factorial : ℝ) * (secantPoleSum (2 * m + 1) s).im)) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set e : ℝ := Real.exp (-(s / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e < 1 := by rw [he, Real.exp_lt_one_iff]; linarith
  have hz : 0 < ((1 / 4 : ℂ) + ((s / (4 * π) : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    norm_num
    positivity
  have hq := EisensteinSeries.qExpansion_identity (k := 2 * m) (by lia)
    ⟨(1 / 4 : ℂ) + ((s / (4 * π) : ℝ) : ℂ) * Complex.I, hz⟩
  rw [exp_two_pi_I_mul, tsum_congr (one_div_add_int_pow s (2 * m + 1)), tsum_mul_left] at hq
  -- the `q`-series
  set Q := ∑' n : ℕ, (n : ℂ) ^ (2 * m) * (Complex.I * (e : ℂ)) ^ n with hQdef
  have hQsum : Summable fun n : ℕ => (n : ℂ) ^ (2 * m) * (Complex.I * (e : ℂ)) ^ n := by
    refine summable_pow_mul_geometric_of_norm_lt_one (2 * m) ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0]
    exact he1
  have hQ : Q = 2 ^ (2 * m + 1) * ((2 * m).factorial : ℂ) * secantPoleSum (2 * m + 1) s := by
    have hfac : ((2 * m).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (-2 * π * Complex.I : ℂ) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
    have h4 : (-4 * (π : ℂ) * Complex.I) = 2 * (-2 * π * Complex.I) := by ring
    rw [h4, mul_pow, div_mul_eq_mul_div, eq_div_iff hfac] at hq
    apply mul_left_cancel₀ (pow_ne_zero (2 * m + 1) h2)
    rw [secantPoleSum]
    linear_combination -hq
  have hQim : Q.im =
      2 ^ (2 * m + 1) * ((2 * m).factorial : ℝ) * (secantPoleSum (2 * m + 1) s).im := by
    rw [hQ, show (2 : ℂ) ^ (2 * m + 1) * ((2 * m).factorial : ℂ) =
      (((2 : ℝ) ^ (2 * m + 1) * ((2 * m).factorial : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.im_ofReal_mul]
  -- the imaginary parts live on the odd indices
  have him := Complex.hasSum_im hQsum.hasSum
  simp only [im_pow_mul_I_pow] at him
  have hodd : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m) *
      e ^ (2 * k + 1)) Q.im := by
    have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := by
      intro a b h
      simp only at h
      lia
    refine ((hinj.hasSum_iff fun n hn => ?_).mpr him).congr_fun fun k => ?_
    · rcases Nat.even_or_odd n with h | ⟨k, rfl⟩
      · simp only [h, ↓reduceIte]
      · exact absurd ⟨k, rfl⟩ hn
    · simp only [Function.comp_apply, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k),
        ↓reduceIte, show (2 * k + 1) / 2 = k by lia]
  have key : HasSum (fun q : ℕ => (-1 : ℝ) ^ q * (2 * (q : ℝ) + 3) ^ (2 * m) *
      e ^ (2 * q + 3)) (e - Q.im) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hodd).neg
    convert h using 1
    · funext q
      push_cast
      ring
    · simp
  have hexp : ∀ q : ℕ, Real.exp (3 * s / 2) * e ^ (2 * q + 3) = Real.exp (-(q * s)) :=
    fun q => by
      rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
  convert key.mul_left (Real.exp (3 * s / 2)) using 1
  · funext q
    rw [← hexp q]
    ring
  · rw [hQim]

-- ## The pole representation of the crown numerator

/-- The bracket `Σ_j α_j 2^(2j+3) (2j+2)! Im P_(2j+3)(s) - e^(-s/2)/(1+e^(-s))` in the pole
representation of the crown numerator, with `α_j = a_(r-1,j) w_j` and rank `r = n + 2`. -/
def centralBracket (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range (n + 2), principalCoeff (n + 1) j * tangentWeight j * 2 ^ (2 * j + 3) *
      ((2 * j + 2).factorial : ℝ) * (secantPoleSum (2 * j + 3) s).im -
    Real.exp (-(s / 2)) / (1 + Real.exp (-s))

private theorem crown_eval_neg_exp_of_pos (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (crownPolynomial n).eval (-Real.exp (-s)) = -((1 + Real.exp (-s)) ^ (2 * (n + 2) + 1) *
      Real.exp (3 * s / 2) / (2 * 4 ^ (n + 2))) * centralBracket n s := by
  set t : ℝ := -Real.exp (-s) with ht
  have he0 : 0 < Real.exp (-s) := Real.exp_pos _
  have he1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hta : |t| < 1 := by rw [ht, abs_neg, abs_of_pos he0]; exact he1
  set α : ℕ → ℝ := fun j => principalCoeff (n + 1) j * tangentWeight j with hα
  set c : ℕ → ℝ := fun j => 2 ^ (2 * j + 3) * ((2 * j + 2).factorial : ℝ) *
    (secantPoleSum (2 * j + 3) s).im with hc
  have hpow (q : ℕ) : t ^ q = (-1) ^ q * Real.exp (-(q * s)) := by
    rw [ht, neg_pow, ← Real.exp_nat_mul]
    ring_nf
  have hA := hasSum_sum (s := range (n + 2)) fun j _ =>
    (hasSum_alternating_odd_pow hs (m := j + 1) (by lia)).mul_left (α j)
  have hB := hasSum_geometric_of_abs_lt_one hta
  have key := (hA.sub hB).mul_left (1 / (2 * 4 ^ (n + 2)))
  have h1 := hasSum_transferTrace_mul_pow n hta
  have hfun : (fun q : ℕ => transferTrace (n + 2) q * t ^ q) = fun q : ℕ =>
      1 / (2 * 4 ^ (n + 2)) * (∑ j ∈ range (n + 2), α j * ((-1 : ℝ) ^ q *
        (2 * (q : ℝ) + 3) ^ (2 * (j + 1)) * Real.exp (-(q * s))) - t ^ q) := by
    funext q
    rw [transferTrace_eq_centeredTracePolynomial _ _ (by lia), show n + 2 - 1 = n + 1 by lia]
    simp only [centeredTracePolynomial, cosecantPolynomial, eval_mul, eval_C, eval_sub,
      eval_one, eval_finsetSum, eval_pow, eval_X]
    rw [hpow q, show n + 1 + 1 = n + 2 by lia, mul_assoc, sub_mul, sum_mul, one_mul]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    simp only [hα]
    ring
  rw [hfun] at h1
  have huniq := h1.unique key
  set E : ℝ := Real.exp (-(s / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hes : Real.exp (-s) = E ^ 2 := by rw [hE, ← Real.exp_nat_mul]; ring_nf
  have he3 : Real.exp (3 * s / 2) * E ^ 3 = 1 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hsum : ∑ j ∈ range (n + 2), α j = 1 := sum_principalCoeff_mul_tangentWeight (n + 1)
  have hsplit : ∑ j ∈ range (n + 2), α j * (Real.exp (3 * s / 2) * (E -
      2 ^ (2 * (j + 1) + 1) * ((2 * (j + 1)).factorial : ℝ) *
        (secantPoleSum (2 * (j + 1) + 1) s).im)) =
      Real.exp (3 * s / 2) * E - Real.exp (3 * s / 2) * ∑ j ∈ range (n + 2), α j * c j := by
    have hterm : ∀ j ∈ range (n + 2), α j * (Real.exp (3 * s / 2) * (E -
        2 ^ (2 * (j + 1) + 1) * ((2 * (j + 1)).factorial : ℝ) *
          (secantPoleSum (2 * (j + 1) + 1) s).im)) =
        Real.exp (3 * s / 2) * E * α j - Real.exp (3 * s / 2) * (α j * c j) := fun j _ => by
      simp only [hc]
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by lia, show 2 * (j + 1) = 2 * j + 2 by lia]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]
  rw [hsplit] at huniq
  have hbr : centralBracket n s = ∑ j ∈ range (n + 2), α j * c j - E / (1 + E ^ 2) := by
    rw [centralBracket, hes]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [hα, hc]
    ring
  rw [hbr]
  rw [ht, hes, sub_neg_eq_add] at huniq
  rw [ht, hes]
  have h1E : (0 : ℝ) < 1 + E ^ 2 := by positivity
  rw [div_eq_iff (pow_pos h1E _).ne'] at huniq
  rw [huniq]
  field_simp
  linear_combination he3

private theorem continuous_centralBracket (n : ℕ) : Continuous (centralBracket n) := by
  unfold centralBracket
  refine (continuous_finsetSum _ fun j _ => continuous_const.mul
    (Complex.continuous_im.comp (continuous_secantPoleSum (by lia)))).sub ?_
  exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s / 2))).div (by fun_prop)
    fun s => by positivity

/-- The pole representation of the crown numerator on the negative axis, Cao–Fu, equation
(wh:real-pf) combined with Lemma 4.2: for `s ≥ 0` and rank `r = n + 2`,
`H_r(-e^(-s)) = -(1+e^(-s))^(2r+1) e^(3s/2)/(2·4^r) · centralBracket n s`. -/
theorem crown_eval_neg_exp (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (crownPolynomial n).eval (-Real.exp (-s)) = -((1 + Real.exp (-s)) ^ (2 * (n + 2) + 1) *
      Real.exp (3 * s / 2) / (2 * 4 ^ (n + 2))) * centralBracket n s := by
  have hl : Continuous fun s : ℝ => (crownPolynomial n).eval (-Real.exp (-s)) :=
    (crownPolynomial n).continuous.comp (by fun_prop)
  have hr : Continuous fun s : ℝ => -((1 + Real.exp (-s)) ^ (2 * (n + 2) + 1) *
      Real.exp (3 * s / 2) / (2 * 4 ^ (n + 2))) * centralBracket n s :=
    (by fun_prop : Continuous fun s : ℝ => -((1 + Real.exp (-s)) ^ (2 * (n + 2) + 1) *
      Real.exp (3 * s / 2) / (2 * 4 ^ (n + 2)))).mul (continuous_centralBracket n)
  refine Set.EqOn.of_subset_closure (fun x hx => crown_eval_neg_exp_of_pos n hx)
    hl.continuousOn hr.continuousOn Set.Ioi_subset_Ici_self ?_ (Set.mem_Ici.mpr hs)
  rw [closure_Ioi]

-- ## The phase at the central nodes

/-- The modulus `ρ = π / sin θ` of the conjugate pole `s - πi` at a central node. -/
def centralModulus (r j : ℕ) : ℝ := π / Real.sin (π * ((j : ℝ) + 3 / 2) / (2 * r + 1))

private theorem sin_centralAngle_pos {r j : ℕ} (hj : j + 1 ≤ r) :
    0 < Real.sin (π * ((j : ℝ) + 3 / 2) / (2 * r + 1)) := by
  obtain ⟨h0, h1⟩ := centralAngle_mem hj
  exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

/-- The central modulus is positive. -/
theorem centralModulus_pos {r j : ℕ} (hj : j + 1 ≤ r) : 0 < centralModulus r j :=
  div_pos Real.pi_pos (sin_centralAngle_pos hj)

/-- The central node is nonnegative. -/
theorem centralNode_nonneg {r j : ℕ} (hj : j + 1 ≤ r) : 0 ≤ centralNode r j := by
  obtain ⟨h0, h1⟩ := centralAngle_mem hj
  rw [centralNode, Real.cot_eq_cos_div_sin]
  exact mul_nonneg Real.pi_pos.le (div_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩) (sin_centralAngle_pos hj).le)

/-- `ρ² = s² + π²` at the central nodes. -/
theorem centralModulus_sq {r j : ℕ} (hj : j + 1 ≤ r) :
    centralModulus r j ^ 2 = centralNode r j ^ 2 + π ^ 2 := by
  have hs := (sin_centralAngle_pos hj).ne'
  rw [centralModulus, centralNode, Real.cot_eq_cos_div_sin]
  set θ : ℝ := π * ((j : ℝ) + 3 / 2) / (2 * r + 1)
  field_simp
  linarith [Real.sin_sq_add_cos_sq θ]

/-- The phase identity at a central node: `(s - πi)^(2r+1) = ρ^(2r+1) (-1)^j i`. -/
theorem pole_pow_centralNode {r j : ℕ} (hj : j + 1 ≤ r) :
    ((centralNode r j : ℂ) - π * Complex.I) ^ (2 * r + 1) =
      ((centralModulus r j ^ (2 * r + 1) : ℝ) : ℂ) * ((-1) ^ j * Complex.I) := by
  set θ : ℝ := π * ((j : ℝ) + 3 / 2) / (2 * r + 1) with hθ
  have hs := (sin_centralAngle_pos hj).ne'
  have hz : (centralNode r j : ℂ) - π * Complex.I =
      (centralModulus r j : ℂ) * (Complex.cos ((-θ : ℝ) : ℂ) +
        Complex.sin ((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, centralNode,
      centralModulus, ← hθ, Real.cot_eq_cos_div_sin]
    have hs' : Complex.sin (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hs
    push_cast
    field_simp
    ring
  have hM : (((2 * r + 1 : ℕ) : ℂ) * ((-θ : ℝ) : ℂ)) =
      ((-(((j : ℝ) + 1) * π + π / 2) : ℝ) : ℂ) := by
    rw [hθ]
    have : (2 * (r : ℂ) + 1) ≠ 0 := by exact_mod_cast (by lia : 2 * r + 1 ≠ 0)
    push_cast
    field_simp
    ring
  rw [hz, mul_pow, Complex.cos_add_sin_mul_I_pow, hM, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi]
  push_cast
  ring

/-- The leading poles at a central node: for `i ≤ r`,
`(-1)^(j+1) ρ^(2r+1) Im (s - πi)^(-(2(r-i)+1)) = Re (s - πi)^(2i)`. -/
theorem im_inv_pole_pow_centralNode {r j i : ℕ} (hj : j + 1 ≤ r) (hi : i ≤ r) :
    (-1) ^ (j + 1) * centralModulus r j ^ (2 * r + 1) *
        (1 / ((centralNode r j : ℂ) - π * Complex.I) ^ (2 * (r - i) + 1)).im =
      (((centralNode r j : ℂ) - π * Complex.I) ^ (2 * i)).re := by
  set ζ : ℂ := (centralNode r j : ℂ) - π * Complex.I with hζ
  have hρ := centralModulus_pos hj
  have hζ0 : ζ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hζ, Real.pi_ne_zero] at this
  have hpow := pole_pow_centralNode hj
  rw [← hζ] at hpow
  have h1 : 1 / ζ ^ (2 * (r - i) + 1) = ζ ^ (2 * i) / ζ ^ (2 * r + 1) := by
    rw [eq_div_iff (pow_ne_zero _ hζ0), show 2 * r + 1 = 2 * (r - i) + 1 + 2 * i by lia, pow_add]
    field_simp
    ring
  have h2 : ζ ^ (2 * i) / ζ ^ (2 * r + 1) =
      ((-(-1) ^ j / centralModulus r j ^ (2 * r + 1) : ℝ) : ℂ) * (ζ ^ (2 * i) * Complex.I) := by
    rw [hpow]
    have : (centralModulus r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq, show (-1 : ℂ) ^ (j * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
    ring
  rw [h1, h2, Complex.im_ofReal_mul, Complex.mul_I_im]
  field_simp
  have h3 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination (ζ ^ (2 * i)).re * h3

-- ## The remaining poles

private theorem sum_range_le_of_telescope {φ g : ℕ → ℝ} (h0 : φ 0 = 0)
    (hg : ∀ k, φ (k + 1) ≤ g k - g (k + 1)) (hgn : ∀ k, 0 ≤ g k) (n : ℕ) :
    ∑ k ∈ range n, φ k ≤ g 0 := by
  rcases n with _ | m
  · simpa using hgn 0
  rw [sum_range_succ', h0, add_zero]
  calc ∑ k ∈ range m, φ (k + 1) ≤ ∑ k ∈ range m, (g k - g (k + 1)) := sum_le_sum fun k _ => hg k
    _ = g 0 - g m := sum_range_sub' g m
    _ ≤ g 0 := by linarith [hgn m]

private theorem tsum_le_of_telescope {φ g : ℕ → ℝ} (hφ : ∀ k, 0 ≤ φ k) (h0 : φ 0 = 0)
    (hg : ∀ k, φ (k + 1) ≤ g k - g (k + 1)) (hgn : ∀ k, 0 ≤ g k) :
    Summable φ ∧ ∑' k, φ k ≤ g 0 :=
  ⟨summable_of_sum_range_le hφ (sum_range_le_of_telescope h0 hg hgn),
    Real.tsum_le_of_sum_range_le hφ (sum_range_le_of_telescope h0 hg hgn)⟩

private theorem tsum_inv_mul_succ :
    Summable (fun k : ℕ => 1 / ((k : ℝ) * (k + 1))) ∧
      ∑' k : ℕ, 1 / ((k : ℝ) * (k + 1)) ≤ 1 := by
  have h := tsum_le_of_telescope (φ := fun k : ℕ => 1 / ((k : ℝ) * (k + 1)))
    (g := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k => by positivity) (by simp)
    (fun k => by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      exact le_of_eq (by field_simp; ring))
    (fun k => by positivity)
  simpa using h

private theorem tsum_inv_mul_succ_sq :
    Summable (fun k : ℕ => 1 / ((k : ℝ) * (k + 1)) ^ 2) ∧
      ∑' k : ℕ, 1 / ((k : ℝ) * (k + 1)) ^ 2 ≤ 1 / 3 := by
  have h := tsum_le_of_telescope (φ := fun k : ℕ => 1 / ((k : ℝ) * (k + 1)) ^ 2)
    (g := fun k : ℕ => 1 / (3 * ((k : ℝ) + 1) ^ 3)) (fun k => by positivity) (by simp)
    (fun k => by
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by positivity : (0 : ℝ) < k + 1) 3,
        pow_pos (by positivity : (0 : ℝ) < k + 1) 4, pow_pos (by positivity : (0 : ℝ) < k + 2) 3])
    (fun k => by positivity)
  simpa using h

/-- A sum over `ℤ` dominated along `4l+1 = ±(2k+1)` by a sum over `ℕ`. -/
private theorem tsum_int_le {f : ℤ → ℝ} {φ : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) (hφ : Summable φ)
    (h1 : ∀ n : ℕ, f n ≤ φ (2 * n)) (h2 : ∀ n : ℕ, f (-(n + 1)) ≤ φ (2 * n + 1)) :
    Summable f ∧ ∑' l, f l ≤ ∑' k, φ k := by
  have he : Summable fun n : ℕ => φ (2 * n) :=
    hφ.comp_injective fun a b h => by simpa using h
  have ho : Summable fun n : ℕ => φ (2 * n + 1) :=
    hφ.comp_injective fun a b h => by simpa using h
  have s1 : Summable fun n : ℕ => f n := Summable.of_nonneg_of_le (fun n => hf n) h1 he
  have s2 : Summable fun n : ℕ => f (-(n + 1)) :=
    Summable.of_nonneg_of_le (fun n => hf _) h2 ho
  refine ⟨Summable.of_nat_of_neg_add_one s1 s2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one s1 s2, ← tsum_even_add_odd he ho]
  exact add_le_add (s1.tsum_le_tsum h1 he) (s2.tsum_le_tsum h2 ho)

private theorem pow_ratio_le_sq {ρ Z : ℝ} (hρ : 0 < ρ) (hρZ : ρ ≤ Z) (p : ℕ) :
    ρ ^ (2 * p + 1) / Z ^ (2 * p + 1) ≤ (ρ ^ 2 / Z ^ 2) ^ p := by
  have hZ : 0 < Z := hρ.trans_le hρZ
  rw [← div_pow, ← div_pow, ← pow_mul, pow_succ]
  have h0 : 0 ≤ ρ / Z := by positivity
  have h1 : ρ / Z ≤ 1 := (div_le_one hZ).mpr hρZ
  exact mul_le_of_le_one_right (pow_nonneg h0 _) h1

/-- One remaining pole, crude form: `(ρ/Z)^(2p+1) ≤ ρ²/(4π²k(k+1))`. -/
private theorem pole_ratio_le_one {ρ Z : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) (hZ : 0 < Z)
    (hZρ : Z ^ 2 = ρ ^ 2 + 4 * π ^ 2 * (k * (k + 1))) {p : ℕ} (hp : 1 ≤ p) :
    ρ ^ (2 * p + 1) / Z ^ (2 * p + 1) ≤ ρ ^ 2 / (4 * π ^ 2) * (1 / ((k : ℝ) * (k + 1))) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < 4 * π ^ 2 * ((k : ℝ) * (k + 1)) := by positivity
  have hρZ : ρ ≤ Z := by nlinarith
  refine (pow_ratio_le_sq hρ hρZ p).trans ?_
  have hb0 : 0 ≤ ρ ^ 2 / Z ^ 2 := by positivity
  have hb1 : ρ ^ 2 / Z ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  refine (pow_le_of_le_one hb0 hb1 (by lia)).trans ?_
  rw [hZρ, div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left (by positivity) hδ (by linarith [sq_nonneg ρ])

private theorem sq_mul_sq_le_one_add_pow {γ : ℝ} (hγ : 0 ≤ γ) {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ 2 * γ ^ 2 / 4 ≤ (1 + γ) ^ p := by
  have key : ∀ m : ℕ, 1 + m * γ + m * (m - 1) / 2 * γ ^ 2 ≤ (1 + γ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmm : (0 : ℝ) ≤ m * (m - 1) := by
        rcases m with _ | m
        · simp
        · push_cast
          nlinarith
      have hm3 : 0 ≤ (m : ℝ) * (m - 1) / 2 * γ ^ 3 :=
        mul_nonneg (div_nonneg hmm two_pos.le) (pow_nonneg hγ 3)
      push_cast
      calc 1 + ((m : ℝ) + 1) * γ + (m + 1) * (m + 1 - 1) / 2 * γ ^ 2
          ≤ (1 + m * γ + m * (m - 1) / 2 * γ ^ 2) * (1 + γ) := by nlinarith
        _ ≤ (1 + γ) ^ m * (1 + γ) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + γ) ^ (m + 1) := (pow_succ _ _).symm
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine le_trans ?_ (key p)
  nlinarith [sq_nonneg γ, mul_nonneg (by linarith : (0 : ℝ) ≤ p - 2) (sq_nonneg γ),
    mul_nonneg (by linarith : (0 : ℝ) ≤ p) hγ]

/-- One remaining pole, fine form for `p ≥ 2`:
`(ρ/Z)^(2p+1) ≤ ρ⁴/(4p²π⁴) · 1/(k(k+1))²`. -/
private theorem pole_ratio_le_two {ρ Z : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) (hZ : 0 < Z)
    (hZρ : Z ^ 2 = ρ ^ 2 + 4 * π ^ 2 * (k * (k + 1))) {p : ℕ} (hp : 2 ≤ p) :
    ρ ^ (2 * p + 1) / Z ^ (2 * p + 1) ≤
      ρ ^ 4 / (4 * p ^ 2 * π ^ 4) * (1 / ((k : ℝ) * (k + 1)) ^ 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hρZ : ρ ≤ Z := by nlinarith [sq_nonneg (π * k)]
  refine (pow_ratio_le_sq hρ hρZ p).trans ?_
  set γ : ℝ := 4 * π ^ 2 * (k * (k + 1)) / ρ ^ 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hb : ρ ^ 2 / Z ^ 2 = 1 / (1 + γ) := by
    rw [hZρ, hγ]
    field_simp
  rw [hb, one_div_pow]
  have h := sq_mul_sq_le_one_add_pow hγ0.le hp
  calc 1 / (1 + γ) ^ p ≤ 1 / ((p : ℝ) ^ 2 * γ ^ 2 / 4) :=
        one_div_le_one_div_of_le (by positivity) h
    _ = _ := by
      rw [hγ]
      field_simp

private theorem norm_pole_sq (s : ℝ) (n : ℕ) :
    ‖(s : ℂ) - (4 * ((n : ℤ) : ℂ) + 1) * π * Complex.I‖ ^ 2 =
      (s ^ 2 + π ^ 2) + 4 * π ^ 2 * (((2 * n : ℕ) : ℝ) * ((2 * n : ℕ) + 1)) := by
  rw [sq_norm_pole]
  push_cast
  ring

private theorem norm_pole_neg_sq (s : ℝ) (n : ℕ) :
    ‖(s : ℂ) - (4 * ((-(n + 1) : ℤ) : ℂ) + 1) * π * Complex.I‖ ^ 2 =
      (s ^ 2 + π ^ 2) + 4 * π ^ 2 * (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) + 1)) := by
  rw [sq_norm_pole]
  push_cast
  ring

/-- The poles other than `s - πi`, with a majorant `φ` along `|4l+1| = 2k+1`. -/
private theorem pole_error_le {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ^ 2 = s ^ 2 + π ^ 2) {p : ℕ}
    (hp : 1 ≤ p) {φ : ℕ → ℝ} (hφ : Summable φ) (hφ0 : φ 0 = 0)
    (hbound : ∀ k : ℕ, 1 ≤ k → ∀ Z : ℝ, 0 < Z → Z ^ 2 = ρ ^ 2 + 4 * π ^ 2 * (k * (k + 1)) →
      ρ ^ (2 * p + 1) / Z ^ (2 * p + 1) ≤ φ k) :
    ρ ^ (2 * p + 1) * ‖secantPoleSum (2 * p + 1) s - 1 / ((s : ℂ) - π * Complex.I) ^ (2 * p + 1)‖ ≤
      ∑' k, φ k := by
  set F : ℤ → ℂ := fun l => 1 / ((s : ℂ) - (4 * l + 1) * π * Complex.I) ^ (2 * p + 1) with hF
  have hsum : Summable F := summable_secantPoleSum (by lia) s
  have h0 : F 0 = 1 / ((s : ℂ) - π * Complex.I) ^ (2 * p + 1) := by simp [hF]
  have hsplit : secantPoleSum (2 * p + 1) s - 1 / ((s : ℂ) - π * Complex.I) ^ (2 * p + 1) =
      ∑' l, if l = 0 then 0 else F l := by
    rw [secantPoleSum, ← h0, hsum.tsum_eq_add_tsum_ite 0, add_sub_cancel_left]
  have hnorm (l : ℤ) : ‖if l = 0 then 0 else F l‖ ≤ 1 / (4 * (l : ℝ) + 1) ^ 2 := by
    split_ifs
    · rw [norm_zero]
      positivity
    · exact norm_pole_term_le (by lia) s l
  have hns : Summable fun l : ℤ => ‖if l = 0 then 0 else F l‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hnorm summable_one_div_sq_four_mul_add_one
  have hterm (l : ℤ) (hl : l ≠ 0) {k : ℕ} (hk : 1 ≤ k)
      (hZ : ‖(s : ℂ) - (4 * (l : ℂ) + 1) * π * Complex.I‖ ^ 2 =
        ρ ^ 2 + 4 * π ^ 2 * (k * (k + 1))) :
      ρ ^ (2 * p + 1) * ‖if l = 0 then 0 else F l‖ ≤ φ k := by
    simp only [hl, ↓reduceIte, hF]
    rw [norm_div, norm_one, norm_pow, ← div_eq_mul_one_div]
    exact hbound k hk _ (norm_pos_iff.mpr (pole_ne_zero s l)) hZ
  have hint := tsum_int_le (f := fun l => ρ ^ (2 * p + 1) * ‖if l = 0 then 0 else F l‖)
    (fun l => by positivity) hφ
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hφ0]
      · exact hterm n (by exact_mod_cast hn.ne') (by lia) (by rw [norm_pole_sq, hρs]))
    (fun n => hterm (-(n + 1)) (by lia) (by lia) (by rw [norm_pole_neg_sq, hρs]))
  rw [hsplit]
  calc ρ ^ (2 * p + 1) * ‖∑' l, if l = 0 then 0 else F l‖
      ≤ ρ ^ (2 * p + 1) * ∑' l, ‖if l = 0 then 0 else F l‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hns) (by positivity)
    _ = ∑' l, ρ ^ (2 * p + 1) * ‖if l = 0 then 0 else F l‖ := (tsum_mul_left).symm
    _ ≤ ∑' k, φ k := hint.2

/-- Lemma 4.4, crude form of the remaining-pole bound, used for `M = 3`: for `p ≥ 1`,
`ρ^(2p+1) |P_(2p+1)(s) - (s-πi)^(-(2p+1))| ≤ ρ²/(4π²)` where `ρ² = s² + π²`. -/
theorem secantPole_error_le_one {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ^ 2 = s ^ 2 + π ^ 2) {p : ℕ}
    (hp : 1 ≤ p) :
    ρ ^ (2 * p + 1) * ‖secantPoleSum (2 * p + 1) s - 1 / ((s : ℂ) - π * Complex.I) ^ (2 * p + 1)‖ ≤
      ρ ^ 2 / (4 * π ^ 2) := by
  obtain ⟨hs, hle⟩ := tsum_inv_mul_succ
  refine (pole_error_le hρ hρs hp (hs.mul_left (ρ ^ 2 / (4 * π ^ 2))) (by simp)
    fun k hk Z hZ hZρ => pole_ratio_le_one hρ hk hZ hZρ hp).trans ?_
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right (by positivity) hle

/-- Lemma 4.4, the remaining poles for `M = 2p+1 ≥ 5`:
`ρ^(2p+1) |P_(2p+1)(s) - (s-πi)^(-(2p+1))| ≤ ρ⁴/(12p²π⁴)`. -/
theorem secantPole_error_le_two {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ^ 2 = s ^ 2 + π ^ 2) {p : ℕ}
    (hp : 2 ≤ p) :
    ρ ^ (2 * p + 1) * ‖secantPoleSum (2 * p + 1) s - 1 / ((s : ℂ) - π * Complex.I) ^ (2 * p + 1)‖ ≤
      ρ ^ 4 / (12 * p ^ 2 * π ^ 4) := by
  obtain ⟨hs, hle⟩ := tsum_inv_mul_succ_sq
  refine (pole_error_le hρ hρs (by lia) (hs.mul_left (ρ ^ 4 / (4 * p ^ 2 * π ^ 4))) (by simp)
    fun k hk Z hZ hZρ => pole_ratio_le_two hρ hk hZ hZρ hp).trans ?_
  rw [tsum_mul_left]
  calc ρ ^ 4 / (4 * p ^ 2 * π ^ 4) * ∑' k : ℕ, 1 / ((k : ℝ) * (k + 1)) ^ 2
      ≤ ρ ^ 4 / (4 * p ^ 2 * π ^ 4) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ρ ^ 4 / (12 * p ^ 2 * π ^ 4) := by
      field_simp
      ring

-- ## Numerical bounds

private theorem factorial_mul_pow_le (a t : ℕ) :
    a.factorial * ((a + 1) * (a + 2 * t)) ^ t ≤ (a + 2 * t).factorial := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    have h := ih (a + 1)
    have hle : (a + 1) * (a + 2 * (t + 1)) ≤ (a + 1 + 1) * (a + 1 + 2 * t) := by nlinarith
    calc a.factorial * ((a + 1) * (a + 2 * (t + 1))) ^ (t + 1)
        = (a + 2 * (t + 1)) * ((a + 1) * a.factorial) * ((a + 1) * (a + 2 * (t + 1))) ^ t := by
          ring
      _ ≤ (a + 2 * (t + 1)) * ((a + 1) * a.factorial) * ((a + 1 + 1) * (a + 1 + 2 * t)) ^ t := by
          gcongr
      _ = (a + 2 * (t + 1)) * ((a + 1).factorial * ((a + 1 + 1) * (a + 1 + 2 * t)) ^ t) := by
          rw [Nat.factorial_succ]
          ring
      _ ≤ (a + 2 * (t + 1)) * (a + 1 + 2 * t).factorial := Nat.mul_le_mul_left _ h
      _ = (a + 2 * (t + 1)).factorial := by
          rw [show a + 2 * (t + 1) = (a + 1 + 2 * t) + 1 by lia, Nat.factorial_succ]

/-- The reduction to rank four: `y^r π^(2r)/(4^r (2r)!) ≤ y^4 π^8/(4^4 8!)` for `y ≤ 5r`. -/
private theorem pow_mul_pi_pow_le {r : ℕ} (hr : 4 ≤ r) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 5 * r) :
    y ^ r * π ^ (2 * r) * (4 ^ 4 * 40320) ≤
      y ^ 4 * π ^ 8 * (4 ^ r * ((2 * r).factorial : ℝ)) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 4 := ⟨r - 4, by lia⟩
  have hfac : (40320 : ℝ) * (18 * ((t : ℝ) + 4)) ^ t ≤ ((2 * (t + 4)).factorial : ℝ) := by
    have h := factorial_mul_pow_le 8 t
    calc (40320 : ℝ) * (18 * ((t : ℝ) + 4)) ^ t =
          ((Nat.factorial 8 * ((8 + 1) * (8 + 2 * t)) ^ t : ℕ) : ℝ) := by
          rw [show Nat.factorial 8 = 40320 by decide]
          push_cast
          ring_nf
      _ ≤ ((8 + 2 * t).factorial : ℝ) := by exact_mod_cast h
      _ = ((2 * (t + 4)).factorial : ℝ) := by rw [show 8 + 2 * t = 2 * (t + 4) by lia]
  have hπ10 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hyπ : y * π ^ 2 ≤ 4 * (18 * ((t : ℝ) + 4)) := by
    push_cast at hy
    nlinarith [sq_nonneg π]
  calc y ^ (t + 4) * π ^ (2 * (t + 4)) * (4 ^ 4 * 40320)
      = y ^ 4 * π ^ 8 * (4 ^ 4 * 40320) * (y * π ^ 2) ^ t := by ring
    _ ≤ y ^ 4 * π ^ 8 * (4 ^ 4 * 40320) * (4 * (18 * ((t : ℝ) + 4))) ^ t := by gcongr
    _ = y ^ 4 * π ^ 8 * 4 ^ (t + 4) * (40320 * (18 * ((t : ℝ) + 4)) ^ t) := by
      rw [mul_pow]
      ring
    _ ≤ y ^ 4 * π ^ 8 * 4 ^ (t + 4) * ((2 * (t + 4)).factorial : ℝ) := by gcongr
    _ = _ := by ring

/-- `cosh x ≥ 1 + x²/2` gives `ρ² ≤ π² cosh(s/2)`, in the form `2Eρ² ≤ π²(1+E²)` with
`E = e^(-s/2)`. -/
private theorem two_mul_exp_mul_le (s : ℝ) :
    2 * Real.exp (-(s / 2)) * (s ^ 2 + π ^ 2) ≤ π ^ 2 * (1 + Real.exp (-(s / 2)) ^ 2) := by
  have hc := sum_le_hasSum (range 2)
    (fun i _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
    (Real.hasSum_cosh (s / 2))
  simp only [sum_range_succ, sum_range_zero] at hc
  norm_num at hc
  rw [Real.cosh_eq] at hc
  have hE := Real.exp_pos (-(s / 2))
  have hprod : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hπ : 8 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : 2 + s ^ 2 / 4 ≤ Real.exp (s / 2) + Real.exp (-(s / 2)) := by nlinarith
  have h2 : Real.exp (-(s / 2)) * (2 + s ^ 2 / 4) ≤ 1 + Real.exp (-(s / 2)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg π), mul_nonneg hE.le (sq_nonneg s),
    mul_nonneg (mul_nonneg hE.le (sq_nonneg s)) (by linarith : (0 : ℝ) ≤ π ^ 2 - 8)]

private theorem tangentWeight_lower {r : ℕ} {T : ℝ} (hr : 1 ≤ r) (hT : T = tangentWeight (r - 1)) :
    4 * (4 ^ r * 4 ^ r) * ((2 * r).factorial : ℝ) ≤
      π ^ (2 * r) * (T * 2 ^ (2 * r + 1) * ((2 * r).factorial : ℝ)) := by
  have h := two_mul_pow_le_tangentWeight (r - 1)
  rw [show r - 1 + 1 = r by lia, ← hT] at h
  have hπ : 0 < π ^ (2 * r) := by positivity
  have h2 : (2 : ℝ) ^ (2 * r + 1) = 2 * 4 ^ r := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have h3 : π ^ (2 * r) * (2 * (2 / π) ^ (2 * r)) = 2 * 4 ^ r := by
    rw [div_pow, pow_mul 2]
    field_simp
    norm_num
  have hk : 2 * 4 ^ r ≤ π ^ (2 * r) * T := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h hπ.le
  have hf : (0 : ℝ) ≤ 2 * 4 ^ r * ((2 * r).factorial : ℝ) := by positivity
  rw [h2]
  calc 4 * (4 ^ r * 4 ^ r) * ((2 * r).factorial : ℝ) =
        2 * 4 ^ r * (2 * 4 ^ r * ((2 * r).factorial : ℝ)) := by ring
    _ ≤ π ^ (2 * r) * T * (2 * 4 ^ r * ((2 * r).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hk hf
    _ = _ := by ring

private theorem sq_core_bound (E : ℝ) : E ≤ 3 / 10 * (1 + E ^ 2) ^ 3 := by
  nlinarith [sq_nonneg (E ^ 2 - 1 / 5), sq_nonneg (E - 1 / 2), sq_nonneg (E - 1 / 3)]

private theorem e3_core {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 < E)
    (hρE : 2 * E * ρ ^ 2 ≤ π ^ 2 * (1 + E ^ 2)) :
    ρ ^ 9 * π ^ 8 * E ^ 5 / (512 * 40320 * (1 + E ^ 2) ^ 6) ≤ 17 / 50 := by
  have h1E : 0 < 1 + E ^ 2 := by positivity
  have hx : ρ ^ 2 ≤ π ^ 2 * (1 + E ^ 2) / (2 * E) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h18 : ρ ^ 18 ≤ (π ^ 2 * (1 + E ^ 2) / (2 * E)) ^ 9 := by
    rw [show ρ ^ 18 = (ρ ^ 2) ^ 9 by ring]
    exact pow_le_pow_left₀ (by positivity) hx 9
  have hpi : π ^ 34 ≤ 3.1416 ^ 34 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 34
  have hsq : (ρ ^ 9 * π ^ 8 * E ^ 5 / (512 * 40320 * (1 + E ^ 2) ^ 6)) ^ 2 ≤ (17 / 50) ^ 2 := by
    calc (ρ ^ 9 * π ^ 8 * E ^ 5 / (512 * 40320 * (1 + E ^ 2) ^ 6)) ^ 2
        = ρ ^ 18 * (π ^ 16 * E ^ 10 / ((512 * 40320) ^ 2 * (1 + E ^ 2) ^ 12)) := by
          field_simp
      _ ≤ (π ^ 2 * (1 + E ^ 2) / (2 * E)) ^ 9 *
            (π ^ 16 * E ^ 10 / ((512 * 40320) ^ 2 * (1 + E ^ 2) ^ 12)) :=
          mul_le_mul_of_nonneg_right h18 (by positivity)
      _ = π ^ 34 * E / (2 ^ 9 * (512 * 40320) ^ 2 * (1 + E ^ 2) ^ 3) := by
          field_simp
      _ ≤ π ^ 34 * (3 / 10 * (1 + E ^ 2) ^ 3) / (2 ^ 9 * (512 * 40320) ^ 2 * (1 + E ^ 2) ^ 3) := by
          gcongr
          exact sq_core_bound E
      _ = π ^ 34 * (3 / 10) / (2 ^ 9 * (512 * 40320) ^ 2) := by
          field_simp
      _ ≤ 3.1416 ^ 34 * (3 / 10) / (2 ^ 9 * (512 * 40320) ^ 2) := by gcongr
      _ ≤ (17 / 50) ^ 2 := by norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp hsq

/-- The weight of the two-term expansion error: `E3 ≤ 17/50` after normalization. -/
private theorem e3_bound {r : ℕ} (hr : 4 ≤ r) {ρ E T : ℝ} (hρ : 0 < ρ) (hE : 0 < E)
    (hρE : 2 * E * ρ ^ 2 ≤ π ^ 2 * (1 + E ^ 2)) (h5 : ρ ^ 2 ≤ 5 * r)
    (hT : T = tangentWeight (r - 1)) :
    ρ ^ (2 * r + 1) * (2 * 4 ^ r * E ^ 5 / (1 + E ^ 2) ^ (r + 2)) ≤
      17 / 50 * (T * 2 ^ (2 * r + 1) * ((2 * r).factorial : ℝ)) := by
  have hG := e3_core hρ hE hρE
  have hb := pow_mul_pi_pow_le hr (sq_nonneg ρ) h5
  have hT' := tangentWeight_lower (by lia) hT
  have h1E : 1 ≤ 1 + E ^ 2 := by nlinarith
  have h6 : (1 + E ^ 2) ^ 6 ≤ (1 + E ^ 2) ^ (r + 2) := pow_le_pow_right₀ h1E (by lia)
  set F : ℝ := ((2 * r).factorial : ℝ)
  have hF : 0 < F := by positivity
  have hK : 0 < π ^ (2 * r) * (4 ^ 4 * 40320) := by positivity
  have step : ρ ^ (2 * r + 1) * (2 * 4 ^ r * E ^ 5 / (1 + E ^ 2) ^ (r + 2)) ≤
      ρ ^ (2 * r + 1) * (2 * 4 ^ r * E ^ 5 / (1 + E ^ 2) ^ 6) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h6)
      (by positivity)
  refine step.trans (le_of_mul_le_mul_right ?_ hK)
  calc ρ ^ (2 * r + 1) * (2 * 4 ^ r * E ^ 5 / (1 + E ^ 2) ^ 6) * (π ^ (2 * r) * (4 ^ 4 * 40320))
      = 2 * ρ * 4 ^ r * E ^ 5 / (1 + E ^ 2) ^ 6 *
          ((ρ ^ 2) ^ r * π ^ (2 * r) * (4 ^ 4 * 40320)) := by
        rw [pow_succ, pow_mul]
        ring
    _ ≤ 2 * ρ * 4 ^ r * E ^ 5 / (1 + E ^ 2) ^ 6 * ((ρ ^ 2) ^ 4 * π ^ 8 * (4 ^ r * F)) := by
        gcongr
    _ = ρ ^ 9 * π ^ 8 * E ^ 5 / (512 * 40320 * (1 + E ^ 2) ^ 6) *
          (1024 * 40320 * (4 ^ r * 4 ^ r) * F) := by
        field_simp
        ring
    _ ≤ 17 / 50 * (1024 * 40320 * (4 ^ r * 4 ^ r) * F) := by gcongr
    _ = 17 / 50 * (4 ^ 4 * 40320) * (4 * (4 ^ r * 4 ^ r) * F) := by ring
    _ ≤ 17 / 50 * (4 ^ 4 * 40320) * (π ^ (2 * r) * (T * 2 ^ (2 * r + 1) * F)) := by gcongr
    _ = _ := by ring

private theorem poly_le_four_pow {r : ℕ} (hr : 4 ≤ r) :
    (4 * (r : ℝ) + 5) * (r : ℝ) ^ 3 * 256 ≤ 1344 * 4 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [pow_succ (4 : ℝ) m]
    have h : (4 * ((m : ℝ) + 1) + 5) * ((m : ℝ) + 1) ^ 3 ≤
        4 * ((4 * (m : ℝ) + 5) * (m : ℝ) ^ 3) := by
      nlinarith [pow_pos (by linarith : (0 : ℝ) < m) 3, pow_pos (by linarith : (0 : ℝ) < m) 2]
    nlinarith

/-- The weight of the real secant term: `E2 ≤ 19/100` after normalization. -/
private theorem e2_bound {r : ℕ} (hr : 4 ≤ r) {ρ E T : ℝ} (hρ : 0 < ρ) (hE : 0 < E)
    (hρE : 2 * E * ρ ^ 2 ≤ π ^ 2 * (1 + E ^ 2)) (h5 : ρ ^ 2 ≤ 5 * r)
    (hT : T = tangentWeight (r - 1)) :
    ρ ^ (2 * r + 1) * (E / (1 + E ^ 2)) ≤
      19 / 100 * (T * 2 ^ (2 * r + 1) * ((2 * r).factorial : ℝ)) := by
  have hb := pow_mul_pi_pow_le hr (sq_nonneg ρ) h5
  have hT' := tangentWeight_lower (by lia) hT
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hg : E / (1 + E ^ 2) ≤ π ^ 2 / (2 * ρ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hρr : ρ ≤ r + 5 / 4 := by nlinarith [sq_nonneg ((r : ℝ) - 5 / 4)]
  have hρ7 : ρ ^ 7 ≤ ((r : ℝ) + 5 / 4) * (5 * r) ^ 3 := by
    rw [show ρ ^ 7 = ρ * (ρ ^ 2) ^ 3 by ring]
    exact mul_le_mul hρr (pow_le_pow_left₀ (sq_nonneg ρ) h5 3) (by positivity) (by positivity)
  have hpoly : ((r : ℝ) + 5 / 4) * (5 * r) ^ 3 ≤ 168000 * 4 ^ r / 1024 := by
    have := poly_le_four_pow hr
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hpi : π ^ 10 ≤ 3.1416 ^ 10 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 10
  set F : ℝ := ((2 * r).factorial : ℝ)
  have hF : 0 < F := by positivity
  have hK : 0 < π ^ (2 * r) * (4 ^ 4 * 40320) := by positivity
  refine le_of_mul_le_mul_right ?_ hK
  calc ρ ^ (2 * r + 1) * (E / (1 + E ^ 2)) * (π ^ (2 * r) * (4 ^ 4 * 40320))
      ≤ ρ ^ (2 * r + 1) * (π ^ 2 / (2 * ρ ^ 2)) * (π ^ (2 * r) * (4 ^ 4 * 40320)) := by gcongr
    _ = ρ * π ^ 2 / (2 * ρ ^ 2) * ((ρ ^ 2) ^ r * π ^ (2 * r) * (4 ^ 4 * 40320)) := by
        rw [pow_succ, pow_mul]
        ring
    _ ≤ ρ * π ^ 2 / (2 * ρ ^ 2) * ((ρ ^ 2) ^ 4 * π ^ 8 * (4 ^ r * F)) := by gcongr
    _ = ρ ^ 7 * π ^ 10 * 4 ^ r * F / 2 := by
        field_simp
    _ ≤ (168000 * 4 ^ r / 1024) * 3.1416 ^ 10 * 4 ^ r * F / 2 := by gcongr; exact hρ7.trans hpoly
    _ = 168000 / 1024 * 3.1416 ^ 10 / 2 * (4 ^ r * 4 ^ r * F) := by ring
    _ ≤ 19 / 100 * (4 ^ 4 * 40320) * 4 * (4 ^ r * 4 ^ r * F) := by gcongr; norm_num
    _ = 19 / 100 * (4 ^ 4 * 40320) * (4 * (4 ^ r * 4 ^ r) * F) := by ring
    _ ≤ 19 / 100 * (4 ^ 4 * 40320) * (π ^ (2 * r) * (T * 2 ^ (2 * r + 1) * F)) := by gcongr
    _ = _ := by ring

private theorem real_part_arith {c a P R : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / (16 * R))
    (ha : 0 ≤ a) (hP9 : 9 ≤ P) (hP : P ≤ 10) (hR : 4 ≤ R) (h5 : a + P ≤ 5 * R) :
    11 / 15 ≤ 1 + c * (a - P) - 4 / 15 * ((a + P) / (5 * R)) ^ 2 := by
  have hx : (a + P) / (5 * R) ≤ 1 := (div_le_one (by positivity)).mpr h5
  have hx0 : 0 ≤ (a + P) / (5 * R) := by positivity
  rcases le_or_gt P a with hPa | hPa
  · have : 0 ≤ c * (a - P) := mul_nonneg hc0 (by linarith)
    nlinarith
  · have h1 : (a - P) / (16 * R) ≤ c * (a - P) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonpos_right hc (by linarith)
    have hR0 : 0 < R := by linarith
    have key : 16 * (a + P) ^ 2 + 375 / 4 * R * (P - a) ≤ 400 * R ^ 2 := by
      nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ P - a),
        mul_nonneg (by linarith : (0 : ℝ) ≤ R - 4) (by linarith : (0 : ℝ) ≤ P - a),
        mul_nonneg (by linarith : (0 : ℝ) ≤ R - 4) (by linarith : (0 : ℝ) ≤ R - 4),
        mul_nonneg (by linarith : (0 : ℝ) ≤ R - 4) ha]
    have h2 : 4 / 15 * ((a + P) / (5 * R)) ^ 2 + (P - a) / (16 * R) ≤ 4 / 15 := by
      rw [div_pow, show 4 / 15 * ((a + P) ^ 2 / (5 * R) ^ 2) + (P - a) / (16 * R) =
        (16 * (a + P) ^ 2 + 375 / 4 * R * (P - a)) / (1500 * R ^ 2) by field_simp; ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    have : (a - P) / (16 * R) = -((P - a) / (16 * R)) := by ring
    linarith

private theorem centralWeight_nonneg (i : ℕ) : 0 ≤ centralWeight i := by
  unfold centralWeight
  split_ifs <;> positivity

private theorem succ_mul_pow_le {N : ℕ} (hN : 3 ≤ N) :
    ((N : ℝ) + 1) * (3 / 8) ^ (N - 2) ≤ 3 / 2 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m + 1 - 2 = m - 2 + 1 by lia, pow_succ]
    have : (0 : ℝ) ≤ (3 / 8) ^ (m - 2) := by positivity
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith

/-- The remaining poles weighted by the normalized coefficients, Cao–Fu, Lemma 4.4:
the total is at most `225/(16π⁴) + 5/(16π²)`. -/
private theorem central_error_le {N : ℕ} (hN : 3 ≤ N) {ρ : ℝ} (h5 : ρ ^ 2 ≤ 5 * (N + 1))
    {err : ℕ → ℝ} (herr0 : ∀ i, 0 ≤ err i)
    (herr2 : ∀ i < N, err i ≤ ρ ^ 4 / (12 * ((N + 1 - i : ℕ) : ℝ) ^ 2 * π ^ 4))
    (herr1 : err N ≤ ρ ^ 2 / (4 * π ^ 2)) :
    ∑ i ∈ range (N + 1), centralCoeff N i * (ρ ^ 2) ^ i * err i ≤
      225 / (16 * π ^ 4) + 5 / (16 * π ^ 2) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set x : ℝ := ρ ^ 2 / (5 * (N + 1)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr h5
  have hc (i : ℕ) (hi : i ≤ N) : centralCoeff N i * (ρ ^ 2) ^ i ≤ centralWeight i := by
    have h := pow_mul_centralCoeff_le hN hi
    have hρx : (ρ ^ 2) ^ i = (5 * ((N : ℝ) + 1)) ^ i * x ^ i := by
      rw [← mul_pow, hx]
      field_simp
    rw [hρx]
    calc centralCoeff N i * ((5 * ((N : ℝ) + 1)) ^ i * x ^ i)
        = (5 * ((N : ℝ) + 1)) ^ i * centralCoeff N i * x ^ i := by ring
      _ ≤ centralWeight i * 1 :=
          mul_le_mul h (pow_le_one₀ hx0 hx1) (by positivity) (centralWeight_nonneg i)
      _ = centralWeight i := mul_one _
  have hcn (i : ℕ) : 0 ≤ centralCoeff N i * (ρ ^ 2) ^ i :=
    mul_nonneg (centralCoeff_nonneg N i) (by positivity)
  have hπ : 0 < π := Real.pi_pos
  rw [sum_range_succ]
  have hA : ∑ i ∈ range N, centralCoeff N i * (ρ ^ 2) ^ i * err i ≤
      ∑ i ∈ range N, centralWeight i * ((i : ℝ) + 1) ^ 2 * (25 / (12 * π ^ 4)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hp : (2 : ℝ) ≤ ((N + 1 - i : ℕ) : ℝ) := by exact_mod_cast (by lia : 2 ≤ N + 1 - i)
    have hpi : ((N : ℝ) + 1) ≤ ((i : ℝ) + 1) * ((N + 1 - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]
      push_cast
      have : (i : ℝ) ≤ N := by exact_mod_cast hi'.le
      nlinarith
    have herr : err i ≤ ((i : ℝ) + 1) ^ 2 * (25 / (12 * π ^ 4)) := by
      refine (herr2 i hi').trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h4 : ρ ^ 4 ≤ 25 * ((N : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ρ]
      have h5' : ((N : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 * ((N + 1 - i : ℕ) : ℝ) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hN1.le hpi 2
      have : ((i : ℝ) + 1) ^ 2 * (25 / (12 * π ^ 4)) *
          (12 * ((N + 1 - i : ℕ) : ℝ) ^ 2 * π ^ 4) =
            25 * (((i : ℝ) + 1) ^ 2 * ((N + 1 - i : ℕ) : ℝ) ^ 2) := by
        field_simp
      rw [this]
      linarith
    calc centralCoeff N i * (ρ ^ 2) ^ i * err i ≤ centralWeight i * err i :=
          mul_le_mul_of_nonneg_right (hc i hi'.le) (herr0 i)
      _ ≤ centralWeight i * (((i : ℝ) + 1) ^ 2 * (25 / (12 * π ^ 4))) :=
          mul_le_mul_of_nonneg_left herr (centralWeight_nonneg i)
      _ = _ := by ring
  have hsumw : ∑ i ∈ range N, centralWeight i * ((i : ℝ) + 1) ^ 2 ≤ 27 / 4 := by
    rw [← sum_range_add_sum_Ico _ (show 2 ≤ N by lia)]
    have h := sum_centralWeight_mul_sq_le N
    have h0 : centralWeight 0 = 1 := by simp [centralWeight]
    have h1 : centralWeight 1 = 5 / 16 := by simp [centralWeight]
    simp only [sum_range_succ, sum_range_zero, h0, h1]
    norm_num
    linarith
  have hB : centralCoeff N N * (ρ ^ 2) ^ N * err N ≤ 5 / (16 * π ^ 2) := by
    have hw := centralWeight_of_two_le (show 2 ≤ N by lia)
    have hs := succ_mul_pow_le hN
    calc centralCoeff N N * (ρ ^ 2) ^ N * err N ≤ centralWeight N * (ρ ^ 2 / (4 * π ^ 2)) :=
          mul_le_mul (hc N le_rfl) herr1 (herr0 N) (centralWeight_nonneg N)
      _ ≤ centralWeight N * (5 * (N + 1) / (4 * π ^ 2)) :=
          mul_le_mul_of_nonneg_left (by gcongr) (centralWeight_nonneg N)
      _ = ((N : ℝ) + 1) * (3 / 8) ^ (N - 2) * (5 / (24 * π ^ 2)) := by
          rw [hw]
          field_simp
          ring
      _ ≤ 3 / 2 * (5 / (24 * π ^ 2)) := by gcongr
      _ = 5 / (16 * π ^ 2) := by
          field_simp
          ring
  have hA' : ∑ i ∈ range N, centralWeight i * ((i : ℝ) + 1) ^ 2 * (25 / (12 * π ^ 4)) ≤
      225 / (16 * π ^ 4) := by
    rw [← sum_mul]
    calc (∑ i ∈ range N, centralWeight i * ((i : ℝ) + 1) ^ 2) * (25 / (12 * π ^ 4))
        ≤ 27 / 4 * (25 / (12 * π ^ 4)) := by gcongr
      _ = 225 / (16 * π ^ 4) := by
          field_simp
          ring
  linarith

/-- The leading poles weighted by the normalized coefficients, Cao–Fu, proof of Lemma 4.5:
`Σ_i c_i Re (s-πi)^(2i) ≥ 11/15` whenever `s² + π² ≤ 5r`. -/
private theorem central_real_part_ge {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (h5 : s ^ 2 + π ^ 2 ≤ 5 * ((N : ℝ) + 1)) :
    11 / 15 ≤ ∑ i ∈ range (N + 1), centralCoeff N i * (((s : ℂ) - π * Complex.I) ^ (2 * i)).re := by
  set ζ : ℂ := (s : ℂ) - π * Complex.I with hζ
  have hn : ‖ζ‖ ^ 2 = s ^ 2 + π ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hζ]
    simp
    ring
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set x : ℝ := (s ^ 2 + π ^ 2) / (5 * ((N : ℝ) + 1)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr h5
  rw [← sum_range_add_sum_Ico _ (show 2 ≤ N + 1 by lia)]
  have hre : (ζ ^ 2).re = s ^ 2 - π ^ 2 := by
    rw [hζ]
    simp [sq]
  have h01 : ∑ i ∈ range 2, centralCoeff N i * (ζ ^ (2 * i)).re =
      1 + centralCoeff N 1 * (s ^ 2 - π ^ 2) := by
    simp [sum_range_succ, hre]
  have htail : -(4 / 15 * x ^ 2) ≤ ∑ i ∈ Ico 2 (N + 1), centralCoeff N i * (ζ ^ (2 * i)).re := by
    calc -(4 / 15 * x ^ 2) ≤ -∑ i ∈ Ico 2 (N + 1), centralWeight i * x ^ i :=
          neg_le_neg (sum_centralWeight_mul_pow_le hx0 hx1 (N + 1))
      _ = ∑ i ∈ Ico 2 (N + 1), -(centralWeight i * x ^ i) := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun i hi => by
          have hi' : i ≤ N := by have := (mem_Ico.mp hi).2; lia
          have hw := pow_mul_centralCoeff_le hN hi'
          have hre' : -‖ζ‖ ^ (2 * i) ≤ (ζ ^ (2 * i)).re := by
            rw [← norm_pow]
            exact neg_le_of_abs_le (Complex.abs_re_le_norm _)
          have hpow : ‖ζ‖ ^ (2 * i) = (5 * ((N : ℝ) + 1)) ^ i * x ^ i := by
            rw [pow_mul, hn, ← mul_pow, hx]
            field_simp
          have hc0 := centralCoeff_nonneg N i
          have hxi : 0 ≤ x ^ i := pow_nonneg hx0 i
          rw [hpow] at hre'
          nlinarith [mul_le_mul_of_nonneg_left hre' hc0, mul_le_mul_of_nonneg_right hw hxi]
  rw [h01]
  have hpi9 : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi10 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hR : (4 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := real_part_arith (centralCoeff_nonneg N 1) (centralCoeff_one_le hN) (sq_nonneg s)
    hpi9 hpi10 hR h5
  linarith

-- ## The conjugate-pole comparison

private theorem central_coeff_mul {n i : ℕ} (hi : i ≤ n + 1) :
    principalCoeff (n + 1) (n + 1 - i) * tangentWeight (n + 1 - i) * 2 ^ (2 * (n + 1 - i) + 3) *
        ((2 * (n + 1 - i) + 2).factorial : ℝ) =
      centralCoeff (n + 1) i * (tangentWeight (n + 1) * 2 ^ (2 * (n + 2) + 1) *
        ((2 * (n + 2)).factorial : ℝ)) := by
  have h2 : (2 : ℝ) ^ (2 * (n + 2) + 1) = 2 ^ (2 * (n + 1 - i) + 3) * 4 ^ i := by
    rw [show 2 * (n + 2) + 1 = 2 * (n + 1 - i) + 3 + 2 * i by lia, pow_add, pow_mul]
    norm_num
  have ht := (tangentWeight_pos (n + 1)).ne'
  have hf : ((2 * (n + 1) + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [centralCoeff, h2, show 2 * (n + 2) = 2 * (n + 1) + 2 by lia]
  field_simp

private theorem pi_error_lt :
    225 / (16 * π ^ 4) + 5 / (16 * π ^ 2) < 11 / 15 - 19 / 100 - 17 / 50 := by
  have h2 : 9.86 < π ^ 2 := by nlinarith [Real.pi_gt_d4]
  have h4 : 97 < π ^ 4 := by nlinarith
  have e1 : 225 / (16 * π ^ 4) < 225 / (16 * 97) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have e2 : 5 / (16 * π ^ 2) < 5 / (16 * 9.86) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have : (225 : ℝ) / (16 * 97) + 5 / (16 * 9.86) < 11 / 15 - 19 / 100 - 17 / 50 := by norm_num
  linarith

/-- Cao–Fu, Lemma 4.5 (wh:central), the conjugate-pole comparison: at a central node
`s = π cot(π(j+3/2)/(2r+1))` with `s² + π² ≤ 5r` and `r ≥ 4`, the crown numerator dominates
the correction, `|t B_(r-1)(t)| < (-1)^j H_r(t)` at `t = -e^(-s)`. -/
theorem central_comparison {r j : ℕ} (hr : 4 ≤ r) (hj : j + 1 ≤ r)
    (h5 : centralNode r j ^ 2 + π ^ 2 ≤ 5 * r) :
    |(correction (r - 2)).eval (-Real.exp (-centralNode r j))| <
      (-1) ^ j * (crownPolynomial (r - 2)).eval (-Real.exp (-centralNode r j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by lia⟩
  rw [show n + 2 - 2 = n by lia]
  set s : ℝ := centralNode (n + 2) j with hsdef
  set ρ : ℝ := centralModulus (n + 2) j with hρdef
  have hs0 : 0 ≤ s := centralNode_nonneg hj
  have hρ : 0 < ρ := centralModulus_pos hj
  have hρs : ρ ^ 2 = s ^ 2 + π ^ 2 := centralModulus_sq hj
  have hρ5 : ρ ^ 2 ≤ 5 * ((n + 2 : ℕ) : ℝ) := by rw [hρs]; exact h5
  set E : ℝ := Real.exp (-(s / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hes : Real.exp (-s) = E ^ 2 := by rw [hE, ← Real.exp_nat_mul]; ring_nf
  have he3 : Real.exp (3 * s / 2) * E ^ 3 = 1 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hρE : 2 * E * ρ ^ 2 ≤ π ^ 2 * (1 + E ^ 2) := by rw [hρs]; exact two_mul_exp_mul_le s
  have hT : tangentWeight (n + 1) = tangentWeight (n + 2 - 1) := rfl
  set D : ℝ := tangentWeight (n + 1) * 2 ^ (2 * (n + 2) + 1) * ((2 * (n + 2)).factorial : ℝ)
    with hD
  have hD0 : 0 < D := by
    have := tangentWeight_pos (n + 1)
    positivity
  have hE2 := e2_bound (by lia : 4 ≤ n + 2) hρ hE0 hρE hρ5 hT
  have hE3 := e3_bound (by lia : 4 ≤ n + 2) hρ hE0 hρE hρ5 hT
  set ζ : ℂ := (s : ℂ) - π * Complex.I with hζ
  set P : ℝ := ρ ^ (2 * (n + 2) + 1) with hP
  have hP0 : 0 < P := by positivity
  set err : ℕ → ℝ := fun i => ρ ^ (2 * (n + 2 - i) + 1) *
    ‖secantPoleSum (2 * (n + 2 - i) + 1) s - 1 / ζ ^ (2 * (n + 2 - i) + 1)‖ with herr
  -- each normalized pole sum is the leading pole up to the remaining poles
  have hY (i : ℕ) (hi : i ≤ n + 1) : (ζ ^ (2 * i)).re - (ρ ^ 2) ^ i * err i ≤
      (-1) ^ (j + 1) * P * (secantPoleSum (2 * (n + 2 - i) + 1) s).im := by
    have hlead := im_inv_pole_pow_centralNode hj (show i ≤ n + 2 by lia)
    set M := 2 * (n + 2 - i) + 1 with hM
    have hsplit : (secantPoleSum M s).im =
        (1 / ζ ^ M).im + (secantPoleSum M s - 1 / ζ ^ M).im := by simp
    have hpow : P = (ρ ^ 2) ^ i * ρ ^ M := by
      rw [hP, ← pow_mul, ← pow_add]
      congr 1
      lia
    have habs : |(-1) ^ (j + 1) * P * (secantPoleSum M s - 1 / ζ ^ M).im| ≤
        (ρ ^ 2) ^ i * err i := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hP0, hpow,
        herr, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)) (by positivity)
    rw [hsplit, mul_add, hlead]
    linarith [neg_abs_le ((-1) ^ (j + 1) * P * (secantPoleSum M s - 1 / ζ ^ M).im)]
  -- the bracket in normalized form
  have hBexp : (-1) ^ (j + 1) * P * centralBracket n s =
      D * ∑ i ∈ range (n + 2), centralCoeff (n + 1) i *
        ((-1) ^ (j + 1) * P * (secantPoleSum (2 * (n + 2 - i) + 1) s).im) -
      (-1) ^ (j + 1) * P * (E / (1 + E ^ 2)) := by
    rw [centralBracket, hes, mul_sub, mul_sum, mul_sum]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n + 1 := by have := mem_range.mp hi; lia
    rw [show n + 2 - 1 - i = n + 1 - i by lia, central_coeff_mul hi',
      show 2 * (n + 1 - i) + 3 = 2 * (n + 2 - i) + 1 by lia]
    ring
  -- the lower bound for the normalized sum
  have hsumY : 11 / 15 - (225 / (16 * π ^ 4) + 5 / (16 * π ^ 2)) ≤
      ∑ i ∈ range (n + 2), centralCoeff (n + 1) i *
        ((-1) ^ (j + 1) * P * (secantPoleSum (2 * (n + 2 - i) + 1) s).im) := by
    have h5' : s ^ 2 + π ^ 2 ≤ 5 * (((n + 1 : ℕ) : ℝ) + 1) := by
      rw [← hρs]
      push_cast at hρ5 ⊢
      linarith
    have hρ5' : ρ ^ 2 ≤ 5 * (((n + 1 : ℕ) : ℝ) + 1) := by rw [hρs]; exact h5'
    have hre := central_real_part_ge (N := n + 1) (by lia) h5'
    have herrb := central_error_le (N := n + 1) (by lia) hρ5' (err := err)
      (fun i => by positivity)
      (fun i hi => secantPole_error_le_two hρ hρs (p := n + 2 - i) (by lia))
      (secantPole_error_le_one hρ hρs (p := n + 2 - (n + 1)) (by lia))
    calc 11 / 15 - (225 / (16 * π ^ 4) + 5 / (16 * π ^ 2))
        ≤ ∑ i ∈ range (n + 1 + 1), centralCoeff (n + 1) i * (ζ ^ (2 * i)).re -
          ∑ i ∈ range (n + 1 + 1), centralCoeff (n + 1) i * (ρ ^ 2) ^ i * err i :=
          sub_le_sub hre herrb
      _ = ∑ i ∈ range (n + 2),
            centralCoeff (n + 1) i * ((ζ ^ (2 * i)).re - (ρ ^ 2) ^ i * err i) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (hY i (by have := mem_range.mp hi; lia)) (centralCoeff_nonneg _ _)
  have hsign : (-1 : ℝ) ^ (j + 1) ≤ 1 := by
    rcases neg_one_pow_eq_or ℝ (j + 1) with h | h
    · rw [h]
    · rw [h]
      norm_num
  have hg0 : 0 ≤ P * (E / (1 + E ^ 2)) := by positivity
  set K : ℝ := 2 * 4 ^ (n + 2) * E ^ 5 / (1 + E ^ 2) ^ (n + 2 + 2) with hK
  have hmain : P * K < (-1) ^ (j + 1) * P * centralBracket n s := by
    rw [hBexp]
    have h1 : (-1) ^ (j + 1) * P * (E / (1 + E ^ 2)) ≤ P * (E / (1 + E ^ 2)) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left hg0 hsign
    have h2 : D * (11 / 15 - (225 / (16 * π ^ 4) + 5 / (16 * π ^ 2))) ≤ D * ∑ i ∈ range (n + 2),
        centralCoeff (n + 1) i *
          ((-1) ^ (j + 1) * P * (secantPoleSum (2 * (n + 2 - i) + 1) s).im) :=
      mul_le_mul_of_nonneg_left hsumY hD0.le
    have h3 := pi_error_lt
    have h4 : D * (19 / 100 + 17 / 50) < D * (11 / 15 - (225 / (16 * π ^ 4) + 5 / (16 * π ^ 2))) :=
      mul_lt_mul_of_pos_left (by linarith) hD0
    nlinarith
  have hK' : K < (-1) ^ (j + 1) * centralBracket n s := by
    rw [show (-1) ^ (j + 1) * P * centralBracket n s = P * ((-1) ^ (j + 1) * centralBracket n s)
      by ring] at hmain
    exact lt_of_mul_lt_mul_left hmain hP0.le
  -- back to the crown numerator
  have hcrown := crown_eval_neg_exp n hs0
  have hcorr := abs_correction_eval_le n (t := -(E ^ 2)) (by nlinarith)
  rw [abs_neg, abs_of_nonneg (sq_nonneg E)] at hcorr
  rw [hes] at hcrown ⊢
  rw [hcrown]
  set W : ℝ := (1 + E ^ 2) ^ (2 * (n + 2) + 1) * Real.exp (3 * s / 2) / (2 * 4 ^ (n + 2)) with hW
  have hW0 : 0 < W := by positivity
  have hWK : E ^ 2 * (1 + E ^ 2) ^ (n + 1) = W * K := by
    rw [hW, hK]
    have h1E : (0 : ℝ) < 1 + E ^ 2 := by positivity
    field_simp
    linear_combination (-(1 + E ^ 2) ^ (2 * (n + 2) + 1)) * he3
  calc |(correction n).eval (-E ^ 2)| ≤ E ^ 2 * (1 + E ^ 2) ^ (n + 1) := hcorr
    _ = W * K := hWK
    _ < W * ((-1) ^ (j + 1) * centralBracket n s) := mul_lt_mul_of_pos_left hK' hW0
    _ = (-1) ^ j * (-W * centralBracket n s) := by ring

/-- Cao–Fu, Theorem 1.2 (thm:wheel-whirl), the root statement for the pencil: for every rank
`r ≥ 3` and `0 ≤ λ ≤ 1`, the polynomial `H_r - λ t B_(r-1)` has degree `2r - 2` and `2r - 2`
distinct negative roots. -/
theorem pencil_rank_roots {r : ℕ} (hr : 3 ≤ r) {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil (r - 2) lam).natDegree = 2 * r - 2 ∧ (pencil (r - 2) lam).Splits ∧
      (pencil (r - 2) lam).roots.Nodup ∧ ∀ z ∈ (pencil (r - 2) lam).roots, z < 0 := by
  rcases (show r = 3 ∨ 4 ≤ r by lia) with rfl | hr4
  · exact pencil_one_roots hlam hlam₁
  · exact pencil_rank_roots_of_central_comparisons hr4
      (fun _ _ hjr h5 => central_comparison hr4 (by lia) h5) hlam hlam₁

end RealRooted.CaoFu
