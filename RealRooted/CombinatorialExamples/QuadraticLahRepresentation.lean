module

public import RealRooted.CombinatorialExamples.QuadraticLahBeta
public import RealRooted.CombinatorialExamples.QuadraticLahCentralDifference
public import RealRooted.CombinatorialExamples.QuadraticLahCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Beta representation of the quadratic Lah rows

For `c, d > 0` let `Q_n` be the normalized rows of `QuadraticLah`, `S = rootScale c d` and
`g_n(v) = v Q_n(-v²/S²)` (`scaledPolynomial`).  Following the paper proof in
RealRooted #2065, comment 7304914414
(<https://github.com/PerAlexandersson/RealRooted/issues/2065#issuecomment-7304914414>),
formalized for RealRooted issue #2684, we prove the exact beta-average representation

`ρ_n g_n(v) = E[Ψ(v, Y_n)]`,  `Y_n = log (U/(1-U))`,  `U ~ Beta(n, n)`,

with the positive normalization `ρ_n = E[cos (√(d/c) Y_n)]` (`cosMoment`) and the explicit
kernel `Ψ = betaKernel c d`, together with the analogous representations of `g_n'` and
`g_n'' + g_n`.

## Main results

* `pi_mul_prod_eq_integral_cos`: `π ∏_{j ≤ n} (t² + j²) = Γ(n+1)² t sinh(πt) E[cos(tY)]`.
* `coeff_polynomial_eq_integral_centralKernel`: the coefficients of `P_{m+1}` as beta
  averages of a central-difference kernel.
* `cosMoment_mul_aeval_scaledPolynomial`: the beta representation of `g_n`.
* `cosMoment_mul_aeval_derivative`, `cosMoment_mul_aeval_curv`: the representations of `g_n'`
  and of `g_n'' + g_n`.

The kernel used here is the symmetrization `(B(y) sin(vA(y)) + B(-y) sin(vA(-y)))/2` of the
kernel in the paper (`kernel_add_kernel_neg`); since `Y_n` is symmetric both give the same
average.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Polynomial

noncomputable section

namespace RealRooted.QuadraticLah

private theorem norm_Gamma_one_add_sq (t : ℝ) :
    ‖Complex.Gamma (1 + Complex.I * t)‖ ^ 2 * (t * Real.sinh (Real.pi * t)) =
      Real.pi * t ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hit : Complex.I * t ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
  have hsh : Real.sinh (Real.pi * t) ≠ 0 := by
    intro h
    exact mul_ne_zero Real.pi_ne_zero ht (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  have hconj : (starRingEnd ℂ) (Complex.Gamma (1 + Complex.I * t)) =
      Complex.Gamma (1 - Complex.I * t) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [map_add, Complex.conj_I, sub_eq_add_neg]
  have hprod : Complex.Gamma (1 + Complex.I * t) * Complex.Gamma (1 - Complex.I * t) =
      (t * Real.pi / Real.sinh (Real.pi * t) : ℝ) := by
    rw [add_comm, Complex.Gamma_add_one _ hit, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
    have hs : Complex.sin (Real.pi * (Complex.I * t)) =
        (Real.sinh (Real.pi * t) : ℂ) * Complex.I := by
      rw [show (Real.pi : ℂ) * (Complex.I * t) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.sin_mul_I, Complex.ofReal_sinh]
    rw [hs]
    have hsh' : (Real.sinh (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast hsh
    push_cast
    field_simp
  have hn : ((‖Complex.Gamma (1 + Complex.I * t)‖ ^ 2 : ℝ) : ℂ) =
      (t * Real.pi / Real.sinh (Real.pi * t) : ℝ) := by
    rw [← hprod, ← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn' := Complex.ofReal_injective hn
  rw [hn', div_mul_eq_mul_div, div_eq_iff hsh]
  ring

private theorem norm_Gamma_sq_mul (n : ℕ) (t : ℝ) :
    ‖Complex.Gamma (((n + 1 : ℕ) : ℝ) + Complex.I * t)‖ ^ 2 *
        (t * Real.sinh (Real.pi * t)) =
      Real.pi * ∏ j ∈ range (n + 1), (t ^ 2 + (j : ℝ) ^ 2) := by
  induction n with
  | zero => simpa using norm_Gamma_one_add_sq t
  | succ n ih =>
      have hne : (((n + 1 : ℕ) : ℝ) : ℂ) + Complex.I * t ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        norm_cast at this
      have hstep : (((n + 1 + 1 : ℕ) : ℝ) : ℂ) + Complex.I * t =
          ((((n + 1 : ℕ) : ℝ) : ℂ) + Complex.I * t) + 1 := by
        push_cast
        ring
      rw [hstep, Complex.Gamma_add_one _ hne, norm_mul, mul_pow, prod_range_succ, mul_assoc,
        ih]
      have hnorm : ‖(((n + 1 : ℕ) : ℝ) : ℂ) + Complex.I * t‖ ^ 2 =
          t ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      rw [hnorm]
      ring

/-- The beta average of `cos (t Y)` is the gamma-reflection product `∏ (t² + j²)`. -/
theorem pi_mul_prod_eq_integral_cos (n : ℕ) (t : ℝ) :
    Real.pi * ∏ j ∈ range (n + 1), (t ^ 2 + (j : ℝ) ^ 2) =
      Real.Gamma ((n + 1 : ℕ) : ℝ) ^ 2 * (t * Real.sinh (Real.pi * t)) *
        ∫ u : ℝ, Real.cos (t * Real.log (u / (1 - u)))
          ∂betaMeasure ((n + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [integral_cos_mul_log_beta hpos t, ← norm_Gamma_sq_mul n t]
  have hg := (Real.Gamma_pos_of_pos hpos).ne'
  field_simp


private theorem sum_choose_exp (k : ℕ) (w : ℂ) :
    ∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
      Complex.exp (2 * ((j : ℂ) - k) * w) = (2 * Complex.sinh w) ^ (2 * k) := by
  have h2 : 2 * Complex.sinh w = Complex.exp w + -Complex.exp (-w) := by
    rw [Complex.sinh]
    ring
  rw [h2, add_pow]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hc : ((2 * k - j : ℕ) : ℂ) = 2 * k - j := by
    push_cast [Nat.cast_sub hj']
    ring
  rw [neg_pow (Complex.exp (-w)), ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hc,
    show 2 * ((j : ℂ) - k) * w = j * w + (2 * k - j) * -w by ring, Complex.exp_add]
  ring

private theorem sum_choose_mul_exp (k : ℕ) (w : ℂ) :
    ∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
      (((j : ℂ) - k) * Complex.exp (2 * ((j : ℂ) - k) * w)) =
      k * (2 * Complex.sinh w) ^ (2 * k - 1) * (2 * Complex.cosh w) := by
  have hL : HasDerivAt (fun w => ∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) *
      ((2 * k).choose j : ℂ) * Complex.exp (2 * ((j : ℂ) - k) * w))
      (∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
        (Complex.exp (2 * ((j : ℂ) - k) * w) * (2 * ((j : ℂ) - k)))) w := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.const_mul
    simpa using ((hasDerivAt_id w).const_mul (2 * ((j : ℂ) - k))).cexp
  have hR : HasDerivAt (fun w => (2 * Complex.sinh w) ^ (2 * k))
      (((2 * k : ℕ) : ℂ) * (2 * Complex.sinh w) ^ (2 * k - 1) * (2 * Complex.cosh w)) w :=
    ((Complex.hasDerivAt_sinh w).const_mul 2).fun_pow (2 * k)
  rw [show (fun w => ∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) *
      ((2 * k).choose j : ℂ) * Complex.exp (2 * ((j : ℂ) - k) * w)) =
      fun w => (2 * Complex.sinh w) ^ (2 * k) from funext (sum_choose_exp k)] at hL
  have h := hL.unique hR
  have h2 : (2 : ℂ) * ∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) *
      ((2 * k).choose j : ℂ) * (((j : ℂ) - k) * Complex.exp (2 * ((j : ℂ) - k) * w)) =
      ∑ j ∈ range (2 * k + 1), (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
        (Complex.exp (2 * ((j : ℂ) - k) * w) * (2 * ((j : ℂ) - k))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  push_cast at h
  linear_combination h2 / 2 + h / 2


/-- The odd Chebyshev-type value `k (2 sinh w)^(2k-1) (2 cosh w)` of the central sum. -/
def centralSinhValue (k : ℕ) (w : ℂ) : ℂ :=
  k * (2 * Complex.sinh w) ^ (2 * k - 1) * (2 * Complex.cosh w)

private theorem centralSinhValue_neg (k : ℕ) (w : ℂ) :
    centralSinhValue k (-w) = -centralSinhValue k w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [centralSinhValue]
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by lia⟩
  simp only [centralSinhValue, Complex.sinh_neg, Complex.cosh_neg, mul_neg, hodd.neg_pow]
  ring

/-- The complex point `π κ / 2 + i κ y / 2` of the beta kernel. -/
def kernelPoint (κ y : ℝ) : ℂ :=
  ((Real.pi / 2 * κ : ℝ) : ℂ) + ((κ / 2 * y : ℝ) : ℂ) * Complex.I

private theorem real_term_eq (κ y t : ℝ) (m : ℂ) (ht : (t : ℂ) = κ * m) :
    ((t * Real.sinh (Real.pi * t) * Real.cos (t * y) : ℝ) : ℂ) =
      κ / 4 * (m * Complex.exp (2 * m * kernelPoint κ y) +
        m * Complex.exp (2 * m * kernelPoint κ (-y)) -
        m * Complex.exp (2 * m * -kernelPoint κ (-y)) -
        m * Complex.exp (2 * m * -kernelPoint κ y)) := by
  have e1 : Complex.exp (2 * m * kernelPoint κ y) =
      Complex.exp (Real.pi * t) * Complex.exp (t * y * Complex.I) := by
    rw [← Complex.exp_add, ht, kernelPoint]
    push_cast
    ring_nf
  have e2 : Complex.exp (2 * m * kernelPoint κ (-y)) =
      Complex.exp (Real.pi * t) * Complex.exp (-(t * y) * Complex.I) := by
    rw [← Complex.exp_add, ht, kernelPoint]
    push_cast
    ring_nf
  have e3 : Complex.exp (2 * m * -kernelPoint κ (-y)) =
      Complex.exp (-(Real.pi * t)) * Complex.exp (t * y * Complex.I) := by
    rw [← Complex.exp_add, ht, kernelPoint]
    push_cast
    ring_nf
  have e4 : Complex.exp (2 * m * -kernelPoint κ y) =
      Complex.exp (-(Real.pi * t)) * Complex.exp (-(t * y) * Complex.I) := by
    rw [← Complex.exp_add, ht, kernelPoint]
    push_cast
    ring_nf
  rw [e1, e2, e3, e4]
  push_cast
  rw [Complex.sinh, Complex.cos, ht]
  ring

/-- The weighted central sum of `t sinh (π t) cos (t y)` on the grid `t = κ (j - k)`. -/
theorem sum_central_sinh_cos (κ y : ℝ) (k : ℕ) :
    ((∑ j ∈ range (2 * k + 1), (-1 : ℝ) ^ (2 * k - j) * ((2 * k).choose j : ℝ) *
        (κ * ((j : ℝ) - k) * Real.sinh (Real.pi * (κ * ((j : ℝ) - k))) *
          Real.cos (κ * ((j : ℝ) - k) * y)) : ℝ) : ℂ) =
      κ * ((centralSinhValue k (kernelPoint κ y) +
        centralSinhValue k (kernelPoint κ (-y))) / 2) := by
  push_cast
  have hterm : ∀ j ∈ range (2 * k + 1),
      (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
        ((((κ * ((j : ℝ) - k)) * Real.sinh (Real.pi * (κ * ((j : ℝ) - k))) *
          Real.cos (κ * ((j : ℝ) - k) * y) : ℝ) : ℂ)) =
      κ / 4 * ((-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
          (((j : ℂ) - k) * Complex.exp (2 * ((j : ℂ) - k) * kernelPoint κ y)) +
        (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
          (((j : ℂ) - k) * Complex.exp (2 * ((j : ℂ) - k) * kernelPoint κ (-y))) -
        (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
          (((j : ℂ) - k) * Complex.exp (2 * ((j : ℂ) - k) * -kernelPoint κ (-y))) -
        (-1 : ℂ) ^ (2 * k - j) * ((2 * k).choose j : ℂ) *
          (((j : ℂ) - k) * Complex.exp (2 * ((j : ℂ) - k) * -kernelPoint κ y))) := by
    intro j _
    rw [real_term_eq κ y _ ((j : ℂ) - k) (by push_cast; ring)]
    ring
  have hsum := sum_congr rfl hterm
  push_cast at hsum
  rw [hsum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib]
  simp only [sum_choose_mul_exp]
  rw [← centralSinhValue, ← centralSinhValue, ← centralSinhValue, ← centralSinhValue,
    centralSinhValue_neg, centralSinhValue_neg]
  ring


/-- The symmetrized central kernel `(S_k(w(y)) + S_k(w(-y))) / 2`. -/
def centralKernel (c d : ℝ) (k : ℕ) (y : ℝ) : ℂ :=
  (centralSinhValue k (kernelPoint (Real.sqrt (d / c)) y) +
    centralSinhValue k (kernelPoint (Real.sqrt (d / c)) (-y))) / 2

/-- The log-odds map `u ↦ log (u / (1 - u))` is measurable. -/
theorem measurable_logOdds : Measurable fun u : ℝ => Real.log (u / (1 - u)) :=
  Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

/-- `cos (t Y)` is integrable for the symmetric beta log odds `Y`. -/
theorem integrable_cos_logOdds {N : ℝ} (hN : 0 < N) (t : ℝ) :
    Integrable (fun u : ℝ => Real.cos (t * Real.log (u / (1 - u)))) (betaMeasure N N) := by
  have := isProbabilityMeasureBeta hN hN
  exact (integrable_const (1 : ℝ)).mono'
    (Real.continuous_cos.measurable.comp (measurable_logOdds.const_mul t)).aestronglyMeasurable
    (ae_of_all _ fun u => by simpa using Real.abs_cos_le_one _)

private theorem eval_quadratic_newton (c : ℝ) (m : ℕ) (z : ℝ) :
    ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) m).comp (X ^ 2)).eval z =
      ∏ i ∈ range m, (z ^ 2 + c * (i : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [newtonBasisPolynomial_succ, mul_comp, eval_mul, ih, prod_range_succ]
      simp only [add_comp, X_comp, C_comp, eval_add, eval_pow, eval_X, eval_C]
      ring

private theorem pi_mul_eval_quadratic_newton {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (m : ℕ) (x : ℝ) :
    Real.pi * ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) (m + 1)).comp (X ^ 2)).eval
        (Real.sqrt d * x) =
      c ^ (m + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt (d / c) * x * Real.sinh (Real.pi * (Real.sqrt (d / c) * x))) *
        ∫ u : ℝ, Real.cos (Real.sqrt (d / c) * x * Real.log (u / (1 - u)))
          ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) := by
  have hfac : ∀ i ∈ range (m + 1), (Real.sqrt d * x) ^ 2 + c * (i : ℝ) ^ 2 =
      c * ((Real.sqrt (d / c) * x) ^ 2 + (i : ℝ) ^ 2) := by
    intro i _
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (div_pos hd hc).le]
    field_simp
  rw [eval_quadratic_newton, prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range,
    mul_left_comm, pi_mul_prod_eq_integral_cos]
  ring

/-- Each quadratic Lah coefficient is a beta average of the central kernel. -/
theorem coeff_polynomial_eq_integral_centralKernel {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (m k : ℕ) :
    ((Real.pi * d ^ k * ((2 * k).factorial : ℝ) * (polynomial c d (m + 1)).coeff k : ℝ) : ℂ) =
      ((c ^ (m + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (d / c) : ℝ) : ℂ) *
        ∫ u : ℝ, centralKernel c d k (Real.log (u / (1 - u)))
          ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by positivity
  set κ := Real.sqrt (d / c) with hκ
  have hcoeff := coeff_polynomial_eq_centralDifference hd c (m + 1) k
  have hsq : Real.sqrt d ^ (2 * k) = d ^ k := by rw [pow_mul, Real.sq_sqrt hd.le]
  rw [hsq] at hcoeff
  have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hreal : Real.pi * d ^ k * ((2 * k).factorial : ℝ) * (polynomial c d (m + 1)).coeff k =
      c ^ (m + 1) * Real.Gamma N ^ 2 *
        ∫ u : ℝ, ∑ j ∈ range (2 * k + 1), (-1 : ℝ) ^ (2 * k - j) * ((2 * k).choose j : ℝ) *
          (κ * ((j : ℝ) - k) * Real.sinh (Real.pi * (κ * ((j : ℝ) - k))) *
            Real.cos (κ * ((j : ℝ) - k) * Real.log (u / (1 - u)))) ∂betaMeasure N N := by
    have hint : ∀ j ∈ range (2 * k + 1), Integrable (fun u : ℝ =>
        (-1 : ℝ) ^ (2 * k - j) * ((2 * k).choose j : ℝ) *
          (κ * ((j : ℝ) - k) * Real.sinh (Real.pi * (κ * ((j : ℝ) - k))) *
            Real.cos (κ * ((j : ℝ) - k) * Real.log (u / (1 - u))))) (betaMeasure N N) :=
      fun j _ => ((integrable_cos_logOdds hNpos _).const_mul _).const_mul _
    rw [hcoeff, integral_finsetSum _ hint]
    have hd' : d ^ k * ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    rw [show Real.pi * d ^ k * ((2 * k).factorial : ℝ) *
        (centralDifferenceValue (Real.sqrt d) k
          ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) (m + 1)).comp (X ^ 2)) /
          (d ^ k * ((2 * k).factorial : ℝ))) =
        Real.pi * centralDifferenceValue (Real.sqrt d) k
          ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) (m + 1)).comp (X ^ 2)) by
      field_simp]
    rw [centralDifferenceValue, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, show Real.pi * ((-1 : ℝ) ^ (2 * k - j) * ((2 * k).choose j : ℝ) *
        ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) (m + 1)).comp (X ^ 2)).eval
          (Real.sqrt d * ((j : ℝ) - k))) =
        (-1 : ℝ) ^ (2 * k - j) * ((2 * k).choose j : ℝ) * (Real.pi *
          ((newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) (m + 1)).comp (X ^ 2)).eval
            (Real.sqrt d * ((j : ℝ) - k))) by ring, pi_mul_eval_quadratic_newton hc hd]
    rw [integral_const_mul, ← hN, ← hκ]
    ring
  rw [hreal]
  push_cast
  rw [← integral_complex_ofReal]
  simp_rw [sum_central_sinh_cos]
  rw [integral_const_mul]
  simp only [centralKernel]
  ring

/-- The scaled row is the explicit odd sum of normalized coefficient ratios. -/
theorem aeval_scaledPolynomial_eq_sum {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (m : ℕ) (v : ℂ) :
    aeval v (scaledPolynomial c d (m + 1)) =
      ∑ k ∈ range (m + 1), (((polynomial c d (m + 1)).coeff (k + 1) /
        (polynomial c d (m + 1)).coeff 1 : ℝ) : ℂ) *
          (v * (-v ^ 2 / (rootScale c d : ℂ) ^ 2) ^ k) := by
  rw [scaledPolynomial, aeval_mul, aeval_X, aeval_comp, aeval_eq_sum_range,
    natDegree_normalizedPolynomial hc hd, Nat.add_sub_cancel, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [normalizedPolynomial, coeff_C_mul, aeval_mul, aeval_C, aeval_X_pow,
    Complex.coe_algebraMap, polynomial_succ, coeff_X_mul, coeff_zero_reducedPolynomial]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem centralSinhValue_one (w : ℂ) :
    centralSinhValue 1 w = 2 * Complex.sinh (2 * w) := by
  simp only [centralSinhValue, Complex.sinh_two_mul]
  norm_num
  ring

private theorem two_mul_kernelPoint (κ y : ℝ) :
    2 * kernelPoint κ y = ((Real.pi * κ : ℝ) : ℂ) + ((κ * y : ℝ) : ℂ) * Complex.I := by
  simp only [kernelPoint]
  push_cast
  ring

private theorem centralKernel_one (c d y : ℝ) :
    centralKernel c d 1 y =
      ((2 * Real.sinh (Real.pi * Real.sqrt (d / c)) * Real.cos (Real.sqrt (d / c) * y) : ℝ) :
        ℂ) := by
  simp only [centralKernel, centralSinhValue_one, two_mul_kernelPoint, Complex.sinh_add,
    Complex.sinh_mul_I, Complex.cosh_mul_I]
  push_cast
  simp only [mul_neg, Complex.cos_neg, Complex.sin_neg]
  ring


/-- The kernel frequency `τ = √(d/c) / 2`. -/
def kernelRate (c d : ℝ) : ℝ := Real.sqrt (d / c) / 2

/-- The kernel ratio `coth a`, where `a = π √(d/c) / 2`. -/
def kernelCoth (c d : ℝ) : ℝ :=
  Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) / Real.sinh (Real.pi / 2 * Real.sqrt (d / c))

/-- The symmetrized beta kernel `E[B(Y) sin(v A(Y))]` in closed form, with
`α = cos (τ y)`, `β = sin (τ y)` and `p = coth a`:
`α sin(vα) cosh(pvβ) - p⁻¹ β cos(vα) sinh(pvβ)`. -/
def betaKernel (c d : ℝ) (v : ℂ) (y : ℝ) : ℂ :=
  Real.cos (kernelRate c d * y) * Complex.sin (v * Real.cos (kernelRate c d * y)) *
      Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) -
    (kernelCoth c d)⁻¹ * Real.sin (kernelRate c d * y) *
      Complex.cos (v * Real.cos (kernelRate c d * y)) *
      Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y))

/-- One term `B(w) (-1)^k (v A(w))^(2k+1) / (2k+1)!` of the sine series of the kernel. -/
def kernelTerm (c d : ℝ) (v : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  Complex.cosh w / (Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ) *
    ((-1) ^ k * (v * (Complex.sinh w / (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ))) ^
      (2 * k + 1) / ((2 * k + 1).factorial : ℂ))

private theorem hasSum_kernelTerm (c d : ℝ) (v w : ℂ) :
    HasSum (fun k => kernelTerm c d v k w)
      (Complex.cosh w / (Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ) *
        Complex.sin (v * (Complex.sinh w /
          (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ)))) :=
  (Complex.hasSum_sin _).mul_left _

private theorem sinh_pos_half {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) :=
  Real.sinh_pos_iff.mpr (mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hd hc)))

private theorem rootScale_sq {c d : ℝ} (hd : 0 < d) :
    rootScale c d ^ 2 = 4 * Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) ^ 2 / d := by
  rw [rootScale, mul_pow, div_pow, Real.sq_sqrt hd.le]
  ring

/-- Each normalized central coefficient is a term of the sine series. -/
theorem coeff_mul_centralSinhValue {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v w : ℂ) (k : ℕ) :
    ((d / (d ^ (k + 1) * ((2 * (k + 1)).factorial : ℝ) *
        Real.sinh (Real.pi * Real.sqrt (d / c))) : ℝ) : ℂ) *
        (v * (-v ^ 2 / (rootScale c d : ℂ) ^ 2) ^ k) * centralSinhValue (k + 1) w =
      kernelTerm c d v k w := by
  have hs := sinh_pos_half hc hd
  have hch := Real.cosh_pos (Real.pi / 2 * Real.sqrt (d / c))
  have hS2 : (rootScale c d : ℂ) ^ 2 =
      (2 * (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ)) ^ 2 / d := by
    rw [mul_pow]
    exact_mod_cast rootScale_sq (c := c) hd
  have hsh2 : Real.sinh (Real.pi * Real.sqrt (d / c)) =
      2 * Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) *
        Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) := by
    rw [← Real.sinh_two_mul]
    ring_nf
  have hfac : ((2 * (k + 1)).factorial : ℝ) = (2 * k + 2) * ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    ring
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by lia
  have h4 : (-v ^ 2 / (rootScale c d : ℂ) ^ 2) ^ k = (-1) ^ k * (v ^ 2 * d) ^ k /
      (2 * (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ)) ^ (2 * k) := by
    rw [hS2, div_div_eq_mul_div, show -v ^ 2 * (d : ℂ) /
        (2 * (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ)) ^ 2 =
        (-1) * (v ^ 2 * d / (2 * (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ)) ^ 2) by
      ring, mul_pow, div_pow, ← pow_mul]
    ring
  rw [h4, hsh2, hfac, centralSinhValue, hexp, kernelTerm]
  generalize Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) = s at hs ⊢
  generalize Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) = ch at hch ⊢
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hch' : (ch : ℂ) ≠ 0 := by exact_mod_cast hch.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf' : ((2 * k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  simp only [mul_pow, div_pow]
  field_simp
  ring

private theorem sinh_kernelPoint (κ b : ℝ) :
    Complex.sinh (((Real.pi / 2 * κ : ℝ) : ℂ) + (b : ℂ) * Complex.I) =
      Real.sinh (Real.pi / 2 * κ) * Real.cos b +
        Real.cosh (Real.pi / 2 * κ) * Real.sin b * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

private theorem cosh_kernelPoint (κ b : ℝ) :
    Complex.cosh (((Real.pi / 2 * κ : ℝ) : ℂ) + (b : ℂ) * Complex.I) =
      Real.cosh (Real.pi / 2 * κ) * Real.cos b +
        Real.sinh (Real.pi / 2 * κ) * Real.sin b * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

/-- The symmetrized sine-series kernel is the closed-form beta kernel. -/
theorem kernel_add_kernel_neg {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (y : ℝ) :
    (Complex.cosh (kernelPoint (Real.sqrt (d / c)) y) /
          (Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ) *
        Complex.sin (v * (Complex.sinh (kernelPoint (Real.sqrt (d / c)) y) /
          (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ))) +
      Complex.cosh (kernelPoint (Real.sqrt (d / c)) (-y)) /
          (Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ) *
        Complex.sin (v * (Complex.sinh (kernelPoint (Real.sqrt (d / c)) (-y)) /
          (Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) : ℂ)))) / 2 =
      betaKernel c d v y := by
  have hs := (sinh_pos_half hc hd).ne'
  have hch := (Real.cosh_pos (Real.pi / 2 * Real.sqrt (d / c))).ne'
  set s := Real.sinh (Real.pi / 2 * Real.sqrt (d / c)) with hs_def
  set ch := Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) with hch_def
  set b := kernelRate c d * y with hb
  have hp : kernelCoth c d = ch / s := rfl
  have hpt : ∀ y' : ℝ, kernelPoint (Real.sqrt (d / c)) y' =
      ((Real.pi / 2 * Real.sqrt (d / c) : ℝ) : ℂ) + ((kernelRate c d * y' : ℝ) : ℂ) * Complex.I :=
    fun _ => rfl
  rw [hpt, hpt, sinh_kernelPoint, cosh_kernelPoint, sinh_kernelPoint, cosh_kernelPoint,
    ← hs_def, ← hch_def, mul_neg, ← hb, Real.cos_neg, Real.sin_neg]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hch' : (ch : ℂ) ≠ 0 := by exact_mod_cast hch
  have h1 : v * (((s : ℂ) * (Real.cos b : ℂ) + ch * (Real.sin b : ℂ) * Complex.I) / s) =
      v * (Real.cos b : ℂ) + (ch / s * v * (Real.sin b : ℂ)) * Complex.I := by
    field_simp
  have hm : v * (((s : ℂ) * (Real.cos b : ℂ) + ch * -(Real.sin b : ℂ) * Complex.I) / s) =
      v * (Real.cos b : ℂ) + (-(ch / s * v * (Real.sin b : ℂ))) * Complex.I := by
    field_simp
  rw [show ((-Real.sin b : ℝ) : ℂ) = -(Real.sin b : ℂ) by push_cast; ring]
  rw [h1, hm, Complex.sin_add, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
    Complex.cos_mul_I, Complex.sin_mul_I, Complex.cosh_neg, Complex.sinh_neg, betaKernel, hp, ← hb]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


/-- The positive normalization `ρ_n = E cos (κ Y_n)` of the beta representation. -/
def cosMoment (c d : ℝ) (n : ℕ) : ℝ :=
  ∫ u : ℝ, Real.cos (Real.sqrt (d / c) * Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) (n : ℝ)

/-- The normalization `ρ_n` is positive on every positive row. -/
theorem cosMoment_pos {c d : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < cosMoment c d n :=
  integral_cos_mul_log_beta_pos (by exact_mod_cast hn) _

/-- `‖sinh z‖ ≤ cosh (re z)`. -/
theorem norm_sinh_le_cosh_re (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, Complex.norm_two]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  simp [Complex.norm_exp]

/-- `‖cosh z‖ ≤ cosh (re z)`. -/
theorem norm_cosh_le_cosh_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_two]
  gcongr
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_exp]

private theorem norm_kernelTerm_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (k : ℕ)
    (y : ℝ) :
    ‖kernelTerm c d v k (kernelPoint (Real.sqrt (d / c)) y)‖ ≤
      (‖v‖ * kernelCoth c d) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  have hs := sinh_pos_half hc hd
  have hch := Real.cosh_pos (Real.pi / 2 * Real.sqrt (d / c))
  have hre : (kernelPoint (Real.sqrt (d / c)) y).re = Real.pi / 2 * Real.sqrt (d / c) := by
    simp [kernelPoint]
  have h1 := norm_sinh_le_cosh_re (kernelPoint (Real.sqrt (d / c)) y)
  have h2 := norm_cosh_le_cosh_re (kernelPoint (Real.sqrt (d / c)) y)
  rw [hre] at h1 h2
  rw [kernelTerm, norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg hch.le, Real.norm_of_nonneg hs.le, kernelCoth]
  have hb : ‖Complex.cosh (kernelPoint (Real.sqrt (d / c)) y)‖ /
      Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) ≤ 1 := (div_le_one hch).mpr h2
  calc _ ≤ 1 * ((‖v‖ * (Real.cosh (Real.pi / 2 * Real.sqrt (d / c)) /
        Real.sinh (Real.pi / 2 * Real.sqrt (d / c)))) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by
        gcongr
    _ = _ := one_mul _

private theorem continuous_centralKernel (c d : ℝ) (k : ℕ) :
    Continuous (centralKernel c d k) := by
  unfold centralKernel centralSinhValue kernelPoint
  fun_prop


private theorem integral_centralKernel_one {c d : ℝ} (m : ℕ) :
    ∫ u : ℝ, centralKernel c d 1 (Real.log (u / (1 - u)))
        ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) =
      ((2 * Real.sinh (Real.pi * Real.sqrt (d / c)) * cosMoment c d (m + 1) : ℝ) : ℂ) := by
  simp only [centralKernel_one]
  rw [integral_complex_ofReal, integral_const_mul, cosMoment]

/-- The series term multiplying the coefficient ratio of the scaled row. -/
private def seriesTerm (c d : ℝ) (v : ℂ) (k : ℕ) (y : ℝ) : ℂ :=
  ((d / (d ^ (k + 1) * ((2 * (k + 1)).factorial : ℝ) *
      Real.sinh (Real.pi * Real.sqrt (d / c))) : ℝ) : ℂ) *
    (v * (-v ^ 2 / (rootScale c d : ℂ) ^ 2) ^ k) * centralKernel c d (k + 1) y

private theorem seriesTerm_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (k : ℕ) (y : ℝ) :
    seriesTerm c d v k y = (kernelTerm c d v k (kernelPoint (Real.sqrt (d / c)) y) +
      kernelTerm c d v k (kernelPoint (Real.sqrt (d / c)) (-y))) / 2 := by
  rw [← coeff_mul_centralSinhValue hc hd, ← coeff_mul_centralSinhValue hc hd, seriesTerm,
    centralKernel]
  ring

private theorem hasSum_seriesTerm {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (y : ℝ) :
    HasSum (fun k => seriesTerm c d v k y) (betaKernel c d v y) := by
  rw [← kernel_add_kernel_neg hc hd]
  simp only [seriesTerm_eq hc hd]
  exact ((hasSum_kernelTerm c d v _).add (hasSum_kernelTerm c d v _)).div_const 2

private theorem norm_seriesTerm_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (k : ℕ)
    (y : ℝ) :
    ‖seriesTerm c d v k y‖ ≤
      (‖v‖ * kernelCoth c d) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  rw [seriesTerm_eq hc hd, norm_div, Complex.norm_two]
  have h := (norm_add_le _ _).trans
    (add_le_add (norm_kernelTerm_le hc hd v k y) (norm_kernelTerm_le hc hd v k (-y)))
  linarith

private theorem integrable_seriesTerm {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (k : ℕ)
    {N : ℝ} (hN : 0 < N) :
    Integrable (fun u : ℝ => seriesTerm c d v k (Real.log (u / (1 - u))))
      (betaMeasure N N) := by
  have := isProbabilityMeasureBeta hN hN
  refine Integrable.of_bound ?_ _ (ae_of_all _ fun u => norm_seriesTerm_le hc hd v k _)
  have hcont : Continuous (seriesTerm c d v k) := by
    unfold seriesTerm
    exact continuous_const.mul (continuous_centralKernel c d (k + 1))
  exact (hcont.measurable.comp measurable_logOdds).aestronglyMeasurable

private theorem coeff_ratio_eq_integral {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (m k : ℕ)
    (v : ℂ) :
    (cosMoment c d (m + 1) : ℂ) * ((((polynomial c d (m + 1)).coeff (k + 1) /
        (polynomial c d (m + 1)).coeff 1 : ℝ) : ℂ) *
          (v * (-v ^ 2 / (rootScale c d : ℂ) ^ 2) ^ k)) =
      ∫ u : ℝ, seriesTerm c d v k (Real.log (u / (1 - u)))
        ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) := by
  have hk := coeff_polynomial_eq_integral_centralKernel hc hd m (k + 1)
  have h1 := coeff_polynomial_eq_integral_centralKernel hc hd m 1
  rw [integral_centralKernel_one] at h1
  simp only [seriesTerm]
  rw [integral_const_mul]
  have hρ := cosMoment_pos (c := c) (d := d) (Nat.le_add_left 1 m)
  have hsh : 0 < Real.sinh (Real.pi * Real.sqrt (d / c)) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos hd hc)))
  have hX : 0 < c ^ (m + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (d / c) :=
    mul_pos (mul_pos (pow_pos hc _) (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _))
      (Real.sqrt_pos.mpr (div_pos hd hc))
  have hp1 : (polynomial c d (m + 1)).coeff 1 ≠ 0 := by
    rw [coeff_one_polynomial]
    exact (normalizingCoeff_pos hc hd m).ne'
  generalize ∫ u : ℝ, centralKernel c d (k + 1) (Real.log (u / (1 - u)))
    ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) = J at hk ⊢
  generalize (polynomial c d (m + 1)).coeff (k + 1) = pk at hk ⊢
  generalize (polynomial c d (m + 1)).coeff 1 = p1 at h1 hp1 ⊢
  generalize cosMoment c d (m + 1) = ρ at h1 hρ ⊢
  generalize Real.sinh (Real.pi * Real.sqrt (d / c)) = sh at h1 hsh ⊢
  generalize c ^ (m + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (d / c) = X
    at hk h1 hX ⊢
  have hp1' : (p1 : ℂ) ≠ 0 := by exact_mod_cast hp1
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hsh' : (sh : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : (((2 * (k + 1)).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast at hk h1 ⊢
  norm_num [Nat.factorial] at h1
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero hpi hX')
  linear_combination (ρ * (v * (-(v ^ 2 / (rootScale c d : ℂ) ^ 2)) ^ k) * sh * X) * hk -
    (v * (-(v ^ 2 / (rootScale c d : ℂ) ^ 2)) ^ k * J * X / 2) * h1


/-- **Beta-average representation** of the scaled rows (RealRooted #2065, comment
7304914414, equation (2)): for every complex `v`, `ρ_n g_n(v)` is the beta average of the
symmetrized kernel `(B(Y) sin(v A(Y)) + B(-Y) sin(v A(-Y))) / 2`. -/
theorem cosMoment_mul_aeval_scaledPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : 1 ≤ n) (v : ℂ) :
    (cosMoment c d n : ℂ) * aeval v (scaledPolynomial c d n) =
      ∫ u : ℝ, betaKernel c d v (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have := isProbabilityMeasureBeta hN hN
  have hzero : ∀ k ∉ range (m + 1), ∫ u : ℝ, seriesTerm c d v k (Real.log (u / (1 - u)))
      ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) = 0 := by
    intro k hk
    rw [← coeff_ratio_eq_integral hc hd m k v, coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_polynomial]
      simp only [mem_range, not_lt] at hk
      lia)]
    simp
  have hsum : Summable fun k => ∫ u : ℝ, ‖seriesTerm c d v k (Real.log (u / (1 - u)))‖
      ∂betaMeasure ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) := by
    refine (Real.hasSum_sinh (‖v‖ * kernelCoth c d)).summable.of_nonneg_of_le
      (fun k => integral_nonneg fun u => norm_nonneg _) fun k => ?_
    refine (integral_mono (integrable_seriesTerm hc hd v k hN).norm (integrable_const _)
      fun u => norm_seriesTerm_le hc hd v k _).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [aeval_scaledPolynomial_eq_sum hc hd, mul_sum]
  simp_rw [coeff_ratio_eq_integral hc hd m]
  rw [← tsum_eq_sum (L := SummationFilter.unconditional ℕ) hzero,
    integral_tsum_of_summable_integral_norm (fun k => integrable_seriesTerm hc hd v k hN) hsum]
  exact integral_congr_ae (ae_of_all _ fun u => (hasSum_seriesTerm hc hd v _).tsum_eq)


/-- The `v`-derivative of the beta kernel:
`(α² - β²) cos(vα) cosh(pvβ) + (p + p⁻¹) α β sin(vα) sinh(pvβ)`. -/
def betaKernelDeriv (c d : ℝ) (v : ℂ) (y : ℝ) : ℂ :=
  (Real.cos (kernelRate c d * y) ^ 2 - Real.sin (kernelRate c d * y) ^ 2 : ℝ) *
      Complex.cos (v * Real.cos (kernelRate c d * y)) *
      Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
    (kernelCoth c d + (kernelCoth c d)⁻¹) * Real.cos (kernelRate c d * y) *
      Real.sin (kernelRate c d * y) * Complex.sin (v * Real.cos (kernelRate c d * y)) *
      Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y))

/-- The curvature kernel `∂²_v Ψ + Ψ`, which vanishes to second order at `y = 0`:
`(p² + 3) α β² sin(vα) cosh(pvβ) + β (2pα² - (p + p⁻¹) β²) cos(vα) sinh(pvβ)`. -/
def betaKernelCurv (c d : ℝ) (v : ℂ) (y : ℝ) : ℂ :=
  (kernelCoth c d ^ 2 + 3) * Real.cos (kernelRate c d * y) *
      Real.sin (kernelRate c d * y) ^ 2 * Complex.sin (v * Real.cos (kernelRate c d * y)) *
      Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
    Real.sin (kernelRate c d * y) * (2 * kernelCoth c d * Real.cos (kernelRate c d * y) ^ 2 -
      (kernelCoth c d + (kernelCoth c d)⁻¹) * Real.sin (kernelRate c d * y) ^ 2) *
      Complex.cos (v * Real.cos (kernelRate c d * y)) *
      Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y))

/-- The kernel ratio `coth a` is positive. -/
theorem kernelCoth_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < kernelCoth c d :=
  div_pos (Real.cosh_pos _) (sinh_pos_half hc hd)

private theorem hasDerivAt_trig (a p β : ℂ) (v : ℂ) :
    HasDerivAt (fun v => Complex.sin (v * a) * Complex.cosh (p * v * β))
        (Complex.cos (v * a) * a * Complex.cosh (p * v * β) +
          Complex.sin (v * a) * (Complex.sinh (p * v * β) * (p * β))) v ∧
      HasDerivAt (fun v => Complex.cos (v * a) * Complex.sinh (p * v * β))
        (-Complex.sin (v * a) * a * Complex.sinh (p * v * β) +
          Complex.cos (v * a) * (Complex.cosh (p * v * β) * (p * β))) v ∧
      HasDerivAt (fun v => Complex.cos (v * a) * Complex.cosh (p * v * β))
        (-Complex.sin (v * a) * a * Complex.cosh (p * v * β) +
          Complex.cos (v * a) * (Complex.sinh (p * v * β) * (p * β))) v ∧
      HasDerivAt (fun v => Complex.sin (v * a) * Complex.sinh (p * v * β))
        (Complex.cos (v * a) * a * Complex.sinh (p * v * β) +
          Complex.sin (v * a) * (Complex.cosh (p * v * β) * (p * β))) v := by
  have hl : HasDerivAt (fun v : ℂ => v * a) a v := by simpa using (hasDerivAt_id v).mul_const a
  have hr : HasDerivAt (fun v : ℂ => p * v * β) (p * β) v := by
    simpa using ((hasDerivAt_id v).const_mul p).mul_const β
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hl.csin.fun_mul hr.ccosh using 1
  · convert hl.ccos.fun_mul hr.csinh using 1
  · convert hl.ccos.fun_mul hr.ccosh using 1
  · convert hl.csin.fun_mul hr.csinh using 1


private theorem hasDerivAt_betaKernel {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ)
    (y : ℝ) : HasDerivAt (fun v => betaKernel c d v y) (betaKernelDeriv c d v y) v := by
  have hp : (kernelCoth c d : ℂ) ≠ 0 := by exact_mod_cast (kernelCoth_pos hc hd).ne'
  obtain ⟨h1, h2, -, -⟩ := hasDerivAt_trig (Real.cos (kernelRate c d * y) : ℂ)
    (kernelCoth c d) (Real.sin (kernelRate c d * y) : ℂ) v
  convert (h1.const_mul (Real.cos (kernelRate c d * y) : ℂ)).fun_sub
    (h2.const_mul ((kernelCoth c d : ℂ)⁻¹ * Real.sin (kernelRate c d * y))) using 1
  · funext v
    simp only [betaKernel]
    push_cast
    ring
  · simp only [betaKernelDeriv]
    push_cast
    field_simp
    ring

private theorem hasDerivAt_betaKernelDeriv {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ)
    (y : ℝ) : HasDerivAt (fun v => betaKernelDeriv c d v y)
      (betaKernelCurv c d v y - betaKernel c d v y) v := by
  have hp : (kernelCoth c d : ℂ) ≠ 0 := by exact_mod_cast (kernelCoth_pos hc hd).ne'
  have hab : (Real.cos (kernelRate c d * y) : ℂ) ^ 2 + (Real.sin (kernelRate c d * y) : ℂ) ^ 2
      = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq _
  obtain ⟨-, -, h3, h4⟩ := hasDerivAt_trig (Real.cos (kernelRate c d * y) : ℂ)
    (kernelCoth c d) (Real.sin (kernelRate c d * y) : ℂ) v
  convert (h3.const_mul ((Real.cos (kernelRate c d * y) ^ 2 -
      Real.sin (kernelRate c d * y) ^ 2 : ℝ) : ℂ)).fun_add
    (h4.const_mul (((kernelCoth c d : ℂ) + (kernelCoth c d : ℂ)⁻¹) *
      Real.cos (kernelRate c d * y) * Real.sin (kernelRate c d * y))) using 1
  · funext v
    simp only [betaKernelDeriv]
    push_cast
    ring
  · simp only [betaKernelCurv, betaKernel]
    push_cast at hab ⊢
    field_simp
    linear_combination (↑(kernelCoth c d) * Complex.cos (↑(kernelRate c d) * ↑y) *
        Complex.sin (Complex.cos (↑(kernelRate c d) * ↑y) * v) *
        Complex.cosh (↑(kernelCoth c d) * Complex.sin (↑(kernelRate c d) * ↑y) * v) -
      Complex.sin (↑(kernelRate c d) * ↑y) *
        Complex.cos (Complex.cos (↑(kernelRate c d) * ↑y) * v) *
        Complex.sinh (↑(kernelCoth c d) * Complex.sin (↑(kernelRate c d) * ↑y) * v)) * hab


/-- `cosh x ≤ exp |x|`. -/
theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

/-- `‖sinh z‖ ≤ exp ‖z‖`. -/
theorem norm_sinh_le_exp (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.exp ‖z‖ :=
  (norm_sinh_le_cosh_re z).trans ((cosh_le_exp_abs _).trans
    (Real.exp_le_exp.mpr (Complex.abs_re_le_norm z)))

/-- `‖cosh z‖ ≤ exp ‖z‖`. -/
theorem norm_cosh_le_exp (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ :=
  (norm_cosh_le_cosh_re z).trans ((cosh_le_exp_abs _).trans
    (Real.exp_le_exp.mpr (Complex.abs_re_le_norm z)))

private theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h := norm_sinh_le_exp (z * Complex.I)
  rwa [Complex.sinh_mul_I, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one] at h

private theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h := norm_cosh_le_exp (z * Complex.I)
  rwa [Complex.cosh_mul_I, norm_mul, Complex.norm_I, mul_one] at h

private theorem norm_shape_le {f g h k : ℂ → ℂ} (hf : ∀ z, ‖f z‖ ≤ Real.exp ‖z‖)
    (hg : ∀ z, ‖g z‖ ≤ Real.exp ‖z‖) (hh : ∀ z, ‖h z‖ ≤ Real.exp ‖z‖)
    (hk : ∀ z, ‖k z‖ ≤ Real.exp ‖z‖) (A B a b p : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hp : 0 ≤ p) (v : ℂ) :
    ‖(A : ℂ) * f (v * a) * g (p * v * b) + (B : ℂ) * h (v * a) * k (p * v * b)‖ ≤
      (|A| + |B|) * (Real.exp ‖v‖ * Real.exp (p * ‖v‖)) := by
  have h1 : Real.exp ‖v * (a : ℂ)‖ ≤ Real.exp ‖v‖ := by
    rw [Real.exp_le_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) ha
  have h2 : Real.exp ‖(p : ℂ) * v * b‖ ≤ Real.exp (p * ‖v‖) := by
    rw [Real.exp_le_exp, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_of_le_one_right (by positivity) hb
  have hE : 0 ≤ Real.exp ‖v‖ * Real.exp (p * ‖v‖) := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  have e1 : ‖f (v * a)‖ * ‖g (p * v * b)‖ ≤ Real.exp ‖v‖ * Real.exp (p * ‖v‖) :=
    mul_le_mul ((hf _).trans h1) ((hg _).trans h2) (norm_nonneg _) (Real.exp_pos _).le
  have e2 : ‖h (v * a)‖ * ‖k (p * v * b)‖ ≤ Real.exp ‖v‖ * Real.exp (p * ‖v‖) :=
    mul_le_mul ((hh _).trans h1) ((hk _).trans h2) (norm_nonneg _) (Real.exp_pos _).le
  have e3 := mul_le_mul_of_nonneg_left e1 (abs_nonneg A)
  have e4 := mul_le_mul_of_nonneg_left e2 (abs_nonneg B)
  linarith

private theorem abs_cos_le (x : ℝ) : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x

private theorem abs_sin_le (x : ℝ) : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x

private theorem norm_betaKernel_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ) (y : ℝ) :
    ‖betaKernel c d v y‖ ≤ (1 + (kernelCoth c d)⁻¹) *
      (Real.exp ‖v‖ * Real.exp (kernelCoth c d * ‖v‖)) := by
  have hp := kernelCoth_pos hc hd
  have heq : betaKernel c d v y = ((Real.cos (kernelRate c d * y) : ℝ) : ℂ) *
      Complex.sin (v * Real.cos (kernelRate c d * y)) *
        Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
      ((-((kernelCoth c d)⁻¹ * Real.sin (kernelRate c d * y)) : ℝ) : ℂ) *
        Complex.cos (v * Real.cos (kernelRate c d * y)) *
        Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) := by
    simp only [betaKernel]
    push_cast
    ring
  rw [heq]
  refine (norm_shape_le norm_sin_le_exp norm_cosh_le_exp norm_cos_le_exp norm_sinh_le_exp
    _ _ _ _ _ (abs_cos_le _) (abs_sin_le _) hp.le v).trans ?_
  gcongr
  · exact abs_cos_le _
  · rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_of_le_one_right (inv_pos.mpr hp).le (abs_sin_le _)


private theorem norm_betaKernelDeriv_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ)
    (y : ℝ) :
    ‖betaKernelDeriv c d v y‖ ≤ (1 + (kernelCoth c d + (kernelCoth c d)⁻¹)) *
      (Real.exp ‖v‖ * Real.exp (kernelCoth c d * ‖v‖)) := by
  have hp := kernelCoth_pos hc hd
  have heq : betaKernelDeriv c d v y =
      ((Real.cos (kernelRate c d * y) ^ 2 - Real.sin (kernelRate c d * y) ^ 2 : ℝ) : ℂ) *
        Complex.cos (v * Real.cos (kernelRate c d * y)) *
        Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
      (((kernelCoth c d + (kernelCoth c d)⁻¹) * Real.cos (kernelRate c d * y) *
        Real.sin (kernelRate c d * y) : ℝ) : ℂ) *
        Complex.sin (v * Real.cos (kernelRate c d * y)) *
        Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) := by
    simp only [betaKernelDeriv]
    push_cast
    ring
  rw [heq]
  refine (norm_shape_le norm_cos_le_exp norm_cosh_le_exp norm_sin_le_exp norm_sinh_le_exp
    _ _ _ _ _ (abs_cos_le _) (abs_sin_le _) hp.le v).trans ?_
  have h1 := abs_cos_le (kernelRate c d * y)
  have h2 := abs_sin_le (kernelRate c d * y)
  have hpq : 0 < kernelCoth c d + (kernelCoth c d)⁻¹ := by positivity
  gcongr
  · rw [abs_le]
    constructor <;> nlinarith [Real.cos_sq_add_sin_sq (kernelRate c d * y)]
  · rw [abs_mul, abs_mul, abs_of_pos hpq]
    calc _ ≤ (kernelCoth c d + (kernelCoth c d)⁻¹) * 1 * 1 := by gcongr
      _ = _ := by ring

private theorem norm_betaKernelCurv_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (v : ℂ)
    (y : ℝ) :
    ‖betaKernelCurv c d v y‖ ≤ ((kernelCoth c d ^ 2 + 3) +
      (2 * kernelCoth c d + (kernelCoth c d + (kernelCoth c d)⁻¹))) *
      (Real.exp ‖v‖ * Real.exp (kernelCoth c d * ‖v‖)) := by
  have hp := kernelCoth_pos hc hd
  have heq : betaKernelCurv c d v y =
      (((kernelCoth c d ^ 2 + 3) * Real.cos (kernelRate c d * y) *
        Real.sin (kernelRate c d * y) ^ 2 : ℝ) : ℂ) *
        Complex.sin (v * Real.cos (kernelRate c d * y)) *
        Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
      ((Real.sin (kernelRate c d * y) * (2 * kernelCoth c d * Real.cos (kernelRate c d * y) ^ 2 -
        (kernelCoth c d + (kernelCoth c d)⁻¹) * Real.sin (kernelRate c d * y) ^ 2) : ℝ) : ℂ) *
        Complex.cos (v * Real.cos (kernelRate c d * y)) *
        Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) := by
    simp only [betaKernelCurv]
    push_cast
    ring
  rw [heq]
  refine (norm_shape_le norm_sin_le_exp norm_cosh_le_exp norm_cos_le_exp norm_sinh_le_exp
    _ _ _ _ _ (abs_cos_le _) (abs_sin_le _) hp.le v).trans ?_
  have h1 := abs_cos_le (kernelRate c d * y)
  have h2 := abs_sin_le (kernelRate c d * y)
  have hq := inv_pos.mpr hp
  have hc2 : Real.cos (kernelRate c d * y) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.cos (kernelRate c d * y))]
  have hs2 : Real.sin (kernelRate c d * y) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin (kernelRate c d * y))]
  have hc0 := sq_nonneg (Real.cos (kernelRate c d * y))
  have hs0 := sq_nonneg (Real.sin (kernelRate c d * y))
  gcongr
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < kernelCoth c d ^ 2 + 3),
      abs_sq]
    calc _ ≤ (kernelCoth c d ^ 2 + 3) * 1 * 1 := by gcongr
      _ = _ := by ring
  · rw [abs_mul]
    have hin : |2 * kernelCoth c d * Real.cos (kernelRate c d * y) ^ 2 -
        (kernelCoth c d + (kernelCoth c d)⁻¹) * Real.sin (kernelRate c d * y) ^ 2| ≤
        2 * kernelCoth c d + (kernelCoth c d + (kernelCoth c d)⁻¹) := by
      have e1 := mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 2 * kernelCoth c d)
      have e2 := mul_le_mul_of_nonneg_left hs2
        (by positivity : (0 : ℝ) ≤ kernelCoth c d + (kernelCoth c d)⁻¹)
      have e3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * kernelCoth c d) hc0
      have e4 := mul_nonneg (by positivity : (0 : ℝ) ≤ kernelCoth c d + (kernelCoth c d)⁻¹) hs0
      rw [abs_le]
      constructor <;> nlinarith
    calc _ ≤ 1 * (2 * kernelCoth c d + (kernelCoth c d + (kernelCoth c d)⁻¹)) := by gcongr
      _ = _ := one_mul _


private theorem hasDerivAt_integral_logOdds {N : ℝ} (hN : 0 < N) {F F' : ℂ → ℝ → ℂ}
    (v₀ : ℂ) (C : ℝ) (hF : ∀ v, Continuous (F v)) (hF' : ∀ v, Continuous (F' v))
    (hbF : ∀ y, ‖F v₀ y‖ ≤ C) (hbF' : ∀ v ∈ Metric.ball v₀ 1, ∀ y, ‖F' v y‖ ≤ C)
    (hd : ∀ v y, HasDerivAt (fun v => F v y) (F' v y) v) :
    HasDerivAt (fun v => ∫ u : ℝ, F v (Real.log (u / (1 - u))) ∂betaMeasure N N)
      (∫ u : ℝ, F' v₀ (Real.log (u / (1 - u))) ∂betaMeasure N N) v₀ := by
  have := isProbabilityMeasureBeta hN hN
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds v₀ one_pos)
    (Filter.Eventually.of_forall fun v =>
      ((hF v).measurable.comp measurable_logOdds).aestronglyMeasurable)
    (Integrable.of_bound (((hF v₀).measurable.comp measurable_logOdds).aestronglyMeasurable)
      C (ae_of_all _ fun u => hbF _))
    (((hF' v₀).measurable.comp measurable_logOdds).aestronglyMeasurable)
    (ae_of_all _ fun u v hv => hbF' v hv _) (integrable_const C)
    (ae_of_all _ fun u v _ => hd v _)).2

private theorem continuous_betaKernel (c d : ℝ) (v : ℂ) : Continuous (betaKernel c d v) := by
  unfold betaKernel
  fun_prop

private theorem continuous_betaKernelDeriv (c d : ℝ) (v : ℂ) :
    Continuous (betaKernelDeriv c d v) := by
  unfold betaKernelDeriv
  fun_prop

private theorem continuous_betaKernelCurv (c d : ℝ) (v : ℂ) :
    Continuous (betaKernelCurv c d v) := by
  unfold betaKernelCurv
  fun_prop

private theorem exp_bound_mono {p R : ℝ} (hp : 0 < p) {v : ℂ} (hv : ‖v‖ ≤ R) :
    Real.exp ‖v‖ * Real.exp (p * ‖v‖) ≤ Real.exp R * Real.exp (p * R) := by
  gcongr

private theorem integrable_kernel_logOdds {N : ℝ} (hN : 0 < N) {F : ℝ → ℂ} (hF : Continuous F)
    (C : ℝ) (hb : ∀ y, ‖F y‖ ≤ C) :
    Integrable (fun u : ℝ => F (Real.log (u / (1 - u)))) (betaMeasure N N) := by
  have := isProbabilityMeasureBeta hN hN
  exact Integrable.of_bound ((hF.measurable.comp measurable_logOdds).aestronglyMeasurable) C
    (ae_of_all _ fun u => hb _)

/-- **Derivative representation**: `ρ_n g_n'(v)` is the beta average of the `v`-derivative
of the kernel. -/
theorem cosMoment_mul_aeval_derivative {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : 1 ≤ n) (v : ℂ) :
    (cosMoment c d n : ℂ) * aeval v (derivative (scaledPolynomial c d n)) =
      ∫ u : ℝ, betaKernelDeriv c d v (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) (n : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := kernelCoth_pos hc hd
  have hL := ((scaledPolynomial c d n).hasDerivAt_aeval v).const_mul (cosMoment c d n : ℂ)
  have hfun : (fun v => (cosMoment c d n : ℂ) * aeval v (scaledPolynomial c d n)) =
      fun v => ∫ u : ℝ, betaKernel c d v (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) n :=
    funext (cosMoment_mul_aeval_scaledPolynomial hc hd hn)
  rw [hfun] at hL
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + (kernelCoth c d)⁻¹ + (1 + (kernelCoth c d +
      (kernelCoth c d)⁻¹))) * (Real.exp (‖v‖ + 1) * Real.exp (kernelCoth c d * (‖v‖ + 1))) :=
    ⟨_, rfl⟩
  have hR := hasDerivAt_integral_logOdds hN v K (continuous_betaKernel c d)
    (continuous_betaKernelDeriv c d)
    (fun y => (norm_betaKernel_le hc hd v y).trans (by
      refine (mul_le_mul_of_nonneg_left (exp_bound_mono (R := ‖v‖ + 1) hp (by linarith))
        (by positivity)).trans ?_
      rw [hK]
      exact mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hp]) (by positivity)))
    (fun w hw y => (norm_betaKernelDeriv_le hc hd w y).trans (by
      have hw' : ‖w‖ ≤ ‖v‖ + 1 := by
        have := norm_le_norm_add_norm_sub' w v
        rw [Metric.mem_ball, dist_eq_norm] at hw
        linarith
      refine (mul_le_mul_of_nonneg_left (exp_bound_mono hp hw') (by positivity)).trans ?_
      rw [hK]
      exact mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hp]) (by positivity)))
    (fun w y => hasDerivAt_betaKernel hc hd w y)
  exact hL.unique hR


/-- **Curvature representation**: `ρ_n (g_n''(v) + g_n(v))` is the beta average of the
curvature kernel, which vanishes to second order at `y = 0`. -/
theorem cosMoment_mul_aeval_curv {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : 1 ≤ n) (v : ℂ) :
    (cosMoment c d n : ℂ) * (aeval v (derivative (derivative (scaledPolynomial c d n))) +
        aeval v (scaledPolynomial c d n)) =
      ∫ u : ℝ, betaKernelCurv c d v (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) (n : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := kernelCoth_pos hc hd
  have hq := inv_pos.mpr hp
  have hL := ((derivative (scaledPolynomial c d n)).hasDerivAt_aeval v).const_mul
    (cosMoment c d n : ℂ)
  rw [funext (cosMoment_mul_aeval_derivative hc hd hn)] at hL
  obtain ⟨K, hK⟩ : ∃ K, K = ((1 + (kernelCoth c d + (kernelCoth c d)⁻¹)) +
      ((kernelCoth c d ^ 2 + 3) + (2 * kernelCoth c d + (kernelCoth c d +
        (kernelCoth c d)⁻¹))) + (1 + (kernelCoth c d)⁻¹)) *
      (Real.exp (‖v‖ + 1) * Real.exp (kernelCoth c d * (‖v‖ + 1))) := ⟨_, rfl⟩
  have hR := hasDerivAt_integral_logOdds hN v K (continuous_betaKernelDeriv c d)
    (fun w => (continuous_betaKernelCurv c d w).sub (continuous_betaKernel c d w))
    (fun y => (norm_betaKernelDeriv_le hc hd v y).trans (by
      refine (mul_le_mul_of_nonneg_left (exp_bound_mono (R := ‖v‖ + 1) hp (by linarith))
        (by positivity)).trans ?_
      rw [hK]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
    (fun w hw y => (norm_sub_le _ _).trans (by
      have hw' : ‖w‖ ≤ ‖v‖ + 1 := by
        have := norm_le_norm_add_norm_sub' w v
        rw [Metric.mem_ball, dist_eq_norm] at hw
        linarith
      have hE := exp_bound_mono hp hw'
      have h1 := (norm_betaKernelCurv_le hc hd w y).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
      have h2 := (norm_betaKernel_le hc hd w y).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
      rw [hK]
      nlinarith [Real.exp_pos (‖v‖ + 1), Real.exp_pos (kernelCoth c d * (‖v‖ + 1)),
        mul_pos (Real.exp_pos (‖v‖ + 1)) (Real.exp_pos (kernelCoth c d * (‖v‖ + 1)))]))
    (fun w y => hasDerivAt_betaKernelDeriv hc hd w y)
  have h := hL.unique hR
  simp only [Pi.sub_apply] at h
  have hbound : ∀ y, ‖betaKernel c d v y‖ ≤ (1 + (kernelCoth c d)⁻¹) *
      (Real.exp ‖v‖ * Real.exp (kernelCoth c d * ‖v‖)) := norm_betaKernel_le hc hd v
  rw [integral_sub (integrable_kernel_logOdds hN (continuous_betaKernelCurv c d v) _
      (norm_betaKernelCurv_le hc hd v))
    (integrable_kernel_logOdds hN (continuous_betaKernel c d v) _ hbound),
    ← cosMoment_mul_aeval_scaledPolynomial hc hd hn] at h
  rw [mul_add, h]
  ring


/-- The beta kernel is integrable against every positive symmetric beta law. -/
theorem integrable_betaKernel {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {N : ℝ} (hN : 0 < N)
    (v : ℂ) :
    Integrable (fun u : ℝ => betaKernel c d v (Real.log (u / (1 - u)))) (betaMeasure N N) :=
  integrable_kernel_logOdds hN (continuous_betaKernel c d v) _ (norm_betaKernel_le hc hd v)

/-- The derivative kernel is integrable against every positive symmetric beta law. -/
theorem integrable_betaKernelDeriv {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {N : ℝ} (hN : 0 < N)
    (v : ℂ) :
    Integrable (fun u : ℝ => betaKernelDeriv c d v (Real.log (u / (1 - u))))
      (betaMeasure N N) :=
  integrable_kernel_logOdds hN (continuous_betaKernelDeriv c d v) _
    (norm_betaKernelDeriv_le hc hd v)

/-- The curvature kernel is integrable against every positive symmetric beta law. -/
theorem integrable_betaKernelCurv {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {N : ℝ} (hN : 0 < N)
    (v : ℂ) :
    Integrable (fun u : ℝ => betaKernelCurv c d v (Real.log (u / (1 - u))))
      (betaMeasure N N) :=
  integrable_kernel_logOdds hN (continuous_betaKernelCurv c d v) _
    (norm_betaKernelCurv_le hc hd v)

end RealRooted.QuadraticLah
