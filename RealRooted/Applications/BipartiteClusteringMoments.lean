module

public import RealRooted.Hermite.Gaussian
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.PowerSeries.Exp
import RealRooted.Mathlib.RingTheory.PowerSeries.FiniteSubstitution
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Centered falling-factorial moments for bipartite block limits

The functional sending `X ^ k` to `(m)_k` is algebraic; its centered, rescaled
second moment is `-1`. Its moments converge to `Hₖ(0;1)`. These are the moment
limits used in the unpublished Hermite-limit proof of RealRooted #2683:
https://github.com/PerAlexandersson/RealRooted/issues/2646#issuecomment-7304912667.
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology

namespace RealRooted.BipartiteClustering

/-- The linear functional sending the monomial `X ^ k` to the falling factorial `(m)_k`.
The real parameter permits algebraic continuation of the finite coefficient formula. -/
def factorialFunctional (m : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (R := ℝ) fun k => (descPochhammer ℝ k).eval m • LinearMap.id

/-- The falling-factorial functional on a monomial. -/
@[simp] theorem factorialFunctional_monomial (m c : ℝ) (k : ℕ) :
    factorialFunctional m (monomial k c) = (descPochhammer ℝ k).eval m * c := by
  simp [factorialFunctional, Polynomial.lsum]

/-- The falling-factorial functional fixes constants. -/
@[simp] theorem factorialFunctional_C (m c : ℝ) :
    factorialFunctional m (C c) = c := by
  simpa only [monomial_zero_left, descPochhammer_zero, eval_one, one_mul] using
    factorialFunctional_monomial m c 0

/-- On natural parameters, the functional has the expected descending-factorial values. -/
theorem factorialFunctional_X_pow (m k : ℕ) :
    factorialFunctional m (X ^ k) = (m.descFactorial k : ℝ) := by
  rw [← monomial_one_right_eq_X_pow, factorialFunctional_monomial,
    descPochhammer_eval_eq_descFactorial, mul_one]

/-- The algebraic integration-by-parts identity for falling-factorial moments. -/
theorem factorialFunctional_X_mul (m : ℝ) (p : ℝ[X]) :
    factorialFunctional m (X * p) =
      m * factorialFunctional m p - factorialFunctional m (X * p.derivative) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq]
    ring
  | monomial k c =>
    rw [X_mul_monomial, factorialFunctional_monomial, derivative_monomial]
    cases k with
    | zero => simp
    | succ k =>
      rw [X_mul_monomial, Nat.succ_sub_one, factorialFunctional_monomial,
        factorialFunctional_monomial, descPochhammer_succ_eval]
      push_cast
      ring

/-- Center the falling-factorial functional at `m` and divide the variable by `s`. -/
def centeredFactorialFunctional (m s : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (factorialFunctional m).comp ((aeval (C s⁻¹ * (X - C m))).toLinearMap)

/-- The centered functional is the original functional after the affine substitution. -/
theorem centeredFactorialFunctional_apply (m s : ℝ) (p : ℝ[X]) :
    centeredFactorialFunctional m s p =
      factorialFunctional m (p.comp (C s⁻¹ * (X - C m))) := rfl

/-- The centered functional fixes constants. -/
@[simp] theorem centeredFactorialFunctional_C (m s c : ℝ) :
    centeredFactorialFunctional m s (C c) = c := by
  simp [centeredFactorialFunctional_apply]

/-- The centered functional annihilates the linear monomial. -/
@[simp] theorem centeredFactorialFunctional_X (m s : ℝ) :
    centeredFactorialFunctional m s X = 0 := by
  simp only [centeredFactorialFunctional_apply, X_comp, mul_sub,
    ← smul_eq_C_mul, map_sub, map_smul]
  have hx : factorialFunctional m X = m := by
    simpa only [monomial_one_one_eq_X, descPochhammer_one, eval_X, mul_one] using
      factorialFunctional_monomial m 1 1
  simp [hx]

/-- Centered integration by parts at the square-root scale. -/
theorem centeredFactorialFunctional_X_mul {m s : ℝ} (hs : s ≠ 0)
    (hm : s ^ 2 = m) (p : ℝ[X]) :
    centeredFactorialFunctional m s (X * p) =
      -centeredFactorialFunctional m s p.derivative -
        s⁻¹ * centeredFactorialFunctional m s (X * p.derivative) := by
  let A : ℝ[X] := C s⁻¹ * (X - C m)
  let q := p.comp A
  have hscale : s • A = X - C m := by
    simp only [A, smul_eq_C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hs, C_1, one_mul]
  have hmul : X * q = s • ((X * p).comp A) + m • q := by
    simp only [mul_comp, X_comp, ← smul_mul_assoc, hscale, smul_eq_C_mul, q]
    ring
  have hder : q.derivative = s⁻¹ • p.derivative.comp A := by
    simp only [q, derivative_comp, A, derivative_mul, derivative_C, zero_mul,
      derivative_sub, derivative_X, sub_zero, mul_one, zero_add, smul_eq_C_mul]
  have hdermul : X * q.derivative =
      (X * p.derivative).comp A + s • p.derivative.comp A := by
    have hms : m * s⁻¹ = s := by rw [← hm, pow_two, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    rw [hder]
    simp only [mul_comp, X_comp, smul_eq_C_mul, A]
    have he : C m * C s⁻¹ = C s := by rw [← C_mul, hms]
    linear_combination p.derivative.comp A * he
  have h := factorialFunctional_X_mul m q
  rw [hmul, hdermul, map_add, map_add, map_smul, map_smul, map_smul] at h
  simp only [smul_eq_mul] at h
  change s * centeredFactorialFunctional m s (X * p) +
      m * centeredFactorialFunctional m s p =
    m * centeredFactorialFunctional m s p -
      (centeredFactorialFunctional m s (X * p.derivative) +
        s * centeredFactorialFunctional m s p.derivative) at h
  apply (mul_left_cancel₀ hs)
  rw [mul_sub, mul_neg, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  linarith

/-- The centered moments satisfy a closed two-step recurrence. -/
theorem centeredFactorialFunctional_X_pow_add_two {m s : ℝ} (hs : s ≠ 0)
    (hm : s ^ 2 = m) (k : ℕ) :
    centeredFactorialFunctional m s (X ^ (k + 2)) =
      -(k + 1 : ℝ) * (centeredFactorialFunctional m s (X ^ k) +
        s⁻¹ * centeredFactorialFunctional m s (X ^ (k + 1))) := by
  have h := centeredFactorialFunctional_X_mul hs hm (X ^ (k + 1))
  simp only [derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul,
    mul_smul_comm, map_smul, smul_eq_mul, ← pow_succ', Nat.cast_add, Nat.cast_one] at h
  rw [show k + 1 + 1 = k + 2 by lia] at h
  rw [h]
  ring

/-- Every fixed centered falling-factorial moment has a Hermite limit. -/
theorem tendsto_centeredFactorialFunctional_X_pow (k : ℕ) :
    Tendsto (fun m : ℕ => centeredFactorialFunctional m (Real.sqrt m) (X ^ k)) atTop
      (𝓝 ((hermiteReal k).eval 0)) := by
  have hinv : Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  induction k using Nat.twoStepInduction with
  | zero => simpa only [pow_zero, ← C_1, centeredFactorialFunctional_C,
      hermiteReal_zero, eval_C] using tendsto_const_nhds
  | one => simpa only [pow_one, centeredFactorialFunctional_X, hermiteReal_one,
      eval_X] using tendsto_const_nhds
  | more k ih ih' =>
    have he : ∀ᶠ m : ℕ in atTop,
        centeredFactorialFunctional m (Real.sqrt m) (X ^ (k + 2)) =
          -(k + 1 : ℝ) * (centeredFactorialFunctional m (Real.sqrt m) (X ^ k) +
            (Real.sqrt (m : ℝ))⁻¹ *
              centeredFactorialFunctional m (Real.sqrt m) (X ^ (k + 1))) := by
      filter_upwards [eventually_gt_atTop 0] with m hm
      exact centeredFactorialFunctional_X_pow_add_two
        (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm))
        (Real.sq_sqrt (Nat.cast_nonneg m)) k
    have h := (ih.add (hinv.mul ih')).const_mul (-(k + 1 : ℝ))
    rw [hermiteReal_add_two]
    simp only [eval_sub, eval_mul, eval_X, zero_mul, eval_C, zero_sub]
    simpa only [zero_mul, add_zero, neg_mul] using
      h.congr' (by filter_upwards [he] with m hm; exact hm.symm)

/-- The falling-factorial functional is exactly factorial-scaled exponential extraction. -/
theorem factorialFunctional_eq_factorial_coeff (m : ℕ) (p : ℝ[X]) :
    factorialFunctional m p =
      (m.factorial : ℝ) * PowerSeries.coeff m (PowerSeries.exp ℝ * (p : PowerSeries ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coe_add, mul_add, hp, hq]
  | monomial k c =>
    rw [factorialFunctional_monomial, descPochhammer_eval_eq_descFactorial]
    simp only [Polynomial.coe_monomial, mul_comm (PowerSeries.exp ℝ),
      PowerSeries.monomial_eq_C_mul_X_pow, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · have hfac : ((m - k).factorial : ℝ) * (m.descFactorial k : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hk
      rw [PowerSeries.coeff_exp]
      norm_num only [map_div₀, map_natCast, map_one]
      rw [← hfac]
      have hn : ((m - k).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by lia)]
      simp

/-- A centered functional on a monomial is its coefficient times the centered moment. -/
theorem centeredFactorialFunctional_monomial (m s c : ℝ) (k : ℕ) :
    centeredFactorialFunctional m s (monomial k c) =
      c * centeredFactorialFunctional m s (X ^ k) := by
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The centered moment limit applies to any bounded-degree polynomial whose
coefficients converge, including the varying polynomials in the block-model proof. -/
theorem tendsto_centeredFactorialFunctional_of_coeff_tendsto
    {p : ℕ → ℝ[X]} {q : ℝ[X]} {N : ℕ}
    (hdeg : ∀ m, (p m).natDegree ≤ N)
    (hcoeff : ∀ k ≤ N, Tendsto (fun m => (p m).coeff k) atTop (𝓝 (q.coeff k))) :
    Tendsto (fun m : ℕ => centeredFactorialFunctional m (Real.sqrt m) (p m)) atTop
      (𝓝 (∑ k ∈ Finset.range (N + 1), q.coeff k * (hermiteReal k).eval 0)) := by
  have he (m : ℕ) : centeredFactorialFunctional m (Real.sqrt m) (p m) =
      ∑ k ∈ Finset.range (N + 1),
        (p m).coeff k * centeredFactorialFunctional m (Real.sqrt m) (X ^ k) := by
    conv_lhs => rw [(p m).as_sum_range' (N + 1) (Nat.lt_succ_of_le (hdeg m))]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact centeredFactorialFunctional_monomial _ _ _ _
  simp_rw [he]
  exact tendsto_finsetSum _ fun k hk =>
    (hcoeff k (by have := Finset.mem_range.mp hk; lia)).mul
      (tendsto_centeredFactorialFunctional_X_pow k)

/-- Each centered moment is exactly a polynomial in the reciprocal square-root
scale. Its value at zero is the limiting Hermite moment. -/
theorem exists_polynomial_centeredFactorialFunctional (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = (hermiteReal k).eval 0 ∧
      ∀ m s : ℝ, s ≠ 0 → s ^ 2 = m →
        centeredFactorialFunctional m s (X ^ k) = p.eval s⁻¹ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, by simp, by simp, ?_⟩
    intro m s _ _
    simpa only [pow_zero, eval_one, C_1] using centeredFactorialFunctional_C m s 1
  | one =>
    refine ⟨0, by simp, by simp, ?_⟩
    intro m s _ _
    simp
  | more k ih ih' =>
    obtain ⟨p, hpdeg, hpzero, hp⟩ := ih
    obtain ⟨q, hqdeg, hqzero, hq⟩ := ih'
    refine ⟨-C (k + 1 : ℝ) * (p + X * q), ?_, ?_, ?_⟩
    · rw [← map_neg]
      refine (natDegree_C_mul_le _ _).trans ?_
      apply natDegree_add_le_of_degree_le
      · exact hpdeg.trans (by lia)
      · calc
          (X * q).natDegree ≤ (X : ℝ[X]).natDegree + q.natDegree := natDegree_mul_le
          _ ≤ 1 + (k + 1) := Nat.add_le_add (by simp) hqdeg
          _ = k + 2 := by lia
    · simp only [eval_mul, eval_neg, eval_C, eval_add, eval_X, zero_mul, add_zero,
        hpzero, hermiteReal_add_two, eval_sub, zero_sub]
      ring
    · intro m s hs hm
      rw [centeredFactorialFunctional_X_pow_add_two hs hm, hp m s hs hm, hq m s hs hm]
      simp only [eval_mul, eval_neg, eval_C, eval_add, eval_X]

/-- At quadratic parameter `-1/2`, the algebraic Gaussian moments agree with
probabilists' Hermite polynomials at zero. -/
theorem hermiteHomogeneous_zero_eq_hermiteReal (k : ℕ) :
    hermiteHomogeneous (0 : ℂ) (-1 / 2) k = (((hermiteReal k).eval (0 : ℝ) : ℝ) : ℂ) := by
  have h := hermiteHomogeneous_mul (w := (1 : ℂ)) (s := -1 / 2) (by norm_num) 0 k
  simpa only [one_mul, one_pow, ← coeff_zero_eq_eval_zero, coeff_map,
    Complex.ofRealHom_eq_coe] using h

/-- The centered falling-factorial functional converges on every fixed polynomial
to the algebraic Gaussian functional of quadratic parameter `-1/2`. -/
theorem tendsto_centeredFactorialFunctional (p : ℝ[X]) :
    Tendsto (fun m : ℕ => centeredFactorialFunctional m (Real.sqrt m) p) atTop
      (𝓝 ((gaussianEval (-1 / 2) (p.map Complex.ofRealHom)).re)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, Polynomial.map_add, gaussianEval_add, Complex.add_re] using hp.add hq
  | monomial k c =>
    have h := (tendsto_centeredFactorialFunctional_X_pow k).const_mul c
    simpa only [centeredFactorialFunctional_monomial, map_monomial,
      Complex.ofRealHom_eq_coe, gaussianEval_monomial, hermiteHomogeneous_zero_eq_hermiteReal,
      ← Complex.ofReal_mul, Complex.ofReal_re] using h

/-- Apply the falling-factorial extraction separately to both vertex variables.
The outer polynomial variable represents the right vertices. -/
def bivariateFactorialFunctional (m n : ℝ) : ℝ[X][X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun j => (descPochhammer ℝ j).eval n • factorialFunctional m

/-- The bivariate functional on an outer monomial. -/
@[simp] theorem bivariateFactorialFunctional_monomial (m n : ℝ) (j : ℕ) (p : ℝ[X]) :
    bivariateFactorialFunctional m n (monomial j p) =
      (descPochhammer ℝ j).eval n * factorialFunctional m p := by
  simp [bivariateFactorialFunctional, Polynomial.lsum]

/-- Extracting the right-vertex variable leaves the left-vertex falling-factorial functional. -/
theorem bivariateFactorialFunctional_eq_factorial_coeff (m : ℝ) (n : ℕ) (p : ℝ[X][X]) :
    bivariateFactorialFunctional m n p =
      (n.factorial : ℝ) * factorialFunctional m
        (PowerSeries.coeff n (PowerSeries.exp ℝ[X] * (p : PowerSeries ℝ[X]))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coe_add, mul_add, hp, hq]
  | monomial j q =>
    rw [bivariateFactorialFunctional_monomial, descPochhammer_eval_eq_descFactorial]
    simp only [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow,
      mul_comm (PowerSeries.exp ℝ[X]), mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    split_ifs with hj
    · have hfac : ((n - j).factorial : ℝ) * (n.descFactorial j : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hj
      have he : PowerSeries.coeff (n - j) (PowerSeries.exp ℝ[X]) =
          C ((n - j).factorial : ℝ)⁻¹ := by
        simp [PowerSeries.coeff_exp, ← Polynomial.algebraMap_eq]
      rw [he, mul_comm q, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← hfac]
      have hn : ((n - j).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by lia)]
      simp

/-- Exact iterated EGF extraction, with both vertex factorials included. -/
theorem bivariateFactorialFunctional_eq_egf (m n : ℕ) (p : ℝ[X][X]) :
    bivariateFactorialFunctional m n p =
      (m.factorial : ℝ) * (n.factorial : ℝ) * PowerSeries.coeff m
        (PowerSeries.exp ℝ * (((PowerSeries.coeff n
          (PowerSeries.exp ℝ[X] * (p : PowerSeries ℝ[X])) : ℝ[X])) : PowerSeries ℝ)) := by
  rw [bivariateFactorialFunctional_eq_factorial_coeff, factorialFunctional_eq_factorial_coeff]
  ring

/-- The finite falling-factorial sum for a bipartite block polynomial `B`.
When `B` is divisible by the right-vertex variable, only `k ≤ n` pieces contribute. -/
def blockRow (B : ℝ[X][X]) (m n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    monomial k (bivariateFactorialFunctional m n (B ^ k) / (k.factorial : ℝ))

/-- The finite row has degree at most the number of right vertices. -/
theorem natDegree_blockRow_le (B : ℝ[X][X]) (m n : ℕ) :
    (blockRow B m n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hk; lia)

/-- Each block-count coefficient is the corresponding falling-factorial sum. -/
theorem coeff_blockRow (B : ℝ[X][X]) (m n k : ℕ) :
    (blockRow B m n).coeff k =
      if k ≤ n then bivariateFactorialFunctional m n (B ^ k) / (k.factorial : ℝ) else 0 := by
  classical
  rw [blockRow, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- The zero-piece coefficient is exactly one for every bipartite block row. -/
@[simp] theorem coeff_zero_blockRow (B : ℝ[X][X]) (m n : ℕ) :
    (blockRow B m n).coeff 0 = 1 := by
  rw [coeff_blockRow]
  simp only [Nat.zero_le, ite_true, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have he : (1 : ℝ[X][X]) = monomial 0 (C 1) := by simp
  rw [he, bivariateFactorialFunctional_monomial, factorialFunctional_C]
  simp

/-- Every block row is nonzero because the empty packing contributes one. -/
theorem blockRow_ne_zero (B : ℝ[X][X]) (m n : ℕ) : blockRow B m n ≠ 0 := by
  intro h
  have hz := coeff_zero_blockRow B m n
  rw [h, coeff_zero] at hz
  exact zero_ne_one hz

/-- The fixed-side-zero boundary of the model is the constant polynomial one. -/
@[simp] theorem blockRow_zero_right (B : ℝ[X][X]) (m : ℕ) : blockRow B m 0 = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => rw [coeff_blockRow, ite_eq_right (by lia), coeff_one]; simp

/-- The finite-sum coefficient agrees exactly with exponential extraction in both
vertex variables and the expansion `exp(tB) = ∑ tᵏ Bᵏ/k!`, for every contributing `k`. -/
theorem coeff_blockRow_eq_egf (B : ℝ[X][X]) (m n k : ℕ) (hk : k ≤ n) :
    (blockRow B m n).coeff k =
      (m.factorial : ℝ) * (n.factorial : ℝ) / (k.factorial : ℝ) * PowerSeries.coeff m
        (PowerSeries.exp ℝ * (((PowerSeries.coeff n
          (PowerSeries.exp ℝ[X] * ((B ^ k : ℝ[X][X]) : PowerSeries ℝ[X]))) :
            ℝ[X]) : PowerSeries ℝ)) := by
  rw [coeff_blockRow, ite_eq_left hk, bivariateFactorialFunctional_eq_egf]
  ring

/-- More pieces than right vertices give zero exponential extraction when every
piece uses at least one right vertex. -/
theorem bivariateFactorialFunctional_pow_eq_zero {B : ℝ[X][X]}
    (hB : B.coeff 0 = 0) (m n k : ℕ) (hnk : n < k) :
    bivariateFactorialFunctional m n (B ^ k) = 0 := by
  have hB' : PowerSeries.constantCoeff (B : PowerSeries ℝ[X]) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]
    exact hB
  have hc : PowerSeries.coeff n
      (PowerSeries.exp ℝ[X] * ((B ^ k : ℝ[X][X]) : PowerSeries ℝ[X])) = 0 := by
    rw [Polynomial.coe_pow, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j.2 ≤ n := by have := Finset.mem_antidiagonal.mp hj; lia
    rw [PowerSeries.coeff_pow_eq_zero_of_lt _ hB' (hjn.trans_lt hnk), mul_zero]
  rw [bivariateFactorialFunctional_eq_factorial_coeff, hc, map_zero, mul_zero]

/-- The EGF coefficient formula holds for every block count; the finite cut-off
is justified by the hypothesis that pieces use right vertices. -/
theorem coeff_blockRow_eq_egf_of_coeff_zero {B : ℝ[X][X]} (hB : B.coeff 0 = 0)
    (m n k : ℕ) :
    (blockRow B m n).coeff k =
      (m.factorial : ℝ) * (n.factorial : ℝ) / (k.factorial : ℝ) * PowerSeries.coeff m
        (PowerSeries.exp ℝ * (((PowerSeries.coeff n
          (PowerSeries.exp ℝ[X] * ((B ^ k : ℝ[X][X]) : PowerSeries ℝ[X]))) :
            ℝ[X]) : PowerSeries ℝ)) := by
  by_cases hk : k ≤ n
  · exact coeff_blockRow_eq_egf B m n k hk
  · have hz := bivariateFactorialFunctional_pow_eq_zero hB m n k (by lia)
    have he := bivariateFactorialFunctional_eq_egf m n (B ^ k)
    rw [hz] at he
    rw [coeff_blockRow, ite_eq_right hk]
    rw [show (m.factorial : ℝ) * (n.factorial : ℝ) / (k.factorial : ℝ) *
        PowerSeries.coeff m
          (PowerSeries.exp ℝ * (((PowerSeries.coeff n
            (PowerSeries.exp ℝ[X] * ((B ^ k : ℝ[X][X]) : PowerSeries ℝ[X]))) :
              ℝ[X]) : PowerSeries ℝ)) =
        ((m.factorial : ℝ) * (n.factorial : ℝ) * PowerSeries.coeff m
          (PowerSeries.exp ℝ * (((PowerSeries.coeff n
            (PowerSeries.exp ℝ[X] * ((B ^ k : ℝ[X][X]) : PowerSeries ℝ[X]))) :
              ℝ[X]) : PowerSeries ℝ))) / (k.factorial : ℝ) by ring]
    rw [← he, zero_div]

/-- The formal series `exp(y) exp(tB(x,y))`, with variables ordered as `t,y,x`.
The remaining unmarked factor `exp(x)` is inserted at the final extraction. -/
def blockExponential (B : ℝ[X][X]) : PowerSeries (PowerSeries ℝ[X]) :=
  PowerSeries.C (PowerSeries.exp ℝ[X]) *
    PowerSeries.rescale (B : PowerSeries ℝ[X]) (PowerSeries.exp (PowerSeries ℝ[X]))

/-- The two outer coefficients of the formal block exponential. -/
theorem coeff_coeff_blockExponential (B : ℝ[X][X]) (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k (blockExponential B)) =
      C ((k.factorial : ℝ)⁻¹) * PowerSeries.coeff n
        (PowerSeries.exp ℝ[X] * ((B ^ k : ℝ[X][X]) : PowerSeries ℝ[X])) := by
  have he : algebraMap ℚ (PowerSeries ℝ[X]) (1 / (k.factorial : ℚ)) =
      PowerSeries.C (C ((k.factorial : ℝ)⁻¹)) := by
    simp [PowerSeries.algebraMap_apply, ← Polynomial.algebraMap_eq]
  rw [blockExponential, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, he]
  rw [show PowerSeries.exp ℝ[X] *
      ((B : PowerSeries ℝ[X]) ^ k * PowerSeries.C (C ((k.factorial : ℝ)⁻¹))) =
      PowerSeries.C (C ((k.factorial : ℝ)⁻¹)) *
        (PowerSeries.exp ℝ[X] * (B : PowerSeries ℝ[X]) ^ k) by ring]
  rw [PowerSeries.coeff_C_mul, Polynomial.coe_pow]

/-- The finite falling-factorial row is exactly `m! n! [xᵐ yⁿ] exp(x+y+tB)`.
The equality is coefficientwise in the piece-count variable, with no truncation hypothesis
on that coefficient index. -/
theorem coeff_blockRow_eq_blockExponential {B : ℝ[X][X]} (hB : B.coeff 0 = 0)
    (m n k : ℕ) :
    (blockRow B m n).coeff k =
      (m.factorial : ℝ) * (n.factorial : ℝ) * PowerSeries.coeff m
        (PowerSeries.exp ℝ * (((PowerSeries.coeff n
          (PowerSeries.coeff k (blockExponential B))) : ℝ[X]) : PowerSeries ℝ)) := by
  rw [coeff_coeff_blockExponential, Polynomial.coe_mul, Polynomial.coe_C,
    mul_left_comm, PowerSeries.coeff_C_mul, coeff_blockRow_eq_egf_of_coeff_zero hB]
  ring

end RealRooted.BipartiteClustering
