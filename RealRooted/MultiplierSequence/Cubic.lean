module

public import RealRooted.PFPolynomial
public import RealRooted.MultiplierSequence
public import RealRooted.MultiplierSequence.CubicCoefficients
import RealRooted.MultiplierSequence.CubicPF
import RealRooted.MultiplierSequence.FiniteQuadratic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-!
# A finite multiplier from cubic powers

For `m ≥ 0` and `w ≥ 0`, the weights
`γ k = ∑ j ≤ min(k,m-2k), choose(k,j) choose(m-2k,j) w^j/(j+1)`
preserve PF polynomials of degree at most `m/2`, including zero. We prove
this by identifying their Jensen polynomial with a coefficient of
`(1 + xt + t(1 + wxt)²)^(m/2+1)` and applying the scaled PF triple theorem.

Source: the unpublished A273717 short-proof report and its referee report.
This replaces the second telescope discussed alongside RealRooted issue #2235;
it is independent of that issue's first-telescope generating-function migration.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The cubic finite multiplier. Terms beyond `m - 2*k` vanish by the binomial convention. -/
def cubicMultiplier (m : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * ((m - 2 * k).choose j : ℝ) * w ^ j / (j + 1)

/-- The multiplier written on the support in the paper. -/
theorem cubicMultiplier_eq_sum_min (m k : ℕ) (w : ℝ) :
    cubicMultiplier m w k = ∑ j ∈ Finset.range (min k (m - 2 * k) + 1),
      (k.choose j : ℝ) * ((m - 2 * k).choose j : ℝ) * w ^ j / (j + 1) := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by lia))
  intro j hj hjmin
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hjr : m - 2 * k < j := by
    have : min k (m - 2 * k) + 1 ≤ j := by simpa only [Finset.mem_range, not_lt] using hjmin
    lia
  simp [Nat.choose_eq_zero_of_lt hjr]

/-- The parameter-zero multiplier is the identity. -/
theorem cubicMultiplier_zero (m k : ℕ) : cubicMultiplier m 0 k = 1 := by
  rw [cubicMultiplier, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma coeff_one_add_C_mul_X_pow (w : ℝ) (r j : ℕ) :
    ((1 + C w * X) ^ r).coeff j = (r.choose j : ℝ) * w ^ j := by
  have h : (1 + C w * X) ^ r = ((1 + X) ^ r).comp (C w * X) := by
    simp
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow]

private lemma choose_succ_div (k j : ℕ) (hj : j ≤ k) :
    ((k + 1).choose (k - j) : ℝ) = (k + 1 : ℝ) * (k.choose j : ℝ) / (j + 1) := by
  have hs : (k + 1).choose (k - j) = (k + 1).choose (j + 1) := by
    rw [← Nat.choose_symm (show j + 1 ≤ k + 1 by lia)]
    congr 1
    lia
  rw [hs]
  have h := Nat.add_one_mul_choose_eq k j
  have hc : (k + 1 : ℝ) * (k.choose j : ℝ) =
      ((k + 1).choose (j + 1) : ℝ) * (j + 1) := by exact_mod_cast h
  exact (eq_div_iff (by positivity)).mpr hc.symm

/-- Coefficient identity giving the binomial sum in the cubic multiplier. -/
theorem cubicMultiplier_mul_eq_coeff (m k : ℕ) (w : ℝ) :
    (k + 1 : ℝ) * cubicMultiplier m w k =
      ((1 + X) ^ (k + 1) * (1 + C w * X) ^ (m - 2 * k)).coeff k := by
  rw [mul_comm ((1 + X) ^ (k + 1)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cubicMultiplier, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_X_pow,
    choose_succ_div k j (by have := Finset.mem_range.mp hj; lia)]
  ring

/-- The cubic-power coefficient is exactly the Jensen polynomial, for either parity. -/
theorem jensenPolynomial_cubicMultiplier (d p : ℕ) (w : ℝ) :
    jensenPolynomial d (cubicMultiplier (2 * d + p) w) =
      C (1 / (d + 1 : ℝ)) *
        (cubicKernel w ^ (d + 1) * (1 + C (C w * X) * X) ^ p).coeff d := by
  ext k
  rw [coeff_jensenPolynomial, coeff_C_mul, cubicKernel_pow_coeff_coeff]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, ite_eq_left ⟨hk, by lia⟩,
      show d + 1 - (d - k) = k + 1 by lia,
      show 2 * (d - k) + p = 2 * d + p - 2 * k by lia,
      ← cubicMultiplier_mul_eq_coeff]
    have hs : (d + 1).choose (d - k) = (d + 1).choose (k + 1) := by
      rw [← Nat.choose_symm (show k + 1 ≤ d + 1 by lia)]
      congr 1
      lia
    have h := Nat.add_one_mul_choose_eq d k
    have hc : (d + 1 : ℝ) * (d.choose k : ℝ) =
        ((d + 1).choose (d - k) : ℝ) * (k + 1) := by rw [hs]; exact_mod_cast h
    field_simp
    linear_combination cubicMultiplier (2 * d + p) w k * hc
  · simp [hk]

/-- The Jensen polynomial of the cubic multiplier is PF for each parity. -/
theorem jensenPolynomial_cubicMultiplier_isPFPolynomial (d : ℕ) {p : ℕ} (hp : p ≤ 1)
    {w : ℝ} (hw : 0 < w) : IsPFPolynomial
      (jensenPolynomial d (cubicMultiplier (2 * d + p) w)) := by
  rw [jensenPolynomial_cubicMultiplier]
  apply IsPFPolynomial.const_mul (by positivity : 0 < 1 / (d + 1 : ℝ))
  match p with
  | 0 =>
      simp only [pow_zero, mul_one]
      exact cubicPowerCoeff_isPFPolynomial (d + 1) hw d (by lia)
  | 1 =>
      have h := cubicPowerCoeff_add_isPFPolynomial (d + 1) hw d (by lia)
      cases d with
      | zero => simpa [cubicShift, cubicPowerCoeff, cubicKernel] using h
      | succ d =>
          rw [pow_one, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]
          change IsPFPolynomial ((cubicKernel w ^ (d + 1 + 1)).coeff (d + 1) +
            (cubicKernel w ^ (d + 1 + 1)).coeff d * (C w * X))
          simp only [cubicShift, cubicPowerCoeff] at h
          convert h using 1
          ring
  | p + 2 => lia

/-- The cubic binomial-sum weights preserve every PF polynomial of degree at most `m/2`.
The parameter may be zero, and both zero inputs and zero outputs are included. -/
theorem isFinitePFMultiplierSequence_cubicMultiplier (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    IsFinitePFMultiplierSequence (m / 2) (cubicMultiplier m w) := by
  rcases hw.eq_or_lt with rfl | hw
  · have h : cubicMultiplier m 0 = fun _ => 1 := funext (cubicMultiplier_zero m)
    rw [h]
    intro q hq hdeg
    exact isFinitePFMultiplierSequence_one_sequence (m / 2) hq hdeg
  · have hm : 2 * (m / 2) + m % 2 = m := by lia
    apply isFinitePFMultiplierSequence_iff_jensen_isPF.mpr
    have h := jensenPolynomial_cubicMultiplier_isPFPolynomial (m / 2)
      (p := m % 2) (by lia) hw
    rw [hm] at h
    exact h

/-- All cubic multiplier weights are strictly positive at a nonnegative parameter. -/
theorem cubicMultiplier_pos (m k : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 < cubicMultiplier m w k := by
  apply Finset.sum_pos'
  · intro j _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (by lia), by simp⟩

/-- At parameter one, Vandermonde's identity reduces the multiplier to a binomial quotient. -/
theorem cubicMultiplier_one (m k : ℕ) (hk : 2 * k ≤ m) :
    cubicMultiplier m 1 k = ((m - k + 1).choose k : ℝ) / (k + 1) := by
  apply (eq_div_iff (by positivity : (k + 1 : ℝ) ≠ 0)).mpr
  rw [mul_comm, cubicMultiplier_mul_eq_coeff]
  simp only [C_1, one_mul, ← pow_add, coeff_one_add_X_pow]
  congr 2
  lia

/-- Applying the cubic finite multiplier preserves PF polynomials within its degree range. -/
theorem IsPFPolynomial.diagonalOperator_cubicMultiplier {q : ℝ[X]} (hq : IsPFPolynomial q)
    (m : ℕ) (hdeg : q.natDegree ≤ m / 2) {w : ℝ} (hw : 0 ≤ w) :
    IsPFPolynomial (diagonalOperator (cubicMultiplier m w) q) :=
  isFinitePFMultiplierSequence_cubicMultiplier m hw hq hdeg

end RealRooted
