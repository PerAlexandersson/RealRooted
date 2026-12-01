module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Hadamard.Product
public import RealRooted.PFPolynomial
public import RealRooted.BinaryRunTransformation.Coefficients
public import Mathlib.Data.Nat.Choose.Basic
import RealRooted.Hadamard.Consequences
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.BinaryRunTransformation.Sturm
import RealRooted.LinearPowerFamily
import RealRooted.WagnerX.AffineFactors
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Fuss–Catalan NNE polynomials

We use the closed formula of Ryan Halper, *Real Zeros for Fuss–Catalan Paths*
(unpublished manuscript, 2026), independently obtained by Dawson Metzger-Fleetwood,
*Real zeros of Fuss–Catalan peak polynomials* (2026).
The binomial core is a Hadamard product. Its fixed-rank comparisons reuse
Garloff–Wagner preservation and its fixed-size comparisons reuse the binary-run
Sturm chain. These give the interlacing statements of Wang–Zhang,
*Interlacing property of a family of generating polynomials over Dyck paths*
(arXiv:2309.05903), transported to every positive Fuss parameter.

The polynomials are defined algebraically; no path enumeration is formalized.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.FussCatalanNNE

/-- The binomial core `C(n,k)`, with the diagonal convention `C(n,n) = 1`. -/
def binomialCore (n k : ℕ) : ℝ[X] :=
  if n = k then 1 else
    ∑ j ∈ Icc 1 k, monomial j ((k.choose j : ℝ) * ((n - k - 1).choose (j - 1) : ℝ))

/-- The scalar in the Fuss–Catalan NNE closed formula. -/
def weight (m n k : ℕ) : ℝ := (Nat.choose (m * n) (k - 1) : ℝ) / k

/-- The Fuss–Catalan NNE polynomial, defined by Halper's closed formula. -/
def polynomial (m n k : ℕ) : ℝ[X] := C (weight m n k) * binomialCore n k

/-- The core on the diagonal is the constant polynomial one. -/
@[simp] theorem binomialCore_self (n : ℕ) : binomialCore n n = 1 := by
  rw [binomialCore, ite_eq_left rfl]

/-- The constant coefficient vanishes off the diagonal. -/
theorem coeff_zero_binomialCore {n k : ℕ} (h : n ≠ k) : (binomialCore n k).coeff 0 = 0 := by
  rw [binomialCore, ite_eq_right h, finsetSum_coeff]
  apply sum_eq_zero
  intro j hj
  exact coeff_monomial_of_ne _ (by have := (mem_Icc.mp hj).1; lia)

/-- The positive-degree coefficients of the core are the displayed binomial products. -/
theorem coeff_binomialCore_succ {n k : ℕ} (h : n ≠ k) (j : ℕ) :
    (binomialCore n k).coeff (j + 1) =
      (k.choose (j + 1) : ℝ) * ((n - k - 1).choose j : ℝ) := by
  rw [binomialCore, ite_eq_right h, finsetSum_coeff]
  by_cases hj : j + 1 ≤ k
  · rw [sum_eq_single (j + 1)]
    · rw [coeff_monomial_same, Nat.add_sub_cancel]
    · intro b _ hb
      exact coeff_monomial_of_ne _ (Ne.symm hb)
    · intro hb
      exact (hb (mem_Icc.mpr ⟨by lia, hj⟩)).elim
  · rw [Nat.choose_eq_zero_of_lt (by lia : k < j + 1), Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro b hb
    exact coeff_monomial_of_ne _ (by have := (mem_Icc.mp hb).2; lia)

/-- The binomial core is a coefficientwise product of two split polynomials. -/
theorem binomialCore_eq_hadamardProduct {n k : ℕ} (h : n ≠ k) :
    binomialCore n k = hadamardProduct ((1 + X) ^ k) (X * (1 + X) ^ (n - k - 1)) := by
  ext j
  cases j with
  | zero => simp only [coeff_zero_binomialCore h, coeff_hadamardProduct, coeff_X_mul_zero, mul_zero]
  | succ j =>
    rw [coeff_binomialCore_succ h, coeff_hadamardProduct, coeff_X_mul,
      coeff_one_add_X_pow, coeff_one_add_X_pow]

private theorem isPFPolynomial_power (r : ℕ) : IsPFPolynomial ((1 + X : ℝ[X]) ^ r) := by
  simpa only [add_comm] using isPFPolynomial_X_add_one.pow r

/-- Every binomial core is a Pólya-frequency polynomial, including the boundary cases. -/
theorem binomialCore_isPFPolynomial (n k : ℕ) : IsPFPolynomial (binomialCore n k) := by
  by_cases h : n = k
  · rw [h, binomialCore_self]
    exact IsPFPolynomial.one
  · rw [binomialCore_eq_hadamardProduct h]
    exact (isPFPolynomial_power k).hadamardProduct (isPFPolynomial_power _).X_mul

/-- For positive rank the binomialCore never vanishes. -/
theorem binomialCore_ne_zero {n k : ℕ} (hk : 0 < k) : binomialCore n k ≠ 0 := by
  by_cases h : n = k
  · rw [h, binomialCore_self]
    exact one_ne_zero
  · intro hz
    have hc := coeff_binomialCore_succ h 0
    simp only [hz, coeff_zero, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at hc
    exact (Nat.cast_ne_zero.mpr (by lia : k ≠ 0)) hc.symm

/-- The Fuss scalar is positive throughout the path-polynomial parameter range. -/
theorem weight_pos {m n k : ℕ} (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) :
    0 < weight m n k := by
  have hnm : n ≤ m * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ m by lia)
  exact div_pos (by exact_mod_cast Nat.choose_pos (by lia : k - 1 ≤ m * n))
    (by exact_mod_cast hk)

/-- The closed-form Fuss–Catalan NNE polynomials are nonzero and real-rooted. -/
theorem polynomial_isRealRooted {m n k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) :
    polynomial m n k ≠ 0 ∧ (polynomial m n k).Splits := by
  exact ⟨mul_ne_zero (C_ne_zero.mpr (weight_pos hm hk hkn).ne') (binomialCore_ne_zero hk),
    (binomialCore_isPFPolynomial n k).splits.C_mul _⟩

/-- Splitting holds for every natural parameter, including vanishing weights. -/
theorem polynomial_splits (m n k : ℕ) : (polynomial m n k).Splits := by
  exact (binomialCore_isPFPolynomial n k).splits.C_mul _

/-- The Fuss parameter only changes a nonzero scalar, so the root multisets agree. -/
theorem roots_polynomial {m n k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) :
    (polynomial m n k).roots = (binomialCore n k).roots := by
  exact roots_C_mul _ (weight_pos hm hk hkn).ne'

/-- The general Fuss polynomial is a positive binomial multiple of the Dyck polynomial. -/
theorem polynomial_eq_dyck_multiple {n k : ℕ} (hkn : k ≤ n) (m : ℕ) :
    polynomial m n k =
      C ((Nat.choose (m * n) (k - 1) : ℝ) / (Nat.choose n (k - 1) : ℝ)) *
        polynomial 1 n k := by
  have hc : (Nat.choose n (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
  simp only [polynomial, weight, one_mul, ← mul_assoc, ← C_mul]
  congr 2
  field_simp

/-- Immediately after the diagonal the core is `k X`. -/
theorem binomialCore_succ_self (k : ℕ) : binomialCore (k + 1) k = C (k : ℝ) * X := by
  ext j
  cases j with
  | zero =>
    rw [coeff_zero_binomialCore (by lia)]
    simp only [coeff_C_mul, coeff_X_zero, mul_zero]
  | succ j =>
    rw [coeff_binomialCore_succ (by lia)]
    cases j with
    | zero => simp only [Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one,
        mul_one, coeff_C_mul, coeff_X_one]
    | succ j => simp only [show k + 1 - k - 1 = 0 by lia, Nat.choose_zero_succ,
        Nat.cast_zero, mul_zero, coeff_C_mul, coeff_X_of_ne_one (by lia : j + 1 + 1 ≠ 1)]

/-- For fixed positive rank, consecutive cores are in directed weak proper position. -/
theorem binomialCore_strictInterl_succ {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    StrictInterl (binomialCore n k) (binomialCore (n + 1) k) := by
  by_cases h : n = k
  · subst n
    rw [binomialCore_self, binomialCore_succ_self]
    exact ((interlaces_one_linear (p := (X : ℝ[X])) (by simp)).toStrictInterl).C_mul_right
      (Nat.cast_ne_zero.mpr (by lia : k ≠ 0))
  · have hn : k < n := by lia
    have hpow : StrictInterl ((1 + X : ℝ[X]) ^ (n - k - 1))
        ((1 + X) ^ (n - k - 1 + 1)) := by
      simpa only [C_1, add_comm] using strictInterl_X_add_C_pow_succ 1 (n - k - 1)
    have hx : StrictInterl (X * (1 + X : ℝ[X]) ^ (n - k - 1))
        (X * (1 + X) ^ (n - k - 1 + 1)) :=
      hpow.mul_common_factor X_ne_zero Splits.X
    have hp := isPFPolynomial_power k
    have hq := (isPFPolynomial_power (n - k - 1)).X_mul
    have hr := (isPFPolynomial_power (n - k - 1 + 1)).X_mul
    have hc := garloffWagnerHadamardPFInterl_of_nonnegStrictInterl
      hp hp hq hr (Interl.refl (fun _ => hp.splits)) hx.toInterl
    rw [← binomialCore_eq_hadamardProduct h,
      show n - k - 1 + 1 = n + 1 - k - 1 by lia,
      ← binomialCore_eq_hadamardProduct (by lia : n + 1 ≠ k)] at hc
    exact hc.toStrictInterl_of_ne (binomialCore_ne_zero hk) (binomialCore_ne_zero hk)

/-- For every positive Fuss parameter and rank, consecutive sizes interlace. -/
theorem polynomial_strictInterl_succ {m n k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) :
    StrictInterl (polynomial m n k) (polynomial m (n + 1) k) := by
  exact ((binomialCore_strictInterl_succ hk hkn).C_mul_left (weight_pos hm hk hkn).ne').C_mul_right
    (weight_pos hm hk (by lia : k ≤ n + 1)).ne'

/-- A descending finite prefix of the fixed-rank sequence, starting at size `k`. -/
def sizePrefix (m k : ℕ) : ℕ → List ℝ[X]
  | 0 => [polynomial m k k]
  | r + 1 => polynomial m (k + (r + 1)) k :: sizePrefix m k r

/-- Every fixed-rank finite prefix is a generalized Sturm sequence.
The terminology allows equal consecutive degrees, as in Wang–Zhang. -/
theorem sizePrefix_isGeneralizedSturmSeq {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (r : ℕ) :
    IsGeneralizedSturmSeq (sizePrefix m k r) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero =>
      exact ⟨polynomial_strictInterl_succ hm hk le_rfl, trivial⟩
    | succ r =>
      exact ⟨by simpa only [Nat.add_assoc] using
        polynomial_strictInterl_succ hm hk (by lia : k ≤ k + (r + 1)), ih⟩

/-- The binomial core is a scalar multiple of the existing binary-run basis image. -/
theorem binomialCore_eq_binaryRunPolynomial {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    binomialCore n k = C (Nat.choose (n - 1) (n - k) : ℝ) *
      binaryRunPolynomial (n - 1) (n - k) := by
  by_cases h : n = k
  · subst n
    simp only [binomialCore_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, C_1,
      binaryRunPolynomial_zero, one_mul]
  · have hr : 0 < n - k := by lia
    have hb : (Nat.choose (n - 1) (n - k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
    ext j
    cases j with
    | zero =>
      rw [coeff_zero_binomialCore h, coeff_C_mul,
        coeff_zero_binaryRunPolynomial_of_pos _ _ hr, mul_zero]
    | succ j =>
      rw [coeff_binomialCore_succ h, coeff_C_mul,
        coeff_binaryRunPolynomial_of_pos_formula (n - 1) (n - k) (j + 1) hr (by lia),
        show n - 1 + 1 - (n - k) = k by lia, Nat.add_sub_cancel]
      field_simp

/-- The fixed-size chain increases toward its midpoint. -/
theorem binomialCore_strictInterl_rank_succ {n k : ℕ} (hk : 0 < k) (hmid : 2 * k + 1 < n) :
    StrictInterl (binomialCore n k) (binomialCore n (k + 1)) := by
  have h := strictInterl_binaryRunPolynomial_succ_reverse (n - 1) (n - k - 1)
    (by lia) (by lia)
  rw [show n - k - 1 + 1 = n - k by lia] at h
  rw [binomialCore_eq_binaryRunPolynomial hk (by lia),
    binomialCore_eq_binaryRunPolynomial (by lia : 0 < k + 1) (by lia)]
  exact (h.C_mul_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia : n - k ≤ n - 1)).ne')).C_mul_right
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia : n - (k + 1) ≤ n - 1)).ne')

/-- The fixed-size chain decreases past its midpoint, including the final constant. -/
theorem binomialCore_strictInterl_rank_succ_reverse {n k : ℕ}
    (hk : 0 < k) (hkn : k < n) (hmid : n < 2 * k + 1) :
    StrictInterl (binomialCore n (k + 1)) (binomialCore n k) := by
  have h := strictInterl_binaryRunPolynomial_succ_of_two_mul_lt
    (n - 1) (n - k - 1) (by lia)
  rw [show n - k - 1 + 1 = n - k by lia] at h
  rw [binomialCore_eq_binaryRunPolynomial hk hkn.le,
    binomialCore_eq_binaryRunPolynomial (by lia : 0 < k + 1) (by lia)]
  exact (h.C_mul_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia : n - (k + 1) ≤ n - 1)).ne')).C_mul_right
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia : n - k ≤ n - 1)).ne')

/-- At an odd-size midpoint the adjacent cores are nonzero scalar multiples. -/
theorem binomialCore_strictInterl_rank_midpoint {n k : ℕ}
    (hk : 0 < k) (hmid : 2 * k + 1 = n) :
    StrictInterl (binomialCore n k) (binomialCore n (k + 1)) ∧
      StrictInterl (binomialCore n (k + 1)) (binomialCore n k) := by
  have heq := binaryRunPolynomial_eq_succ_of_two_mul_eq (n - 1) k hk (by lia)
  have hb : (binaryRunPolynomial (n - 1) k).Splits := by
    have hcore := (binomialCore_isPFPolynomial n (k + 1)).splits
    rw [binomialCore_eq_binaryRunPolynomial (by lia : 0 < k + 1) (by lia),
      show n - (k + 1) = k by lia] at hcore
    have hc : (Nat.choose (n - 1) k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
    exact (splits_mul_iff_right (C_ne_zero.mpr hc) (Splits.C _)).mp hcore
  have hbne : binaryRunPolynomial (n - 1) k ≠ 0 := by
    have hc := binomialCore_ne_zero (n := n) (by lia : 0 < k + 1)
    rw [binomialCore_eq_binaryRunPolynomial (by lia : 0 < k + 1) (by lia),
      show n - (k + 1) = k by lia] at hc
    exact (mul_ne_zero_iff.mp hc).2
  rw [binomialCore_eq_binaryRunPolynomial hk (by lia),
    binomialCore_eq_binaryRunPolynomial (by lia : 0 < k + 1) (by lia),
    show n - k = k + 1 by lia, show n - (k + 1) = k by lia, ← heq]
  have h1 : (Nat.choose (n - 1) (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
  have h2 : (Nat.choose (n - 1) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
  exact ⟨((StrictInterl.refl hbne hb).C_mul_left h1).C_mul_right h2,
    ((StrictInterl.refl hbne hb).C_mul_left h2).C_mul_right h1⟩

private theorem binomialCore_strictInterl_rank_succ_of_le {n k : ℕ}
    (hk : 0 < k) (hmid : 2 * k + 1 ≤ n) :
    StrictInterl (binomialCore n k) (binomialCore n (k + 1)) := by
  rcases hmid.eq_or_lt with h | h
  · exact (binomialCore_strictInterl_rank_midpoint hk h).1
  · exact binomialCore_strictInterl_rank_succ hk h

/-- The fixed-size Fuss sequence is Sturm-unimodal with pivot `(n + 1) / 2`.
The adjacent pair at an odd-size midpoint interlaces in both directions. -/
theorem polynomial_sturmUnimodal {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ∧
      (∀ k, 1 ≤ k → k < p →
        StrictInterl (polynomial m n k) (polynomial m n (k + 1))) ∧
      (∀ k, p ≤ k → k < n →
        StrictInterl (polynomial m n (k + 1)) (polynomial m n k)) := by
  refine ⟨(n + 1) / 2, by lia, by lia, ?_, ?_⟩
  · intro k hk hkp
    exact ((binomialCore_strictInterl_rank_succ_of_le hk (by lia)).C_mul_left
      (weight_pos hm hk (by lia)).ne').C_mul_right
        (weight_pos hm (by lia : 0 < k + 1) (by lia)).ne'
  · intro k hpk hkn
    have hk : 0 < k := by lia
    have hc : StrictInterl (binomialCore n (k + 1)) (binomialCore n k) := by
      by_cases h : n = 2 * k + 1
      · exact (binomialCore_strictInterl_rank_midpoint hk h.symm).2
      · exact binomialCore_strictInterl_rank_succ_reverse hk hkn (by lia)
    exact (hc.C_mul_left (weight_pos hm (by lia : 0 < k + 1) (by lia)).ne').C_mul_right
      (weight_pos hm hk hkn.le).ne'

end RealRooted.FussCatalanNNE
