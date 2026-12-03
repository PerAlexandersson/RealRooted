module

public import RealRooted.Basic.Coefficients
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial convolution of polynomial sequences

The weighted convolution in RealRooted #2360 is a convolution in the row
index. Its binomial weights arise from substituting a sum in a monomial.
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted

/-- Weighted binomial convolution in the sequence index. -/
noncomputable def binomialConvolution (P Q : ℕ → ℝ[X]) (a b : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) * P k * Q (n - k)

/-- The constant row is the product of the two constant rows. -/
@[simp] theorem binomialConvolution_zero (P Q : ℕ → ℝ[X]) (a b : ℝ) :
    binomialConvolution P Q a b 0 = P 0 * Q 0 := by
  simp [binomialConvolution]

/-- Degree bounds for the input rows give the same degree bound for convolution. -/
theorem natDegree_binomialConvolution_le {P Q : ℕ → ℝ[X]} {a b : ℝ} {n : ℕ}
    (hP : ∀ k ≤ n, (P k).natDegree ≤ k) (hQ : ∀ k ≤ n, (Q k).natDegree ≤ k) :
    (binomialConvolution P Q a b n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk : k ≤ n := mem_range_succ_iff.mp hk
  exact natDegree_mul_le.trans (by
    have := natDegree_C_mul_le ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) (P k)
    have := hP k hk
    have := hQ (n - k) (Nat.sub_le n k)
    lia)

/-- The coefficient in degree `n` is the weighted convolution of leading
coefficients whenever each input row has its prescribed exact degree. -/
theorem coeff_binomialConvolution {P Q : ℕ → ℝ[X]} (a b : ℝ) (n : ℕ)
    (hP : ∀ k ≤ n, (P k).natDegree = k) (hQ : ∀ k ≤ n, (Q k).natDegree = k) :
    (binomialConvolution P Q a b n).coeff n =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * a ^ k * b ^ (n - k) *
          (P k).leadingCoeff * (Q (n - k)).leadingCoeff := by
  rw [binomialConvolution, finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hk : k ≤ n := mem_range_succ_iff.mp hk
  have ht := coeff_mul_add_eq_of_natDegree_le (hP k hk).le
    (hQ (n - k) (Nat.sub_le n k)).le
  rw [show k + (n - k) = n by lia] at ht
  rw [mul_assoc, coeff_C_mul, ht]
  have hp : (P k).coeff k = (P k).leadingCoeff := by
    rw [← coeff_natDegree, hP k hk]
  have hq : (Q (n - k)).coeff (n - k) = (Q (n - k)).leadingCoeff := by
    rw [← coeff_natDegree, hQ (n - k) (Nat.sub_le n k)]
  rw [hp, hq]
  ring

/-- Positive weights and positive leading coefficients prevent cancellation in
the top coefficient, giving exact degree and a positive leading coefficient. -/
theorem binomialConvolution_degree_leadingCoeff {P Q : ℕ → ℝ[X]} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (hP : ∀ k ≤ n, (P k).natDegree = k ∧ HasPosLeadingCoeff (P k))
    (hQ : ∀ k ≤ n, (Q k).natDegree = k ∧ HasPosLeadingCoeff (Q k)) :
    (binomialConvolution P Q a b n).natDegree = n ∧
      HasPosLeadingCoeff (binomialConvolution P Q a b n) := by
  have htop : 0 < (binomialConvolution P Q a b n).coeff n := by
    rw [coeff_binomialConvolution a b n (fun k hk => (hP k hk).1)
      (fun k hk => (hQ k hk).1)]
    apply sum_pos
    · intro k hk
      have hk : k ≤ n := mem_range_succ_iff.mp hk
      have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
      exact mul_pos (mul_pos (mul_pos (mul_pos hchoose (pow_pos ha _))
        (pow_pos hb _)) (hP k hk).2) (hQ (n - k) (Nat.sub_le n k)).2
    · exact nonempty_range_iff.mpr (by lia)
  have hd := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_binomialConvolution_le (fun k hk => (hP k hk).1.le)
      (fun k hk => (hQ k hk).1.le)) htop.ne'
  exact ⟨hd, by simpa only [HasPosLeadingCoeff, leadingCoeff, hd] using htop⟩

end RealRooted
