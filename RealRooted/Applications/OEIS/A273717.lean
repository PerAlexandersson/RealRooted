module

public import RealRooted.PFPolynomial
public import RealRooted.MultiplierSequence
public import RealRooted.Applications.OEIS.A273717Coefficients
public import RealRooted.MultiplierSequence.Cubic
public import RealRooted.CombinatorialExamples.PathPowerClique
public import RealRooted.MultiplierSequence.CubicPath
import RealRooted.Applications.OEIS.A273717.Identification
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Real-rooted bargraph rows A273717

The native row of semiperimeter `m + 2` is the cubic multiplier at `w = 1/2`
applied to the scaled path polynomial with coefficients
`2^(m-2k) choose(m-k,k)`. The factorial coefficient sum comes from the Catalan
generating function (`A273717_coeff_eq_Pc`), and the general finite multiplier theorem
replaces the tail identification and parity assembly.

Source: the unpublished A273717 short-proof report and its referee report;
the native recurrence and the factorial coefficient sum are from `ProofsOeis/A273717.lean`
in `sqrt-of-2/real-rooted-oeis-proofs` at `9686881`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Applications.OEIS

/-- The rescaled path polynomial used as input to the cubic multiplier. -/
def a273717Path (m : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ m) * (pathPowerCliquePolynomial 2 m).comp (C (1 / 4 : ℝ) * X)

/-- The scaled path polynomial is PF. -/
theorem a273717Path_isPFPolynomial (m : ℕ) : IsPFPolynomial (a273717Path m) := by
  simpa only [a273717Path, C_0, add_zero] using
    ((isPFPolynomial_pathPowerCliquePolynomial 2 m).comp_C_mul_X_add_C
      (a := 1 / 4) (d := 0) (by norm_num) le_rfl).const_mul
      (a := (2 : ℝ) ^ m) (by positivity)

/-- The coefficients of the scaled path polynomial in the native degree range. -/
theorem a273717Path_coeff (m k : ℕ) :
    (a273717Path m).coeff k =
      (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ k * ((m - k).choose k : ℝ) := by
  simp only [a273717Path, coeff_C_mul, comp_C_mul_X_coeff,
    coeff_pathPowerCliquePolynomial, Nat.reduceSub, one_mul]
  ring

/-- The scaled path polynomial has the degree bound needed by the finite multiplier. -/
theorem a273717Path_natDegree_le (m : ℕ) : (a273717Path m).natDegree ≤ m / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [a273717Path_coeff, Nat.choose_eq_zero_of_lt (by lia : m - k < k)]
  simp

private lemma a273717Factorial_nat (n : ℕ) :
    a273717Factorial n = (n.factorial : ℝ) := by
  simp [a273717Factorial]

private lemma a273717ReciprocalFactorial_nat (n : ℕ) :
    a273717ReciprocalFactorial n = (n.factorial : ℝ)⁻¹ := by
  simp [a273717ReciprocalFactorial]

/-- On its support, a factorial summand is the path coefficient times a multiplier summand. -/
theorem a273717Term_eq_path_mul (m k j : ℕ) (hk : 2 * k ≤ m) (hj : j ≤ k) :
    a273717Term m k j = (a273717Path m).coeff k *
      ((k.choose j : ℝ) * ((m - 2 * k).choose j : ℝ) * (1 / 2 : ℝ) ^ j / (j + 1)) := by
  by_cases hjm : j ≤ m - 2 * k
  · have hmk : (m : ℤ) - k = (m - k : ℕ) := by lia
    have hkj : (k : ℤ) - j = (k - j : ℕ) := by lia
    have hmj : (m : ℤ) - 2 * k - j = (m - 2 * k - j : ℕ) := by lia
    have hj1 : (j : ℤ) + 1 = (j + 1 : ℕ) := by lia
    have hp : (2 : ℝ) ^ m = 2 ^ (m - 2 * k - j) * 4 ^ k * 2 ^ j := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      lia
    rw [a273717Term, hmk, hkj, hmj, hj1, a273717Path_coeff, hp,
      Nat.cast_choose ℝ (by lia : k ≤ m - k), Nat.cast_choose ℝ hj, Nat.cast_choose ℝ hjm,
      show m - k - k = m - 2 * k by lia]
    simp only [a273717Factorial_nat, a273717ReciprocalFactorial_nat, zpow_natCast]
    push_cast [Nat.factorial_succ]
    simp only [one_div, inv_pow]
    field_simp
  · simp [a273717Term, a273717ReciprocalFactorial,
      Nat.choose_eq_zero_of_lt (by lia : m - 2 * k < j),
      reciprocalFactorial_of_neg (by lia : (m : ℤ) - 2 * k - j < 0)]

/-- The first-telescope coefficient sum is the path input times the cubic multiplier. -/
theorem a273717Coeff_eq_path_mul (m k : ℕ) (hk : 2 * k ≤ m) :
    a273717Coeff m k = (a273717Path m).coeff k * cubicMultiplier m (1 / 2) k := by
  rw [a273717Coeff, cubicMultiplier, Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_mono (by lia : k + 1 ≤ m + 2))]
  · exact Finset.sum_congr rfl fun j hj ↦
      a273717Term_eq_path_mul m k j hk (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    have hi : a273717ReciprocalFactorial ((k : ℤ) - j) = 0 := by
      simp [a273717ReciprocalFactorial, reciprocalFactorial_of_neg (by lia : (k : ℤ) - j < 0)]
    rw [a273717Term, hi]
    ring

/-- The native A273717 row is the cubic diagonal transform of the scaled path polynomial. -/
theorem A273717_eq_diagonalOperator (m : ℕ) :
    A273717 m = diagonalOperator (cubicMultiplier m (1 / 2)) (a273717Path m) := by
  ext k
  rw [coeff_diagonalOperator]
  by_cases hk : k ≤ m / 2
  · rw [A273717_coeff_eq_Pc, a273717Coeff_eq_path_mul m k (by lia), mul_comm]
  · rw [A273717_above m k (by lia), coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (a273717Path_natDegree_le m) (by lia)), mul_zero]

/-- The native A273717 row is a rescaled cubic path row at weight `1/2`. -/
theorem A273717_eq_row (m : ℕ) :
    A273717 m = C ((2 : ℝ) ^ m) * (CubicPath.row (1 / 2) m).comp (C (1 / 4 : ℝ) * X) := by
  rw [A273717_eq_diagonalOperator]
  ext k
  simp only [coeff_diagonalOperator, a273717Path, CubicPath.row, coeff_C_mul,
    comp_C_mul_X_coeff]
  ring

/-- Every native A273717 row is a PF polynomial, including the two constant seed rows. -/
theorem A273717_isPFPolynomial (m : ℕ) : IsPFPolynomial (A273717 m) := by
  rw [A273717_eq_diagonalOperator]
  exact (a273717Path_isPFPolynomial m).diagonalOperator_cubicMultiplier m
    (a273717Path_natDegree_le m) (by norm_num)

/-- Every native A273717 row splits over the reals. -/
theorem A273717_splits (m : ℕ) : (A273717 m).Splits :=
  (A273717_isPFPolynomial m).splits

/-- The nonzero constant coefficient excludes the zero row. -/
theorem A273717_ne_zero (m : ℕ) : A273717 m ≠ 0 := by
  intro h
  have he := A273717_eval_zero m
  rw [h, eval_zero] at he
  exact (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne' he.symm

/-- The native A273717 row has degree exactly `floor(m/2)`. -/
theorem A273717_natDegree (m : ℕ) : (A273717 m).natDegree = m / 2 := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => A273717_above m k hk)
  · apply le_natDegree_of_ne_zero
    apply ne_of_gt
    rw [A273717_eq_diagonalOperator, coeff_diagonalOperator, a273717Path_coeff]
    have hb : 0 < ((m - m / 2).choose (m / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m / 2 ≤ m - m / 2 by lia)
    exact mul_pos (cubicMultiplier_pos m (m / 2) (by norm_num)) (by positivity)

/-- There are exactly `floor(m/2)` real roots, counted with multiplicity. -/
theorem A273717_card_roots (m : ℕ) : (A273717 m).roots.card = m / 2 := by
  rw [← (A273717_splits m).natDegree_eq_card_roots, A273717_natDegree]

/-- Every root of a native A273717 row is strictly negative. -/
theorem A273717_root_neg (m : ℕ) {r : ℝ} (hr : r ∈ (A273717 m).roots) : r < 0 := by
  have hn := (A273717_isPFPolynomial m).roots_nonpos r hr
  apply lt_of_le_of_ne hn
  intro heq
  subst r
  have hz : (A273717 m).eval 0 = 0 := (mem_roots (A273717_ne_zero m)).mp hr
  rw [A273717_eval_zero] at hz
  exact (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne' hz

/-- The cleaned native recurrence and its two seeds uniquely identify A273717.
This allows downstream proofs to use their existing recurrence declaration directly. -/
theorem A273717_eq_of_recurrence {P : ℕ → ℝ[X]} (h0 : P 0 = 1) (h1 : P 1 = 2)
    (hrec : ∀ n : ℕ, C ((n : ℝ) + 5) * P (n + 2) =
      C (-14) * X * (P (n + 1)).derivative +
        (C 12 * X + C (-8) * X ^ 2) * (P n).derivative +
        C (16 + 8 * (n : ℝ)) * P (n + 1) +
        (C (-12 - 12 * (n : ℝ)) + C (5 + 5 * (n : ℝ)) * X) * P n)
    (m : ℕ) : P m = A273717 m := by
  refine Nat.twoStepInduction h0 h1 (fun m ih0 ih1 => ?_) m
  refine mul_left_cancel₀ (C_ne_zero.mpr (by positivity : (m : ℝ) + 5 ≠ 0)) ?_
  rw [hrec, A273717_rec, ih0, ih1]

/-- A downstream native recurrence proof needs only its two seed identities and recurrence. -/
theorem A273717_splits_of_recurrence {P : ℕ → ℝ[X]} (h0 : P 0 = 1) (h1 : P 1 = 2)
    (hrec : ∀ n : ℕ, C ((n : ℝ) + 5) * P (n + 2) =
      C (-14) * X * (P (n + 1)).derivative +
        (C 12 * X + C (-8) * X ^ 2) * (P n).derivative +
        C (16 + 8 * (n : ℝ)) * P (n + 1) +
        (C (-12 - 12 * (n : ℝ)) + C (5 + 5 * (n : ℝ)) * X) * P n)
    (m : ℕ) : (P m).Splits := by
  rw [A273717_eq_of_recurrence h0 h1 hrec]
  exact A273717_splits m

end RealRooted.Applications.OEIS
