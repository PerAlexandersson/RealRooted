module

public import RealRooted.PFPolynomial
public import RealRooted.Basic
import RealRooted.MultiplierSequence.CoefficientRatio
import RealRooted.MultiplierSequence.PolyaSchur
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Recurrence.Uniqueness
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.LinearCombination

/-!
# Recurrences of normalized Jensen rows

Fix positive real parameters `a₁, …, aᵣ`, let `q x = (a₁ + x) ⋯ (aᵣ + x)` and let `v` be the
sequence with `v 0 = 1` and `v (n + 1) = (n + 1) * q n * v n`.  The rows with coefficients
`v n / (v k * v (n - k))` are scalar multiples of two-sided Jensen polynomials of a multiplier
sequence, so they are PF polynomials and consecutive rows interlace.  With no parameters they are
the rows `(1 + X) ^ n`, with the parameter `1` they have the coefficients `(n choose k) ^ 2`, and
with `1, 1` the coefficients `(n choose k) ^ 3`.

A recurrence of order two

`P (n + 2) = R n X (1 - X) P (n + 1)' + (U n + V n X) P (n + 1)
  + (W₀ n + W₁ n X + W₂ n X ^ 2) P n`

holds for these rows as soon as one scalar identity in a free variable `k` holds
(`RealRooted.JensenRatio.Compatible`).  So the parameters and that identity certify every
sequence with the seeds `1` and `1 + X` and this recurrence (`splits_of_recurrence`,
`interlaces_of_recurrence`).

Ported from `JensenRatio` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.JensenRatio

/-- A factorial-like step, extended to real indices so out-of-range terms vanish at `-1`. -/
@[expose] def stepFactor (q : ℝ → ℝ) (x : ℝ) : ℝ := (x + 1) * q x

/-- A symmetric normalized coefficient, zero outside the degree range. -/
private def weightCoeff (v : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then v n / (v k * v (n - k)) else 0

/-- Multiplication by a monomial shifts coefficients and inserts initial zeros. -/
private def shiftedCoeff (v : ℕ → ℝ) (n k d : ℕ) : ℝ :=
  if d ≤ k then weightCoeff v n (k - d) else 0

/-- A common factor for a second-order coefficient recurrence. -/
private def commonFactor (v : ℕ → ℝ) (n k : ℕ) : ℝ :=
  v n / (v k * v (n + 2 - k))

variable {q : ℝ → ℝ} {v : ℕ → ℝ}

private theorem coeff_two (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k ≤ n + 2) :
    weightCoeff v (n + 2) k =
      stepFactor q ((n : ℝ) + 1) * stepFactor q n * commonFactor v n k := by
  rw [weightCoeff, ite_eq_left hk, commonFactor, hstep (n + 1), hstep n]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem coeff_one (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k ≤ n + 2) :
    weightCoeff v (n + 1) k =
      stepFactor q n * stepFactor q ((n : ℝ) + 1 - k) * commonFactor v n k := by
  by_cases hkn : k ≤ n + 1
  · have htail : n + 2 - k = (n + 1 - k) + 1 := by lia
    have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by
      rw [Nat.cast_sub hkn]
      push_cast
      rfl
    simp only [weightCoeff, ite_eq_left hkn, commonFactor]
    field_simp [hne]
    rw [htail, hstep (n + 1 - k), hstep n, hcast]
    ring
  · have heq : k = n + 2 := by lia
    subst k
    have hz : (n : ℝ) + 1 - ((n + 2 : ℕ) : ℝ) = -1 := by push_cast; ring
    rw [hz]
    simp [weightCoeff, show ¬ n + 2 ≤ n + 1 by lia, stepFactor]

private theorem coeff_one_shift (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k ≤ n + 2) :
    shiftedCoeff v (n + 1) k 1 =
      stepFactor q n * stepFactor q ((k : ℝ) - 1) * commonFactor v n k := by
  cases k with
  | zero => simp [shiftedCoeff, stepFactor]
  | succ k =>
      have hkn : k ≤ n + 1 := by lia
      have htail : n + 2 - (k + 1) = n + 1 - k := by lia
      simp only [shiftedCoeff, show 1 ≤ k + 1 by lia, ite_true,
        Nat.add_sub_cancel, weightCoeff, ite_eq_left hkn, commonFactor, htail]
      field_simp [hne]
      rw [hstep n, hstep k]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      ring

private theorem coeff_zero (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k ≤ n + 2) :
    weightCoeff v n k = stepFactor q ((n : ℝ) + 1 - k) *
      stepFactor q ((n : ℝ) - k) * commonFactor v n k := by
  by_cases hkn : k ≤ n
  · have htail : n + 2 - k = (n - k) + 2 := by lia
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
    simp only [weightCoeff, ite_eq_left hkn, commonFactor]
    field_simp [hne]
    rw [htail, hstep (n - k + 1), hstep (n - k)]
    simp only [Nat.cast_add, Nat.cast_one, hcast]
    have harg : (n : ℝ) - k + 1 = (n : ℝ) + 1 - k := by ring
    rw [harg]
    ring
  · have hedges : k = n + 1 ∨ k = n + 2 := by lia
    rcases hedges with rfl | rfl
    · have hz : (n : ℝ) - ((n + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hz]
      simp [weightCoeff, show ¬ n + 1 ≤ n by lia, stepFactor]
    · have hz : (n : ℝ) + 1 - ((n + 2 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hz]
      simp [weightCoeff, show ¬ n + 2 ≤ n by lia, stepFactor]

private theorem coeff_zero_shift (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k ≤ n + 2) :
    shiftedCoeff v n k 1 = stepFactor q ((k : ℝ) - 1) *
      stepFactor q ((n : ℝ) + 1 - k) * commonFactor v n k := by
  cases k with
  | zero => simp [shiftedCoeff, stepFactor]
  | succ k =>
      by_cases hkn : k ≤ n
      · have htail : n + 2 - (k + 1) = (n - k) + 1 := by lia
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
        simp only [shiftedCoeff, show 1 ≤ k + 1 by lia, ite_true,
          Nat.add_sub_cancel, weightCoeff, ite_eq_left hkn, commonFactor]
        field_simp [hne]
        rw [htail, hstep (n - k), hstep k, hcast]
        have harg : (n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) = (n : ℝ) - k := by
          push_cast; ring
        rw [harg]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        ring
      · have heq : k = n + 1 := by lia
        subst k
        have hz : (n : ℝ) + 1 - ((n + 1 + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [hz]
        simp [shiftedCoeff, weightCoeff, show ¬ n + 1 ≤ n by lia, stepFactor]

private theorem coeff_zero_shift_two (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k ≤ n + 2) :
    shiftedCoeff v n k 2 = stepFactor q ((k : ℝ) - 1) *
      stepFactor q ((k : ℝ) - 2) * commonFactor v n k := by
  cases k with
  | zero => simp [shiftedCoeff, stepFactor]
  | succ k =>
      cases k with
      | zero => norm_num [shiftedCoeff, stepFactor]
      | succ k =>
          have hkn : k ≤ n := by lia
          have htail : n + 2 - (k + 1 + 1) = n - k := by lia
          simp only [shiftedCoeff, show 2 ≤ k + 1 + 1 by lia, ite_true,
            show k + 1 + 1 - 2 = k by lia, weightCoeff, ite_eq_left hkn,
            commonFactor, htail]
          field_simp [hne]
          rw [hstep (k + 1), hstep k]
          have harg₁ : ((k + 1 + 1 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by push_cast; ring
          have harg₂ : ((k + 1 + 1 : ℕ) : ℝ) - 2 = (k : ℝ) := by push_cast; ring
          rw [harg₁, harg₂]
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- The finite row associated with normalized weight coefficients. -/
private def weightedRow (v : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.ofFn (n + 1) (fun k ↦ weightCoeff v n k)

private theorem coeff_weightedRow (v : ℕ → ℝ) (n k : ℕ) :
    (weightedRow v n).coeff k = weightCoeff v n k := by
  by_cases hk : k < n + 1
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
  · rw [weightedRow, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by lia)]
    simp [weightCoeff, show ¬ k ≤ n by lia]

private theorem weightedRow_natDegree_le (v : ℕ → ℝ) (n : ℕ) :
    (weightedRow v n).natDegree ≤ n := by
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by lia) _)

private theorem coeff_X_mul_row (v : ℕ → ℝ) (n k : ℕ) :
    (X * weightedRow v n).coeff k = shiftedCoeff v n k 1 := by
  cases k <;> simp [shiftedCoeff, coeff_weightedRow]

private theorem coeff_X_sq_mul_row (v : ℕ → ℝ) (n k : ℕ) :
    (X ^ 2 * weightedRow v n).coeff k = shiftedCoeff v n k 2 := by
  cases k with
  | zero => simp [pow_two, mul_assoc, shiftedCoeff]
  | succ k =>
      cases k <;> simp [pow_two, mul_assoc, shiftedCoeff, coeff_weightedRow]

private theorem coeff_X_sq_mul_derivative_row (v : ℕ → ℝ) (n k : ℕ) :
    (X ^ 2 * (weightedRow v n).derivative).coeff k =
      ((k : ℝ) - 1) * shiftedCoeff v n k 1 := by
  cases k <;>
    simp [pow_two, mul_assoc, shiftedCoeff, coeff_X_mul_derivative, coeff_weightedRow]

/-- A polynomial identity in the coefficient index certifies the complete row recurrence. -/
private theorem weightedRow_recurrence
    (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hcompat : ∀ (n : ℕ) (k : ℝ),
      stepFactor q ((n : ℝ) + 1) * stepFactor q n =
        (R n * k + U n) * stepFactor q n * stepFactor q ((n : ℝ) + 1 - k) +
        (V n - R n * (k - 1)) * stepFactor q n * stepFactor q (k - 1) +
        W₀ n * stepFactor q ((n : ℝ) + 1 - k) * stepFactor q ((n : ℝ) - k) +
        W₁ n * stepFactor q (k - 1) * stepFactor q ((n : ℝ) + 1 - k) +
        W₂ n * stepFactor q (k - 1) * stepFactor q (k - 2)) :
    ∀ n, weightedRow v (n + 2) =
      (C (R n) * X - C (R n) * X ^ 2) * (weightedRow v (n + 1)).derivative +
        (C (U n) + C (V n) * X) * weightedRow v (n + 1) +
        (C (W₀ n) + C (W₁ n) * X + C (W₂ n) * X ^ 2) * weightedRow v n := by
  intro n
  ext k
  simp only [sub_mul, add_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_mul_derivative, coeff_X_sq_mul_derivative_row, coeff_X_mul_row,
    coeff_X_sq_mul_row, coeff_weightedRow]
  by_cases hk : k ≤ n + 2
  · rw [coeff_two hstep hk, coeff_one hne hstep hk,
      coeff_one_shift hne hstep hk, coeff_zero hne hstep hk,
      coeff_zero_shift hne hstep hk, coeff_zero_shift_two hne hstep hk]
    linear_combination commonFactor v n k * hcompat n k
  · have h₀ : ¬ k ≤ n := by lia
    have h₁ : ¬ k ≤ n + 1 := by lia
    have h₁₁ : ¬ k - 1 ≤ n + 1 := by lia
    have h₀₁ : ¬ k - 1 ≤ n := by lia
    have h₀₂ : ¬ k - 2 ≤ n := by lia
    simp [weightCoeff, shiftedCoeff, hk, h₀, h₁, h₁₁, h₀₁, h₀₂]

/-- The horizontal coefficient identity for a factorial-like weight sequence. -/
private theorem weightCoeff_ratio (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    {n k : ℕ} (hk : k < n) :
    stepFactor q k * weightCoeff v n (k + 1) =
      stepFactor q ((n : ℝ) - k - 1) * weightCoeff v n k := by
  have htail : n - k = (n - (k + 1)) + 1 := by lia
  have hcast : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by lia : k + 1 ≤ n)]
    push_cast; ring
  simp only [weightCoeff, ite_eq_left (by lia : k + 1 ≤ n), ite_eq_left hk.le]
  field_simp [hne]
  rw [hstep k, htail, hstep (n - (k + 1)), hcast]
  ring

private theorem coeff_weightedRow_zero (hne : ∀ n, v n ≠ 0) (hzero : v 0 = 1) (n : ℕ) :
    (weightedRow v n).coeff 0 = 1 := by
  simp [coeff_weightedRow, weightCoeff, hzero, hne]

private theorem coeff_weightedRow_top (hne : ∀ n, v n ≠ 0) (hzero : v 0 = 1) (n : ℕ) :
    (weightedRow v n).coeff n = 1 := by
  simp [coeff_weightedRow, weightCoeff, hzero, hne]

private theorem weightedRow_natDegree (hne : ∀ n, v n ≠ 0) (hzero : v 0 = 1) (n : ℕ) :
    (weightedRow v n).natDegree = n := by
  apply le_antisymm (weightedRow_natDegree_le v n)
  exact le_natDegree_of_ne_zero (by rw [coeff_weightedRow_top hne hzero]; exact one_ne_zero)

/-- Accumulate a factorial-like product from its general step function. -/
private def weight (q : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => stepFactor q n * weight q n

private theorem weight_pos (hq : ∀ n : ℕ, 0 < q n) : ∀ n, 0 < weight q n := by
  intro n
  induction n with
  | zero => norm_num [weight]
  | succ n ih =>
      rw [weight, stepFactor]
      have := hq n
      positivity

/-- A parameter list determines the polynomial in a Pochhammer coefficient ratio. -/
@[expose] def parameterPolynomial (parameters : List ℝ) (x : ℝ) : ℝ :=
  (parameters.map fun a ↦ a + x).prod

private theorem parameterPolynomial_pos {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    0 < parameterPolynomial parameters n := prod_map_add_natCast_pos hp n

/-- Normalized symmetric Jensen rows for an arbitrary positive parameter list. -/
def normalizedRow (parameters : List ℝ) (n : ℕ) : ℝ[X] :=
  weightedRow (weight (parameterPolynomial parameters)) n

private theorem normalizedRow_coeff_ratio {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) {n k : ℕ} (hk : k < n) :
    ((k : ℝ) + 1) * (parameters.map (fun a : ℝ ↦ a + k)).prod *
        (normalizedRow parameters n).coeff (k + 1) =
      ((n : ℝ) - k) * (parameters.map (fun a : ℝ ↦ a + n - k - 1)).prod *
        (normalizedRow parameters n).coeff k := by
  have hne : ∀ m, weight (parameterPolynomial parameters) m ≠ 0 :=
    fun m ↦ (weight_pos (parameterPolynomial_pos hp) m).ne'
  have h := weightCoeff_ratio (q := parameterPolynomial parameters) hne (fun m ↦ rfl) hk
  simpa [normalizedRow, coeff_weightedRow, stepFactor,
    parameterPolynomial, add_sub_assoc] using h

private theorem normalizedRow_coeff_zero {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    (normalizedRow parameters n).coeff 0 = 1 :=
  coeff_weightedRow_zero (fun m ↦ (weight_pos (parameterPolynomial_pos hp) m).ne') rfl n

/-- The `n`-th normalized row has degree `n`. -/
theorem normalizedRow_natDegree {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    (normalizedRow parameters n).natDegree = n :=
  weightedRow_natDegree (fun m ↦ (weight_pos (parameterPolynomial_pos hp) m).ne') rfl n

/-- The coefficient ratio gives an exact, all-rank relation to a general Jensen polynomial. -/
private theorem normalizedRow_eq_jensen {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    normalizedRow parameters n =
      C (1 / (pochhammerJensenPolynomial n parameters parameters).coeff 0) *
        pochhammerJensenPolynomial n parameters parameters := by
  have hd := natDegree_twoSidedJensenPolynomial (invPochhammerProduct_pos hp)
    (invPochhammerProduct_pos hp) n
  have hz := pochhammerJensenPolynomial_coeff_pos hp hp (Nat.zero_le n)
  have h := eq_C_mul_of_coeff_ratio (d := n)
    (p := normalizedRow parameters n)
    (q := pochhammerJensenPolynomial n parameters parameters)
    (A := fun k ↦ ((k : ℝ) + 1) * (parameters.map (fun a : ℝ ↦ a + k)).prod)
    (B := fun k ↦ ((n : ℝ) - k) * (parameters.map (fun a : ℝ ↦ a + n - k - 1)).prod)
    (fun k _ ↦ by have := prod_map_add_natCast_pos hp k; positivity)
    (normalizedRow_natDegree hp n).le hd.le hz.ne'
    (fun _ hk ↦ normalizedRow_coeff_ratio hp hk)
    (fun _ hk ↦ pochhammerJensenPolynomial_coeff_ratio hp hp hk)
  simpa only [normalizedRow_coeff_zero hp n] using h

/-- The normalized rows of a positive parameter list are PF polynomials. -/
theorem isPFPolynomial_normalizedRow {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    IsPFPolynomial (normalizedRow parameters n) := by
  apply isPFPolynomial_of_pochhammer_list_coeff_ratio hp hp
    (normalizedRow_natDegree hp n).le
  · rw [normalizedRow_coeff_zero hp n]
    norm_num
  · exact fun _ hk ↦ normalizedRow_coeff_ratio hp hk

/-- The same positive parameter list supplies adjacent interlacing at every rank. -/
theorem interlaces_normalizedRow {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    Interlaces (normalizedRow parameters n) (normalizedRow parameters (n + 1)) := by
  have hm : IsMultiplierSequence (invPochhammerProduct parameters) :=
    (isPFMultiplierSequence_iff_multiplierSequence_and_nonneg.mp
      (isPFMultiplierSequence_invPochhammerProduct hp)).1
  have hz : ∀ m, (pochhammerJensenPolynomial m parameters parameters).coeff 0 ≠ 0 :=
    fun m ↦ (pochhammerJensenPolynomial_coeff_pos hp hp (Nat.zero_le m)).ne'
  have hi : StrictInterl (normalizedRow parameters n)
      (normalizedRow parameters (n + 1)) := by
    rw [normalizedRow_eq_jensen hp n, normalizedRow_eq_jensen hp (n + 1)]
    exact ((strictInterl_twoSidedJensenPolynomial_succ hm hm
      (invPochhammerProduct_pos hp) (invPochhammerProduct_pos hp) n).C_mul_left
      (div_ne_zero one_ne_zero (hz n))).C_mul_right
      (div_ne_zero one_ne_zero (hz (n + 1)))
  exact hi.toInterlaces (by rw [normalizedRow_natDegree hp n,
    normalizedRow_natDegree hp (n + 1)])

/-- Every family of normalized rows starts with the constant row one. -/
theorem normalizedRow_zero (parameters : List ℝ) :
    normalizedRow parameters 0 = 1 := by
  ext k
  cases k <;>
    simp [normalizedRow, coeff_weightedRow, weightCoeff, weight, Polynomial.coeff_one]

/-- Its first row is independent of the positive parameter list. -/
theorem normalizedRow_one {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) : normalizedRow parameters 1 = 1 + X := by
  have hne : ∀ m, weight (parameterPolynomial parameters) m ≠ 0 :=
    fun m ↦ (weight_pos (parameterPolynomial_pos hp) m).ne'
  ext k
  cases k with
  | zero => simp [normalizedRow_coeff_zero hp]
  | succ k =>
      cases k with
      | zero =>
          change (weightedRow (weight (parameterPolynomial parameters)) 1).coeff 1 = _
          rw [coeff_weightedRow_top hne rfl]
          simp [Polynomial.coeff_one, coeff_X]
      | succ k =>
          rw [coeff_eq_zero_of_natDegree_lt (by
            rw [normalizedRow_natDegree hp]
            lia)]
          simp [Polynomial.coeff_one, coeff_X]

/-- Compatibility is a scalar identity in the unrestricted coefficient index. -/
@[expose] def Compatible (q : ℝ → ℝ) (R U V W₀ W₁ W₂ : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : ℝ),
    stepFactor q ((n : ℝ) + 1) * stepFactor q n =
      (R n * k + U n) * stepFactor q n * stepFactor q ((n : ℝ) + 1 - k) +
      (V n - R n * (k - 1)) * stepFactor q n * stepFactor q (k - 1) +
      W₀ n * stepFactor q ((n : ℝ) + 1 - k) * stepFactor q ((n : ℝ) - k) +
      W₁ n * stepFactor q (k - 1) * stepFactor q ((n : ℝ) + 1 - k) +
      W₂ n * stepFactor q (k - 1) * stepFactor q (k - 2)

/-- The differential operator corresponding to the scalar compatibility identity. -/
@[expose] def rowOperator (R U V W₀ W₁ W₂ : ℕ → ℝ) (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  (C (R n) * X - C (R n) * X ^ 2) * p.derivative +
    (C (U n) + C (V n) * X) * p +
    (C (W₀ n) + C (W₁ n) * X + C (W₂ n) * X ^ 2) * q

/-- A scalar identity certifies the complete recurrence of the general family. -/
theorem normalizedRow_recurrence {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂) :
    ∀ n, normalizedRow parameters (n + 2) = rowOperator R U V W₀ W₁ W₂ n
      (normalizedRow parameters (n + 1)) (normalizedRow parameters n) :=
  weightedRow_recurrence
    (fun m ↦ (weight_pos (parameterPolynomial_pos hp) m).ne')
    (fun _ ↦ rfl) R U V W₀ W₁ W₂ hc

/-- Defining seeds and an all-index recurrence establish the family identity. -/
theorem eq_normalizedRow_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n)) :
    ∀ n, P n = normalizedRow parameters n :=
  sequence_eq_of_same_lag_two_recurrence (rowOperator R U V W₀ W₁ W₂)
    (hzero.trans (normalizedRow_zero parameters).symm)
    (hone.trans (normalizedRow_one hp).symm)
    hrec (normalizedRow_recurrence hp R U V W₀ W₁ W₂ hc)

/-- Positive Jensen parameters and recurrence compatibility certify every row PF. -/
theorem isPFPolynomial_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n))
    (n : ℕ) : IsPFPolynomial (P n) := by
  rw [eq_normalizedRow_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec n]
  exact isPFPolynomial_normalizedRow hp n

/-- The same certified recurrence proves splitting without any family-specific input. -/
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n))
    (n : ℕ) : (P n).Splits :=
  (isPFPolynomial_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec n).splits

/-- The same certificate also proves adjacent interlacing. -/
theorem interlaces_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n))
    (n : ℕ) : Interlaces (P n) (P (n + 1)) := by
  rw [eq_normalizedRow_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec n,
    eq_normalizedRow_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec (n + 1)]
  exact interlaces_normalizedRow hp n

end RealRooted.JensenRatio
