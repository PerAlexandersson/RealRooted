module

public import Mathlib.Algebra.Polynomial.OfFn
public import RealRooted.MultiplierSequence.CoefficientRatio
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.MultiplierSequence.PolyaSchur
import RealRooted.Recurrence.Uniqueness

/-!
# Normalized Jensen rows from a factorial-like coefficient ratio

Let `v` be a nonvanishing weight with `v (n + 1) = (n + 1) * q n * v n`, and consider the
symmetric rows `weightedRow v n = ∑ₖ v n / (v k * v (n - k)) * X ^ k`.

* `RealRooted.JensenRatio.weightedRow_recurrence`: a scalar identity in an unrestricted
  coefficient index (`Compatible`) certifies the complete three-term differential recurrence
  `weightedRow v (n + 2) = rowOperator … n (weightedRow v (n + 1)) (weightedRow v n)`.
* For a positive parameter list `parameters` and `q x = ∏ₐ (a + x)`, the rows
  `normalizedJensenRow parameters n` are the normalized two-sided reciprocal-Pochhammer Jensen
  polynomials (`normalizedJensenRow_eq_jensen`); hence they are PF
  (`normalizedJensenRow_isPF`) and consecutive rows interlace (`normalizedJensenRow_interlaces`).
* `isPF_of_recurrence`, `splits_of_recurrence`, `interlaces_of_recurrence`: any sequence with the
  seeds `1`, `1 + X` that satisfies a compatible recurrence is this family, so every row is PF,
  splits, and consecutive rows interlace.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/JensenRatio.lean`).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.JensenRatio

/-- A factorial-like step `(x + 1) * q x`, extended to real indices so that out-of-range terms
vanish at `x = -1`. -/
def stepFactor (q : ℝ → ℝ) (x : ℝ) : ℝ := (x + 1) * q x

/-- The symmetric normalized coefficient `v n / (v k * v (n - k))`, zero outside the degree
range. -/
def weightCoeff (v : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then v n / (v k * v (n - k)) else 0

/-- The coefficients of `X ^ d` times a weighted row: shifted, with initial zeros. -/
def shiftedCoeff (v : ℕ → ℝ) (n k d : ℕ) : ℝ :=
  if d ≤ k then weightCoeff v n (k - d) else 0

/-- The common factor `v n / (v k * v (n + 2 - k))` of a second-order coefficient recurrence. -/
def commonFactor (v : ℕ → ℝ) (n k : ℕ) : ℝ :=
  v n / (v k * v (n + 2 - k))

/-- Compatibility of recurrence coefficients with the step `q`: a scalar identity in an
unrestricted real coefficient index `k`. -/
def Compatible (q : ℝ → ℝ) (R U V W₀ W₁ W₂ : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : ℝ),
    stepFactor q ((n : ℝ) + 1) * stepFactor q n =
      (R n * k + U n) * stepFactor q n * stepFactor q ((n : ℝ) + 1 - k) +
      (V n - R n * (k - 1)) * stepFactor q n * stepFactor q (k - 1) +
      W₀ n * stepFactor q ((n : ℝ) + 1 - k) * stepFactor q ((n : ℝ) - k) +
      W₁ n * stepFactor q (k - 1) * stepFactor q ((n : ℝ) + 1 - k) +
      W₂ n * stepFactor q (k - 1) * stepFactor q (k - 2)

/-- The differential operator corresponding to the scalar compatibility identity. -/
def rowOperator (R U V W₀ W₁ W₂ : ℕ → ℝ) (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  (C (R n) * X - C (R n) * X ^ 2) * p.derivative +
    (C (U n) + C (V n) * X) * p +
    (C (W₀ n) + C (W₁ n) * X + C (W₂ n) * X ^ 2) * q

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
  · obtain rfl : k = n + 2 := by lia
    have hz : (n : ℝ) + 1 - ((n + 2 : ℕ) : ℝ) = -1 := by push_cast; ring
    rw [hz]
    simp [weightCoeff, stepFactor]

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
  · obtain rfl | rfl : k = n + 1 ∨ k = n + 2 := by lia
    · have hz : (n : ℝ) - ((n + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hz]
      simp [weightCoeff, stepFactor]
    · have hz : (n : ℝ) + 1 - ((n + 2 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hz]
      simp [weightCoeff, stepFactor]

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
      · obtain rfl : k = n + 1 := by lia
        have hz : (n : ℝ) + 1 - ((n + 1 + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [hz]
        simp [shiftedCoeff, weightCoeff, stepFactor]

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

/-- The finite row `∑_{k ≤ n} weightCoeff v n k * X ^ k`. -/
def weightedRow (v : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.ofFn (n + 1) (fun k => weightCoeff v n k)

/-- The coefficients of a weighted row are the normalized weight coefficients. -/
theorem coeff_weightedRow (v : ℕ → ℝ) (n k : ℕ) :
    (weightedRow v n).coeff k = weightCoeff v n k := by
  by_cases hk : k < n + 1
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
  · rw [weightedRow, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by lia)]
    simp [weightCoeff, show ¬ k ≤ n by lia]

/-- A weighted row has degree at most `n`. -/
theorem weightedRow_natDegree_le (v : ℕ → ℝ) (n : ℕ) :
    (weightedRow v n).natDegree ≤ n :=
  Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by lia) _)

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

/-- A compatibility identity in the coefficient index certifies the complete row recurrence. -/
theorem weightedRow_recurrence
    (hne : ∀ n, v n ≠ 0)
    (hstep : ∀ n, v (n + 1) = stepFactor q n * v n)
    (R U V W₀ W₁ W₂ : ℕ → ℝ) (hcompat : Compatible q R U V W₀ W₁ W₂) (n : ℕ) :
    weightedRow v (n + 2) =
      rowOperator R U V W₀ W₁ W₂ n (weightedRow v (n + 1)) (weightedRow v n) := by
  ext k
  simp only [rowOperator, sub_mul, add_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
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

/-- The horizontal coefficient identity
`stepFactor q k * c (k + 1) = stepFactor q (n - k - 1) * c k` for a factorial-like weight. -/
theorem weightCoeff_ratio (hne : ∀ n, v n ≠ 0)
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

/-- A weighted row with `v 0 = 1` has constant coefficient one. -/
theorem coeff_weightedRow_zero (hne : ∀ n, v n ≠ 0) (hzero : v 0 = 1) (n : ℕ) :
    (weightedRow v n).coeff 0 = 1 := by
  simp [coeff_weightedRow, weightCoeff, hzero, hne]

/-- A weighted row with `v 0 = 1` has top coefficient one. -/
theorem coeff_weightedRow_top (hne : ∀ n, v n ≠ 0) (hzero : v 0 = 1) (n : ℕ) :
    (weightedRow v n).coeff n = 1 := by
  simp [coeff_weightedRow, weightCoeff, hzero, hne]

/-- A weighted row with `v 0 = 1` has degree exactly `n`. -/
theorem weightedRow_natDegree (hne : ∀ n, v n ≠ 0) (hzero : v 0 = 1) (n : ℕ) :
    (weightedRow v n).natDegree = n := by
  apply le_antisymm (weightedRow_natDegree_le v n)
  exact le_natDegree_of_ne_zero (by rw [coeff_weightedRow_top hne hzero]; exact one_ne_zero)

/-- The factorial-like product `∏_{j < n} stepFactor q j` accumulated from its step function. -/
def weight (q : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => stepFactor q n * weight q n

/-- A step function positive at the natural numbers gives a positive weight. -/
theorem weight_pos (hq : ∀ n : ℕ, 0 < q n) (n : ℕ) : 0 < weight q n := by
  induction n with
  | zero => norm_num [weight]
  | succ n ih =>
      rw [weight, stepFactor]
      have := hq n
      positivity

/-- The polynomial `x ↦ ∏ₐ (a + x)` attached to a parameter list, which appears in a Pochhammer
coefficient ratio. -/
def parameterPolynomial (parameters : List ℝ) (x : ℝ) : ℝ :=
  (parameters.map fun a => a + x).prod

/-- Positive parameters give a parameter polynomial that is positive at the natural numbers. -/
theorem parameterPolynomial_pos {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    0 < parameterPolynomial parameters n := prod_map_add_natCast_pos hp n

/-- Normalized symmetric Jensen rows for an arbitrary parameter list. -/
def normalizedJensenRow (parameters : List ℝ) (n : ℕ) : ℝ[X] :=
  weightedRow (weight (parameterPolynomial parameters)) n

private theorem weight_parameterPolynomial_ne_zero {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (m : ℕ) :
    weight (parameterPolynomial parameters) m ≠ 0 :=
  (weight_pos (parameterPolynomial_pos hp) m).ne'

/-- The Pochhammer coefficient ratio of a normalized Jensen row. -/
theorem normalizedJensenRow_coeff_ratio {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) {n k : ℕ} (hk : k < n) :
    ((k : ℝ) + 1) * (parameters.map (fun a : ℝ => a + k)).prod *
        (normalizedJensenRow parameters n).coeff (k + 1) =
      ((n : ℝ) - k) * (parameters.map (fun a : ℝ => a + n - k - 1)).prod *
        (normalizedJensenRow parameters n).coeff k := by
  have h := weightCoeff_ratio (q := parameterPolynomial parameters)
    (weight_parameterPolynomial_ne_zero hp) (fun m => rfl) hk
  simpa [normalizedJensenRow, coeff_weightedRow, stepFactor,
    parameterPolynomial, add_sub_assoc] using h

/-- A normalized Jensen row has constant coefficient one. -/
theorem normalizedJensenRow_coeff_zero {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    (normalizedJensenRow parameters n).coeff 0 = 1 :=
  coeff_weightedRow_zero (weight_parameterPolynomial_ne_zero hp) rfl n

/-- A normalized Jensen row has degree exactly `n`. -/
theorem normalizedJensenRow_natDegree {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    (normalizedJensenRow parameters n).natDegree = n :=
  weightedRow_natDegree (weight_parameterPolynomial_ne_zero hp) rfl n

/-- The coefficient ratio identifies a normalized Jensen row, at every rank, with the normalized
two-sided reciprocal-Pochhammer Jensen polynomial. -/
theorem normalizedJensenRow_eq_jensen {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    normalizedJensenRow parameters n =
      C (1 / (pochhammerJensenPolynomial n parameters parameters).coeff 0) *
        pochhammerJensenPolynomial n parameters parameters := by
  have hd := natDegree_twoSidedJensenPolynomial (invPochhammerProduct_pos hp)
    (invPochhammerProduct_pos hp) n
  have hz := pochhammerJensenPolynomial_coeff_pos hp hp (Nat.zero_le n)
  have h := eq_C_mul_of_coeff_ratio (d := n)
    (p := normalizedJensenRow parameters n)
    (q := pochhammerJensenPolynomial n parameters parameters)
    (A := fun k => ((k : ℝ) + 1) * (parameters.map (fun a : ℝ => a + k)).prod)
    (B := fun k => ((n : ℝ) - k) * (parameters.map (fun a : ℝ => a + n - k - 1)).prod)
    (fun k _ => by have := prod_map_add_natCast_pos hp k; positivity)
    (normalizedJensenRow_natDegree hp n).le hd.le hz.ne'
    (fun _ hk => normalizedJensenRow_coeff_ratio hp hk)
    (fun _ hk => pochhammerJensenPolynomial_coeff_ratio hp hp hk)
  simpa only [normalizedJensenRow_coeff_zero hp n] using h

/-- For a positive parameter list, every normalized Jensen row is a PF polynomial. -/
theorem normalizedJensenRow_isPF {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    IsPFPolynomial (normalizedJensenRow parameters n) := by
  apply isPFPolynomial_of_pochhammer_list_coeff_ratio hp hp
    (normalizedJensenRow_natDegree hp n).le
  · rw [normalizedJensenRow_coeff_zero hp n]
    norm_num
  · exact fun _ hk => normalizedJensenRow_coeff_ratio hp hk

/-- For a positive parameter list, consecutive normalized Jensen rows interlace. -/
theorem normalizedJensenRow_interlaces {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (n : ℕ) :
    Interlaces (normalizedJensenRow parameters n) (normalizedJensenRow parameters (n + 1)) := by
  have hm : IsMultiplierSequence (invPochhammerProduct parameters) :=
    (isPFMultiplierSequence_iff_multiplierSequence_and_nonneg.mp
      (isPFMultiplierSequence_invPochhammerProduct hp)).1
  have hz : ∀ m, (pochhammerJensenPolynomial m parameters parameters).coeff 0 ≠ 0 :=
    fun m => (pochhammerJensenPolynomial_coeff_pos hp hp (Nat.zero_le m)).ne'
  have hi : StrictInterl (normalizedJensenRow parameters n)
      (normalizedJensenRow parameters (n + 1)) := by
    rw [normalizedJensenRow_eq_jensen hp n, normalizedJensenRow_eq_jensen hp (n + 1)]
    exact ((strictInterl_twoSidedJensenPolynomial_succ hm hm
      (invPochhammerProduct_pos hp) (invPochhammerProduct_pos hp) n).C_mul_left
      (div_ne_zero one_ne_zero (hz n))).C_mul_right
      (div_ne_zero one_ne_zero (hz (n + 1)))
  exact hi.toInterlaces (by rw [normalizedJensenRow_natDegree hp n,
    normalizedJensenRow_natDegree hp (n + 1)])

/-- Every normalized Jensen family starts with the constant row one. -/
theorem normalizedJensenRow_zero (parameters : List ℝ) :
    normalizedJensenRow parameters 0 = 1 := by
  ext k
  cases k <;>
    simp [normalizedJensenRow, coeff_weightedRow, weightCoeff, weight, Polynomial.coeff_one]

/-- The first normalized Jensen row is `1 + X`, independently of the positive parameter list. -/
theorem normalizedJensenRow_one {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) : normalizedJensenRow parameters 1 = 1 + X := by
  ext k
  cases k with
  | zero => simp [normalizedJensenRow_coeff_zero hp]
  | succ k =>
      cases k with
      | zero =>
          change (weightedRow (weight (parameterPolynomial parameters)) 1).coeff 1 = _
          rw [coeff_weightedRow_top (weight_parameterPolynomial_ne_zero hp) rfl]
          simp [Polynomial.coeff_one, coeff_X]
      | succ k =>
          rw [coeff_eq_zero_of_natDegree_lt (by
            rw [normalizedJensenRow_natDegree hp]
            lia)]
          simp [Polynomial.coeff_one, coeff_X]

/-- A compatibility identity certifies the complete recurrence of the normalized Jensen
family. -/
theorem normalizedJensenRow_recurrence {parameters : List ℝ}
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂) (n : ℕ) :
    normalizedJensenRow parameters (n + 2) = rowOperator R U V W₀ W₁ W₂ n
      (normalizedJensenRow parameters (n + 1)) (normalizedJensenRow parameters n) :=
  weightedRow_recurrence (weight_parameterPolynomial_ne_zero hp) (fun _ => rfl)
    R U V W₀ W₁ W₂ hc n

/-- The seeds `1`, `1 + X` and a compatible recurrence identify a sequence with the normalized
Jensen family. -/
theorem eq_normalizedJensen_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n)) :
    ∀ n, P n = normalizedJensenRow parameters n :=
  sequence_eq_of_same_lag_two_recurrence (rowOperator R U V W₀ W₁ W₂)
    (hzero.trans (normalizedJensenRow_zero parameters).symm)
    (hone.trans (normalizedJensenRow_one hp).symm)
    hrec (normalizedJensenRow_recurrence hp R U V W₀ W₁ W₂ hc)

/-- Positive Jensen parameters and a compatible recurrence certify every row PF. -/
theorem isPF_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n))
    (n : ℕ) : IsPFPolynomial (P n) := by
  rw [eq_normalizedJensen_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec n]
  exact normalizedJensenRow_isPF hp n

/-- Positive Jensen parameters and a compatible recurrence make every row split. -/
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n))
    (n : ℕ) : (P n).Splits :=
  (isPF_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec n).splits

/-- Positive Jensen parameters and a compatible recurrence make consecutive rows interlace. -/
theorem interlaces_of_recurrence {P : ℕ → ℝ[X]} (parameters : List ℝ)
    (hp : ∀ a ∈ parameters, 0 < a) (R U V W₀ W₁ W₂ : ℕ → ℝ)
    (hc : Compatible (parameterPolynomial parameters) R U V W₀ W₁ W₂)
    (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = rowOperator R U V W₀ W₁ W₂ n (P (n + 1)) (P n))
    (n : ℕ) : Interlaces (P n) (P (n + 1)) := by
  rw [eq_normalizedJensen_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec n,
    eq_normalizedJensen_of_recurrence parameters hp R U V W₀ W₁ W₂ hc hzero hone hrec (n + 1)]
  exact normalizedJensenRow_interlaces hp n

end RealRooted.JensenRatio

end
