module

public import RealRooted.PolynomialValueEulerNumerator.ShiftedBinomial
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Normalized shifted-binomial numerators and OEIS A156654

For `0 < b < 2` the A156654 parameter family of RealRooted issue #1864 is
`R₀ = 1`, `Rₙ₊₁ = O_{b,2n+1} (O_{n+1,2n} Rₙ) / (b (n + 1))`, where
`O_{c,D} f = (c + (D + 1 - c) X) f + X (1 - X) f'` is `orderNumeratorStep`
(`normalizedShiftedBinomialNumerator`).  Following RealRooted issue #2397 we prove:

* the two order-numerator steps of consecutive ambient degrees commute
  (`orderNumeratorStep_comm`);
* the A156654 normalization `K_{n,0,b} = bⁿ Rₙ` of the shifted-binomial numerators
  (`shiftedBinomialNumerator_zero_eq_C_pow_mul`), so every `Rₙ` is a Pólya-frequency polynomial
  of degree at most `n` for `0 < b ≤ 2`;
* the reciprocity of canonical Euler numerators: reflecting the numerator of `p` gives the
  numerator of `m ↦ (-1) ^ deg p p(-(m + 1))`, and hence `reflect n K_{n,0,b} = K_{n,0,n+1-b}`;
* for OEIS A156654 (the padded reversal of `Rₙ` at `b = 1/2`): its defining series
  `∑ₘ (2m + 2n + 1)ⁿ binom(m + n, n) xᵐ = Aₙ(x) / (1 - x)^(2n+1)` and the Pólya-frequency
  property of every row.

The companion result of issue #2396 is in `A262226`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### Order-numerator steps -/

/-- The order-numerator steps of consecutive ambient degrees commute:
`O_{a,D+1} O_{c,D} = O_{c,D+1} O_{a,D}`. -/
theorem orderNumeratorStep_comm (a c : ℝ) (D : ℕ) (p : ℝ[X]) :
    orderNumeratorStep a (D + 1) (orderNumeratorStep c D p) =
      orderNumeratorStep c (D + 1) (orderNumeratorStep a D p) := by
  simp only [orderNumeratorStep, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_sub, derivative_one, zero_mul, zero_add, zero_sub]
  push_cast
  simp only [map_add, map_sub, map_one, map_natCast]
  ring

/-- The order-numerator step raises a degree bound by at most one. -/
theorem natDegree_orderNumeratorStep_le {c : ℝ} {D m : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ m) : (orderNumeratorStep c D p).natDegree ≤ m + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : k ≠ 0)
  rw [orderNumeratorStep_coeff_succ, coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < j + 1),
    coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < j)]
  ring

/-- At the tight parameter `D + 1 - c = m`, the order-numerator step keeps the degree bound
`m`. -/
theorem natDegree_orderNumeratorStep_le_of_tight {c : ℝ} {D m : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ m) (hc : (D : ℝ) + 1 - c = m) :
    (orderNumeratorStep c D p).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : k ≠ 0)
  rw [orderNumeratorStep_coeff_succ, coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < j + 1)]
  rcases (show m ≤ j by lia).eq_or_lt with rfl | h
  · rw [hc, sub_self, zero_mul, mul_zero, zero_add]
  · rw [coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < j)]
    ring

/-! ### The normalized family -/

/-- The normalized shifted-binomial numerators `R_n^{(b)}` of the A156654 parameter family:
`R₀ = 1` and `Rₙ₊₁ = O_{b,2n+1} (O_{n+1,2n} Rₙ) / (b (n + 1))`. -/
def normalizedShiftedBinomialNumerator (b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C (b * ((n : ℝ) + 1))⁻¹ * orderNumeratorStep b (2 * n + 1)
      (orderNumeratorStep ((n : ℝ) + 1) (2 * n) (normalizedShiftedBinomialNumerator b n))

/-- The initial normalized row is `1`. -/
@[simp] theorem normalizedShiftedBinomialNumerator_zero (b : ℝ) :
    normalizedShiftedBinomialNumerator b 0 = 1 := rfl

/-- The defining recurrence of the normalized rows. -/
theorem normalizedShiftedBinomialNumerator_succ (b : ℝ) (n : ℕ) :
    normalizedShiftedBinomialNumerator b (n + 1) =
      C (b * ((n : ℝ) + 1))⁻¹ * orderNumeratorStep b (2 * n + 1)
        (orderNumeratorStep ((n : ℝ) + 1) (2 * n) (normalizedShiftedBinomialNumerator b n)) :=
  rfl

/-- **The A156654 normalization of issue #2397:** `K_{n,0,b} = bⁿ R_n^{(b)}` for `b ≠ 0`. -/
theorem shiftedBinomialNumerator_zero_eq_C_pow_mul {b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    shiftedBinomialNumerator n 0 b = C (b ^ n) * normalizedShiftedBinomialNumerator b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [shiftedBinomialNumerator_succ, ih, orderNumeratorStep_C_mul, orderNumeratorStep_C_mul,
      add_zero, orderNumeratorStep_comm, normalizedShiftedBinomialNumerator_succ, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul,
      show ((n : ℝ) + 1)⁻¹ * b ^ n = b ^ (n + 1) * (b * ((n : ℝ) + 1))⁻¹ by field_simp; ring]

/-- The normalized rows have degree at most `n`. -/
theorem natDegree_normalizedShiftedBinomialNumerator_le (b : ℝ) (n : ℕ) :
    (normalizedShiftedBinomialNumerator b n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [normalizedShiftedBinomialNumerator_succ]
    refine (natDegree_C_mul_le _ _).trans
      (natDegree_orderNumeratorStep_le (natDegree_orderNumeratorStep_le_of_tight ih ?_))
    push_cast
    ring

/-- For `0 < b ≤ 2`, every normalized row `R_n^{(b)}` is a Pólya-frequency polynomial. -/
theorem isPFPolynomial_normalizedShiftedBinomialNumerator {b : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 2)
    (n : ℕ) : IsPFPolynomial (normalizedShiftedBinomialNumerator b n) := by
  have h := isPFPolynomial_shiftedBinomialNumerator_zero hb0.le hb2 n
  rw [shiftedBinomialNumerator_zero_eq_C_pow_mul hb0.ne'] at h
  exact (IsPFPolynomial.const_mul_iff (pow_pos hb0 n)).1 h

/-- For `b ≠ 0`, the numerator `K_{n,0,b}` has degree at most `n`. -/
theorem natDegree_shiftedBinomialNumerator_zero_le {b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    (shiftedBinomialNumerator n 0 b).natDegree ≤ n := by
  rw [shiftedBinomialNumerator_zero_eq_C_pow_mul hb]
  exact (natDegree_C_mul_le _ _).trans (natDegree_normalizedShiftedBinomialNumerator_le b n)

/-! ### Reciprocity -/

/-- The shifted-binomial numerator is the canonical Euler numerator of its source. -/
private theorem shiftedBinomialNumerator_eq (n : ℕ) (α b : ℝ) :
    shiftedBinomialNumerator n α b = polynomialValueEulerNumerator (shiftedBinomialSource n α b) :=
  eq_polynomialValueEulerNumerator_of_mul_invOneSubPow (by
    rw [natDegree_shiftedBinomialSource]
    exact (mk_eval_shiftedBinomialSource n α b).symm)

/-- Reflection at a degree bound `d` as an explicit sum. -/
private theorem reflect_eq_sum_C_mul_X_pow {d : ℕ} {h : ℝ[X]} (hh : h.natDegree ≤ d) :
    reflect d h = ∑ k ∈ Finset.range (d + 1), C (h.coeff k) * X ^ (d - k) := by
  ext i
  rw [coeff_reflect, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rcases le_or_gt i d with hi | hi
  · rw [revAt_le hi, Finset.sum_eq_single (d - i)]
    · simp [Nat.sub_sub_self hi]
    · intro k hk hne
      have := Finset.mem_range.1 hk
      exact ite_eq_right_iff.2 fun h => absurd h (by lia)
    · intro hni
      exact absurd (Finset.mem_range.2 (by lia)) hni
  · rw [revAt_eq_self_of_lt hi, coeff_eq_zero_of_natDegree_lt (by lia)]
    refine (Finset.sum_eq_zero fun k hk => ite_eq_right_iff.2 fun h => absurd h ?_).symm
    have := Finset.mem_range.1 hk
    lia

/-- Reciprocity for canonical Euler numerators: the reflected numerator of `p` is the numerator
of the values `(-1) ^ deg p p(-(m + 1))`. -/
theorem mk_eval_neg_eq_reflect_eulerNumerator_mul (p : ℝ[X]) :
    PowerSeries.mk (fun m : ℕ => (-1) ^ p.natDegree * p.eval (-((m : ℝ) + 1))) =
      (reflect p.natDegree (polynomialValueEulerNumerator p) : PowerSeries ℝ) *
        (PowerSeries.invOneSubPow ℝ (p.natDegree + 1)).val := by
  rw [reflect_eq_sum_C_mul_X_pow (natDegree_polynomialValueEulerNumerator_le p),
    ← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  ext m
  rw [PowerSeries.coeff_mk, neg_one_pow_mul_eval_neg_eq_sum_eulerNumerator_coeff, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  simp only [coeToPowerSeries.ringHom_apply, coe_mul, coe_C, coe_pow, coe_X]
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_mk, show p.natDegree + (m - (p.natDegree - k)) = m + k by lia]
  · rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]

/-- The source values at negative integers:
`binom(-(m+1) + n, n) (b - (m + 1))ⁿ = binom(m, n) (m + 1 - b)ⁿ`. -/
private theorem eval_shiftedBinomialSource_neg (n m : ℕ) (b : ℝ) :
    (-1) ^ (2 * n) * (shiftedBinomialSource n 0 b).eval (-((m : ℝ) + 1)) =
      (descPochhammer ℝ n).eval (m : ℝ) / n.factorial * ((m : ℝ) + (1 - b)) ^ n := by
  have hd : (descPochhammer ℝ n).eval (-((m : ℝ) + 1) + n + 0) =
      (-1) ^ n * (descPochhammer ℝ n).eval (m : ℝ) := by
    rw [descPochhammer_eval_eq_ascPochhammer, ← ascPochhammer_eval_neg_eq_descPochhammer]
    ring_nf
  rw [eval_shiftedBinomialSource, hd, pow_mul,
    show -((m : ℝ) + 1) + b = -1 * ((m : ℝ) + (1 - b)) by ring, mul_pow]
  ring_nf
  simp

/-- Reciprocity for the shifted-binomial numerators: `reflect n K_{n,0,b} = K_{n,0,n+1-b}` for
`b ≠ 0`. -/
theorem reflect_shiftedBinomialNumerator_zero {b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    reflect n (shiftedBinomialNumerator n 0 b) = shiftedBinomialNumerator n 0 (n + 1 - b) := by
  have hdeg := natDegree_shiftedBinomialNumerator_zero_le hb n
  have hseries : PowerSeries.mk (fun m : ℕ => (-1) ^ (2 * n) *
      (shiftedBinomialSource n 0 b).eval (-((m : ℝ) + 1))) =
      (reflect (2 * n) (shiftedBinomialNumerator n 0 b) : PowerSeries ℝ) *
        (PowerSeries.invOneSubPow ℝ (2 * n + 1)).val := by
    have h := mk_eval_neg_eq_reflect_eulerNumerator_mul (shiftedBinomialSource n 0 b)
    rwa [natDegree_shiftedBinomialSource, ← shiftedBinomialNumerator_eq] at h
  have hshift : PowerSeries.mk (fun m : ℕ => (-1) ^ (2 * n) *
      (shiftedBinomialSource n 0 b).eval (-((m : ℝ) + 1))) =
      PowerSeries.X ^ n * PowerSeries.mk (fun m : ℕ =>
        (shiftedBinomialSource n 0 (n + 1 - b)).eval (m : ℝ)) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', eval_shiftedBinomialSource_neg]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [PowerSeries.coeff_mk, eval_shiftedBinomialSource, Nat.add_sub_cancel_left]
      push_cast
      ring_nf
    · rw [descPochhammer_eval_eq_descFactorial, (Nat.descFactorial_eq_zero_iff_lt).2 (by lia)]
      simp
  rw [hshift, mk_eval_shiftedBinomialSource, ← mul_assoc, Units.mul_left_inj, ← coe_X,
    ← coe_pow, ← coe_mul, Polynomial.coe_inj,
    reflect_eq_X_pow_mul_reverse _ (hdeg.trans (by lia : n ≤ 2 * n)),
    show 2 * n - (shiftedBinomialNumerator n 0 b).natDegree =
      n + (n - (shiftedBinomialNumerator n 0 b).natDegree) by lia, pow_add, mul_assoc,
    ← reflect_eq_X_pow_mul_reverse _ hdeg] at hseries
  exact mul_left_cancel₀ (pow_ne_zero n X_ne_zero) hseries.symm

end RealRooted

/-! ### OEIS A156654 -/

namespace RealRooted.Applications.OEIS.A156654

/-- The row polynomials of A156654: the padded reversals `xⁿ Rₙ(1/x)` of the normalized
shifted-binomial numerators at `b = 1/2`. -/
def row (n : ℕ) : ℝ[X] := reflect n (normalizedShiftedBinomialNumerator (1 / 2) n)

/-- The A156654 rows are the rescaled numerators `2ⁿ K_{n,0,n+1/2}`. -/
theorem row_eq_C_mul_shiftedBinomialNumerator (n : ℕ) :
    row n = C (2 ^ n) * shiftedBinomialNumerator n 0 (n + 1 / 2) := by
  have h := shiftedBinomialNumerator_zero_eq_C_pow_mul (b := 1 / 2) (by norm_num) n
  rw [row, show normalizedShiftedBinomialNumerator (1 / 2) n =
      C (2 ^ n) * shiftedBinomialNumerator n 0 (1 / 2) by
        rw [h, ← mul_assoc, ← C_mul, ← mul_pow]
        norm_num,
    reflect_C_mul, reflect_shiftedBinomialNumerator_zero (by norm_num)]
  norm_num
  congr 1
  ring

/-- **The OEIS definition of A156654:**
`∑ₘ (2m + 2n + 1)ⁿ binom(m + n, n) xᵐ = Aₙ(x) / (1 - x)^(2n+1)`, that is,
`Aₙ(x) = (1 - x)^(2n+1) x⁻ⁿ ∑_{j ≥ n} (2j + 1)ⁿ binom(j, n) xʲ`. -/
theorem mk_eq_row_mul_invOneSubPow (n : ℕ) :
    PowerSeries.mk (fun m : ℕ => (2 * (m : ℝ) + 2 * n + 1) ^ n * ((m + n).choose n : ℝ)) =
      (row n : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (2 * n + 1)).val := by
  rw [row_eq_C_mul_shiftedBinomialNumerator, coe_mul, coe_C, mul_assoc,
    ← mk_eval_shiftedBinomialSource]
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    eval_shiftedBinomialSource, show (m : ℝ) + n + 0 = ((m + n : ℕ) : ℝ) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp
  rw [mul_assoc, ← mul_pow]
  ring_nf

/-- **A156654 from issue #2397.**  Every A156654 row is a Pólya-frequency polynomial. -/
theorem isPFPolynomial_row (n : ℕ) : IsPFPolynomial (row n) :=
  (isPFPolynomial_normalizedShiftedBinomialNumerator (by norm_num) (by norm_num) n
    ).reciprocalShift (natDegree_normalizedShiftedBinomialNumerator_le _ n)

/-- Every A156654 row splits over the reals. -/
theorem row_splits (n : ℕ) : (row n).Splits :=
  (isPFPolynomial_row n).splits

end RealRooted.Applications.OEIS.A156654
