module

public import RealRooted.PFPolynomial
public import RealRooted.Recurrence.ReciprocalFactorial
import Mathlib.Tactic
import RealRooted.CombinatorialExamples.PathPowerIndependence
import RealRooted.GarloffWagner.Algebra
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.Hadamard.Product
import RealRooted.MultiplierSequence.Infinite
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.VeroneseRecognition.Interlacing

/-!
# Pólya frequency rows from products of factorials

A rational coefficient sequence `f` is a *PF row* (`RealRooted.IsPFRow f`) when it is the
coefficient sequence of a PF polynomial, that is, a polynomial with nonnegative coefficients and
only real roots.  PF rows are closed under coefficientwise products (Schur–Malo), even with one
extra factor `k!` (`IsPFRow.mul`, `IsPFRow.factorial_mul`), and under nonnegative scaling.
Writing every factor as a factorial `integerFactorial` or reciprocal factorial
`reciprocalFactorial` of an integer argument, which vanish appropriately outside their support,
the following building blocks are PF rows:

* `IsPFRow.div_factorial`: division by a shifted factorial `(k + s)!`;
* `IsPFRow.rise`: multiplication by the rising product `(k + M)! / k!`;
* `IsPFRow.choose_section`: Veronese sections `1 / ((r k + j)! (L - r k)!)` of a binomial row,
  for `j < r`;
* `IsPFRow.choose_sub`, `IsPFRow.descent`, `IsPFRow.descent_between`, `IsPFRow.descent_zero`: the
  telescoping rows `(L - a k)! / (k! (L - r k)!)` for `a < r`.

A product of such factorials is then certified by reordering its factors.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowPFProduct.lean` and
`ProofsOeis/Tactic/RowIntegerFactorial.lean`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The factorial of an integer, extended by zero at negative arguments. -/
def integerFactorial (z : ℤ) : ℚ :=
  if 0 ≤ z then (z.toNat.factorial : ℚ) else 0

/-- At a nonnegative integer, `integerFactorial` is the usual factorial. -/
theorem integerFactorial_of_nonneg {z : ℤ} (hz : 0 ≤ z) :
    integerFactorial z = (z.toNat.factorial : ℚ) := by
  simp [integerFactorial, hz]

/-- At a negative integer, `integerFactorial` vanishes. -/
theorem integerFactorial_of_neg {z : ℤ} (hz : z < 0) :
    integerFactorial z = 0 := by
  simp [integerFactorial, not_le.mpr hz]

/-- On natural-number arguments, `integerFactorial` is the factorial. -/
theorem integerFactorial_natCast (n : ℕ) : integerFactorial (n : ℤ) = (n.factorial : ℚ) := by
  simp [integerFactorial]

/-- `integerFactorial` is the inverse of `reciprocalFactorial`, including at negative arguments,
where both sides vanish. -/
theorem integerFactorial_eq_inv_reciprocal (z : ℤ) :
    integerFactorial z = (reciprocalFactorial z)⁻¹ := by
  by_cases hz : 0 ≤ z
  · simp [integerFactorial_of_nonneg hz, reciprocalFactorial_of_nonneg hz]
  · simp [integerFactorial_of_neg (by lia : z < 0), reciprocalFactorial_of_neg (by lia : z < 0)]

/-- A rational sequence is a PF row when it is the coefficient sequence of a PF polynomial, i.e.
of a real polynomial with nonnegative coefficients and only real roots. -/
def IsPFRow (f : ℕ → ℚ) : Prop :=
  ∃ p : ℝ[X], IsPFPolynomial p ∧ ∀ k, p.coeff k = (f k : ℝ)

namespace IsPFRow

variable {f g : ℕ → ℚ}

/-- PF rows are invariant under pointwise equality. -/
theorem congr (hf : IsPFRow f) (h : ∀ k, g k = f k) : IsPFRow g := by
  obtain ⟨p, hp, hc⟩ := hf
  exact ⟨p, hp, fun k => by rw [hc, h]⟩

/-- The coefficientwise product of two PF rows is a PF row. -/
theorem mul (hf : IsPFRow f) (hg : IsPFRow g) : IsPFRow fun k => f k * g k := by
  obtain ⟨p, hp, hpc⟩ := hf
  obtain ⟨q, hq, hqc⟩ := hg
  refine ⟨hadamardProduct p q, hp.hadamardProduct hq, fun k => ?_⟩
  rw [coeff_hadamardProduct, hpc, hqc]
  push_cast
  rfl

/-- The coefficientwise product of two PF rows may contain one extra factorial `k!`. -/
theorem factorial_mul (hf : IsPFRow f) (hg : IsPFRow g) :
    IsPFRow fun k => (k.factorial : ℚ) * f k * g k := by
  obtain ⟨p, hp, hpc⟩ := hf
  obtain ⟨q, hq, hqc⟩ := hg
  refine ⟨factorialHadamardProduct p q, hp.factorialHadamardProduct hq, fun k => ?_⟩
  rw [coeff_factorialHadamardProduct, hpc, hqc]
  push_cast
  rfl

/-- A nonnegative multiple of a PF row is a PF row. -/
theorem const_mul (c : ℚ) (hc : 0 ≤ c) (hf : IsPFRow f) : IsPFRow fun k => c * f k := by
  obtain ⟨p, hp, hpc⟩ := hf
  refine ⟨C (c : ℝ) * p, (IsPFPolynomial.of_C_nonneg (by exact_mod_cast hc)).mul hp,
    fun k => ?_⟩
  rw [coeff_C_mul, hpc]
  push_cast
  rfl

/-- A PF row absorbs a factor whose product with `1 / k!` is a PF row. -/
theorem absorb (hf : IsPFRow f) (hg : IsPFRow fun k => reciprocalFactorial (k : ℤ) * g k) :
    IsPFRow fun k => f k * g k := by
  refine (hf.factorial_mul hg).congr fun k => ?_
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [reciprocalFactorial_of_nonneg (by positivity), Int.toNat_natCast]
  field_simp

private theorem factorial_add (s k : ℕ) :
    ((k + s).factorial : ℝ) = s.factorial * (ascPochhammer ℝ k).eval ((s : ℝ) + 1) := by
  have h := ascPochhammer_nat_eq_ascFactorial (s + 1) k
  have hc := ascPochhammer_eval_cast (S := ℝ) k (s + 1)
  rw [h, Nat.cast_add, Nat.cast_one] at hc
  rw [← hc]
  exact_mod_cast by rw [Nat.factorial_mul_ascFactorial, add_comm]

/-- Division of a PF row by a shifted factorial `(k + s)!` gives a PF row. -/
theorem div_factorial (s : ℕ) (hf : IsPFRow f) :
    IsPFRow fun k => reciprocalFactorial ((k : ℤ) + s) * f k := by
  obtain ⟨p, hp, hpc⟩ := hf
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have h := (isPFMultiplierSequence_inv_ascPochhammer hs).diagonalOperator_isPF hp
  refine ⟨C ((s.factorial : ℝ)⁻¹) * diagonalOperator _ p,
    (IsPFPolynomial.of_C_nonneg (by positivity)).mul h, fun k => ?_⟩
  have hk : ((k : ℤ) + s).toNat = k + s := by lia
  beta_reduce
  rw [coeff_C_mul, coeff_diagonalOperator, hpc, reciprocalFactorial_of_nonneg (by positivity), hk]
  push_cast
  rw [factorial_add, mul_inv]
  ring

/-- Division of a PF row by `k!` gives a PF row. -/
theorem div_factorial_zero (hf : IsPFRow f) :
    IsPFRow fun k => reciprocalFactorial (k : ℤ) * f k := by
  simpa only [Nat.cast_zero, add_zero] using hf.div_factorial 0

/-- Multiplication of a PF row by the rising product `(k + M)! / k!`, from repeated
differentiation, gives a PF row. -/
theorem rise (M : ℕ) (hf : IsPFRow f) :
    IsPFRow fun k => integerFactorial ((k : ℤ) + M) * reciprocalFactorial (k : ℤ) * f k := by
  obtain ⟨p, hp, hpc⟩ := hf
  have hd : ∀ (m : ℕ) {q : ℝ[X]}, IsPFPolynomial q → IsPFPolynomial (derivative^[m] q) := by
    intro m
    induction m with
    | zero => exact fun h => h
    | succ m ih =>
      intro q h
      rw [Function.iterate_succ_apply]
      exact ih h.derivative
  have hX : IsPFPolynomial (X ^ M * p) := (isPFPolynomial_X_pow M).mul hp
  refine ⟨derivative^[M] (X ^ M * p), hd M hX, fun k => ?_⟩
  have hk : ((k : ℤ) + M).toNat = k + M := by lia
  rw [coeff_iterate_derivative, coeff_X_pow_mul, hpc, nsmul_eq_mul]
  beta_reduce
  rw [integerFactorial_of_nonneg (by positivity), reciprocalFactorial_of_nonneg (by positivity),
    hk, Int.toNat_natCast]
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left M k)
  rw [Nat.add_sub_cancel] at h
  have hc : ((k + M).factorial : ℝ) = k.factorial * ((k + M).descFactorial M : ℝ) := by
    exact_mod_cast h.symm
  have hz : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [hc]
  field_simp

private theorem isPF_one_add_X_pow (L : ℕ) : IsPFPolynomial ((1 + X : ℝ[X]) ^ L) := by
  simpa only [add_comm] using isPFPolynomial_X_add_one.pow L

/-- Sections of a binomial row: `1 / ((r k + j)! (L - r k)!)` is a PF row.  The offset must be
smaller than the step: dropping the first terms of a binomial row can create nonreal roots. -/
theorem choose_section (r j L : ℕ) (hj : j < r) :
    IsPFRow fun k => reciprocalFactorial ((r : ℤ) * k + j) *
      reciprocalFactorial ((L : ℤ) - r * k) := by
  have hr : 0 < r := by lia
  refine ⟨C (((L + j).factorial : ℝ)⁻¹) *
    veroneseSectionPolynomial r j ((1 + X : ℝ[X]) ^ (L + j)),
    (IsPFPolynomial.of_C_nonneg (by positivity)).mul
      ((isPF_one_add_X_pow _).veroneseSection hr hj), fun k => ?_⟩
  beta_reduce
  rw [coeff_C_mul, coeff_veroneseSectionPolynomial hr, coeff_one_add_X_pow]
  by_cases h : r * k ≤ L
  · have h1 : ((r : ℤ) * k + j).toNat = r * k + j := by
      rw [← Nat.cast_mul]; lia
    have h2 : ((L : ℤ) - r * k).toNat = L - r * k := by
      rw [← Nat.cast_mul]; lia
    rw [reciprocalFactorial_of_nonneg (by positivity), reciprocalFactorial_of_nonneg
      (by rw [← Nat.cast_mul]; lia), h1, h2, Nat.cast_choose ℝ (by lia : j + r * k ≤ L + j),
      show L + j - (j + r * k) = L - r * k by lia, add_comm j (r * k)]
    push_cast
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by lia), reciprocalFactorial_of_neg (a := (L : ℤ) - r * k)
      (by rw [← Nat.cast_mul]; lia)]
    simp

/-- The rows `(L - a k)! / (k! (L - (a + 1) k)!)` are PF rows. -/
theorem choose_sub (a L : ℕ) :
    IsPFRow fun k => reciprocalFactorial (k : ℤ) * (integerFactorial ((L : ℤ) - a * k) *
      reciprocalFactorial ((L : ℤ) - (a + 1 : ℕ) * k)) := by
  have hcoeff : ∀ k, (∑ i ∈ Finset.range (L + 1),
      C (((L - a * i).choose i : ℕ) : ℝ) * X ^ i).coeff k = ((L - a * k).choose k : ℝ) := by
    intro k
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]
  refine ⟨_, IsPFPolynomial.of_realRooted_nonneg ?_ (splits_sum_choose_sub_mul a L), fun k => ?_⟩
  · intro k
    rw [hcoeff]
    positivity
  · beta_reduce
    rw [hcoeff]
    by_cases h : (a + 1) * k ≤ L
    · have h1 : ((L : ℤ) - a * k).toNat = L - a * k := by rw [← Nat.cast_mul]; lia
      have h2 : ((L : ℤ) - (a + 1 : ℕ) * k).toNat = L - a * k - k := by
        rw [← Nat.cast_mul]; lia
      rw [integerFactorial_of_nonneg (by rw [← Nat.cast_mul]; lia),
        reciprocalFactorial_of_nonneg (by positivity),
        reciprocalFactorial_of_nonneg (a := (L : ℤ) - (a + 1 : ℕ) * k)
          (by rw [← Nat.cast_mul]; lia), h1, h2, Int.toNat_natCast,
        Nat.cast_choose ℝ (by lia : k ≤ L - a * k)]
      push_cast
      field_simp
    · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      rw [Nat.choose_eq_zero_of_lt (by lia),
        reciprocalFactorial_of_neg (a := (L : ℤ) - (a + 1 : ℕ) * k)
          (by rw [← Nat.cast_mul]; lia)]
      simp

/-- Descending factorials telescope: `(L - a k)! / (k! (L - (a + d + 1) k)!)` is a PF row. -/
theorem descent (a d L : ℕ) :
    IsPFRow fun k => reciprocalFactorial (k : ℤ) * (integerFactorial ((L : ℤ) - a * k) *
      reciprocalFactorial ((L : ℤ) - (a + d + 1 : ℕ) * k)) := by
  induction d with
  | zero => simpa only [add_zero] using choose_sub a L
  | succ d ih =>
    refine (ih.absorb (choose_sub (a + d + 1) L)).congr fun k => ?_
    by_cases hz : (0 : ℤ) ≤ (L : ℤ) - (a + d + 1 : ℕ) * k
    · have h : reciprocalFactorial ((L : ℤ) - (a + d + 1 : ℕ) * k) *
          integerFactorial ((L : ℤ) - (a + d + 1 : ℕ) * k) = 1 := by
        rw [integerFactorial_eq_inv_reciprocal, reciprocalFactorial_of_nonneg hz]
        exact mul_inv_cancel₀ (by positivity)
      rw [show a + (d + 1) + 1 = a + d + 1 + 1 by lia]
      linear_combination (-(reciprocalFactorial (k : ℤ)) * integerFactorial ((L : ℤ) - a * k) *
        reciprocalFactorial ((L : ℤ) - (a + d + 1 + 1 : ℕ) * k)) * h
    · have h : (L : ℤ) - (a + (d + 1) + 1 : ℕ) * k < 0 := by
        push_cast at hz ⊢
        nlinarith [Int.natCast_nonneg k]
      rw [reciprocalFactorial_of_neg h, reciprocalFactorial_of_neg (not_le.mp hz)]
      ring

/-- For `a < r`, the row `(L - a k)! / (k! (L - r k)!)` is a PF row (`descent` with both ends
given). -/
theorem descent_between (a r L : ℕ) (h : a < r) :
    IsPFRow fun k => reciprocalFactorial (k : ℤ) * (integerFactorial ((L : ℤ) - (a : ℤ) * k) *
      reciprocalFactorial ((L : ℤ) - (r : ℤ) * k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  exact descent a d L

/-- For `0 < r`, the row `1 / (k! (L - r k)!)` is a PF row (`descent` from the constant `L!`). -/
theorem descent_zero (r L : ℕ) (h : 0 < r) :
    IsPFRow fun k => reciprocalFactorial (k : ℤ) * reciprocalFactorial ((L : ℤ) - (r : ℤ) * k) := by
  refine ((descent_between 0 r L h).const_mul ((L.factorial : ℚ)⁻¹) (by positivity)).congr
    fun k => ?_
  have hz : (L.factorial : ℚ) ≠ 0 := by positivity
  rw [show (L : ℤ) - ((0 : ℕ) : ℤ) * k = (L : ℤ) by simp, integerFactorial_natCast]
  field_simp

end IsPFRow

end RealRooted
