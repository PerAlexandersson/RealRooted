module

public import RealRooted.SimpleRoots
public import Mathlib.Algebra.Polynomial.Inductions
import RealRooted.ThreeTermRecurrence.Coefficients
import RealRooted.ThreeTermRecurrence.Degree
import RealRooted.ThreeTermRecurrence.Interlacing
import RealRooted.ThreeTermRecurrence.NoCommonRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Acyclic sink polynomials of ladders

We define the polynomials by the recurrence in Alexandersson (2026),
[SymCat](https://www.symmetricfunctions.com/realRootedGraphs.htm#ladderSinkPolynomials).
The identification with orientation counts is outside the scope of this module.

For `Qₙ = Sₙ₊₁ / (2X)`, the recurrence is
`Qₙ₊₂ = (X + 6) Qₙ₊₁ + 9 (X - 1) Qₙ`.
The transformed pair `Qₙ, Qₙ₊₁ - 3 Qₙ` has nonnegative coefficients.
We apply the existing three-term interlacing theorem and exclude common roots
by descent through the recurrence. This proves simplicity and strict interlacing.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.LadderSink

/-- The reduced ladder sink polynomial `Qₙ = Sₙ₊₁ / (2X)`. -/
def reduced : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C 6
  | n + 2 => (X + C 6) * reduced (n + 1) + C 9 * (X - 1) * reduced n

/-- The ladder sink polynomial, defined by its recurrence; the auxiliary row `S₀` is zero. -/
def polynomial : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C 2 * X
  | 2 => C 2 * X * (X + C 6)
  | n + 3 => (X + C 6) * polynomial (n + 2) + C 9 * (X - 1) * polynomial (n + 1)

/-- The initial reduced row is `1`. -/
@[simp] theorem reduced_zero : reduced 0 = 1 := rfl

/-- The first reduced row is `X + 6`. -/
@[simp] theorem reduced_one : reduced 1 = X + C 6 := rfl

/-- The recurrence for the reduced rows. -/
theorem reduced_add_two (n : ℕ) :
    reduced (n + 2) = (X + C 6) * reduced (n + 1) + C 9 * (X - 1) * reduced n := rfl

/-- The first ladder has sink polynomial `2X`. -/
@[simp] theorem polynomial_one : polynomial 1 = C 2 * X := rfl

/-- The second ladder has sink polynomial `12X + 2X²`. -/
theorem polynomial_two : polynomial 2 = C 12 * X + C 2 * X ^ 2 := by
  simp only [polynomial, C_ofNat]
  ring

/-- The three-term recurrence for ladders with at least three rungs. -/
theorem polynomial_add_three (n : ℕ) :
    polynomial (n + 3) =
      (X + C 6) * polynomial (n + 2) + C 9 * (X - 1) * polynomial (n + 1) := rfl

/-- Removing the common factor `2X` gives the reduced recurrence. -/
theorem polynomial_succ (n : ℕ) : polynomial (n + 1) = C 2 * (X * reduced n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Nat.zero_add, polynomial_one, reduced_zero, mul_one]
  | one => simp only [polynomial, reduced_one]; ring
  | more n h0 h1 =>
    rw [polynomial_add_three, h1, h0, reduced_add_two]
    ring

/-- Division by the zero root leaves twice the reduced polynomial. -/
theorem polynomial_divX (n : ℕ) : (polynomial (n + 1)).divX = C 2 * reduced n := by
  ext k
  simp only [polynomial_succ, coeff_divX, coeff_C_mul, coeff_X_mul]

/-- The reduced rows have nonnegative coefficients, despite the negative lag constant. -/
theorem reduced_hasNonnegCoeffs (n : ℕ) : HasNonnegCoeffs (reduced n) := by
  refine (hasNonnegCoeffs_and_sub_mul_of_threeTerm (R := C 3) reduced_add_two
    (hasNonnegCoeffs_C (by norm_num)) ?_ ?_ ?_ ?_ n).1
  · intro k
    convert hasNonnegCoeffs_X.add (hasNonnegCoeffs_C (a := 3) (by norm_num)) using 1
    simp only [C_ofNat]
    ring
  · intro k
    convert (hasNonnegCoeffs_C (a := 12) (by norm_num)).mul hasNonnegCoeffs_X using 1
    simp only [C_ofNat]
    ring
  · simpa only [reduced_zero] using hasNonnegCoeffs_one
  · convert hasNonnegCoeffs_X.add (hasNonnegCoeffs_C (a := 3) (by norm_num)) using 1
    simp only [reduced_one, reduced_zero, mul_one, C_ofNat]
    ring

/-- The reduced row has degree `n` and positive leading coefficient. -/
theorem reduced_degree_and_leadingCoeff (n : ℕ) :
    (reduced n).natDegree = n ∧ 0 < (reduced n).leadingCoeff := by
  simpa only [Nat.zero_add, Nat.one_mul] using
    threeTermPos_natDegree_eq_and_leadingCoeff_pos (D₀ := 0) (d := 1) reduced_add_two
      (fun _ => by simp only [natDegree_X_add_C]; lia)
      (fun _ => by compute_degree; lia)
      (by simp only [reduced_zero, natDegree_one]; lia)
      (by simp only [reduced_one, natDegree_X_add_C]; lia)
      (by norm_num) (by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num [coeff_X, coeff_one])
      (fun _ => by norm_num [coeff_X, coeff_one]) n

/-- Every reduced row is positive at zero. -/
theorem reduced_eval_zero_pos (n : ℕ) : 0 < (reduced n).eval 0 := by
  exact threeTermRatio_eval_zero_pos (ρ := 3) reduced_add_two
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) n

/-- At `1`, the reduced recurrence becomes geometric. -/
theorem reduced_eval_one (n : ℕ) : (reduced n).eval 1 = 7 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n _ h1 =>
    simp only [reduced_add_two, eval_add, eval_mul, eval_X, eval_C, eval_sub, eval_one,
      sub_self, mul_zero, zero_mul, add_zero, h1]
    norm_num
    rw [pow_succ]
    ring

/-- Consecutive reduced rows interlace in degree-gap-one order. -/
theorem reduced_interlaces (n : ℕ) : Interlaces (reduced n) (reduced (n + 1)) := by
  apply threeTerm_interlaces_of_nonnegCoeffs (D₀ := 0) reduced_add_two
    (fun k => by simpa only [Nat.zero_add] using (reduced_degree_and_leadingCoeff k).1)
    (fun k => (reduced_degree_and_leadingCoeff k).2) reduced_hasNonnegCoeffs
  · intro k r hr
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
    linarith
  · apply interlaces_of_natDegree_eq_zero_of_natDegree_eq_one
    · simp only [reduced_zero, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [reduced_zero, natDegree_one]
    · simp only [reduced_one, natDegree_X_add_C]

/-- Consecutive reduced rows have no common real root. -/
theorem reduced_no_common_root (n : ℕ) (r : ℝ) :
    (reduced (n + 1)).IsRoot r → ¬ (reduced n).IsRoot r := by
  apply threeTerm_not_isRoot_of_isRoot_succ reduced_add_two
  · intro k x hx hzero
    have hx1 : x = 1 := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one] at hzero
      linarith
    subst x
    have hne : (7 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hne ((reduced_eval_one (k + 1)).symm.trans hx.eq_zero)
  · intro x _
    simp only [reduced_zero, IsRoot.def, eval_one, one_ne_zero, not_false_eq_true]

/-- The reduced rows have only simple real roots. -/
theorem reduced_hasSimpleRoots (n : ℕ) : HasSimpleRoots (reduced n) := by
  exact ((reduced_interlaces n).toStrictInterl.hasSimpleRoots_of_no_common_root
    (fun r hr => reduced_no_common_root n r hr.2 hr.1)).1

/-- All zeros of the reduced ladder sink polynomial are strictly negative. -/
theorem reduced_roots_neg (n : ℕ) : ∀ r ∈ (reduced n).roots, r < 0 := by
  apply roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne (reduced_hasNonnegCoeffs n)
  rw [coeff_zero_eq_eval_zero]
  exact (reduced_eval_zero_pos n).ne'

/-- Strict interlacing means degree-gap-one interlacing without shared roots. -/
theorem reduced_strict_interlacing (n : ℕ) :
    Interlaces (reduced n) (reduced (n + 1)) ∧
      ∀ r : ℝ, ¬ ((reduced n).IsRoot r ∧ (reduced (n + 1)).IsRoot r) :=
  ⟨reduced_interlaces n, fun r hr => reduced_no_common_root n r hr.2 hr.1⟩

/-- Consecutive sink polynomials strictly interlace after division by `X`.
The statement holds already for the constant quotient of `S₁`. -/
theorem polynomial_divX_strict_interlacing (n : ℕ) :
    Interlaces (polynomial (n + 1)).divX (polynomial (n + 2)).divX ∧
      ∀ r : ℝ, ¬ ((polynomial (n + 1)).divX.IsRoot r ∧
        (polynomial (n + 2)).divX.IsRoot r) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [polynomial_divX, show n + 2 = (n + 1) + 1 by lia, polynomial_divX]
  refine ⟨?_, ?_⟩
  · refine (((reduced_interlaces n).toStrictInterl.C_mul_left h2).C_mul_right h2).toInterlaces ?_
    simp only [natDegree_C_mul h2, (reduced_degree_and_leadingCoeff n).1,
      (reduced_degree_and_leadingCoeff (n + 1)).1]
  · intro r hr
    apply reduced_no_common_root n r
    · simpa only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, h2, false_or] using hr.2
    · simpa only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, h2, false_or] using hr.1

/-- Every nonempty ladder sink polynomial is nonzero and splits over the reals. -/
theorem polynomial_isRealRooted (n : ℕ) :
    polynomial (n + 1) ≠ 0 ∧ (polynomial (n + 1)).Splits := by
  rw [polynomial_succ]
  have hr := (reduced_interlaces n).toStrictInterl.1
  exact ⟨mul_ne_zero (C_ne_zero.mpr (by norm_num)) (mul_ne_zero X_ne_zero hr.1),
    (Splits.X.mul hr.2).C_mul 2⟩

/-- Every zero of a nonempty ladder sink polynomial is simple. -/
theorem polynomial_hasSimpleRoots (n : ℕ) : HasSimpleRoots (polynomial (n + 1)) := by
  rw [polynomial_succ]
  apply ((reduced_hasSimpleRoots n).X_mul ?_).C_mul (by norm_num)
  exact fun h => (reduced_eval_zero_pos n).ne' h.eq_zero

/-- Zero is a simple root of every nonempty ladder sink polynomial. -/
theorem polynomial_rootMultiplicity_zero (n : ℕ) :
    (polynomial (n + 1)).rootMultiplicity 0 = 1 := by
  apply polynomial_hasSimpleRoots n
  simp only [polynomial_succ, IsRoot.def, eval_mul, eval_C, eval_X, zero_mul, mul_zero]

/-- Every nonzero real root of a ladder sink polynomial is negative. -/
theorem polynomial_isRoot_neg {n : ℕ} {r : ℝ}
    (hr : (polynomial (n + 1)).IsRoot r) (hr0 : r ≠ 0) : r < 0 := by
  have hred : (reduced n).IsRoot r := by
    rw [polynomial_succ, IsRoot.def, eval_mul, eval_C, eval_mul, eval_X] at hr
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (by norm_num))).resolve_left hr0
  exact reduced_roots_neg n r ((mem_roots (reduced_hasSimpleRoots n).ne_zero).mpr hred)

/-- Alexandersson (2026): all roots are simple, the root at zero occurs once,
and every other root is negative. -/
theorem polynomial_roots (n : ℕ) :
    (polynomial (n + 1)).Splits ∧ HasSimpleRoots (polynomial (n + 1)) ∧
      (polynomial (n + 1)).rootMultiplicity 0 = 1 ∧
      ∀ r ∈ (polynomial (n + 1)).roots, r ≠ 0 → r < 0 :=
  ⟨(polynomial_isRealRooted n).2, polynomial_hasSimpleRoots n,
    polynomial_rootMultiplicity_zero n,
    fun _ hr hr0 => polynomial_isRoot_neg (isRoot_of_mem_roots hr) hr0⟩

/-- The acyclic-orientation specialization is `2 · 7ⁿ` (OEIS A109808). -/
theorem polynomial_eval_one (n : ℕ) : (polynomial (n + 1)).eval 1 = 2 * 7 ^ n := by
  simp only [polynomial_succ, eval_mul, eval_C, eval_X, one_mul, reduced_eval_one]

end RealRooted.LadderSink
