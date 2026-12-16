module

public import RealRooted.Basic.ProperPosition
public import RealRooted.GeneralizedEulerian
import Mathlib.Tactic
import RealRooted.GeneralizedEulerian.GeneratingFunction
import RealRooted.Interlacing.OuterDifference
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.Recurrence.RowModel
import RealRooted.SimpleRoots

/-!
# The row polynomials of OEIS A318408

For `n ≥ 2`, row `n` of A318408 counts the permutations of `[n]` whose index in the
lexicographic order, counted from zero, is `1` or `5` modulo `6`, by descents.  It is the local
`h^*`-polynomial of the factoradic simplex (Solus, arXiv:1807.08223), who proved that its zeros
are real.

`restrictedEulerian m` is row `m + 2` divided by `X`, defined by the recurrence

`R (m + 1) = m * X * R m + X * (1 - X) * (R m)' + E (m + 1)`,

where `E m = generalizedEulerian 1 m` is the Eulerian polynomial of degree `m`.  This module
works with the recurrence; the counting interpretation is not formalized here.

The proof uses the closed form `(1 - X) ^ 2 * R m = (1 + X) * E (m + 1) - 2 (m + 2) X * E m`.  At a
zero of `E (m + 1)`, which is negative, `R m` therefore has the sign of `E m`, and `E m` strictly
interlaces `E (m + 1)`.  So `R m` interlaces `E (m + 1)` too.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- For a positive parameter, the zeros of a generalized Eulerian polynomial are negative. -/
theorem generalizedEulerian_isRoot_neg {c : ℝ} (hc : 0 < c) (n : ℕ) {r : ℝ}
    (hr : (generalizedEulerian c n).IsRoot r) : r < 0 := by
  by_contra! h
  have hpos := (generalizedEulerian_invariants hc n).2.1.eval_pos_of_coeff_zero_pos (by simp) h
  exact hpos.ne' hr

/-- For a positive parameter, consecutive generalized Eulerian polynomials have no common
zero. -/
theorem generalizedEulerian_noCommonRoot_succ {c : ℝ} (hc : 0 < c) (n : ℕ) (r : ℝ) :
    ¬ ((generalizedEulerian c n).IsRoot r ∧ (generalizedEulerian c (n + 1)).IsRoot r) := by
  induction n generalizing r with
  | zero => simp [generalizedEulerian]
  | succ n ih =>
    rintro ⟨h1, h2⟩
    have hsimple := ((interlaces_generalizedEulerian_succ hc n).toStrictInterl
      |>.hasSimpleRoots_of_no_common_root ih).2
    have hr := generalizedEulerian_isRoot_neg hc (n + 1) h1
    have hder := hsimple.eval_derivative_ne_zero h1
    rw [IsRoot.def] at h1 h2
    rw [generalizedEulerian_succ] at h2
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X, h1, mul_zero,
      zero_add] at h2
    have hne : c * r * (1 - r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc.ne' hr.ne) (by linarith)
    exact (mul_ne_zero hne hder) h2

namespace Applications.OEIS.A318408

/-- Row `m + 2` of A318408, divided by `X`. -/
@[expose] def restrictedEulerian : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 => C (m : ℝ) * X * restrictedEulerian m
      + X * (1 - X) * (restrictedEulerian m).derivative + generalizedEulerian 1 (m + 1)

lemma restrictedEulerian_succ (m : ℕ) :
    restrictedEulerian (m + 1) = C (m : ℝ) * X * restrictedEulerian m
      + X * (1 - X) * (restrictedEulerian m).derivative + generalizedEulerian 1 (m + 1) :=
  rfl

@[simp] lemma coeff_zero_restrictedEulerian (m : ℕ) : (restrictedEulerian m).coeff 0 = 1 := by
  cases m with
  | zero => simp [restrictedEulerian]
  | succ m => simp [restrictedEulerian_succ, mul_assoc, coeff_zero_generalizedEulerian]

/-- The recurrence for the entries: with `T (m + 2) (k + 1) = (restrictedEulerian m).coeff k`, this
is `T n k = (k - 1) * T (n - 1) k + (n - k - 1) * T (n - 1) (k - 1) + A008292 (n - 1) k`. -/
lemma coeff_restrictedEulerian_succ (m k : ℕ) :
    (restrictedEulerian (m + 1)).coeff (k + 1) =
      ((k : ℝ) + 1) * (restrictedEulerian m).coeff (k + 1)
        + ((m : ℝ) - k) * (restrictedEulerian m).coeff k
        + (generalizedEulerian 1 (m + 1)).coeff (k + 1) := by
  rw [restrictedEulerian_succ, show C (m : ℝ) * X * restrictedEulerian m
      + X * (1 - X) * (restrictedEulerian m).derivative =
        X * (C (m : ℝ) * restrictedEulerian m + (restrictedEulerian m).derivative
          - X * (restrictedEulerian m).derivative) by ring]
  rw [coeff_add, coeff_X_mul, coeff_sub, coeff_add, coeff_C_mul, coeff_derivative]
  cases k with
  | zero => simp; ring
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- The closed form through two consecutive Eulerian polynomials. -/
theorem one_sub_X_sq_mul_restrictedEulerian (m : ℕ) :
    (1 - X) ^ 2 * restrictedEulerian m =
      (1 + X) * generalizedEulerian 1 (m + 1)
        - C (2 * ((m : ℝ) + 2)) * X * generalizedEulerian 1 m := by
  induction m with
  | zero =>
    simp only [restrictedEulerian, generalizedEulerian, CharP.cast_eq_zero, mul_zero, zero_add,
      map_one, derivative_one, map_mul, map_ofNat, one_mul, mul_one, add_zero]
    ring
  | succ m ih =>
    have hd := congrArg derivative ih
    have h1 := generalizedEulerian_succ 1 m
    have h2 := generalizedEulerian_succ 1 (m + 1)
    rw [restrictedEulerian_succ]
    simp only [derivative_mul, derivative_sq, derivative_sub, derivative_one, derivative_X,
      derivative_natCast, derivative_ofNat, map_mul, map_add, map_one, map_ofNat, map_natCast,
      one_mul, Nat.cast_add, Nat.cast_one] at hd h1 h2 ih ⊢
    linear_combination ((m : ℝ[X]) + 2) * X * ih + X * (1 - X) * hd - (1 + X) * h2
      + 2 * ((m : ℝ[X]) + 2) * X * h1

/-- Row `m` interlaces the Eulerian polynomial of degree `m + 1`. -/
theorem interlaces_restrictedEulerian (m : ℕ) :
    Interlaces (restrictedEulerian m) (generalizedEulerian 1 (m + 1)) := by
  have hpos : ∀ k, HasPosLeadingCoeff (generalizedEulerian 1 k) := fun k ↦ by
    simp [HasPosLeadingCoeff, (generalizedEulerian_monic 1 k).leadingCoeff]
  have hclosed := one_sub_X_sq_mul_restrictedEulerian m
  refine MaWang.interlaces_of_eval_mul_derivative_pos (generalizedEulerian_splits one_pos _)
    (hpos _) ?_ fun r hr ↦ ?_
  · rw [generalizedEulerian_natDegree]
    by_cases h0 : restrictedEulerian m = 0
    · simp [h0]
    have h1X : ((1 - X : ℝ[X]) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, show (1 - X : ℝ[X]) = -(X - C 1) by simp, natDegree_neg,
        natDegree_X_sub_C]
    have h1X0 : (1 - X : ℝ[X]) ^ 2 ≠ 0 := by
      intro h
      simp [h] at h1X
    have hdeg := congrArg natDegree hclosed
    rw [natDegree_mul h1X0 h0, h1X] at hdeg
    have hE1 := generalizedEulerian_natDegree 1 (m + 1)
    have hE0 := generalizedEulerian_natDegree 1 m
    have hle : ((1 + X) * generalizedEulerian 1 (m + 1)
        - C (2 * ((m : ℝ) + 2)) * X * generalizedEulerian 1 m).natDegree ≤ m + 2 := by
      compute_degree
      lia
    lia
  · have hr0 := generalizedEulerian_isRoot_neg one_pos (m + 1) hr
    have hsign := (interlaces_generalizedEulerian_succ one_pos m).toStrictInterl
      |>.eval_mul_derivative_pos_of_right_root_of_no_common (hpos m) (hpos (m + 1))
        (fun x h h' ↦ generalizedEulerian_noCommonRoot_succ one_pos m x ⟨h, h'⟩) hr
    have heval := congrArg (eval r) hclosed
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, eval_C,
      IsRoot.def.mp hr, mul_zero, zero_sub] at heval
    have hsq : 0 < (1 - r) ^ 2 := by nlinarith
    have hfac : 0 < -(2 * ((m : ℝ) + 2) * r) := by
      have : 0 < 2 * ((m : ℝ) + 2) := by positivity
      nlinarith
    refine pos_of_mul_pos_right (a := (1 - r) ^ 2) ?_ hsq.le
    calc 0 < -(2 * ((m : ℝ) + 2) * r) *
          ((generalizedEulerian 1 m).eval r *
            (generalizedEulerian 1 (m + 1)).derivative.eval r) := mul_pos hfac hsign
      _ = _ := by linear_combination
                    -(generalizedEulerian 1 (m + 1)).derivative.eval r * heval

/-- The row polynomials of A318408 have only real zeros. -/
theorem restrictedEulerian_splits (m : ℕ) : (restrictedEulerian m).Splits :=
  (interlaces_restrictedEulerian m).2.1.2

/-- The lag-two recurrence operator for A318408, at row `n + 3`. -/
@[expose] def nextRow (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  (1 + C (1 + (n : ℝ)) * X) * p + (3 * X - X ^ 2) * p.derivative
    + C (4 - 4 * (n : ℝ)) * X * q - (4 * X - C (8 - 2 * (n : ℝ)) * X ^ 2) * q.derivative
    - (2 * X ^ 2 - 2 * X ^ 3) * q.derivative.derivative

/-- The rows satisfy a recurrence that does not mention the Eulerian polynomials. -/
theorem restrictedEulerian_add_two (m : ℕ) :
    restrictedEulerian (m + 2) =
      nextRow (m + 1) (restrictedEulerian (m + 1)) (restrictedEulerian m) := by
  have c0 := one_sub_X_sq_mul_restrictedEulerian m
  have c1 := one_sub_X_sq_mul_restrictedEulerian (m + 1)
  have c2 := one_sub_X_sq_mul_restrictedEulerian (m + 2)
  rw [generalizedEulerian_succ 1 (m + 2)] at c2
  rw [generalizedEulerian_succ 1 (m + 1)] at c1 c2
  rw [generalizedEulerian_succ 1 m] at c0 c1 c2
  have d0 := congrArg derivative c0
  have dd0 := congrArg derivative d0
  have d1 := congrArg derivative c1
  have hne : (1 - X : ℝ[X]) ^ 4 ≠ 0 := by
    refine pow_ne_zero 4 fun h ↦ ?_
    have := congrArg (eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  rw [nextRow]
  simp only [derivative_mul, derivative_sq, derivative_one, derivative_X,
    derivative_natCast, derivative_ofNat, derivative_zero, map_mul, map_add, map_sub,
    map_one, map_ofNat, map_natCast, one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    at c0 c1 c2 d0 dd0 d1 ⊢
  linear_combination (1 - X) ^ 2 * c2
    - (1 + ((m : ℝ[X]) + 2) * X) * (1 - X) ^ 2 * c1
    - (3 * X - X ^ 2) * ((1 - X) ^ 2 * d1 + 2 * (1 - X) * c1)
    + 4 * (m : ℝ[X]) * X * (1 - X) ^ 2 * c0
    + (4 * X - (6 - 2 * (m : ℝ[X])) * X ^ 2) * ((1 - X) ^ 2 * d0 + 2 * (1 - X) * c0)
    + (2 * X ^ 2 - 2 * X ^ 3) * ((1 - X) ^ 2 * dd0 + 4 * (1 - X) * d0 + 6 * c0)

/-- A sequence with the A318408 initial rows and recurrence has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (hzero : P 0 = 0) (hone : P 1 = 0) (htwo : P 2 = 1)
    (hrec : ∀ n : ℕ, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1))) (n : ℕ) :
    (P n).Splits := by
  have hP : ∀ m, P (m + 2) = restrictedEulerian m ∧ P (m + 3) = restrictedEulerian (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨htwo, ?_⟩
      rw [hrec 0, hone, htwo]
      simp [nextRow, restrictedEulerian, generalizedEulerian]
    | succ m ih => exact ⟨ih.2, by rw [hrec (m + 1), ih.1, ih.2, restrictedEulerian_add_two]⟩
  match n with
  | 0 => simp [hzero]
  | 1 => simp [hone]
  | m + 2 => exact (hP m).1 ▸ restrictedEulerian_splits m

end Applications.OEIS.A318408

end RealRooted
