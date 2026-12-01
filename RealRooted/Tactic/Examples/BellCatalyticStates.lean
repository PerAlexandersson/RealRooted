module

import RealRooted.Tactic.InterlacesExplicit
import RealRooted.Derivative.Algebra
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Wronskian.WeakForward
import RealRooted.Basic.Coefficients
import Mathlib.Tactic

set_option linter.privateModule false

/-!
# Scope guards for Bell catalytic induction

These are the two artificial one-step packets from
[issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990), recorded in the
unpublished manuscript `reachable-companion-slack-cocycle`, equations (29g.0k)--(29g.0o).
They are explicit counterexamples to universal one-step closure, not threshold-Bell rows.
All computations below construct Lean proofs of these fixed regression statements.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.BellCatalyticCounterexamples

/-- The current low-degree packet passes the parent and ordinary endpoint tests. -/
example : Interl (126 + 610 * X : ℝ[X]) (17 + 86 * X + 5 * X ^ 2) ∧
    Interl ((1 + X) * (1 + 5 * X) : ℝ[X]) (17 + 212 * X + 615 * X ^ 2) := by
  constructor
  · exact (by rr_interlaces_explicit :
      Interlaces (126 + 610 * X : ℝ[X]) (17 + 86 * X + 5 * X ^ 2)).toStrictInterl.toInterl
  · apply StrictInterl.toInterl
    apply strictInterl_of_strictInterl_mul_X_of_sameDegree_of_roots_nonpos
    · exact (by rr_interlaces_explicit :
        Interlaces (17 + 212 * X + 615 * X ^ 2 : ℝ[X]) (X * ((1 + X) * (1 + 5 * X)))).toStrictInterl
    · calc
        ((1 + X) * (1 + 5 * X) : ℝ[X]).natDegree = 2 := by compute_degree!
        _ = (17 + 212 * X + 615 * X ^ 2 : ℝ[X]).natDegree := by
          symm
          compute_degree!
    · apply roots_nonpos_of_hasNonnegCoeffs
      simpa only [C_ofNat] using
        (hasNonnegCoeffs_one.add hasNonnegCoeffs_X).mul
          (hasNonnegCoeffs_one.add
            (hasNonnegCoeffs_C_mul (a := 5) (by norm_num) hasNonnegCoeffs_X))

/-- The next low-degree packet loses parent order. -/
example : ¬ Interl (348 + 1910 * X : ℝ[X]) (34 + 314 * X + 700 * X ^ 2) := by
  intro h
  have hA0 : (348 + 1910 * X : ℝ[X]) ≠ 0 := by rr_ne_zero_explicit
  have hR0 : (34 + 314 * X + 700 * X ^ 2 : ℝ[X]) ≠ 0 := by rr_ne_zero_explicit
  have hAnn : HasNonnegCoeffs (348 + 1910 * X : ℝ[X]) := by
    simpa only [C_ofNat] using (hasNonnegCoeffs_C (a := 348) (by norm_num)).add
      (hasNonnegCoeffs_C_mul (a := 1910) (by norm_num) hasNonnegCoeffs_X)
  have hRnn : HasNonnegCoeffs (34 + 314 * X + 700 * X ^ 2 : ℝ[X]) := by
    simpa only [C_ofNat] using ((hasNonnegCoeffs_C (a := 34) (by norm_num)).add
      (hasNonnegCoeffs_C_mul (a := 314) (by norm_num) hasNonnegCoeffs_X)).add
      (hasNonnegCoeffs_C_mul (a := 700) (by norm_num) (hasNonnegCoeffs_X.pow 2))
  have hW := wronskian_eval_nonneg_of_strictInterl
    (hRnn.pos_leadingCoeff hR0) (hAnn.pos_leadingCoeff hA0)
    (h.toStrictInterl_of_ne hA0 hR0) (-174 / 955)
  norm_num [Polynomial.wronskian, derivative_add, derivative_mul,
    derivative_X, eval_add, eval_mul, eval_pow, eval_X] at hW

private def largeRow : ℝ[X] :=
  (1 + C (1 / 13) * X) * (1 + C (1 / 11) * X) * (1 + C (1 / 9) * X) *
    (1 + C (1 / 7) * X) * (1 + X) * (1 + 5 * X)

private def middleRow : ℝ[X] :=
  (1 + C (1 / 12) * X) * (1 + C (1 / 10) * X) * (1 + C (1 / 8) * X) *
    (1 + C (1 / 3) * X) * (1 + C (10000 / 2001) * X)

private def oldestRow : ℝ[X] :=
  (1 + C (2 / 25) * X) * (1 + C (2 / 21) * X) * (1 + C (2 / 17) * X) *
    (1 + C (1 / 6) * X) * (1 + C (5000 / 1001) * X)

private def currentActive : ℝ[X] := largeRow.derivative + 153 * oldestRow
private def currentRemainder : ℝ[X] := largeRow + 18 * middleRow
private def nextRow : ℝ[X] := currentRemainder + X * currentActive
private def nextActive : ℝ[X] := nextRow.derivative + 171 * middleRow
private def nextRemainder : ℝ[X] := nextRow + 19 * largeRow

private theorem linear_nonneg (a : ℝ) (ha : 0 ≤ a) :
    HasNonnegCoeffs (1 + C a * X) :=
  hasNonnegCoeffs_one.add (hasNonnegCoeffs_C_mul ha hasNonnegCoeffs_X)

private theorem largeRow_nonneg : HasNonnegCoeffs largeRow := by
  dsimp [largeRow]
  simpa only [C_1, C_ofNat, one_mul] using
    ((((((linear_nonneg (1 / 13) (by norm_num)).mul
      (linear_nonneg (1 / 11) (by norm_num))).mul
      (linear_nonneg (1 / 9) (by norm_num))).mul
      (linear_nonneg (1 / 7) (by norm_num))).mul
      (linear_nonneg (1) (by norm_num))).mul
      (linear_nonneg (5) (by norm_num)))

private theorem middleRow_nonneg : HasNonnegCoeffs middleRow := by
  dsimp [middleRow]
  exact
    (((((linear_nonneg (1 / 12) (by norm_num)).mul
      (linear_nonneg (1 / 10) (by norm_num))).mul
      (linear_nonneg (1 / 8) (by norm_num))).mul
      (linear_nonneg (1 / 3) (by norm_num))).mul
      (linear_nonneg (10000 / 2001) (by norm_num)))

private theorem oldestRow_nonneg : HasNonnegCoeffs oldestRow := by
  dsimp [oldestRow]
  exact
    (((((linear_nonneg (2 / 25) (by norm_num)).mul
      (linear_nonneg (2 / 21) (by norm_num))).mul
      (linear_nonneg (2 / 17) (by norm_num))).mul
      (linear_nonneg (1 / 6) (by norm_num))).mul
      (linear_nonneg (5000 / 1001) (by norm_num)))

private theorem scale_nonneg {p : ℝ[X]} (hp : HasNonnegCoeffs p) (a : ℕ) :
    HasNonnegCoeffs ((a : ℝ[X]) * p) := by
  simpa only [map_natCast] using hasNonnegCoeffs_C_mul (a := (a : ℝ)) (by positivity) hp

private theorem nextRow_nonneg : HasNonnegCoeffs nextRow := by
  have hA : HasNonnegCoeffs currentActive :=
    largeRow_nonneg.derivative.add (scale_nonneg oldestRow_nonneg 153)
  have hR : HasNonnegCoeffs currentRemainder :=
    largeRow_nonneg.add (scale_nonneg middleRow_nonneg 18)
  have hF : HasNonnegCoeffs nextRow := hR.add (hasNonnegCoeffs_X.mul hA)
  exact hF

private theorem packet_nonneg :
    HasNonnegCoeffs nextActive ∧ HasNonnegCoeffs nextRemainder :=
  ⟨nextRow_nonneg.derivative.add (scale_nonneg middleRow_nonneg 171),
    nextRow_nonneg.add (scale_nonneg largeRow_nonneg 19)⟩

/-- The stronger packet has the canonical degree profile. -/
example : largeRow.natDegree = 6 ∧ middleRow.natDegree = 5 ∧ oldestRow.natDegree = 5 := by
  dsimp [largeRow, middleRow, oldestRow]
  constructor
  · compute_degree!
  constructor <;> compute_degree!

/-- All pairs in the old window of the stronger packet are ordered. -/
example : Interl oldestRow middleRow ∧ Interl middleRow largeRow ∧
    Interl oldestRow largeRow := by
  refine ⟨?_, ?_, ?_⟩
  · apply StrictInterl.toInterl
    apply strictInterl_of_strictInterl_mul_X_of_sameDegree_of_roots_nonpos
    · have h : Interlaces middleRow (X * oldestRow) := by
        dsimp [middleRow, oldestRow]
        rr_interlaces_explicit
      exact h.toStrictInterl
    · calc
        oldestRow.natDegree = 5 := by dsimp [oldestRow]; compute_degree!
        _ = middleRow.natDegree := by symm; dsimp [middleRow]; compute_degree!
    · exact roots_nonpos_of_hasNonnegCoeffs oldestRow_nonneg
  · have h : Interlaces middleRow largeRow := by
      dsimp [middleRow, largeRow]
      rr_interlaces_explicit
    exact h.toStrictInterl.toInterl
  · have h : Interlaces oldestRow largeRow := by
      dsimp [oldestRow, largeRow]
      rr_interlaces_explicit
    exact h.toStrictInterl.toInterl

/-- The current parent endpoint and the whole shifted ordinary window remain ordered. -/
example : Interl currentActive currentRemainder ∧ Interl largeRow nextRow ∧
    Interl middleRow nextRow := by
  refine ⟨?_, ?_, ?_⟩
  · have h : Interlaces currentActive currentRemainder := by
      dsimp [currentActive, currentRemainder, largeRow, middleRow, oldestRow]
      rr_interlaces_explicit
    exact h.toStrictInterl.toInterl
  · have h : Interlaces nextRow (X * largeRow) := by
      dsimp [nextRow, currentActive, currentRemainder, largeRow, middleRow, oldestRow]
      rr_interlaces_explicit
    apply StrictInterl.toInterl
    apply strictInterl_of_strictInterl_mul_X_of_sameDegree_of_roots_nonpos h.toStrictInterl
    · have hd := h.2.2.1
      rw [natDegree_mul X_ne_zero (right_ne_zero_of_mul h.1.1), natDegree_X] at hd
      lia
    · exact roots_nonpos_of_hasNonnegCoeffs largeRow_nonneg
  · have h : Interlaces middleRow nextRow := by
      dsimp [nextRow, currentActive, currentRemainder, largeRow, middleRow, oldestRow]
      rr_interlaces_explicit
    exact h.toStrictInterl.toInterl

/-- The exact negative diagonal Bezout value in the stronger one-step packet. -/
example : (Polynomial.wronskian nextActive nextRemainder).eval (-1 / 6) =
    -13617195175012663072392925013 / 71321778853332783519744000 := by
  norm_num [nextActive, nextRemainder, nextRow, currentActive, currentRemainder,
    largeRow, middleRow, oldestRow, Polynomial.wronskian, derivative_add,
    derivative_mul, derivative_C_mul, derivative_X, eval_add, eval_mul, eval_pow, eval_X]

/-- Bilinearity isolates the uncontrolled differential term in the next Bezout kernel. -/
example : Polynomial.wronskian nextActive nextRemainder =
    Polynomial.wronskian nextRow.derivative nextRow +
      19 * Polynomial.wronskian nextRow.derivative largeRow +
      171 * Polynomial.wronskian middleRow nextRow +
      3249 * Polynomial.wronskian middleRow largeRow := by
  simp only [nextActive, nextRemainder, Polynomial.wronskian, derivative_add,
    derivative_mul, derivative_ofNat, zero_mul, zero_add]
  ring

/-- The stronger one-step packet fails despite its canonical degrees. -/
example : ¬ Interl nextActive nextRemainder := by
  have hAnn := packet_nonneg.1
  have hRnn := packet_nonneg.2
  have hm0 : middleRow ≠ 0 := by
    intro hz
    have he := congrArg (Polynomial.eval 0) hz
    norm_num [middleRow] at he
  have hf0 : largeRow ≠ 0 := by
    intro hz
    have he := congrArg (Polynomial.eval 0) hz
    norm_num [largeRow] at he
  have hA0 : nextActive ≠ 0 := by
    rw [nextActive]
    apply add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
      nextRow_nonneg.derivative (scale_nonneg middleRow_nonneg 171)
    exact mul_ne_zero (by norm_num) hm0
  have hR0 : nextRemainder ≠ 0 := by
    rw [nextRemainder]
    apply add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
      nextRow_nonneg (scale_nonneg largeRow_nonneg 19)
    exact mul_ne_zero (by norm_num) hf0
  intro h
  have hW := wronskian_eval_nonneg_of_strictInterl
    (hRnn.pos_leadingCoeff hR0) (hAnn.pos_leadingCoeff hA0)
    (h.toStrictInterl_of_ne hA0 hR0) (-1 / 6)
  norm_num [nextActive, nextRemainder, nextRow, currentActive, currentRemainder,
    largeRow, middleRow, oldestRow, Polynomial.wronskian, derivative_add,
    derivative_mul, derivative_C_mul, derivative_X, eval_add, eval_mul, eval_pow, eval_X] at hW

end RealRooted.BellCatalyticCounterexamples
