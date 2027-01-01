module

public import RealRooted.Transforms.FallingFactorialTransform
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Operator identities for weighted falling-factorial transforms

These are the three change-of-basis rules in the unpublished manuscript
*A123382: a short proof*. Multiplication by `s X` becomes `F ↦ X F(X-1)`;
the Euler derivative becomes `F ↦ X F-X F(X-1)`; and multiplication by
`1-s X`, with the order increased, becomes ordinary multiplication.

The second half, ported from real-rooted-oeis-proofs, applies these rules to a general
two-row differential recurrence (`FallingFactorialWindow.step`).  When an explicit polynomial
residual vanishes, the transformed rows are the normalized rising products
`((alpha)_n / (beta)_n) (2 X + boundary)_n`, so the original rows have only negative real
roots (`FallingFactorialPochhammer.splits_of_recurrence`).  A123382 is one instance.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The transform of a constant is its rising-factorial rescaling. -/
theorem fallingFactorialTransform_C (α s : ℝ) (n : ℕ) (a : ℝ) :
    fallingFactorialTransform α s n (C a) = C ((ascPochhammer ℝ n).eval α * a) := by
  change fallingFactorialTransform α s n (monomial 0 a) = _
  rw [fallingFactorialTransform_monomial]
  simp [fallingFactorialPolynomial]

private theorem falling_shift (k : ℕ) :
    X * (fallingFactorialPolynomial k).comp (X - 1) =
      fallingFactorialPolynomial (k + 1) := by
  induction k with
  | zero => simp [fallingFactorialPolynomial]
  | succ k ih =>
      rw [fallingFactorialPolynomial_succ_mul, mul_comp, sub_comp, X_comp, C_comp,
        fallingFactorialPolynomial_succ_mul (k + 1), ← ih]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

private theorem falling_euler (k : ℕ) :
    C (k : ℝ) * fallingFactorialPolynomial k =
      X * fallingFactorialPolynomial k -
        X * (fallingFactorialPolynomial k).comp (X - 1) := by
  rw [falling_shift, fallingFactorialPolynomial_succ_mul]
  ring

/-- The Euler derivative on coefficients becomes `F ↦ X F-X F(X-1)`. -/
theorem fallingFactorialTransform_X_mul_derivative (α s : ℝ) (n : ℕ) (p : ℝ[X]) :
    fallingFactorialTransform α s n (X * p.derivative) =
      X * fallingFactorialTransform α s n p -
        X * (fallingFactorialTransform α s n p).comp (X - 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [derivative_add, mul_add, fallingFactorialTransform_add, add_comp, hp, hq]
      ring
  | monomial k a =>
      have h : X * (monomial k a).derivative = C (k : ℝ) * monomial k a := by
        ext j
        by_cases hj : k = j <;> simp [coeff_X_mul_derivative, coeff_monomial, hj]
      rw [h, fallingFactorialTransform_C_mul, fallingFactorialTransform_monomial, mul_comp, C_comp,
        mul_left_comm X, mul_left_comm X, ← mul_sub, ← falling_euler]
      ring

/-- Multiplication by `s X` raises the order and becomes the backward shift operator. -/
theorem fallingFactorialTransform_smul_X {s : ℝ} (hs : s ≠ 0) (α : ℝ)
    (n : ℕ) (p : ℝ[X]) :
    fallingFactorialTransform α s (n + 1) (C s * (X * p)) =
      X * (fallingFactorialTransform α s n p).comp (X - 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, fallingFactorialTransform_add, add_comp, hp, hq]
  | monomial k a =>
    simp only [X_mul_monomial, C_mul_monomial, fallingFactorialTransform_monomial,
      Nat.add_sub_add_right, mul_comp, C_comp, mul_left_comm X, falling_shift, pow_succ]
    congr 2
    field_simp

/-- Increasing the order inserts the factor `α+n-k` in coefficient degree `k`. -/
theorem fallingFactorialTransform_succ (α s : ℝ) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    fallingFactorialTransform α s (n + 1) p =
      (C (α + n) - X) * fallingFactorialTransform α s n p +
        X * (fallingFactorialTransform α s n p).comp (X - 1) := by
  have h : fallingFactorialTransform α s (n + 1) p +
      fallingFactorialTransform α s n (X * p.derivative) =
      C (α + n) * fallingFactorialTransform α s n p := by
    rw [← fallingFactorialTransform_C_mul]
    simp only [fallingFactorialTransform, ← basisTransform_add]
    congr 1
    ext k
    simp only [coeff_diagonalOperator, coeff_add, coeff_C_mul, coeff_X_mul_derivative]
    by_cases hk : k ≤ n
    · rw [show n + 1 - k = (n - k) + 1 by lia, ascPochhammer_succ_eval, Nat.cast_sub hk]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_ge hk))]
      ring
  rw [fallingFactorialTransform_X_mul_derivative] at h
  linear_combination h

/-- Multiplication by `1-s X` raises the order and becomes ordinary multiplication. -/
theorem fallingFactorialTransform_one_sub_smul_X {s : ℝ} (hs : s ≠ 0) (α : ℝ)
    {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    fallingFactorialTransform α s (n + 1) ((1 - C s * X) * p) =
      (C (α + n) - X) * fallingFactorialTransform α s n p := by
  have hsub : (1 - C s * X) * p = p + C (-1) * (C s * (X * p)) := by
    simp only [map_neg, map_one]
    ring
  rw [hsub, fallingFactorialTransform_add, fallingFactorialTransform_C_mul,
    fallingFactorialTransform_smul_X hs, fallingFactorialTransform_succ α s hp]
  simp only [map_neg, map_one]
  ring

/-! ## Two-row differential recurrences in the falling-factorial basis -/

namespace FallingFactorialWindow

/-- A two-row differential operator adapted to the weighted falling-factorial
basis. Its scalar coefficients are arbitrary.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
@[expose] def step (scale a b c d : ℝ) (p q : ℝ[X]) : ℝ[X] :=
  C a * ((1 - C scale * X) * (X * p.derivative)) +
    C b * ((1 - C scale * X) * p) + C c * (C scale * (X * p)) +
      C d * ((1 - C scale * X) * ((1 - C scale * X) * q))

/-- The image of `step` under the weighted falling-factorial transform.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
@[expose] def transformedStep (alpha : ℝ) (n : ℕ) (a b c d : ℝ) (p q : ℝ[X]) : ℝ[X] :=
  C a * ((C (alpha + (n : ℝ) + 1) - X) * (X * p - X * p.comp (X - 1))) +
    C b * ((C (alpha + (n : ℝ) + 1) - X) * p) + C c * (X * p.comp (X - 1)) +
      C d * ((C (alpha + (n : ℝ) + 1) - X) * ((C (alpha + (n : ℝ)) - X) * q))

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
theorem theta_degree (p : ℝ[X]) : (X * p.derivative).natDegree ≤ p.natDegree := by
  simpa using natDegree_C_mul_add_affine_mul_derivative_le p 0 0 1

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
theorem factor_degree (scale : ℝ) (p : ℝ[X]) :
    ((1 - C scale * X) * p).natDegree ≤ p.natDegree + 1 := by
  have hlin : (1 - C scale * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact natDegree_mul_le.trans (by lia)

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
theorem step_degree (scale a b c d : ℝ) {n : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) :
    (step scale a b c d p q).natDegree ≤ n + 2 := by
  unfold step
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans
          ((factor_degree scale _).trans (by have := theta_degree p; lia))
      · exact (natDegree_C_mul_le _ _).trans ((factor_degree scale _).trans (by lia))
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_C_mul_le _ _).trans
          (natDegree_mul_le.trans (by rw [natDegree_X]; lia)))
  · exact (natDegree_C_mul_le _ _).trans
      ((factor_degree scale _).trans (by have := factor_degree scale q; lia))

/-- The change of basis is an identity of operators, including the degree
conditions needed when the transform order increases.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
theorem transform_step (alpha scale a b c d : ℝ) (hs : scale ≠ 0)
    {n : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) :
    fallingFactorialTransform alpha scale (n + 2) (step scale a b c d p q) =
      transformedStep alpha n a b c d
        (fallingFactorialTransform alpha scale (n + 1) p)
        (fallingFactorialTransform alpha scale n q) := by
  have htheta := (theta_degree p).trans hp
  have hfactor : ((1 - C scale * X) * q).natDegree ≤ n + 1 :=
    (factor_degree scale q).trans (by lia)
  have hx := fallingFactorialTransform_smul_X hs alpha (n + 1) p
  rw [fallingFactorialTransform_C_mul] at hx
  simp only [step, fallingFactorialTransform_add, fallingFactorialTransform_C_mul]
  rw [fallingFactorialTransform_one_sub_smul_X hs _ htheta,
    fallingFactorialTransform_one_sub_smul_X hs _ hp, hx,
    fallingFactorialTransform_one_sub_smul_X hs _ hfactor,
    fallingFactorialTransform_one_sub_smul_X hs _ hq,
    fallingFactorialTransform_X_mul_derivative]
  simp only [transformedStep, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Rows of a `step` recurrence have degree at most their index.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
theorem row_degree (P : ℕ → ℝ[X]) (scale : ℝ) (a b c d leading : ℕ → ℝ)
    (hleading : ∀ n, leading n ≠ 0)
    (hzero : (P 0).natDegree ≤ 0) (hone : (P 1).natDegree ≤ 1)
    (hrec : ∀ n, C (leading n) * P (n + 2) =
      step scale (a n) (b n) (c n) (d n) (P (n + 1)) (P n))
    (n : ℕ) : (P n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => exact hzero
  | one => exact hone
  | more n h0 h1 =>
      have h := congrArg Polynomial.natDegree (hrec n)
      rw [natDegree_C_mul (hleading n)] at h
      rw [h]
      exact step_degree scale (a n) (b n) (c n) (d n) h1 h0

/-- Equality with a transformed source follows from the entire recurrence and
both initial rows; no finite prefix is used as an identity.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialWindow.lean`). -/
theorem eq_transformed_source (P Q : ℕ → ℝ[X]) (alpha scale : ℝ)
    (a b c d leading : ℕ → ℝ) (hs : scale ≠ 0)
    (hleading : ∀ n, leading n ≠ 0) (hdegree : ∀ n, (P n).natDegree ≤ n)
    (hrec : ∀ n, C (leading n) * P (n + 2) =
      step scale (a n) (b n) (c n) (d n) (P (n + 1)) (P n))
    (hsource : ∀ n, C (leading n) * Q (n + 2) =
      transformedStep alpha n (a n) (b n) (c n) (d n) (Q (n + 1)) (Q n))
    (hzero : fallingFactorialTransform alpha scale 0 (P 0) = Q 0)
    (hone : fallingFactorialTransform alpha scale 1 (P 1) = Q 1)
    (n : ℕ) : fallingFactorialTransform alpha scale n (P n) = Q n := by
  induction n using Nat.twoStepInduction with
  | zero => exact hzero
  | one => exact hone
  | more n h0 h1 =>
      have h := congrArg (fallingFactorialTransform alpha scale (n + 2)) (hrec n)
      rw [fallingFactorialTransform_C_mul,
        transform_step alpha scale (a n) (b n) (c n) (d n) hs
          (hdegree (n + 1)) (hdegree n), h0, h1, ← hsource] at h
      exact mul_left_cancel₀ (C_ne_zero.mpr (hleading n)) h

end FallingFactorialWindow

/-! ## Normalized rising products as transformed sources -/

namespace RisingProductSource

/-- The rising product `(2 X + boundary)_n`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def row (boundary : ℝ) (n : ℕ) : ℝ[X] :=
  (ascPochhammer ℝ n).comp (C 2 * X + C boundary)

/-- The factor added to `row boundary n` in the next row.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def linear (boundary : ℝ) (n : ℕ) : ℝ[X] := C 2 * X + C (boundary + n)

/-- The factor multiplying the backward-shifted row in `row_shift`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def shiftFactor (boundary : ℝ) (n : ℕ) : ℝ[X] := C 2 * X + C (boundary + n - 1)

/-- The two factors removed by a unit backward shift in `row_shift`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def shiftProduct (boundary : ℝ) : ℝ[X] :=
  (C 2 * X + C (boundary - 2)) * (C 2 * X + C (boundary - 1))

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem row_succ (boundary : ℝ) (n : ℕ) :
    row boundary (n + 1) = linear boundary n * row boundary n := by
  simp only [row, linear, ascPochhammer_succ_right, mul_comp, add_comp, X_comp,
    natCast_comp, map_add, map_natCast]
  ring

/-- A unit backward shift removes the first two factors of this rising product.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem row_shift (boundary : ℝ) (n : ℕ) :
    shiftFactor boundary n * (row boundary (n + 1)).comp (X - 1) =
      shiftProduct boundary * row boundary n := by
  have hshift : (C 2 * X + C boundary : ℝ[X]).comp (X - 1) =
      C 2 * X + C (boundary - 2) := by
    apply Polynomial.funext
    intro x
    simp only [add_comp, mul_comp, C_comp, X_comp, eval_add, eval_mul, eval_C, eval_sub,
      eval_X, eval_one]
    ring
  have hnext : (X + 1 : ℝ[X]).comp (C 2 * X + C (boundary - 2)) =
      C 2 * X + C (boundary - 1) := by
    apply Polynomial.funext
    intro x
    simp only [add_comp, X_comp, one_comp, eval_add, eval_mul, eval_C, eval_X, eval_one]
    ring
  have hlast : (X + 1 : ℝ[X]).comp (C 2 * X + C (boundary - 1)) =
      C 2 * X + C boundary := by
    apply Polynomial.funext
    intro x
    simp only [add_comp, X_comp, one_comp, eval_add, eval_mul, eval_C, eval_X, eval_one]
    ring
  calc
    _ = (ascPochhammer ℝ (n + 2)).comp (C 2 * X + C (boundary - 2)) := by
      rw [row, comp_assoc, hshift, ascPochhammer_succ_right (S := ℝ) (n + 1)]
      simp only [shiftFactor, mul_comp, add_comp, X_comp, natCast_comp,
        Nat.cast_add, Nat.cast_one, map_add, map_sub, map_natCast, map_ofNat, map_one, one_comp]
      ring
    _ = _ := by
      rw [ascPochhammer_succ_left (S := ℝ) (n + 1), mul_comp, X_comp, comp_assoc, hnext,
        ascPochhammer_succ_left (S := ℝ) n, mul_comp, X_comp, comp_assoc, hlast]
      dsimp only [shiftProduct, row]
      ring

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem shiftFactor_ne_zero (boundary : ℝ) (n : ℕ) : shiftFactor boundary n ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
  norm_num only [shiftFactor, coeff_add, coeff_C_mul, coeff_X_one,
    mul_one, coeff_C_succ, add_zero, coeff_zero] at hcoeff

/-- The normalization `(alpha)_n / (beta)_n`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def normalization (alpha beta : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval alpha / (ascPochhammer ℝ n).eval beta

/-- The ratio of consecutive normalizations.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def ratio (alpha beta : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + alpha) / ((n : ℝ) + beta)

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem normalization_succ (alpha beta : ℝ) (n : ℕ) :
    normalization alpha beta (n + 1) = normalization alpha beta n * ratio alpha beta n := by
  simp only [normalization, ratio, ascPochhammer_succ_eval, mul_div_mul_comm, add_comm]

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem normalization_pos {alpha beta : ℝ} (ha : 0 < alpha) (hb : 0 < beta) (n : ℕ) :
    0 < normalization alpha beta n :=
  div_pos (ascPochhammer_pos n _ ha) (ascPochhammer_pos n _ hb)

/-- The normalized rising product `((alpha)_n / (beta)_n) (2 X + boundary)_n`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
@[expose] def scaled (alpha beta boundary : ℝ) (n : ℕ) : ℝ[X] :=
  C (normalization alpha beta n) * row boundary n

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem scaled_succ (alpha beta boundary : ℝ) (n : ℕ) :
    scaled alpha beta boundary (n + 1) =
      C (ratio alpha beta n) * linear boundary n * scaled alpha beta boundary n := by
  rw [scaled, normalization_succ, row_succ]
  simp only [scaled, map_mul]
  ring

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem scaled_shift (alpha beta boundary : ℝ) (n : ℕ) :
    shiftFactor boundary n * (scaled alpha beta boundary (n + 1)).comp (X - 1) =
      C (ratio alpha beta n) * shiftProduct boundary * scaled alpha beta boundary n := by
  simp only [scaled, mul_comp, C_comp, normalization_succ, map_mul]
  calc
    _ = C (normalization alpha beta n) * C (ratio alpha beta n) *
        (shiftFactor boundary n * (row boundary (n + 1)).comp (X - 1)) := by ring
    _ = _ := by rw [row_shift]; ring

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem row_properties {boundary : ℝ} (hb : 0 < boundary) (n : ℕ) :
    (row boundary n).natDegree = n ∧ IsPFPolynomial (row boundary n) ∧
      0 < (row boundary n).coeff 0 := by
  induction n with
  | zero =>
      refine ⟨by simp [row], ?_, by simp [row]⟩
      simpa only [row, ascPochhammer_zero, one_comp] using IsPFPolynomial.one
  | succ n ih =>
      have hlin : IsPFPolynomial (linear boundary n) := by
        simpa only [linear, C_0, sub_zero] using
          IsPFPolynomial.C_mul_X_add_C_sub_C
            (a := 2) (d := boundary + (n : ℝ)) (u := 0) (by norm_num) (by positivity) le_rfl
      have hzero : row boundary n ≠ 0 := by
        intro h
        simp [h] at ih
      have hlinzero : linear boundary n ≠ 0 := by
        intro h
        have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
        norm_num [linear] at hc
      rw [row_succ]
      refine ⟨?_, hlin.mul ih.2.1, ?_⟩
      · rw [natDegree_mul hlinzero hzero]
        have hd : (linear boundary n).natDegree = 1 := by
          unfold linear
          rw [natDegree_add_C, natDegree_C_mul_X (2 : ℝ) (by norm_num)]
        rw [hd, ih.1]
        lia
      · simp only [linear, mul_coeff_zero, coeff_add, coeff_X_zero, mul_zero,
          coeff_C_zero, zero_add]
        exact mul_pos (by positivity) ih.2.2

/-- Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowRisingProductSource.lean`). -/
theorem scaled_properties {alpha beta boundary : ℝ}
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < boundary) (n : ℕ) :
    (scaled alpha beta boundary n).natDegree = n ∧
      HasPosLeadingCoeff (scaled alpha beta boundary n) ∧
      (scaled alpha beta boundary n).Splits ∧
      ∀ r ∈ (scaled alpha beta boundary n).roots, r < 0 := by
  have hprops := row_properties hc n
  have hpos := normalization_pos ha hb n
  have hconstant : 0 < (scaled alpha beta boundary n).coeff 0 := by
    rw [scaled, coeff_C_mul]
    exact mul_pos hpos hprops.2.2
  have hnonzero : scaled alpha beta boundary n ≠ 0 := by
    intro h
    simp [h] at hconstant
  have hpf : IsPFPolynomial (scaled alpha beta boundary n) := hprops.2.1.const_mul hpos
  refine ⟨?_, hpf.hasNonnegCoeffs.pos_leadingCoeff hnonzero,
    (hpf.ne_zero_and_splits hnonzero).2,
    roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hpf.hasNonnegCoeffs hconstant.ne'⟩
  rw [scaled, natDegree_C_mul hpos.ne', hprops.1]

end RisingProductSource

/-! ## Recurrences that transform onto normalized rising products -/

namespace FallingFactorialPochhammer

open FallingFactorialWindow RisingProductSource

/-- The first transformed row for the normalized rising-product family.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialPochhammer.lean`). -/
theorem initial_one {parameter boundary scale : ℝ} (hp : 0 < parameter)
    (hb : 0 < boundary) (hs : 0 < scale) :
    fallingFactorialTransform parameter scale 1
        (1 + C (2 * parameter / boundary * scale) * X) =
      scaled parameter boundary boundary 1 := by
  have hx : fallingFactorialTransform parameter scale 1
      (C (2 * parameter / boundary * scale) * X) = C (2 * parameter / boundary) * X := by
    have h := fallingFactorialTransform_smul_X hs.ne' parameter 0 (C (2 * parameter / boundary))
    rw [fallingFactorialTransform_C] at h
    rw [show C (2 * parameter / boundary * scale) * X =
      C scale * (X * C (2 * parameter / boundary)) by rw [C_mul]; ring, X_mul_C]
    generalize 2 * parameter / boundary = c at h ⊢
    simpa only [zero_add, ascPochhammer_zero, eval_one, one_mul, C_comp, X_mul_C] using h
  change fallingFactorialTransform parameter scale 1
    (C 1 + C (2 * parameter / boundary * scale) * X) = _
  rw [fallingFactorialTransform_add, fallingFactorialTransform_C, hx]
  apply Polynomial.funext
  intro x
  norm_num [scaled, normalization, row, ascPochhammer_succ_right]
  field_simp [hp.ne', hb.ne']
  ring

/-- The complete algebraic condition for a transformed two-row operator to
preserve the normalized rising-factorial source.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialPochhammer.lean`). -/
@[expose] def residual (alpha beta boundary transformParameter : ℝ) (n : ℕ)
    (a b c d leading : ℝ) : ℝ[X] :=
  let k := C (transformParameter + (n : ℝ) + 1) - X
  let j := C (transformParameter + (n : ℝ)) - X
  let m := shiftFactor boundary n
  let l := linear boundary n
  let l1 := linear boundary (n + 1)
  let h := shiftProduct boundary
  let r := C (ratio alpha beta n)
  let r1 := C (ratio alpha beta (n + 1))
  C leading * r1 * r * l1 * l * m -
    C a * (k * (X * r * l * m - X * r * h)) -
    C b * (k * r * l * m) - C c * (X * r * h) - C d * (k * j * m)

private theorem cleared_step
    (p q r u a b c d leading ratio0 ratio1 k j m l l1 h : ℝ[X])
    (hm : m ≠ 0) (hq : q = ratio0 * l * p) (hr : r = ratio1 * l1 * q)
    (hu : m * u = ratio0 * h * p)
    (hresidual : leading * ratio1 * ratio0 * l1 * l * m -
      a * (k * (X * ratio0 * l * m - X * ratio0 * h)) -
      b * (k * ratio0 * l * m) - c * (X * ratio0 * h) - d * (k * j * m) = 0) :
    leading * r = a * (k * (X * q - X * u)) + b * (k * q) + c * (X * u) +
      d * (k * (j * p)) := by
  apply mul_left_cancel₀ hm
  rw [hr, hq]
  linear_combination p * hresidual + (a * k * X - c * X) * hu

/-- A vanishing residual makes the normalized rising products satisfy the transformed
recurrence.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialPochhammer.lean`). -/
theorem source_recurrence (alpha beta boundary transformParameter : ℝ) (n : ℕ)
    (a b c d leading : ℝ)
    (h : residual alpha beta boundary transformParameter n a b c d leading = 0) :
    C leading * scaled alpha beta boundary (n + 2) =
      transformedStep transformParameter n a b c d
        (scaled alpha beta boundary (n + 1)) (scaled alpha beta boundary n) :=
  cleared_step
    (scaled alpha beta boundary n) (scaled alpha beta boundary (n + 1))
    (scaled alpha beta boundary (n + 2)) ((scaled alpha beta boundary (n + 1)).comp (X - 1))
    (C a) (C b) (C c) (C d) (C leading) (C (ratio alpha beta n))
    (C (ratio alpha beta (n + 1)))
    (C (transformParameter + (n : ℝ) + 1) - X) (C (transformParameter + (n : ℝ)) - X)
    (shiftFactor boundary n) (linear boundary n) (linear boundary (n + 1))
    (shiftProduct boundary) (shiftFactor_ne_zero boundary n)
    (scaled_succ alpha beta boundary n) (scaled_succ alpha beta boundary (n + 1))
    (scaled_shift alpha beta boundary n) h

/-- This certificate requires the original all-index recurrence and all-index
algebraic residual, as well as both transformed initial rows.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowFallingFactorialPochhammer.lean`). -/
theorem splits_of_recurrence (P : ℕ → ℝ[X])
    (alpha beta boundary transformParameter scale : ℝ)
    (a b c d leading : ℕ → ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) (hboundary : 0 < boundary)
    (hparameter : 0 < transformParameter) (hscale : 0 < scale)
    (hleading : ∀ n, leading n ≠ 0)
    (hdegreeZero : (P 0).natDegree ≤ 0) (hdegreeOne : (P 1).natDegree ≤ 1)
    (hzero : fallingFactorialTransform transformParameter scale 0 (P 0) =
      scaled alpha beta boundary 0)
    (hone : fallingFactorialTransform transformParameter scale 1 (P 1) =
      scaled alpha beta boundary 1)
    (hrec : ∀ n, C (leading n) * P (n + 2) =
      step scale (a n) (b n) (c n) (d n) (P (n + 1)) (P n))
    (hresidual : ∀ n, residual alpha beta boundary transformParameter n
      (a n) (b n) (c n) (d n) (leading n) = 0)
    (n : ℕ) : (P n).Splits := by
  have hdegree := row_degree P scale a b c d leading hleading hdegreeZero hdegreeOne hrec
  have heq := eq_transformed_source P (scaled alpha beta boundary) transformParameter scale
    a b c d leading hscale.ne' hleading hdegree hrec
    (fun k => source_recurrence alpha beta boundary transformParameter k
      (a k) (b k) (c k) (d k) (leading k) (hresidual k)) hzero hone
  obtain ⟨hd, hlc, hsp, hr⟩ := scaled_properties ha hb hboundary n
  rw [← heq n] at hd hlc hsp hr
  exact (fallingFactorialTransform_negative_roots hparameter hscale
    (hdegree n) hd hlc hsp hr).2.2.1

end FallingFactorialPochhammer

end RealRooted
