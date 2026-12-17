module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Root windows of linear and quadratic endpoint seeds

Coefficient conditions that place the roots of a linear or quadratic polynomial in an open interval
`(-c, 0)`, as required of the first row in `RealRooted.MaWang.affineEndpointSequence`.

Ported from `RowAffineEndpoint` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

public section

open Polynomial

namespace RealRooted.MaWang

/-- The root of a linear polynomial with positive coefficients that is positive at `-c` after a
sign change lies in `(-c, 0)`. -/
theorem roots_linear_mem_Ioo {b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hc : d < b * c) :
    ∀ z ∈ (C d + C b * X : ℝ[X]).roots, -c < z ∧ z < 0 := by
  intro z hz
  have hroot := isRoot_of_mem_roots hz
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_X] at hroot
  constructor <;> nlinarith

/-- The roots of a quadratic polynomial with nonnegative coefficients and positive constant term
lie in `(-c, 0)` if the polynomial is positive at `-c` and its derivative is nonpositive there. -/
theorem roots_quadratic_mem_Ioo {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (hboundary : 0 < a * c ^ 2 - b * c + d) (hslope : b ≤ 2 * a * c) :
    ∀ z ∈ (C d + C b * X + C a * X ^ 2 : ℝ[X]).roots, -c < z ∧ z < 0 := by
  intro z hz
  have hroot := isRoot_of_mem_roots hz
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_X, eval_pow] at hroot
  constructor
  · by_contra! h
    have hlinear : a * z + b - a * c ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h ha]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show z + c ≤ 0 by linarith) hlinear]
  · by_contra! h
    nlinarith [mul_nonneg ha (sq_nonneg z), mul_nonneg hb h]

end RealRooted.MaWang
