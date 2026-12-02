module

public import RealRooted.Hermite.Gaussian
import Mathlib.Tactic

/-!
# Gaussian contraction of the limiting bipartite exponent

Applying the algebraic Gaussian functional to `exp((z + cu)Y + bY²)` adds
`c²s` to the quadratic parameter. In the bipartite block limit we use `s = -1/2`,
`c = -d` and `b = -b₀/a`, giving variance `d² + 2b₀/a`.
Source: unpublished proof of RealRooted #2683,
https://github.com/PerAlexandersson/RealRooted/issues/2646#issuecomment-7304912667.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.BipartiteClustering

private theorem hermiteHomogeneousPoly_comp (b : ℂ) (A : ℂ[X]) (n : ℕ) :
    (hermiteHomogeneousPoly b n).comp A = hermiteHomogeneous A (C b) n := by
  simpa only [hermiteHomogeneousPoly, coe_compRingHom_apply, X_comp, C_comp] using
    map_hermiteHomogeneous (compRingHom A) X (C b) n

private theorem derivative_hermiteHomogeneous_affine (z c b : ℂ) (n : ℕ) :
    (hermiteHomogeneous (C z + C c * X) (C b) (n + 1)).derivative =
      C ((n + 1 : ℕ) * c) * hermiteHomogeneous (C z + C c * X) (C b) n := by
  rw [← hermiteHomogeneousPoly_comp, derivative_comp, derivative_hermiteHomogeneousPoly]
  simp only [mul_comp, natCast_comp, hermiteHomogeneousPoly_comp, derivative_add,
    derivative_C, derivative_mul, zero_mul, derivative_X, mul_one, zero_add,
    map_mul, map_natCast]
  ring

/-- Gaussian contraction of an affine homogeneous Hermite polynomial adds its
Gaussian quadratic contribution to the original quadratic parameter. -/
theorem gaussianEval_hermiteHomogeneous_affine (s z c b : ℂ) (n : ℕ) :
    gaussianEval s (hermiteHomogeneous (C z + C c * X) (C b) n) =
      hermiteHomogeneous z (b + c ^ 2 * s) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    have he : hermiteHomogeneous (C z + C c * X) (C b) (n + 2) =
        C z * hermiteHomogeneous (C z + C c * X) (C b) (n + 1) +
          C c * (X * hermiteHomogeneous (C z + C c * X) (C b) (n + 1)) +
            C (2 * (n + 1 : ℕ) * b) *
              hermiteHomogeneous (C z + C c * X) (C b) n := by
      rw [hermiteHomogeneous_add_two]
      simp only [map_mul, map_ofNat, map_natCast]
      ring
    rw [he, gaussianEval_add, gaussianEval_add, gaussianEval_C_mul, gaussianEval_C_mul,
      gaussianEval_C_mul, gaussianEval_X_mul, derivative_hermiteHomogeneous_affine,
      gaussianEval_C_mul, ih, ih', hermiteHomogeneous_add_two]
    ring

/-- The limiting functional produces exactly the variance prescribed by the cap-model
Hermite theorem, with no positivity assumption needed for this algebraic identity. -/
theorem gaussianEval_hermiteHomogeneous_variance (a b d z : ℂ) (n : ℕ) :
    gaussianEval (-1 / 2)
        (hermiteHomogeneous (C z - C d * X) (C (-b / a)) n) =
      hermiteHomogeneous z (-(d ^ 2 + 2 * b / a) / 2) n := by
  have he : -b / a + (-d) ^ 2 * (-1 / 2 : ℂ) = -(d ^ 2 + 2 * b / a) / 2 := by
    ring
  simpa only [map_neg, neg_mul, ← sub_eq_add_neg, he] using
    gaussianEval_hermiteHomogeneous_affine (-1 / 2) z (-d) (-b / a) n

end RealRooted.BipartiteClustering
