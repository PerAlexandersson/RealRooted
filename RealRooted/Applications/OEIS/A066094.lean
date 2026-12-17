module

public import RealRooted.CombinatorialExamples.TypeDEulerianFormula
import RealRooted.SymmetricDecomposition.FPolynomial
import Mathlib.Tactic

/-!
# Type D Eulerian polynomials and type D permutohedra (OEIS A066094 and A145902)

OEIS A066094 defines the type D Eulerian triangle by the exponential generating function
(P. Bala)

`((1 - x) exp (z (1 - x)) - z x (1 - x) exp (2 z (1 - x))) / (1 - x exp (2 z (1 - x)))`.

We show that this series is the generating function `TypeDEulerian.egf` of the polynomials
`TypeDEulerian.polynomial`, whose real-rootedness and consecutive interlacing are proved in
`RealRooted.CombinatorialExamples.TypeDEulerianInterlacing`. Hence every row of A066094 from
row `2` on has only real roots (Brenti's conjecture, proved by Savage and Visontai,
*The s-Eulerian polynomials have only real roots*, Trans. Amer. Math. Soc. 367 (2015)).
The OEIS rows `0` and `1` are conventions outside the generating function.

The rows of A145902 are the `f`-vectors of the simplicial complexes dual to the type D
permutohedra, that is, the `f`-polynomial transforms `∑ h_k X ^ k (1 + X) ^ (n - k)` of the rows
of A066094. They have only real roots as well.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A066094

open RealRooted.TypeDEulerian

/-- `exp (c z)` as a power series over `ℝ[X]`. -/
abbrev expSeries (c : ℝ[X]) : PowerSeries ℝ[X] :=
  PowerSeries.rescale c (PowerSeries.exp ℝ[X])

/-- Bala's identity for the generating function `G` of A066094, with the denominator cleared. -/
def IsBalaSeries (G : PowerSeries ℝ[X]) : Prop :=
  (1 - PowerSeries.C X * expSeries (2 * (1 - X))) * G =
    PowerSeries.C (1 - X) * expSeries (1 - X) -
      PowerSeries.X * PowerSeries.C (X * (1 - X)) * expSeries (2 * (1 - X))

/-- The type D Eulerian generating function satisfies Bala's identity. -/
theorem isBalaSeries_egf : IsBalaSeries egf := by
  have h := egf_mul
  unfold IsBalaSeries expSeries
  have hwu : PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X]) *
      PowerSeries.rescale (1 - X) (PowerSeries.exp ℝ[X]) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, show X - 1 + (1 - X) = (0 : ℝ[X]) by ring,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]
  have hww : PowerSeries.rescale (2 * (X - 1)) (PowerSeries.exp ℝ[X]) =
      PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X]) *
        PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X]) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, two_mul]
  have huu : PowerSeries.rescale (2 * (1 - X)) (PowerSeries.exp ℝ[X]) =
      PowerSeries.rescale (1 - X) (PowerSeries.exp ℝ[X]) *
        PowerSeries.rescale (1 - X) (PowerSeries.exp ℝ[X]) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, two_mul]
  rw [hww] at h
  rw [huu]
  set w := PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X])
  set u := PowerSeries.rescale (1 - X) (PowerSeries.exp ℝ[X])
  simp only [map_sub, map_one, map_mul] at h ⊢
  linear_combination (-(u * u)) * h +
    (-(egf * (w * u + 1)) - (PowerSeries.C X - 1) * u) * hwu

/-- Bala's identity determines the generating function. -/
theorem eq_egf_of_isBalaSeries {G : PowerSeries ℝ[X]} (hG : IsBalaSeries G) : G = egf := by
  refine mul_left_cancel₀ (fun h0 => ?_) (hG.trans isBalaSeries_egf.symm)
  have h := congrArg PowerSeries.constantCoeff h0
  simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, expSeries,
    constantCoeff_rescale_exp, mul_one, map_zero] at h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- **A066094.** Every coefficient of a series with Bala's identity is `D n / n!`, so every row of
the type D Eulerian triangle has only real roots. -/
theorem splits_of_isBalaSeries {G : PowerSeries ℝ[X]} (hG : IsBalaSeries G) (n : ℕ) :
    PowerSeries.coeff n G = C ((n.factorial : ℝ)⁻¹) * polynomial n ∧
      (C (n.factorial : ℝ) * PowerSeries.coeff n G).Splits := by
  have hc : PowerSeries.coeff n G = C ((n.factorial : ℝ)⁻¹) * polynomial n := by
    rw [eq_egf_of_isBalaSeries hG, egf, PowerSeries.coeff_mk]
  refine ⟨hc, ?_⟩
  rw [hc, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (by positivity), C_1, one_mul]
  exact polynomial_splits n

/-- The rows of A145902: `f`-vectors of the duals of the type D permutohedra. -/
def typeDPermutohedronFPolynomial (n : ℕ) : ℝ[X] :=
  fPolynomial n (polynomial n)

/-- **A145902.** The `f`-polynomials of the type D permutohedra have only real roots. -/
theorem typeDPermutohedronFPolynomial_splits (n : ℕ) :
    (typeDPermutohedronFPolynomial n).Splits :=
  splits_fPolynomial (natDegree_polynomial_le n) (polynomial_splits n)

/-- Row `3` of A145902. -/
example : typeDPermutohedronFPolynomial 3 = 1 + 14 * X + 36 * X ^ 2 + 24 * X ^ 3 := by
  rw [typeDPermutohedronFPolynomial, polynomial_three]
  simp [fPolynomial, Finset.sum_range_succ, coeff_X, coeff_one, C_ofNat]
  ring

end RealRooted.Applications.OEIS.A066094
