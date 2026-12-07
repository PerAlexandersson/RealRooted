module

public import RealRooted.CombinatorialExamples.PoweredTriangular
public import RealRooted.CombinatorialExamples.SuperEulerian
public import RealRooted.SamePhaseStability
import RealRooted.MultivariateStability.EulerOperators
import RealRooted.MultiplierSequence.FiniteHypergeometric
import RealRooted.MultiplierSequence.FiniteQuadratic
import RealRooted.MultiplierSequence.Laguerre
import RealRooted.MultivariateStability.SamePhase
import RealRooted.SamePhaseStability.Nonnegative
import RealRooted.FiniteFreeRootCount
import RealRooted.MultivariateStability.Diagonal

/-!
# Stable cross-step refinements of the powered Eulerian recurrence

This module proves Theorem C(i), apart from its probabilistic interpretation, of U. Shankar,
*Multivariate stability of powered triangular recurrences and parametrised Eulerian polynomials*,
arXiv:2609.15651. With `m = n - 1`, variable `i : Fin m` represents the paper's `z_(i+2)`.
The normalized refinement is defined by the balanced recurrence and the unnormalized refinement
by the original last-step recurrence. Their diagonal is identified with the existing
`SuperEulerian.superEulerian` family.
-/

@[expose] public section

noncomputable section

open _root_.MvPolynomial

namespace RealRooted.PoweredTriangular

/-- The outgoing north weight of the powered Eulerian recurrence. -/
def eulerianNorth (_m j : ℕ) : ℝ := (j : ℝ) + 1

/-- The outgoing cross weight, with the endpoint-rank shift already included. -/
def eulerianCross (m j : ℕ) : ℝ := (m : ℝ) + 1 - j

/-- The Eulerian coefficient pair `c(n,k) = k + 1`, `d(n,k) = n - k`, initialized at `(0,1)`. -/
def eulerianParameters : AffineParameters where
  alpha := 0
  beta := 1
  gamma := 1
  alpha' := 1
  beta' := -1
  gamma' := 0
  initialHeight := 1
  initialRank := 0

/-- The affine Eulerian north weight agrees with the specialization used here. -/
@[simp] theorem eulerianParameters_north (m j : ℕ) :
    eulerianParameters.north m j = eulerianNorth m j := by
  simp [eulerianParameters, AffineParameters.north, AffineParameters.northWeight, eulerianNorth]

/-- The affine Eulerian cross weight agrees with the specialization used here. -/
@[simp] theorem eulerianParameters_cross (m j : ℕ) :
    eulerianParameters.cross m j = eulerianCross m j := by
  dsimp [eulerianParameters, AffineParameters.cross, AffineParameters.crossWeight, eulerianCross]
  push_cast
  ring

/-- The balanced Eulerian transition multiplier. -/
def eulerianTransition (m j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * ((m : ℝ) + 1 - j) / ((m : ℝ) + 1)

/-- The powered Eulerian cross-step refinement `F_(m+1,ℓ)`. -/
def eulerianCrossStep (ℓ m : ℕ) : MvPolynomial (Fin m) ℝ :=
  crossStep eulerianNorth eulerianCross ℓ m

/-- The normalized powered Eulerian cross-step refinement `P_(m+1,ℓ)`. -/
def eulerianNormalizedCrossStep (ℓ m : ℕ) : MvPolynomial (Fin m) ℝ :=
  balanced eulerianTransition ℓ m

/-- The balanced Eulerian multiplier is positive on every accessible degree. -/
theorem eulerianTransition_pos (m j : ℕ) (hj : j ≤ m) :
    0 < eulerianTransition m j := by
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  unfold eulerianTransition
  exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)

/-- Every natural power of the balanced Eulerian multiplier has a PF Jensen polynomial. -/
theorem isPFPolynomial_jensenPolynomial_eulerianTransition (ℓ m : ℕ) :
    IsPFPolynomial (jensenPolynomial m (fun j => eulerianTransition m j ^ ℓ)) := by
  have hleft : IsFinitePFMultiplierSequence m (fun j => (j : ℝ) + 1) :=
    (isPFMultiplierSequence_natCast_add (r := 1) zero_le_one).finite m
  have hright : IsFinitePFMultiplierSequence m (fun j => (m : ℝ) + 1 - j) :=
    isFinitePFMultiplierSequence_iff_jensen_isPF.mpr
      (isPFPolynomial_jensenPolynomial_sub_natCast
        (d := m) (D := (m : ℝ) + 1) (by linarith))
  have hscale : IsFinitePFMultiplierSequence m (fun _ => ((m : ℝ) + 1)⁻¹) :=
    isFinitePFMultiplierSequence_const_sequence (by positivity)
  have hprod : IsFinitePFMultiplierSequence m
      (fun j => ((j : ℝ) + 1) * ((m : ℝ) + 1 - j)) :=
    IsFinitePFMultiplierSequence.mul hleft hright
  have hscaled : IsFinitePFMultiplierSequence m
      (fun j => ((j : ℝ) + 1) * ((m : ℝ) + 1 - j) * ((m : ℝ) + 1)⁻¹) :=
    IsFinitePFMultiplierSequence.mul hprod hscale
  have hpow : IsFinitePFMultiplierSequence m
      (fun j => (((j : ℝ) + 1) * ((m : ℝ) + 1 - j) * ((m : ℝ) + 1)⁻¹) ^ ℓ) :=
    IsFinitePFMultiplierSequence.pow hscaled ℓ
  simpa only [eulerianTransition, div_eq_mul_inv] using
    isPFPolynomial_jensenPolynomial_of_finitePFMultiplierSequence hpow

/-- The first of the two balancing identities, in binomial normalization. -/
private theorem choose_mul_eulerianTransition (m j : ℕ) (hj : j ≤ m) :
    ((m + 1).choose j : ℝ) * eulerianTransition m j =
      eulerianNorth m j * (m.choose j : ℝ) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq m j)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by lia : j ≤ m + 1), Nat.cast_add, Nat.cast_one] at hc
  unfold eulerianTransition eulerianNorth
  have hden : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination -hc

/-- The second balancing identity includes the increased rank of a cross step. -/
private theorem choose_succ_mul_eulerianTransition (m j : ℕ) :
    ((m + 1).choose (j + 1) : ℝ) * eulerianTransition m j =
      eulerianCross m j * (m.choose j : ℝ) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_one_mul_choose_eq m j)
  push_cast at hc
  unfold eulerianTransition eulerianCross
  have hden : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination -((m : ℝ) + 1 - j) * hc

/-- Restoring each degree by `choose(m,j)^ℓ` gives the original cross-step refinement. -/
theorem homogeneousDiagonal_eulerianNormalizedCrossStep (ℓ m : ℕ) :
    homogeneousDiagonal (fun j => (m.choose j : ℝ) ^ ℓ)
      (eulerianNormalizedCrossStep ℓ m) = eulerianCrossStep ℓ m := by
  exact homogeneousDiagonal_balanced_eq_crossStep eulerianNorth eulerianCross
    eulerianTransition (fun m j => (m.choose j : ℝ)) ℓ (by simp)
    choose_mul_eulerianTransition (fun m j _ => choose_succ_mul_eulerianTransition m j) m

/-- The normalized Eulerian refinement has nonnegative coefficients. -/
theorem hasNonnegCoeffs_eulerianNormalizedCrossStep (ℓ m : ℕ) :
    (eulerianNormalizedCrossStep ℓ m).HasNonnegCoeffs :=
  hasNonnegCoeffs_balanced _ ℓ (fun m j hj => (eulerianTransition_pos m j hj).le) m

/-- The normalized cross-step refinement is real stable for every natural exponent. -/
theorem mvRealStable_eulerianNormalizedCrossStep (ℓ m : ℕ) :
    MvRealStable (eulerianNormalizedCrossStep ℓ m) :=
  mvRealStable_balanced _ ℓ eulerianTransition_pos
    (isPFPolynomial_jensenPolynomial_eulerianTransition ℓ) m

/-- The Eulerian cross-step refinement has nonnegative coefficients. -/
theorem hasNonnegCoeffs_eulerianCrossStep (ℓ m : ℕ) :
    (eulerianCrossStep ℓ m).HasNonnegCoeffs := by
  rw [← homogeneousDiagonal_eulerianNormalizedCrossStep]
  exact (hasNonnegCoeffs_eulerianNormalizedCrossStep ℓ m).homogeneousDiagonal
    fun j => by positivity

/-- The original powered Eulerian cross-step refinement is real stable.
This is the multivariate assertion of Shankar's Theorem C(i). -/
theorem mvRealStable_eulerianCrossStep (ℓ m : ℕ) :
    MvRealStable (eulerianCrossStep ℓ m) := by
  rw [← homogeneousDiagonal_eulerianNormalizedCrossStep]
  apply (mvRealStable_eulerianNormalizedCrossStep ℓ m).homogeneousDiagonal
    (hasNonnegCoeffs_eulerianNormalizedCrossStep ℓ m)
    (totalDegree_balanced_le _ ℓ m)
  · exact isPFPolynomial_jensenPolynomial_of_finitePFMultiplierSequence
      (IsFinitePFMultiplierSequence.pow ((isPFMultiplierSequence_choose m).finite m) ℓ)
  · intro j hj
    exact (pow_pos (by exact_mod_cast Nat.choose_pos hj : (0 : ℝ) < m.choose j) ℓ).ne'

/-- Positive diagonal specializations of `F` split over the reals and are nonzero. -/
theorem commonPhaseRestriction_eulerianCrossStep_splits (ℓ m : ℕ)
    (wt : Fin m → ℝ) (hwt : ∀ i, 0 < wt i) :
    (commonPhaseRestriction wt (eulerianCrossStep ℓ m)).Splits ∧
      commonPhaseRestriction wt (eulerianCrossStep ℓ m) ≠ 0 :=
  (mvRealStable_eulerianCrossStep ℓ m).commonPhaseRestriction_splits_ne_zero_of_pos wt hwt

/-- The diagonal of the cross-step refinement is the existing super-Eulerian polynomial.
Thus no second univariate powered Eulerian family is introduced. -/
theorem diagonal_eulerianCrossStep (ℓ m : ℕ) :
    MvPolynomial.diagonal (eulerianCrossStep ℓ m) =
      SuperEulerian.superEulerian ℓ (m + 1) := by
  induction m with
  | zero =>
      ext j
      cases j <;> simp [eulerianCrossStep, crossStep, SuperEulerian.coeff_superEulerian,
        SuperEulerian.superEulerianNumber, Polynomial.coeff_one]
  | succ m ih =>
      change MvPolynomial.diagonal
        (rename Fin.castSucc
            (homogeneousDiagonal (fun j => eulerianNorth m j ^ ℓ)
              (eulerianCrossStep ℓ m)) + X (Fin.last m) *
          rename Fin.castSucc
            (homogeneousDiagonal (fun j => eulerianCross m j ^ ℓ)
              (eulerianCrossStep ℓ m))) = _
      rw [diagonal_add, diagonal_mul, diagonal_X, diagonal_rename, diagonal_rename,
        diagonal_homogeneousDiagonal, diagonal_homogeneousDiagonal, ih]
      ext j
      cases j with
      | zero =>
          simp only [Polynomial.coeff_add, coeff_diagonalOperator,
            Polynomial.coeff_X_mul_zero, eulerianNorth, Nat.cast_zero, zero_add,
            one_pow, one_mul, add_zero, SuperEulerian.coeff_superEulerian,
            SuperEulerian.superEulerianNumber_succ_succ_zero]
      | succ j =>
          rw [Polynomial.coeff_add, coeff_diagonalOperator, Polynomial.coeff_X_mul,
            coeff_diagonalOperator, SuperEulerian.coeff_superEulerian,
            SuperEulerian.coeff_superEulerian, SuperEulerian.coeff_superEulerian,
            SuperEulerian.superEulerianNumber_succ_succ_succ]
          by_cases hj : j ≤ m + 1
          · push_cast [Nat.cast_sub hj]
            simp only [eulerianNorth, eulerianCross, Nat.cast_add, Nat.cast_one]
            ring
          · rw [SuperEulerian.superEulerianNumber_eq_zero_of_le ℓ (m + 1) j (by lia),
              SuperEulerian.superEulerianNumber_eq_zero_of_le ℓ (m + 1) (j + 1) (by lia)]
            simp

/-- The shifted row API agrees with the existing super-Eulerian polynomial. -/
theorem rowPolynomial_eulerian (ℓ m : ℕ) :
    rowPolynomial eulerianNorth eulerianCross ℓ m = SuperEulerian.superEulerian ℓ (m + 1) := by
  rw [← diagonal_crossStep]
  exact diagonal_eulerianCrossStep ℓ m

/-- The specialized affine triangle is the existing super-Eulerian number triangle. -/
theorem entry_eulerian (ℓ m j : ℕ) :
    entry eulerianNorth eulerianCross ℓ m j =
      (SuperEulerian.superEulerianNumber ℓ (m + 1) j : ℝ) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff j) (rowPolynomial_eulerian ℓ m)
  simpa only [coeff_rowPolynomial, SuperEulerian.coeff_superEulerian] using h

/-- The cross-step refinement has constant coefficient one. -/
theorem coeff_zero_eulerianCrossStep (ℓ m : ℕ) :
    (eulerianCrossStep ℓ m).coeff 0 = 1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval 0) (diagonal_eulerianCrossStep ℓ m)
  simpa only [eval_diagonal, MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq,
    ← Polynomial.coeff_zero_eq_eval_zero, SuperEulerian.coeff_superEulerian,
    SuperEulerian.superEulerianNumber_succ_zero, Nat.cast_one] using h

/-- Positive diagonal specializations of `F` have only negative real zeros. -/
theorem commonPhaseRestriction_eulerianCrossStep_roots (ℓ m : ℕ)
    (wt : Fin m → ℝ) (hwt : ∀ i, 0 < wt i) :
    (commonPhaseRestriction wt (eulerianCrossStep ℓ m)).Splits ∧
      ∀ r ∈ (commonPhaseRestriction wt (eulerianCrossStep ℓ m)).roots, r < 0 := by
  have hs := commonPhaseRestriction_eulerianCrossStep_splits ℓ m wt hwt
  have hpf := IsPFPolynomial.of_realRooted_nonneg
    (commonPhaseRestriction_hasNonnegCoeffs (hasNonnegCoeffs_eulerianCrossStep ℓ m)
      wt (fun i => (hwt i).le)) hs.1
  refine ⟨hs.1, hpf.roots_neg_of_coeff_zero_ne ?_⟩
  rw [Polynomial.coeff_zero_eq_eval_zero, commonPhaseRestriction_eval]
  simpa only [mul_zero, MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq,
    coeff_zero_eulerianCrossStep] using
    (one_ne_zero : (1 : ℝ) ≠ 0)

/-- The normalized cross-step refinement also has constant coefficient one. -/
theorem coeff_zero_eulerianNormalizedCrossStep (ℓ m : ℕ) :
    (eulerianNormalizedCrossStep ℓ m).coeff 0 = 1 := by
  have h := congrArg (fun P : MvPolynomial (Fin m) ℝ => P.coeff 0)
    (homogeneousDiagonal_eulerianNormalizedCrossStep ℓ m)
  simpa only [coeff_homogeneousDiagonal, map_zero, Nat.choose_zero_right, Nat.cast_one,
    one_pow, one_mul, coeff_zero_eulerianCrossStep] using h

/-- The normalized diagonal has only negative real zeros, as asserted in Theorem C(i). -/
theorem diagonal_eulerianNormalizedCrossStep_roots (ℓ m : ℕ) :
    (MvPolynomial.diagonal (eulerianNormalizedCrossStep ℓ m)).Splits ∧
      ∀ r ∈ (MvPolynomial.diagonal (eulerianNormalizedCrossStep ℓ m)).roots, r < 0 := by
  have hs := (mvRealStable_eulerianNormalizedCrossStep ℓ m).diagonal_splits
  have hnn : HasNonnegCoeffs (MvPolynomial.diagonal (eulerianNormalizedCrossStep ℓ m)) := by
    rw [← commonPhaseRestriction_one_eq_diagonal]
    exact commonPhaseRestriction_hasNonnegCoeffs
      (hasNonnegCoeffs_eulerianNormalizedCrossStep ℓ m) (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨hs, (IsPFPolynomial.of_realRooted_nonneg hnn hs).roots_neg_of_coeff_zero_ne ?_⟩
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_diagonal, MvPolynomial.eval_zero',
    MvPolynomial.constantCoeff_eq, coeff_zero_eulerianNormalizedCrossStep]
  exact one_ne_zero

end RealRooted.PoweredTriangular
