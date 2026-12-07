module

public import RealRooted.MultivariateStability.HomogeneousMultiplier
import RealRooted.MultiplierSequence.Laguerre
import RealRooted.MultiplierSequence.FiniteQuadratic

/-!
# Stability of total Euler operators

These are the two operators in Lemma `stab:euler-operators` of U. Shankar,
*Multivariate stability of powered triangular recurrences and parametrised Eulerian polynomials*,
arXiv:2609.15651. The scalar in the complementary operator can be real and can equal the degree.
-/

public section

noncomputable section

open _root_.MvPolynomial

namespace RealRooted

/-- The complementary affine multiplier is finite PF even at the degree boundary. -/
theorem isPFPolynomial_jensenPolynomial_sub_natCast {d : ℕ} {D : ℝ}
    (hD : (d : ℝ) ≤ D) :
    IsPFPolynomial (jensenPolynomial d (fun j => D - j)) := by
  have hJ := isPFPolynomial_jensenPolynomial_of_PFMultiplierSequence
    (isPFMultiplierSequence_natCast_add (sub_nonneg.mpr hD)) d
  have heq : jensenPolynomial d (fun j => D - (j : ℝ)) =
      jensenPolynomial d (fun j => ((d - j : ℕ) : ℝ) + (D - d)) := by
    ext j
    rw [coeff_jensenPolynomial, coeff_jensenPolynomial]
    by_cases hj : j ≤ d
    · rw [ite_eq_left hj, ite_eq_left hj, Nat.cast_sub hj]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]
  rw [heq, jensenPolynomial_complement d (fun j => (j : ℝ) + (D - d))]
  exact hJ.reciprocalShift (natDegree_jensenPolynomial_le _ _)

/-- The shifted total Euler operator is a homogeneous diagonal action. -/
theorem eulerOperator_add_C_mul_eq_homogeneousDiagonal {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (a : ℝ) :
    eulerOperator P + C a * P = homogeneousDiagonal (fun j => (j : ℝ) + a) P := by
  rw [eulerOperator_eq_homogeneousDiagonal]
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_homogeneousDiagonal, coeff_C_mul]
  ring

/-- The complementary total Euler operator is a homogeneous diagonal action. -/
theorem C_mul_sub_eulerOperator_eq_homogeneousDiagonal {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (D : ℝ) :
    C D * P - eulerOperator P = homogeneousDiagonal (fun j => D - j) P := by
  rw [eulerOperator_eq_homogeneousDiagonal]
  ext m
  simp only [coeff_sub, coeff_homogeneousDiagonal, coeff_C_mul]
  ring

/-- Positive shifts of the total Euler operator preserve nonnegative real stability. -/
theorem MvRealStable.eulerOperator_add_C_mul {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {a : ℝ} (ha : 0 < a) :
    MvRealStable (eulerOperator P + C a * P) ∧
      (eulerOperator P + C a * P).HasNonnegCoeffs := by
  rw [eulerOperator_add_C_mul_eq_homogeneousDiagonal]
  exact ⟨hP.homogeneousDiagonal hnn le_rfl
    (isPFPolynomial_jensenPolynomial_of_PFMultiplierSequence
      (isPFMultiplierSequence_natCast_add ha.le) _) (fun j _ => (by positivity)),
    hnn.homogeneousDiagonal (fun j => by positivity)⟩

/-- The complementary total Euler operator preserves nonnegative real stability,
with the zero result included when the degree bound is attained. -/
theorem MvRealStable.C_mul_sub_eulerOperator_zero_or {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {D : ℝ} (hD : (P.totalDegree : ℝ) ≤ D) :
    MvRealStableOrZero (C D * P - eulerOperator P) ∧
      (C D * P - eulerOperator P).HasNonnegCoeffs := by
  rw [C_mul_sub_eulerOperator_eq_homogeneousDiagonal]
  exact ⟨hP.homogeneousDiagonal_zero_or hnn le_rfl
    (isPFPolynomial_jensenPolynomial_sub_natCast hD),
    hnn.homogeneousDiagonal_of_nonneg fun j hj => sub_nonneg.mpr
      ((by exact_mod_cast hj : (j : ℝ) ≤ P.totalDegree).trans hD)⟩

/-- A strict real degree bound prevents annihilation by the complementary Euler operator. -/
theorem MvRealStable.C_mul_sub_eulerOperator {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {D : ℝ} (hD : (P.totalDegree : ℝ) < D) :
    MvRealStable (C D * P - eulerOperator P) := by
  rw [C_mul_sub_eulerOperator_eq_homogeneousDiagonal]
  exact hP.homogeneousDiagonal hnn le_rfl
    (isPFPolynomial_jensenPolynomial_sub_natCast hD.le) fun j hj =>
      (sub_pos.mpr (lt_of_le_of_lt (by exact_mod_cast hj) hD)).ne'

end RealRooted
