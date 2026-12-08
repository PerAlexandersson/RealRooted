module

public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.RootLocation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.RootEnvelope
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.RootDistance
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Exact means for the varying generalized geometric family

The generalized geometric reference has empirical mean
`-(n - 1) / (2 * (β + n - 1))`. Since its roots lie in `[-1,0]`, the negative
mean is exactly its Wasserstein distance to the point mass at zero.

Source: the unpublished root-distribution note in RealRooted #2370, equation (6)
and the point-mass identity following Theorem 2. All identities count multiplicities.
-/

public section

noncomputable section

open Polynomial Set MeasureTheory
open scoped ENNReal

namespace RealRooted

/-- The generalized geometric polynomial has its indicated degree at every positive parameter. -/
theorem natDegree_generalizedGeometricPolynomial {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (generalizedGeometricPolynomial β n).natDegree = n := by
  rw [← betaTransform_X_pow, natDegree_betaTransform hβ (pow_ne_zero _ X_ne_zero),
    natDegree_X_pow]

private theorem geometric_succ_roots {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (generalizedGeometricPolynomial β (n + 1)).roots =
      (betaProduct β X (generalizedGeometricPolynomial β n)).roots := by
  have he := betaTransform_X_mul_eq hβ.ne' (X ^ n)
  rw [← pow_succ', betaTransform_X_pow, betaTransform_X_pow] at he
  rw [he, roots_C_mul _ hβ.ne']

/-- The exact geometric root-sum identity, without division, also covers degree zero. -/
theorem roots_sum_generalizedGeometricPolynomial {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    2 * (β + n - 1) * (generalizedGeometricPolynomial β n).roots.sum =
      -(n : ℝ) * (n - 1) := by
  induction n with
  | zero => simp [generalizedGeometricPolynomial_zero]
  | succ n ih =>
    have he := roots_sum_betaProduct hβ
      (IsRealRootedIn.X (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num))
      (isRealRootedIn_generalizedGeometricPolynomial hβ n)
    rw [natDegree_X, natDegree_generalizedGeometricPolynomial hβ, roots_X,
      Multiset.sum_singleton, mul_zero, zero_add] at he
    rw [geometric_succ_roots hβ]
    norm_num only [Nat.cast_one] at he
    push_cast
    nlinarith [he]

/-- The empirical mean in equation (6), valid uniformly over all positive parameters. -/
theorem roots_sum_generalizedGeometricPolynomial_div {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : n ≠ 0) :
    (generalizedGeometricPolynomial β n).roots.sum / n =
      -((n : ℝ) - 1) / (2 * (β + n - 1)) := by
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hden : 0 < β + n - 1 := by linarith
  have he := roots_sum_generalizedGeometricPolynomial hβ n
  apply (div_eq_div_iff (by exact_mod_cast hn) (mul_ne_zero (by norm_num) hden.ne')).mpr
  nlinarith [he]

/-- A pure power has empirical root measure equal to the point mass at zero. -/
theorem empiricalRootMeasure_X_pow {n : ℕ} (hn : n ≠ 0) :
    empiricalRootMeasure (X ^ n : ℝ[X]) = Measure.dirac (0 : ℝ) := by
  simp only [empiricalRootMeasure, natDegree_X_pow, rootCountingMeasure, roots_X_pow,
    Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton]
  rw [← Nat.cast_smul_eq_nsmul (R := ℝ≥0∞), smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast hn) (by simp), one_smul]

/-- The distance from the generalized geometric roots to the all-zero root list
is the negative root sum, since every geometric root is nonpositive. -/
theorem rootDistance_generalizedGeometricPolynomial_X_pow {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    rootDistance (generalizedGeometricPolynomial β n) (X ^ n) =
      -(generalizedGeometricPolynomial β n).roots.sum := by
  have hp := isRealRootedIn_generalizedGeometricPolynomial hβ n
  have ho := rootwiseLE_X_sub_C_pow hp.splits
    (fun r hr => (hp.mem_of_mem_roots hr).2)
  simp only [C_0, sub_zero, natDegree_generalizedGeometricPolynomial hβ] at ho
  rw [ho.rootDistance_eq, roots_X_pow, Multiset.sum_nsmul, Multiset.sum_singleton,
    nsmul_eq_mul, mul_zero, zero_sub]

/-- Normalized root distance controls the difference of the geometric means,
uniformly over both positive parameters. -/
theorem abs_geometric_mean_sub_le_rootDistance {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (n : ℕ) :
    |(generalizedGeometricPolynomial β n).roots.sum / n -
      (generalizedGeometricPolynomial γ n).roots.sum / n| ≤
      rootDistance (generalizedGeometricPolynomial β n)
        (generalizedGeometricPolynomial γ n) / n := by
  have hc (b : ℝ) (hb : 0 < b) : (generalizedGeometricPolynomial b n).roots.card = n := by
    rw [← (isRealRootedIn_generalizedGeometricPolynomial hb n).splits.natDegree_eq_card_roots,
      natDegree_generalizedGeometricPolynomial hb]
  have hx : (X ^ n : ℝ[X]).roots.card = n := by simp
  have h1 := rootDistance_triangle (f := generalizedGeometricPolynomial β n)
    (g := generalizedGeometricPolynomial γ n) (h := X ^ n)
    ((hc β hβ).trans (hc γ hγ).symm) ((hc γ hγ).trans hx.symm)
  have h2 := rootDistance_triangle (f := generalizedGeometricPolynomial γ n)
    (g := generalizedGeometricPolynomial β n) (h := X ^ n)
    ((hc γ hγ).trans (hc β hβ).symm) ((hc β hβ).trans hx.symm)
  rw [rootDistance_generalizedGeometricPolynomial_X_pow hβ,
    rootDistance_generalizedGeometricPolynomial_X_pow hγ] at h1 h2
  rw [rootDistance_comm (generalizedGeometricPolynomial γ n)] at h2
  rw [← sub_div, abs_div, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact Wasserstein distance from the generalized geometric roots to zero.
There is no lower bound on the positive parameter. -/
theorem wasserstein_generalizedGeometricPolynomial_dirac {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (generalizedGeometricPolynomial β n))
      (Measure.dirac (0 : ℝ))).toReal = (n - 1 : ℝ) / (2 * (β + n - 1)) := by
  have hp := isRealRootedIn_generalizedGeometricPolynomial hβ n
  have hd := natDegree_generalizedGeometricPolynomial hβ n
  have hx : IsRealRootedIn (Icc (-1 : ℝ) 0) (X ^ n : ℝ[X]) :=
    (IsRealRootedIn.X (by norm_num)).pow n
  rw [← empiricalRootMeasure_X_pow hn,
    wassersteinEDist_empiricalRootMeasure_toReal hp.splits hx.splits
      (hd.trans (natDegree_X_pow n).symm) (hd.trans_ne hn), hd,
    rootDistance_generalizedGeometricPolynomial_X_pow hβ, neg_div,
    roots_sum_generalizedGeometricPolynomial_div hβ hn]
  ring

end RealRooted
