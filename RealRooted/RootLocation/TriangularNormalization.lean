module

public import RealRooted.RootLocation.TriangularEigenpolynomial
import Mathlib.Tactic

/-!
# Basiswise monic normalization of triangular operators

Let `T` be a triangular operator with diagonal entries `λ_n` (`IsTriangularOperator`,
`diagEntry`).  Making each basis image `T (X ^ n)` monic replaces `T` by
`T ∘ diag(1 / λ_n)` (`monicNormalization`).  This normalization has all diagonal entries `1`
(`diagEntry_monicNormalization`), so by the bounded-domain unitriangular rigidity of
`RealRooted.RootLocation.TriangularEigenpolynomial` it can preserve roots in a nonempty bounded
set only when `T` is diagonal in the degree box
(`IsTriangularOperator.apply_X_pow_of_monicNormalization`).

The example of [RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357):
the substitution `f ↦ f (2 x + 1)` (`compTwoXAddOne`) preserves roots in `[-1, 0]`
(`mapsRealRootedIn_compTwoXAddOne`), has diagonal entries `2 ^ n` and eigenpolynomials
`(x + 1) ^ n` (`triangularEigenpoly_compTwoXAddOne`).  Its basiswise monic normalization is
`f ↦ f (x + 1 / 2)` (`monicNormalization_compTwoXAddOne`), whose eigenvalues are all `1`, and
which preserves roots in no nonempty bounded set, in particular not in `[-1, 0]`
(`not_mapsRealRootedIn_Icc_monicNormalization_compTwoXAddOne`).
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

/-- The *basiswise monic normalization* `T ∘ diag(1 / λ_n)` of an operator `T` on polynomials:
it sends `X ^ n` to `λ_n⁻¹ T (X ^ n)`, where `λ_n = diagEntry T n`. -/
def monicNormalization (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  lsum fun n => LinearMap.smulRight LinearMap.id ((diagEntry T n)⁻¹ • T (X ^ n))

/-- `monicNormalization T (X ^ n) = λ_n⁻¹ T (X ^ n)`. -/
theorem monicNormalization_X_pow (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) :
    monicNormalization T (X ^ n) = (diagEntry T n)⁻¹ • T (X ^ n) := by
  conv_lhs => rw [X_pow_eq_monomial]
  rw [monicNormalization, lsum_apply, sum_monomial_index _ _ (by simp)]
  simp

/-- The basiswise monic normalization of a triangular operator is triangular. -/
theorem isTriangularOperator_monicNormalization {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsTriangularOperator T) : IsTriangularOperator (monicNormalization T) := fun n => by
  rw [monicNormalization_X_pow]
  exact (natDegree_smul_le _ _).trans (hT n)

/-- Where `λ_n ≠ 0`, the basiswise monic normalization has diagonal entry `1`. -/
theorem diagEntry_monicNormalization (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {n : ℕ} (h : diagEntry T n ≠ 0) :
    diagEntry (monicNormalization T) n = 1 := by
  rw [diagEntry, monicNormalization_X_pow, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    ← diagEntry, inv_mul_cancel₀ h]

/-- **Normalization rigidity.** Let `T` be triangular with `λ_j ≠ 0` for `j ≤ n`.  If its
basiswise monic normalization sends polynomials of degree at most `n` rooted in a nonempty
bounded set `S` to `0` or to `S`-rooted polynomials, then `T` is diagonal in the degree box:
`T (X ^ j) = λ_j X ^ j` for `j ≤ n`. -/
theorem IsTriangularOperator.apply_X_pow_of_monicNormalization {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsTriangularOperator T) {n : ℕ} (hdiag : ∀ j ≤ n, diagEntry T j ≠ 0) {S : Set ℝ}
    (hS : Bornology.IsBounded S) {r : ℝ} (hr : r ∈ S)
    (hmaps : MapsRealRootedIn (monicNormalization T) n S S) {j : ℕ} (hj : j ≤ n) :
    T (X ^ j) = diagEntry T j • X ^ j := by
  have h := (isTriangularOperator_monicNormalization hT).eq_self_of_mapsRealRootedIn_bounded
    (fun i hi => diagEntry_monicNormalization T (hdiag i hi)) hS hr hmaps
    ((natDegree_X_pow_le j).trans hj)
  rw [monicNormalization_X_pow] at h
  calc T (X ^ j) = diagEntry T j • ((diagEntry T j)⁻¹ • T (X ^ j)) := by
        rw [smul_smul, mul_inv_cancel₀ (hdiag j hj), one_smul]
    _ = diagEntry T j • X ^ j := by rw [h]

/-! ### The example `f ↦ f (2 x + 1)` -/

/-- The affine substitution `f ↦ f (2 x + 1)` of issue #2357. -/
def compTwoXAddOne : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (aeval (C 2 * X + C 1 : ℝ[X])).toLinearMap

/-- `compTwoXAddOne f = f.comp (2 X + 1)`. -/
theorem compTwoXAddOne_apply (f : ℝ[X]) : compTwoXAddOne f = f.comp (C 2 * X + C 1) := by
  simp [compTwoXAddOne, comp_eq_aeval]

/-- `f ↦ f (2 x + 1)` is triangular. -/
theorem isTriangularOperator_compTwoXAddOne : IsTriangularOperator compTwoXAddOne := fun n => by
  rw [compTwoXAddOne_apply, X_pow_comp]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left n natDegree_linear_le).trans (by lia))

/-- The diagonal entries of `f ↦ f (2 x + 1)` are `2 ^ n`. -/
theorem diagEntry_compTwoXAddOne (n : ℕ) : diagEntry compTwoXAddOne n = 2 ^ n := by
  have h := coeff_pow_of_natDegree_le (p := C (2 : ℝ) * X + C 1) (m := n) (n := 1)
    natDegree_linear_le
  rw [mul_one] at h
  rw [diagEntry, compTwoXAddOne_apply, X_pow_comp, h]
  simp [coeff_one]

/-- `f ↦ f (2 x + 1)` preserves roots in `[-1, 0]`: the roots move into `[-1, -1/2]`. -/
theorem mapsRealRootedIn_compTwoXAddOne (n : ℕ) :
    MapsRealRootedIn compTwoXAddOne n (Icc (-1) 0) (Icc (-1) 0) := by
  intro f _ hf
  right
  rw [compTwoXAddOne_apply]
  refine (hf.comp_C_mul_X_add_C_Icc_of_pos 1 two_pos).mono fun x hx => ?_
  simp only [mem_Icc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

/-- The monic eigenpolynomials of `f ↦ f (2 x + 1)` are `(x + 1) ^ n`, with eigenvalues
`2 ^ n`. -/
theorem triangularEigenpoly_compTwoXAddOne (n : ℕ) :
    triangularEigenpoly compTwoXAddOne n = (X + 1) ^ n := by
  have hd : ∀ j < n, diagEntry compTwoXAddOne j ≠ diagEntry compTwoXAddOne n := fun j hj => by
    rw [diagEntry_compTwoXAddOne, diagEntry_compTwoXAddOne]
    exact (pow_lt_pow_right₀ one_lt_two hj).ne
  have hm : ((X + 1 : ℝ[X]) ^ n).Monic := by simpa using (monic_X_add_C (1 : ℝ)).pow n
  refine (isTriangularOperator_compTwoXAddOne.eq_triangularEigenpoly hd hm ?_ ?_).symm
  · simp
  · rw [compTwoXAddOne_apply, pow_comp, add_comp, X_comp, one_comp, diagEntry_compTwoXAddOne,
      smul_eq_C_mul]
    simp only [map_pow, map_ofNat, map_one]
    rw [← mul_pow]
    congr 1
    ring

/-- The basiswise monic normalization of `f ↦ f (2 x + 1)` is `f ↦ f (x + 1 / 2)`. -/
theorem monicNormalization_compTwoXAddOne (f : ℝ[X]) :
    monicNormalization compTwoXAddOne f = f.comp (X + C (1 / 2)) := by
  have hL : monicNormalization compTwoXAddOne = (aeval (X + C (1 / 2) : ℝ[X])).toLinearMap := by
    refine lhom_ext' fun n => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, ← X_pow_eq_monomial, monicNormalization_X_pow,
      compTwoXAddOne_apply, diagEntry_compTwoXAddOne, X_pow_comp, AlgHom.toLinearMap_apply,
      map_pow, aeval_X]
    rw [smul_eq_C_mul, ← inv_pow, C_pow, ← mul_pow, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    norm_num
  rw [hL, AlgHom.toLinearMap_apply, comp_eq_aeval]

/-- All diagonal entries (eigenvalues) of the normalized operator `f ↦ f (x + 1 / 2)` are
`1`. -/
theorem diagEntry_monicNormalization_compTwoXAddOne (n : ℕ) :
    diagEntry (monicNormalization compTwoXAddOne) n = 1 :=
  diagEntry_monicNormalization _ (by rw [diagEntry_compTwoXAddOne]; positivity)

/-- The normalized operator `f ↦ f (x + 1 / 2)` preserves roots in no nonempty bounded set,
already in degree `1`. -/
theorem not_mapsRealRootedIn_monicNormalization_compTwoXAddOne {n : ℕ} (hn : 1 ≤ n)
    {S : Set ℝ} (hS : Bornology.IsBounded S) {r : ℝ} (hr : r ∈ S) :
    ¬ MapsRealRootedIn (monicNormalization compTwoXAddOne) n S S := by
  intro hmaps
  have h := isTriangularOperator_compTwoXAddOne.apply_X_pow_of_monicNormalization
    (fun j _ => by rw [diagEntry_compTwoXAddOne]; positivity) hS hr hmaps hn
  rw [compTwoXAddOne_apply, diagEntry_compTwoXAddOne, pow_one, pow_one, X_comp] at h
  have h0 := congrArg (eval 0) h
  norm_num at h0

/-- **The normalization does not preserve `[-1, 0]`.** Although `f ↦ f (2 x + 1)` preserves
roots in `[-1, 0]`, its basiswise monic normalization `f ↦ f (x + 1 / 2)` does not, already in
degree `1` (it sends `x + 1` to `x + 3 / 2`). -/
theorem not_mapsRealRootedIn_Icc_monicNormalization_compTwoXAddOne {n : ℕ} (hn : 1 ≤ n) :
    ¬ MapsRealRootedIn (monicNormalization compTwoXAddOne) n (Icc (-1) 0) (Icc (-1) 0) :=
  not_mapsRealRootedIn_monicNormalization_compTwoXAddOne hn (Metric.isBounded_Icc _ _)
    (r := 0) (by norm_num)

end RealRooted
