module

public import RealRooted.CriticalValueContinuation
import RealRooted.OperatorInterlacingUpgrade.RootOrder
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.GarloffWagner.KreinExpansion
public import RealRooted.PFPolynomial
public import RealRooted.RootPolynomial
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.Linear

/-!
# Implicit root motion under a linear operator

Let `T` be a linear operator, `p_r = ∏ j, (X - r_j)` and `ρ` a simple root of `T p_r`.  Moving
the input root `r_i` to `r_i + s` moves `ρ` along a differentiable branch `ρ(s)` with
`ρ'(0) = T(p_r / (X - r_i))(ρ) / (T p_r)'(ρ)`
(`exists_hasDerivAt_finRootPolynomial_shift`, by the one-variable implicit function theorem).
For a monomial-chain operator and nonpositive input roots the derivative is nonnegative
(`finRootPolynomial_shift_deriv_nonneg_of_monomialChain`): `T(p_r / (X - r_i))` interlaces
`T p_r`, so output roots move right when an input root moves right.
-/

@[expose] public section

open Polynomial
open scoped BigOperators
open scoped Topology

noncomputable section

namespace RealRooted

/-- The repository root polynomial attached to a finite root vector. -/
abbrev finRootPolynomial {n : ℕ} (r : Fin n → ℝ) : ℝ[X] :=
  rootPolynomial ((Finset.univ : Finset (Fin n)).val.map r)

/-- The finite-vector notation is definitionally the repository multiset notation. -/
theorem finRootPolynomial_eq_rootPolynomial {n : ℕ} (r : Fin n → ℝ) :
    finRootPolynomial r = rootPolynomial ((Finset.univ : Finset (Fin n)).val.map r) := rfl

/-- The root polynomial of a finite root vector is the product of its linear factors. -/
theorem finRootPolynomial_eq_prod {n : ℕ} (r : Fin n → ℝ) :
    finRootPolynomial r = ∏ j : Fin n, (X - C (r j)) := by
  simp [finRootPolynomial, rootPolynomial, List.prod_ofFn]

/-- Shifting one root gives the exact affine polynomial family used below. -/
theorem finRootPolynomial_shift_eq_sub_mul_div
    {n : ℕ} (r : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    finRootPolynomial (Function.update r i (r i + s)) =
      finRootPolynomial r - C s * (finRootPolynomial r / (X - C (r i))) := by
  have hprod := Finset.mul_prod_erase Finset.univ (fun j => X - C (r j)) (Finset.mem_univ i)
  have hrest : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (X - C ((Function.update r i (r i + s)) j))) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (X - C (r j)) :=
    Finset.prod_congr rfl fun j hj => by simp [Function.update, Finset.ne_of_mem_erase hj]
  rw [finRootPolynomial_eq_prod, finRootPolynomial_eq_prod, ← hprod,
    mul_div_cancel_left₀ _ (X_sub_C_ne_zero _),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hrest, map_add]
  ring

private theorem finRootPolynomial_div_factor_eq_delete
    {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    finRootPolynomial r / (X - C (r i)) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (X - C (r j)) := by
  rw [finRootPolynomial_eq_prod]
  exact (EuclideanDomain.eq_div_of_mul_eq_right (X_sub_C_ne_zero _)
    (Finset.mul_prod_erase _ (fun j => X - C (r j)) (Finset.mem_univ i))).symm

private theorem hasNonnegCoeffs_finRootPolynomial_of_nonpos
    {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, r j ≤ 0) :
    HasNonnegCoeffs (finRootPolynomial r) := by
  rw [finRootPolynomial_eq_prod]
  exact hasNonnegCoeffs_finsetProd Finset.univ (fun j => X - C (r j))
    (fun j _ => hasNonnegCoeffs_X_sub_C (hr j))

private theorem hasNonnegCoeffs_finRootPolynomial_div_factor_of_nonpos
    {n : ℕ} {r : Fin n → ℝ} (i : Fin n) (hr : ∀ j, r j ≤ 0) :
    HasNonnegCoeffs (finRootPolynomial r / (X - C (r i))) := by
  rw [finRootPolynomial_div_factor_eq_delete]
  exact hasNonnegCoeffs_finsetProd _ (fun j => X - C (r j))
    (fun j _ => hasNonnegCoeffs_X_sub_C (hr j))

private theorem strictInterl_finRootPolynomial_div_factor
    {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    StrictInterl (finRootPolynomial r / (X - C (r i))) (finRootPolynomial r) := by
  have hpne : finRootPolynomial r ≠ 0 :=
    (rootPolynomial_monic ((Finset.univ : Finset (Fin n)).val.map r)).ne_zero
  have hroot : (finRootPolynomial r).IsRoot (r i) := by
    rw [Polynomial.IsRoot.def, finRootPolynomial_eq_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hfactor := IsRoot.mul_div_eq hroot
  have hqne : finRootPolynomial r / (X - C (r i)) ≠ 0 := fun hq =>
    hpne (by rw [← hfactor, hq, mul_zero])
  have hqrr := isRealRooted_of_dvd hpne
    (rootPolynomial_splits ((Finset.univ : Finset (Fin n)).val.map r)) hqne
    (Dvd.intro_left _ hfactor)
  simpa only [hfactor] using strictInterl_self_X_sub_C_mul hqrr.1 hqrr.2 (r i)

/- The local branch theorem below is the one-dimensional implicit-function
calculation.  The quotient is positive in the usual monomial-chain situation;
the sign statement is kept separate because it needs the interlacing API. -/

/--
A simple output root has a differentiable branch under one input-root move.
The shifted input polynomial has derivative `-p/(X-C (r i))`; the two minus
signs in the implicit equation therefore give the displayed positive quotient.
-/
theorem exists_hasDerivAt_finRootPolynomial_shift
    {n : ℕ} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {r : Fin n → ℝ} {i : Fin n} {ρ : ℝ}
    (hroot : (T (finRootPolynomial r)).IsRoot ρ)
    (hregular : (T (finRootPolynomial r)).derivative.eval ρ ≠ 0) :
    ∃ branch : ℝ → ℝ,
      HasDerivAt branch
        ((T (finRootPolynomial r / (X - C (r i)))).eval ρ /
          (T (finRootPolynomial r)).derivative.eval ρ) 0 ∧
        branch 0 = ρ ∧
          ∀ᶠ s in 𝓝 0,
            (T (finRootPolynomial (Function.update r i (r i + s)))).IsRoot (branch s) := by
  obtain ⟨branch, hbranch, hbase, hroots⟩ := exists_hasDerivAt_isRoot_add_C_mul
    (Q := -T (finRootPolynomial r / (X - C (r i)))) hroot hregular
  refine ⟨branch, by simpa only [eval_neg, neg_neg] using hbranch, hbase, ?_⟩
  filter_upwards [hroots] with s hs
  rwa [finRootPolynomial_shift_eq_sub_mul_div, ← smul_eq_C_mul, map_sub, map_smul, smul_eq_C_mul,
    sub_eq_add_neg, ← mul_neg]

/--
For a monomial-chain operator, the existing oriented-interlacing theorem
supplies `hinter` below.  If the input roots are nonpositive, both input
polynomials have nonnegative coefficients automatically, so the output
nonnegativity assumptions needed by the sign lemma are also automatic.
-/
theorem finRootPolynomial_shift_deriv_nonneg_of_strictInterl
    {n : ℕ} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {r : Fin n → ℝ} {i : Fin n} {ρ : ℝ}
    (hr : ∀ j, r j ≤ 0)
    (hinter : StrictInterl
      (T (finRootPolynomial r / (X - C (r i)))) (T (finRootPolynomial r)))
    (hTnn : ∀ ⦃p : ℝ[X]⦄, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hroot : (T (finRootPolynomial r)).IsRoot ρ)
    (hregular : (T (finRootPolynomial r)).derivative.eval ρ ≠ 0) :
    0 ≤ (T (finRootPolynomial r / (X - C (r i)))).eval ρ /
      (T (finRootPolynomial r)).derivative.eval ρ := by
  rw [← mul_div_mul_right _ _ hregular]
  refine div_nonneg (hinter.eval_mul_eval_derivative_nonneg ?_ ?_ hroot) (mul_self_nonneg _)
  · exact (hTnn (hasNonnegCoeffs_finRootPolynomial_div_factor_of_nonpos i hr)).pos_leadingCoeff
      hinter.1.1
  · exact (hTnn (hasNonnegCoeffs_finRootPolynomial_of_nonpos hr)).pos_leadingCoeff
      hinter.2.1.1

/-- The derivative is nonnegative under the monomial-chain hypotheses. -/
theorem finRootPolynomial_shift_deriv_nonneg_of_monomialChain
    {n D : ℕ} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {r : Fin n → ℝ} {i : Fin n} {ρ : ℝ}
    (hr : ∀ j, r j ≤ 0)
    (hTnn : ∀ ⦃p : ℝ[X]⦄, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTrr : ∀ ⦃p : ℝ[X]⦄, IsPFPolynomial p → p ≠ 0 →
      p.natDegree ≤ D → T p ≠ 0 ∧ (T p).Splits)
    (hmono : ∀ m : ℕ, m + 1 ≤ D →
      StrictInterl (T (X ^ m)) (T (X ^ (m + 1))))
    (hD : n ≤ D)
    (hroot : (T (finRootPolynomial r)).IsRoot ρ)
    (hregular : (T (finRootPolynomial r)).derivative.eval ρ ≠ 0) :
    0 ≤ (T (finRootPolynomial r / (X - C (r i)))).eval ρ /
      (T (finRootPolynomial r)).derivative.eval ρ := by
  exact finRootPolynomial_shift_deriv_nonneg_of_strictInterl hr
    (strictInterl_map_of_monomialChain (strictInterl_finRootPolynomial_div_factor r i)
      (hasNonnegCoeffs_finRootPolynomial_div_factor_of_nonpos i hr)
      (hasNonnegCoeffs_finRootPolynomial_of_nonpos hr)
      (by simpa [finRootPolynomial] using hD) hTnn hTrr hmono) hTnn hroot hregular

end RealRooted
