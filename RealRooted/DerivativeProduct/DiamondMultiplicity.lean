module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.Derivative.Algebra
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic

/-!
# The multiplicity at zero of a diamond product

For polynomials with nonnegative coefficients, the least nonzero term of their diamond
product has exponent the maximum of the two least exponents. Sign normalization extends
this to any two kernels rooted in `[-1, 0]`. Both input root hypotheses are essential.

Source: endpoint multiplicity consequence of the diamond formula, RealRooted issue #2363.
-/

public section

open Polynomial Finset Set

namespace RealRooted

private theorem natTrailingDegree_le_iterate_derivative {p : ℝ[X]} {k : ℕ}
    (hp : (derivative^[k]) p ≠ 0) :
    p.natTrailingDegree ≤ k + ((derivative^[k]) p).natTrailingDegree := by
  have h := coeff_natTrailingDegree_ne_zero.mpr hp
  rw [coeff_iterate_derivative, nsmul_eq_mul] at h
  exact (natTrailingDegree_le_of_ne_zero (mul_ne_zero_iff.mp h).2).trans_eq (add_comm _ _)

private theorem natTrailingDegree_iterate_derivative {p : ℝ[X]} {k : ℕ}
    (hk : k ≤ p.natTrailingDegree) :
    ((derivative^[k]) p).natTrailingDegree = p.natTrailingDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.natTrailingDegree_derivative (by
      rw [ih (by lia)]
      lia), ih (by lia)]
    lia

private theorem hasNonnegCoeffs_diamond_term {f g : ℝ[X]}
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) (k : ℕ) :
    HasNonnegCoeffs (C (betaCoeff 1 k) * (X * (X + 1)) ^ k *
      (derivative^[k]) f * (derivative^[k]) g) :=
  (((hasNonnegCoeffs_C (betaCoeff_nonneg one_pos k)).mul
    ((hasNonnegCoeffs_X.mul (hasNonnegCoeffs_X.add hasNonnegCoeffs_one)).pow k)).mul
      (hf.iterate_derivative k)).mul (hg.iterate_derivative k)

private theorem natTrailingDegree_diamond_term {f g : ℝ[X]} {k : ℕ}
    (hf : (derivative^[k]) f ≠ 0) (hg : (derivative^[k]) g ≠ 0) :
    (C (betaCoeff 1 k) * (X * (X + 1)) ^ k *
      (derivative^[k]) f * (derivative^[k]) g).natTrailingDegree =
        k + ((derivative^[k]) f).natTrailingDegree + ((derivative^[k]) g).natTrailingDegree := by
  have hc : betaCoeff 1 k ≠ 0 := by rw [betaCoeff_one_param]; positivity
  have hw : (X * (X + 1) : ℝ[X]) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero X_ne_zero (by exact X_add_C_ne_zero 1))
  rw [natTrailingDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hw) hf) hg,
    natTrailingDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hw) hf,
    natTrailingDegree_mul (C_ne_zero.mpr hc) hw, natTrailingDegree_C, zero_add]
  have hp : ((X + 1 : ℝ[X]) ^ k).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_zero_eq_eval_zero]
    simp
  have hpow : (X + 1 : ℝ[X]) ^ k ≠ 0 := by
    apply pow_ne_zero
    simpa only [C_1] using X_add_C_ne_zero (1 : ℝ)
  rw [mul_pow, mul_comm, natTrailingDegree_mul_X_pow hpow, hp, zero_add]

/-- With nonnegative coefficients, zero has the maximum of the input multiplicities in a
nonzero diamond product. No splitting hypothesis is needed. -/
theorem HasNonnegCoeffs.rootMultiplicity_betaProduct_one_zero {f g : ℝ[X]}
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (betaProduct 1 f g).rootMultiplicity 0 = max (f.rootMultiplicity 0) (g.rootMultiplicity 0) := by
  rw [rootMultiplicity_eq_natTrailingDegree', rootMultiplicity_eq_natTrailingDegree',
    rootMultiplicity_eq_natTrailingDegree']
  let M := max f.natTrailingDegree g.natTrailingDegree
  let k := min f.natTrailingDegree g.natTrailingDegree
  let t (j : ℕ) : ℝ[X] := C (betaCoeff 1 j) * (X * (X + 1)) ^ j *
    (derivative^[j]) f * (derivative^[j]) g
  have ht (j : ℕ) : HasNonnegCoeffs (t j) := hasNonnegCoeffs_diamond_term hf hg j
  have hlow (j : ℕ) : ∀ i < M, (t j).coeff i = 0 := by
    intro i hi
    by_cases hfj : (derivative^[j]) f = 0
    · simp [t, hfj]
    by_cases hgj : (derivative^[j]) g = 0
    · simp [t, hgj]
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rw [natTrailingDegree_diamond_term hfj hgj]
    have h1 := natTrailingDegree_le_iterate_derivative hfj
    have h2 := natTrailingDegree_le_iterate_derivative hgj
    dsimp [M] at hi
    lia
  have hkf : k ≤ f.natTrailingDegree := min_le_left _ _
  have hkg : k ≤ g.natTrailingDegree := min_le_right _ _
  have hfk : (derivative^[k]) f ≠ 0 := by
    intro h
    have hc := coeff_iterate_derivative (k := k) f (f.natTrailingDegree - k)
    rw [h, coeff_zero, Nat.sub_add_cancel hkf, nsmul_eq_mul] at hc
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkf).ne')
      (coeff_natTrailingDegree_ne_zero.mpr hf0)) hc.symm
  have hgk : (derivative^[k]) g ≠ 0 := by
    intro h
    have hc := coeff_iterate_derivative (k := k) g (g.natTrailingDegree - k)
    rw [h, coeff_zero, Nat.sub_add_cancel hkg, nsmul_eq_mul] at hc
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkg).ne')
      (coeff_natTrailingDegree_ne_zero.mpr hg0)) hc.symm
  have htk : t k ≠ 0 := by
    have hc : betaCoeff 1 k ≠ 0 := by rw [betaCoeff_one_param]; positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero k (mul_ne_zero X_ne_zero (X_add_C_ne_zero 1)))) hfk) hgk
  have htd : (t k).natTrailingDegree = M := by
    rw [natTrailingDegree_diamond_term hfk hgk,
      natTrailingDegree_iterate_derivative hkf, natTrailingDegree_iterate_derivative hkg]
    dsimp [k, M]
    lia
  have hpos : 0 < (t k).coeff M := by
    apply lt_of_le_of_ne (ht k M)
    rw [← htd]
    exact Ne.symm (coeff_natTrailingDegree_ne_zero.mpr htk)
  have hsum : betaProduct 1 f g = ∑ j ∈ range (f.natDegree + 1), t j := rfl
  have htop : 0 < (betaProduct 1 f g).coeff M := by
    rw [hsum, finsetSum_coeff]
    exact hpos.trans_le (Finset.single_le_sum (fun j _ => ht j M)
      (mem_range.mpr (lt_of_le_of_lt (hkf.trans (natTrailingDegree_le_natDegree _))
        (Nat.lt_succ_self _))))
  apply le_antisymm (natTrailingDegree_le_of_ne_zero htop.ne')
  apply le_natTrailingDegree (fun h => htop.ne' (by rw [h]; simp))
  intro i hi
  rw [hsum, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ => hlow j i hi

/-- For nonzero split inputs with nonpositive roots, the diamond product has the maximum
input multiplicity at zero. Leading signs are arbitrary. -/
theorem rootMultiplicity_betaProduct_one_zero {f g : ℝ[X]}
    (hf : IsRealRootedIn (Iic 0) f) (hg : IsRealRootedIn (Iic 0) g) :
    (betaProduct 1 f g).rootMultiplicity 0 = max (f.rootMultiplicity 0) (g.rootMultiplicity 0) := by
  let a := f.leadingCoeff⁻¹
  let b := g.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hb : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
  have hF := hf.C_mul ha
  have hG := hg.C_mul hb
  have hFpos : HasPosLeadingCoeff (C a * f) := by
    change 0 < (C a * f).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hf.ne_zero)]
    exact one_pos
  have hGpos : HasPosLeadingCoeff (C b * g) := by
    change 0 < (C b * g).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hg.ne_zero)]
    exact one_pos
  have hFn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hF.splits).2
    ⟨hFpos, fun r hr => hF.mem_of_mem_roots hr⟩).1
  have hGn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hG.splits).2
    ⟨hGpos, fun r hr => hG.mem_of_mem_roots hr⟩).1
  have h := hFn.rootMultiplicity_betaProduct_one_zero hGn hF.ne_zero hG.ne_zero
  rwa [betaProduct_C_mul_left, betaProduct_C_mul_right,
    rootMultiplicity_C_mul ha, rootMultiplicity_C_mul hb,
    rootMultiplicity_C_mul ha, rootMultiplicity_C_mul hb] at h

/-- Reflection about the midpoint of `[-1, 0]` commutes with the diamond product. -/
theorem betaProduct_one_comp_neg_X_sub_one (f g : ℝ[X]) :
    (betaProduct 1 f g).comp (C (-1) * X + C (-1)) =
      betaProduct 1 (f.comp (C (-1) * X + C (-1)))
        (g.comp (C (-1) * X + C (-1))) := by
  have hw : C ((-1 : ℝ)⁻¹ ^ 2) *
      (X * (X + 1) : ℝ[X]).comp (C (-1) * X + C (-1)) = X * (X + 1) := by
    simp only [mul_comp, add_comp, X_comp, one_comp]
    norm_num
    ring
  exact (derivProduct_comp_affine (X * (X + 1)) (betaCoeff 1)
    (neg_ne_zero.mpr one_ne_zero) (-1) f g).trans (by rw [hw]; rfl)

/-- At the left endpoint of `[-1, 0]`, a diamond product has the maximum input multiplicity.
Both inputs are assumed rooted in the interval, and either leading sign is allowed. -/
theorem rootMultiplicity_betaProduct_one_neg_one {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1) 0) f) (hg : IsRealRootedIn (Icc (-1) 0) g) :
    (betaProduct 1 f g).rootMultiplicity (-1) =
      max (f.rootMultiplicity (-1)) (g.rootMultiplicity (-1)) := by
  have hF : IsRealRootedIn (Iic 0) (f.comp (C (-1) * X + C (-1))) :=
    (hf.comp_C_mul_X_add_C (-1) (by norm_num)).mono (by
      intro r hr
      change (-1 : ℝ) * r + -1 ∈ Set.Icc (-1) 0 at hr
      change r ≤ 0
      linarith [hr.1])
  have hG : IsRealRootedIn (Iic 0) (g.comp (C (-1) * X + C (-1))) :=
    (hg.comp_C_mul_X_add_C (-1) (by norm_num)).mono (by
      intro r hr
      change (-1 : ℝ) * r + -1 ∈ Set.Icc (-1) 0 at hr
      change r ≤ 0
      linarith [hr.1])
  have h := rootMultiplicity_betaProduct_one_zero hF hG
  rw [← betaProduct_one_comp_neg_X_sub_one] at h
  simpa only [rootMultiplicity_comp_C_mul_X_add_C _ _ _ _
      (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0)),
    mul_zero, zero_add] using h

end RealRooted
