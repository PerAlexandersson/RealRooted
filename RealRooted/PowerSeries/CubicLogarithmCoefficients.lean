/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Substitution
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import RealRooted.TuranHurwitz.CoefficientDerivation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic

/-!
# Parameter coefficients of formal logarithms

We extract the polynomial parameter from `-log(1-xP)`, over an arbitrary
commutative rational algebra. This is the coefficient step in the unpublished
short proof of A114580 (RealRooted issue #2231).
-/

@[expose] public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Extract a polynomial coefficient from each coefficient of a power series. -/
noncomputable def polynomialCoeff (k : ℕ) :
    PowerSeries (Polynomial R) →ₗ[R] PowerSeries R where
  toFun f := mk fun n ↦ (coeff n f).coeff k
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

/-- Coefficients of coefficientwise polynomial extraction. -/
theorem coeff_polynomialCoeff (k : ℕ) (f : PowerSeries (Polynomial R)) (n : ℕ) :
    coeff n (polynomialCoeff k f) = (coeff n f).coeff k := by
  change coeff n (mk (fun j ↦ (coeff j f).coeff k)) = _
  exact coeff_mk n _

/-- Extracting the parameter in a scalar substitution selects one outer coefficient. -/
theorem polynomialCoeff_subst (f p : PowerSeries R) (hp : constantCoeff p = 0) (k : ℕ) :
    polynomialCoeff k (f.subst (C Polynomial.X * map Polynomial.C p)) =
      C (coeff k f) * p ^ k := by
  let q := C Polynomial.X * map Polynomial.C p
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero' (by
    simp [q, ← coeff_zero_eq_constantCoeff_apply, hp])
  have hpow (j n : ℕ) :
      (coeff n (q ^ j)).coeff k = if j = k then coeff n (p ^ j) else 0 := by
    have he : q ^ j = C (Polynomial.X ^ j) * map Polynomial.C (p ^ j) := by
      simp only [q, mul_pow, ← map_pow]
    rw [he, coeff_C_mul, coeff_map, mul_comm, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero, eq_comm]
  apply PowerSeries.ext
  intro n
  rw [coeff_polynomialCoeff, coeff_subst' hq]
  let φ : Polynomial R →+ R :=
    (Finsupp.applyAddHom k).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  change φ (∑ᶠ j, coeff j f • coeff n (q ^ j)) = _
  rw [φ.map_finsum (coeff_subst_finite' hq f n), finsum_eq_single _ k]
  · change (coeff k f • coeff n (q ^ k)).coeff k = _
    rw [AddMonoidAlgebra.coeff_smul_apply, hpow, ite_eq_left rfl, smul_eq_mul, coeff_C_mul]
  · intro j hj
    change (coeff j f • coeff n (q ^ j)).coeff k = 0
    rw [AddMonoidAlgebra.coeff_smul_apply, hpow, ite_eq_right hj, smul_zero]

variable [Algebra ℚ R]

private theorem log_sign (k : ℕ) : -((algebraMap ℚ R) ((-1 : ℚ) ^ (k + 1) / k)) * (-1 : R) ^ k =
    algebraMap ℚ R (1 / (k : ℚ)) := by
  calc
    _ = algebraMap ℚ R (-((-1 : ℚ) ^ (k + 1) / k) * (-1 : ℚ) ^ k) := by simp
    _ = _ := by
      congr 1
      rw [pow_succ]
      have h : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      calc
        _ = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) / k := by ring
        _ = _ := by rw [h]

/-- The coefficient of positive parameter degree `k` in `-log(1-xP)` is `P^k/k`. -/
theorem polynomialCoeff_neg_logOf_one_sub (p : PowerSeries R)
    (hp : constantCoeff p = 0) {k : ℕ} (hk : k ≠ 0) :
    polynomialCoeff k (-logOf (1 - C Polynomial.X * map Polynomial.C p)) =
      C (algebraMap ℚ R (1 / (k : ℚ))) * p ^ k := by
  have hneg : -(C Polynomial.X * map Polynomial.C p) =
      C Polynomial.X * map Polynomial.C (-p) := by simp
  have hq : HasSubst (C Polynomial.X * map Polynomial.C (-p)) :=
    HasSubst.of_constantCoeff_zero' (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, coeff_map,
        map_neg, coeff_zero_eq_constantCoeff_apply, hp, neg_zero, map_zero, mul_zero])
  have hmap : (map Polynomial.C (log R)).subst
      (C Polynomial.X * map Polynomial.C (-p)) =
        (log R).subst (C Polynomial.X * map Polynomial.C (-p)) := by
    simpa only [Polynomial.algebraMap_eq] using
      RealRooted.TuranHurwitz.subst_map_algebraMap (log R) _ hq
  rw [map_neg, logOf_eq, sub_sub_cancel_left, hneg,
    ← map_log Polynomial.C, hmap,
    polynomialCoeff_subst _ _ (by simp [hp]), coeff_log, ite_eq_right hk]
  calc
    _ = C (-((algebraMap ℚ R) ((-1 : ℚ) ^ (k + 1) / k)) * (-1 : R) ^ k) * p ^ k := by
      rw [neg_pow, map_mul, map_neg, map_pow, map_neg, map_one]
      ring
    _ = _ := by rw [log_sign k]

/-- Positive-degree coefficients of a normalized scalar linear logarithm. -/
theorem coeff_neg_logOf_one_sub_mul_X (a : R) {n : ℕ} (hn : n ≠ 0) :
    coeff n (-logOf (1 - C a * X)) = algebraMap ℚ R (1 / (n : ℚ)) * a ^ n := by
  have he : -(C a * X : PowerSeries R) = (-a) • X := by
    rw [smul_eq_C_mul, map_neg, neg_mul]
  rw [map_neg, logOf_eq, sub_sub_cancel_left, he, ← rescale_eq_subst,
    coeff_rescale, coeff_log, ite_eq_right hn, neg_pow]
  calc
    _ = (-((algebraMap ℚ R) ((-1 : ℚ) ^ (n + 1) / n)) * (-1 : R) ^ n) * a ^ n := by ring
    _ = _ := by rw [log_sign n]

/-- Extracting a positive parameter degree from a normalized affine logarithm
reduces to a power of its normalized quotient. -/
theorem polynomialCoeff_neg_logOf_sub (q b z : PowerSeries R)
    (hq : constantCoeff q = 1) (hz : constantCoeff z = 0)
    (hquot : q * z = b) {k : ℕ} (hk : k ≠ 0) :
    polynomialCoeff k (-logOf (map Polynomial.C q - C Polynomial.X * map Polynomial.C b)) =
      C (algebraMap ℚ R (1 / (k : ℚ))) * z ^ k := by
  let : HasUniqueDiv (Polynomial R) := HasUniqueDiv.of_module_rat _
  have hfac : map Polynomial.C q - C Polynomial.X * map Polynomial.C b =
      map Polynomial.C q * (1 - C Polynomial.X * map Polynomial.C z) := by
    rw [← hquot, map_mul]
    ring
  have hq0 : constantCoeff (map Polynomial.C q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hq, map_one]
  have hz0 : constantCoeff (1 - C Polynomial.X * map Polynomial.C z) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [map_sub, coeff_one, ite_true, coeff_C_mul, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hz, map_zero, mul_zero, sub_zero]
  have hconst : polynomialCoeff k (-logOf (map Polynomial.C q)) = 0 := by
    rw [← map_logOf Polynomial.C q hq, ← map_neg]
    apply PowerSeries.ext
    intro n
    simp only [coeff_polynomialCoeff, coeff_map, Polynomial.coeff_C,
      ite_eq_right hk, map_zero]
  rw [hfac, logOf_mul _ _ hq0 hz0, neg_add, map_add, hconst, zero_add,
    polynomialCoeff_neg_logOf_one_sub z hz hk]

end PowerSeries
