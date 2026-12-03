/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Collision parameters and rotational symmetries of general bands

For `Q(0) ≠ 0` and positive negative bandwidth `r`, collisions of
`Q(z) - t z^r` occur at the critical values of `Q(z) / z^r`. The critical
polynomial is `X Q' - r Q`, whose constant coefficient is nonzero.
Proportional inverse branches yield a rotational symmetry of the entire
symbol. These algebraic steps support Schmidt--Spitzer in issue #2529.

The full spectral target is P. Schmidt and F. Spitzer, *The Toeplitz matrices
of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). The results here are preparatory or restricted as stated.
-/

public section

open Polynomial

namespace RealRooted.Toeplitz

/-- Every label in a complete inverse-root factorization satisfies the symbol
root equation. No distinctness or nonvanishing hypothesis is needed. -/
theorem eval_banded_root_of_factorization {K : Type*} [Field K] {N r : ℕ}
    (Q : K[X]) (t a : K) (z : Fin N → K)
    (hf : Q - C t * X ^ r = C a * ∏ i, (X - C (z i))) (i : Fin N) :
    Q.eval (z i) = t * z i ^ r := by
  have he := congrArg (fun p : K[X] => p.eval (z i)) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at he
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [sub_self]), mul_zero] at he
  exact sub_eq_zero.mp he

/-- An inverse root of a genuine banded symbol is nonzero. -/
theorem banded_root_ne_zero_of_eval {K : Type*} [Field K] (Q : K[X])
    {r : ℕ} (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0) {t w : K}
    (hw : Q.eval w = t * w ^ r) : w ≠ 0 := by
  intro h
  rw [h, zero_pow hr, mul_zero, ← coeff_zero_eq_eval_zero] at hw
  exact hQ hw

/-- Varying the coefficient of a power below the degree preserves the degree. -/
theorem natDegree_banded_denominator {K : Type*} [Field K] (Q : K[X])
    {r : ℕ} (hr : r < Q.natDegree) (t : K) :
    (Q - C t * X ^ r).natDegree = Q.natDegree := by
  apply natDegree_sub_eq_left_of_natDegree_lt
  exact (natDegree_C_mul_le t (X ^ r)).trans_lt (by rwa [natDegree_X_pow])

/-- There are only finitely many collision parameters for a banded symbol.
The roots of `X Q' - r Q` contain every inverse root at a collision. -/
theorem finite_banded_multipleRoot_parameters {K : Type*} [Field K] [CharZero K]
    (Q : K[X]) {r : ℕ} (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0) :
    Set.Finite {t : K | ∃ w : K, (Q - C t * X ^ r).eval w = 0 ∧
      (Q - C t * X ^ r).derivative.eval w = 0} := by
  let p := X * Q.derivative - C (r : K) * Q
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : K[X] => q.coeff 0) h
    have hn : (r : K) * Q.coeff 0 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hr) hQ
    apply hn
    simpa only [p, coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_X, zero_mul,
      eval_C, zero_sub, eval_zero, neg_eq_zero] using he
  apply ((Polynomial.finite_setOfPred_isRoot hp).image
    (fun w => Q.eval w / w ^ r)).subset
  rintro t ⟨w, hw, hd⟩
  have hw' : Q.eval w = t * w ^ r := by
    simpa only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] using hw
  have hwn := banded_root_ne_zero_of_eval Q hr hQ hw'
  have hd' : Q.derivative.eval w = t * ((r : K) * w ^ (r - 1)) := by
    simpa only [derivative_sub, derivative_C_mul, derivative_X_pow, eval_sub, eval_mul,
      eval_C, eval_pow, eval_X, sub_eq_zero] using hd
  refine ⟨w, ?_, ?_⟩
  · change p.eval w = 0
    simp only [p, eval_sub, eval_mul, eval_X, eval_C, hd', hw']
    have hpow : w * w ^ (r - 1) = w ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]
    calc
      w * (t * ((r : K) * w ^ (r - 1))) - (r : K) * (t * w ^ r) =
          t * (r : K) * (w * w ^ (r - 1)) - (r : K) * (t * w ^ r) := by ring
      _ = 0 := by rw [hpow]; ring
  · change Q.eval w / w ^ r = t
    rw [hw', mul_div_cancel_right₀ _ (pow_ne_zero _ hwn)]

/-- Proportional inverse branches over an infinite parameter set give a polynomial
rotational identity. This does not assume analytic branches. -/
theorem comp_eq_of_banded_roots_proportional {K : Type*} [Field K]
    (Q : K[X]) {r : ℕ} (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0)
    {S : Set K} (hS : S.Infinite) (u v : K → K) (c : K)
    (hu : ∀ t ∈ S, Q.eval (u t) = t * u t ^ r)
    (hv : ∀ t ∈ S, Q.eval (v t) = t * v t ^ r)
    (hc : ∀ t ∈ S, v t = c * u t) :
    Q.comp (C c * X) = C (c ^ r) * Q := by
  have hinj : Set.InjOn u S := by
    intro x hx y hy hxy
    apply mul_right_cancel₀
      (pow_ne_zero r (banded_root_ne_zero_of_eval Q hr hQ (hu y hy)))
    rw [← hu y hy, ← hxy, hu x hx, hxy]
  let p := Q.comp (C c * X) - C (c ^ r) * Q
  have heval (t : K) (ht : t ∈ S) : p.IsRoot (u t) := by
    change p.eval (u t) = 0
    simp only [p, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
    rw [← hc t ht, hv t ht, hc t ht, hu t ht, mul_pow]
    ring
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((hS.image hinj).mono (by rintro _ ⟨t, ht, rfl⟩; exact heval t ht))
  exact sub_eq_zero.mp hp

/-- Any rotational symmetry of a symbol with pole order `r` has `c^r = 1`.
This is the obstruction that replaces `c = 1` for Hessenberg symbols. -/
theorem pow_eq_one_of_banded_roots_proportional {K : Type*} [Field K]
    (Q : K[X]) {r : ℕ} (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0)
    {S : Set K} (hS : S.Infinite) (u v : K → K) (c : K)
    (hu : ∀ t ∈ S, Q.eval (u t) = t * u t ^ r)
    (hv : ∀ t ∈ S, Q.eval (v t) = t * v t ^ r)
    (hc : ∀ t ∈ S, v t = c * u t) : c ^ r = 1 := by
  have he := congrArg (fun p : K[X] => p.eval 0)
    (comp_eq_of_banded_roots_proportional Q hr hQ hS u v c hu hv hc)
  simp only [eval_comp, eval_mul, eval_C, eval_X, mul_zero,
    ← coeff_zero_eq_eval_zero] at he
  exact mul_right_cancel₀ hQ (by simpa only [one_mul] using he.symm)

/-- Each nonzero coefficient fixes the corresponding power of a proportionality
constant. Together with the pole order this describes all rotational symmetries. -/
theorem pow_eq_one_of_banded_roots_proportional_coeff {K : Type*} [Field K]
    (Q : K[X]) {r : ℕ} (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0)
    {S : Set K} (hS : S.Infinite) (u v : K → K) (c : K)
    (hu : ∀ t ∈ S, Q.eval (u t) = t * u t ^ r)
    (hv : ∀ t ∈ S, Q.eval (v t) = t * v t ^ r)
    (hc : ∀ t ∈ S, v t = c * u t) {k : ℕ} (hk : Q.coeff k ≠ 0) :
    c ^ k = 1 := by
  have he := congrArg (fun p : K[X] => p.coeff k)
    (comp_eq_of_banded_roots_proportional Q hr hQ hS u v c hu hv hc)
  rw [comp_C_mul_X_coeff, coeff_C_mul,
    pow_eq_one_of_banded_roots_proportional Q hr hQ hS u v c hu hv hc,
    one_mul] at he
  exact mul_left_cancel₀ hk (by simpa only [mul_one] using he)

/-- With primitive band exponents, proportional inverse branches must agree.
The gcd condition says that the Laurent symbol does not factor through `z ↦ z^d`
for an integer `d > 1`. -/
theorem eq_one_of_banded_roots_proportional {K : Type*} [Field K]
    (Q : K[X]) {r : ℕ} (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id))
    {S : Set K} (hS : S.Infinite) (u v : K → K) (c : K)
    (hu : ∀ t ∈ S, Q.eval (u t) = t * u t ^ r)
    (hv : ∀ t ∈ S, Q.eval (v t) = t * v t ^ r)
    (hc : ∀ t ∈ S, v t = c * u t) : c = 1 := by
  have hdr : orderOf c ∣ r := orderOf_dvd_iff_pow_eq_one.mpr
    (pow_eq_one_of_banded_roots_proportional Q hr hQ hS u v c hu hv hc)
  have hdQ : orderOf c ∣ Q.support.gcd id := Finset.dvd_gcd_iff.mpr fun k hk =>
    orderOf_dvd_iff_pow_eq_one.mpr
      (pow_eq_one_of_banded_roots_proportional_coeff Q hr hQ hS u v c hu hv hc
        (mem_support_iff.mp hk))
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hprim ▸ Nat.dvd_gcd hdr hdQ))

end RealRooted.Toeplitz
