/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.LaurentSection
public import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Hessenberg
import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-!
# Generating functions for Hessenberg Toeplitz sections

For a polynomial `Q` with constant coefficient one, the Laurent symbol is `Q(z) / z`.
The characteristic polynomials of its finite sections have generating function
`1 / (Q(z) - t z)`. This is the algebraic first step of the Hessenberg specialization
of Schmidt--Spitzer, tracked in RealRooted issue #2529. The proof uses the existing
Hessenberg determinant identity and holds over any commutative ring.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Toeplitz

variable {R : Type*} [CommRing R]

/-- The coefficient function of the Laurent polynomial `Q(z) / z`. -/
def hessenbergSymbol (Q : R[X]) (k : ℤ) : R :=
  if k < -1 then 0 else Q.coeff (k + 1).toNat

private theorem det_coeff_invOfUnit (p : R[X]) (hp : p.coeff 0 = 1) (n : ℕ) :
    (Matrix.of (fun i j : Fin n =>
      if j.val ≤ i.val + 1 then -p.coeff (i.val + 1 - j.val) else 0)).det =
        PowerSeries.coeff n (PowerSeries.invOfUnit (p : PowerSeries R) 1) := by
  let v (k : ℕ) := PowerSeries.coeff k (PowerSeries.invOfUnit (p : PowerSeries R) 1)
  let A : Matrix ℕ ℕ R := fun i j => if j ≤ i + 1 then -p.coeff (i + 1 - j) else 0
  have hzero : v 0 = 1 := by
    simp [v, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hA (i j : ℕ) (hij : i + 1 < j) : A i j = 0 := by
    simp [A, not_le.mpr hij]
  have hsuper (i : ℕ) : A i (i + 1) = -1 := by simp [A, hp]
  have hv (i : ℕ) : ∑ j ∈ Finset.range (i + 2), A i j * v j = 0 := by
    have h := congrArg (PowerSeries.coeff (i + 1))
      (PowerSeries.invOfUnit_mul (p : PowerSeries R) 1
        (by simpa only [Polynomial.constantCoeff_coe, Units.val_one] using hp))
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false] at h
    calc
      _ = -(∑ j ∈ Finset.range (i + 2), v j * p.coeff (i + 1 - j)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ i + 1 := by
          have := Finset.mem_range.mp hj
          lia
        simp only [A, ite_eq_left hj', neg_mul, mul_comm]
      _ = 0 := by simpa only [v, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd, neg_zero]
        using congrArg Neg.neg h
  cases n with
  | zero => simpa only [Matrix.det_isEmpty] using hzero.symm
  | succ n =>
    have hd := Matrix.det_eq_superdiagonal_prod_mul_of_mulVec_eq_single
      (A.submatrix (Fin.val : Fin (n + 1) → ℕ) Fin.val)
      (fun i j hij => hA i.val j.val hij) (fun j => v j.val) hzero _
      (Matrix.leading_mulVec_eq_single_of_sum_eq_zero A v hA hv n)
    simp only [Matrix.submatrix_apply, Fin.val_castSucc, Fin.val_succ, hsuper,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_mul, neg_neg] at hd
    have hsign : (-1 : R) ^ n * (-1) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simpa only [A, Matrix.submatrix, Matrix.of, v, ← mul_assoc, hsign, one_mul] using hd

/-- The characteristic polynomial of a finite Hessenberg Toeplitz section is the coefficient
of the reciprocal denominator `Q(z) - t z`. No root simplicity hypothesis is needed. -/
theorem eval_charpoly_hessenbergSymbol (Q : R[X]) (hQ : Q.coeff 0 = 1) (t : R) (n : ℕ) :
    (laurentSection (hessenbergSymbol Q) n).charpoly.eval t =
      PowerSeries.coeff n
        (PowerSeries.invOfUnit ((Q - C t * X : R[X]) : PowerSeries R) 1) := by
  rw [Matrix.eval_charpoly]
  have hm : Matrix.scalar (Fin n) t - laurentSection (hessenbergSymbol Q) n =
      Matrix.of (fun i j : Fin n =>
        if j.val ≤ i.val + 1 then -(Q - C t * X).coeff (i.val + 1 - j.val) else 0) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      laurentSection, hessenbergSymbol, Matrix.of_apply, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X]
    by_cases hij : i = j
    · subst j
      simp
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [ite_eq_right hij]
      by_cases hj : j.val ≤ i.val + 1
      · have ht : ((i : ℤ) - (j : ℤ) + 1).toNat = i.val + 1 - j.val := by
          rw [show (i : ℤ) - (j : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) - j.val by
            push_cast; ring, ← Int.ofNat_sub hj]
          rfl
        have hn : ¬(i : ℤ) - (j : ℤ) < -1 := by lia
        have hd : i.val + 1 - j.val ≠ 1 := by lia
        simp only [ite_eq_right hn, ite_eq_left hj, ht, ite_eq_right hd.symm,
          mul_zero, sub_zero, zero_sub]
      · have hn : (i : ℤ) - (j : ℤ) < -1 := by lia
        simp only [ite_eq_left hn, ite_eq_right hj, sub_zero]
  rw [hm]
  apply det_coeff_invOfUnit
  simp [hQ]

/-- The generating series of the characteristic polynomials, evaluated at `t`, is the
formal reciprocal of `Q(z) - t z`. -/
theorem charpoly_hessenbergSymbol_series (Q : R[X]) (hQ : Q.coeff 0 = 1) (t : R) :
    PowerSeries.mk (fun n => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) *
      ((Q - C t * X : R[X]) : PowerSeries R) = 1 := by
  have hs : PowerSeries.mk
      (fun n => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) =
        PowerSeries.invOfUnit ((Q - C t * X : R[X]) : PowerSeries R) 1 := by
    ext n
    simpa only [PowerSeries.coeff_mk] using eval_charpoly_hessenbergSymbol Q hQ t n
  rw [hs]
  apply PowerSeries.invOfUnit_mul
  simp [hQ]

private theorem geometric_mul_sub {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    PowerSeries.mk (fun n => z⁻¹ ^ n) *
      ((X - C z : K[X]) : PowerSeries K) = PowerSeries.C (-z) := by
  have h := congrArg (PowerSeries.rescale z⁻¹) (PowerSeries.mk_one_mul_one_sub_eq_one K)
  have he : PowerSeries.rescale z⁻¹ (PowerSeries.mk 1) =
      PowerSeries.mk (fun n => z⁻¹ ^ n) := by
    ext n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one]
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, he] at h
  have hf : ((X - C z : K[X]) : PowerSeries K) =
      PowerSeries.C (-z) * (1 - PowerSeries.C z⁻¹ * PowerSeries.X) := by
    simp only [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, mul_sub,
      mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hz, map_neg, map_one]
    ring
  rw [hf, mul_left_comm, h, mul_one]

private theorem coeff_invOfUnit_eq_sum {K ι : Type*} [Field K]
    (p : K[X]) (hp : p.coeff 0 = 1) (s : Finset ι) (z : ι → K)
    (hs : s.Nonempty) (hz : Set.InjOn z s) (a : K)
    (hfactor : p = C a * Lagrange.nodal s z) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (p : PowerSeries K) 1) =
      ∑ i ∈ s, -(z i * p.derivative.eval (z i))⁻¹ * (z i)⁻¹ ^ n := by
  classical
  have ha : a ≠ 0 := by
    intro h
    simp only [h, map_zero, zero_mul] at hfactor
    simp only [hfactor, Polynomial.coeff_zero, zero_ne_one] at hp
  have hroot (i : ι) (hi : i ∈ s) : p.eval (z i) = 0 := by
    simp only [hfactor, Polynomial.eval_mul, Polynomial.eval_C,
      Lagrange.eval_nodal_at_node hi, mul_zero]
  have hzn (i : ι) (hi : i ∈ s) : z i ≠ 0 := by
    intro h
    have hr := hroot i hi
    rw [h, ← Polynomial.coeff_zero_eq_eval_zero, hp] at hr
    exact one_ne_zero hr
  have hd (i : ι) : p.derivative.eval (z i) =
      a * (Lagrange.nodal s z).derivative.eval (z i) := by
    simp only [hfactor, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hb (i : ι) (hi : i ∈ s) :
      C (p.derivative.eval (z i))⁻¹ * (C a * Lagrange.nodal (s.erase i) z) =
        Lagrange.basis s z i := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
      ← Lagrange.nodal_erase_eq_nodal_div hi,
      Lagrange.nodalWeight_eq_eval_derivative_nodal hi, hd]
    simp only [mul_inv_rev, ← mul_assoc, ← map_mul]
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  let F : PowerSeries K := ∑ i ∈ s,
    PowerSeries.C (-(z i * p.derivative.eval (z i))⁻¹) *
      PowerSeries.mk (fun n => (z i)⁻¹ ^ n)
  have hmul : F * (p : PowerSeries K) = 1 := by
    dsimp only [F]
    rw [Finset.sum_mul]
    have he (i : ι) (hi : i ∈ s) :
        PowerSeries.C (-(z i * p.derivative.eval (z i))⁻¹) *
            PowerSeries.mk (fun n => (z i)⁻¹ ^ n) * (p : PowerSeries K) =
          ((Lagrange.basis s z i : K[X]) : PowerSeries K) := by
      have hp' : p = (X - C (z i)) * (C a * Lagrange.nodal (s.erase i) z) := by
        rw [hfactor, Lagrange.nodal_eq_mul_nodal_erase hi]
        ring
      conv_lhs => arg 2; rw [hp']
      rw [Polynomial.coe_mul, ← mul_assoc,
        mul_assoc (PowerSeries.C _), geometric_mul_sub (z i) (hzn i hi),
        ← map_mul]
      have hc : -(z i * p.derivative.eval (z i))⁻¹ * -z i =
          (p.derivative.eval (z i))⁻¹ := by
        rw [mul_inv_rev]
        field_simp [hzn i hi]
      rw [hc, ← Polynomial.coe_C, ← Polynomial.coe_mul, hb i hi]
    rw [Finset.sum_congr rfl he]
    change (∑ i ∈ s, Polynomial.coeToPowerSeries.ringHom (Lagrange.basis s z i)) = 1
    rw [← map_sum]
    have hi : ∑ i ∈ s, Lagrange.basis s z i = 1 := by
      simpa only [Lagrange.interpolate_apply, Pi.one_apply, map_one, one_mul] using
        Lagrange.interpolate_one hz hs
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, hi, Polynomial.coe_one]
  have heq : F = PowerSeries.invOfUnit (p : PowerSeries K) 1 := by
    calc
      F = F * ((p : PowerSeries K) * PowerSeries.invOfUnit (p : PowerSeries K) 1) := by
        rw [PowerSeries.mul_invOfUnit _ _ (by simpa using hp), mul_one]
      _ = _ := by rw [← mul_assoc, hmul, one_mul]
  rw [← heq]
  simp only [F, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

/-- At distinct roots of the denominator, the Hessenberg characteristic polynomials are a
finite exponential sum with the residue coefficients from issue #2529. The factorization
hypothesis states that the displayed list contains all roots, with no multiplicities. -/
theorem eval_charpoly_hessenbergSymbol_eq_sum {K ι : Type*} [Field K]
    (Q : K[X]) (hQ : Q.coeff 0 = 1) (t : K) (s : Finset ι) (z : ι → K)
    (hs : s.Nonempty) (hz : Set.InjOn z s) (a : K)
    (hfactor : Q - C t * X = C a * Lagrange.nodal s z) (n : ℕ) :
    (laurentSection (hessenbergSymbol Q) n).charpoly.eval t =
      ∑ i ∈ s, -(z i * (Q - C t * X).derivative.eval (z i))⁻¹ * (z i)⁻¹ ^ n := by
  rw [eval_charpoly_hessenbergSymbol Q hQ]
  apply coeff_invOfUnit_eq_sum _ _ s z hs hz a hfactor
  simp [hQ]

/-- Distinct inverse branches of a normalized Hessenberg symbol cannot differ by a constant
factor on an infinite parameter set. The constant coefficient one rules out rotational
symmetries. This is the algebraic nondegeneracy argument needed in issue #2529. -/
theorem eq_one_of_hessenberg_roots_proportional {K : Type*} [Field K]
    (Q : K[X]) (hQ : Q.coeff 0 = 1) {S : Set K} (hS : S.Infinite)
    (u v : K → K) (c : K)
    (hu : ∀ t ∈ S, Q.eval (u t) = t * u t)
    (hv : ∀ t ∈ S, Q.eval (v t) = t * v t)
    (hc : ∀ t ∈ S, v t = c * u t) : c = 1 := by
  have hun (t : K) (ht : t ∈ S) : u t ≠ 0 := by
    intro h
    have he := hu t ht
    simp only [h, ← Polynomial.coeff_zero_eq_eval_zero, hQ, mul_zero] at he
    exact one_ne_zero he
  have hinj : Set.InjOn u S := by
    intro x hx y hy hxy
    apply mul_right_cancel₀ (hun y hy)
    rw [← hu y hy, ← hxy, hu x hx, hxy]
  let p := Q.comp (C c * X) - C c * Q
  have heval (t : K) (ht : t ∈ S) : p.IsRoot (u t) := by
    change p.eval (u t) = 0
    simp only [p, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [← hc t ht, hv t ht, hc t ht, hu t ht]
    ring
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((hS.image hinj).mono (by rintro _ ⟨t, ht, rfl⟩; exact heval t ht))
  have he := congrArg (fun q : K[X] => q.eval 0) hp
  simp only [p, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    hQ, mul_one, Polynomial.eval_zero] at he
  exact (sub_eq_zero.mp he).symm

/-- Only finitely many spectral parameters of a normalized Hessenberg symbol have a multiple
inverse root. They are critical values of `Q(z) / z`; the critical polynomial has constant
coefficient minus one, so it is nonzero. -/
theorem finite_hessenberg_multipleRoot_parameters {K : Type*} [Field K]
    (Q : K[X]) (hQ : Q.coeff 0 = 1) :
    Set.Finite {t : K | ∃ w : K, (Q - C t * X).eval w = 0 ∧
      (Q - C t * X).derivative.eval w = 0} := by
  let p := X * Q.derivative - Q
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : K[X] => q.coeff 0) h
    simp [p, hQ] at he
  apply ((Polynomial.finite_setOfPred_isRoot hp).image (fun w => Q.derivative.eval w)).subset
  rintro t ⟨w, hw, hd⟩
  have hd' : Q.derivative.eval w = t := by
    have he : Q.derivative.eval w - t = 0 := by simpa using hd
    exact sub_eq_zero.mp he
  have hw' : Q.eval w = t * w := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] using hw
  refine ⟨w, ?_, hd'⟩
  change p.eval w = 0
  simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, hd', hw']
  ring

end RealRooted.Toeplitz
