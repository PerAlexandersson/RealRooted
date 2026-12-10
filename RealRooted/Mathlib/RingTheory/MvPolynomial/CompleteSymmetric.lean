/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Higher Lorentzian binary forms: CompleteSymmetric

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/RingTheory/MvPolynomial/CompleteSymmetric.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section


namespace Multiset

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- hsymm; adapted from `PaperLib.RingTheory.MvPolynomial.CompleteSymmetric`. -/
noncomputable def hsymm (s : Multiset R) (n : ℕ) : R :=
  (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod.coeff n

theorem hsymm_def (s : Multiset R) (n : ℕ) :
    hsymm s n = (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod.coeff n := by
  rfl

theorem mk_hsymm_eq_prod_mk_pow (s : Multiset R) :
    PowerSeries.mk (fun n ↦ hsymm s n) =
      (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod :=
  PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_mk, hsymm_def]

@[simp]
theorem hsymm_zero_degree (s : Multiset R) : hsymm s 0 = 1 := by
  rw [hsymm_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_multiset_prod]
  refine Multiset.prod_eq_one fun y hy ↦ ?_
  rcases Multiset.mem_map.mp hy with ⟨p, hp, rfl⟩
  rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
  simp

theorem mk_esymm_eq_prod_one_add_X (s : Multiset R) :
    PowerSeries.mk (fun n ↦ s.esymm n) =
      (s.map fun x ↦ 1 + PowerSeries.C x * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [Multiset.map_zero, Multiset.prod_zero, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), Multiset.esymm_of_card_lt (by simp)]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Multiset.esymm_cons, add_mul, one_mul, _root_.map_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]

end CommSemiring

end Multiset

namespace MvPolynomial

theorem aeval_hsymm_eq_multiset_hsymm {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (f : σ → S) (n : ℕ) :
    MvPolynomial.aeval f (MvPolynomial.hsymm σ R n) =
      Multiset.hsymm (Finset.univ.val.map f) n := by
  have h := congrArg (PowerSeries.coeff n) (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R) f)
  rw [PowerSeries.coeff_mk] at h
  rw [h, Multiset.hsymm_def, Multiset.map_map]
  rfl

theorem eval_hsymm_eq_multiset_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (f : σ → R) (n : ℕ) :
    MvPolynomial.eval f (MvPolynomial.hsymm σ R n) =
      Multiset.hsymm (Finset.univ.val.map f) n := by
  simpa only [MvPolynomial.aeval_eq_eval] using aeval_hsymm_eq_multiset_hsymm (R := R) f n

end MvPolynomial

namespace Multiset

section Bridges

variable {R : Type*} [CommSemiring R]

end Bridges

section CommRing

variable {R : Type*} [CommRing R]

theorem mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (s : Multiset R) :
    PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) =
      (s.map fun x ↦ 1 - PowerSeries.C x * PowerSeries.X).prod := by
  rw [← PowerSeries.rescale_mk, mk_esymm_eq_prod_one_add_X, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply, _root_.map_add, _root_.map_mul, _root_.map_one, _root_.map_neg,
    PowerSeries.rescale_X, PowerSeries.rescale_C]
  ring

theorem mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (s : Multiset R) :
    PowerSeries.mk (fun n ↦ hsymm s n) *
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) = 1 := by
  rw [mk_hsymm_eq_prod_mk_pow, mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      mul_mul_mul_comm, TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a, one_mul, ih]

theorem sum_range_neg_one_pow_mul_esymm_mul_hsymm (s : Multiset R) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * s.esymm j * hsymm s (k - j) = 0 := by
  have hprod :
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) *
        PowerSeries.mk (fun n ↦ hsymm s n) = 1 := by
    rw [mul_comm]
    exact mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one s
  have h := congrArg (PowerSeries.coeff k) hprod
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by lia),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_mk] using h

end CommRing

section Witnesses

end Witnesses

end Multiset
