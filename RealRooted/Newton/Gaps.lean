/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RealRooted.Newton.Means
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.Newton.Polynomial
import RealRooted.Derivative.Interlacing
import RealRooted.NewtonAux
import Mathlib.Tactic

/-!
# Adjacent zeros of weighted symmetric means

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `HomogeneousRealRoots.lean` and `SymmetricSlice.lean` for
Shuqi Hu, Changyu Ren and Ziyi Wang, *Newton-Maclaurin type inequalities
for linear combinations of elementary symmetric functions*, arXiv:2410.13913.

The corrected multiplicity direction is upward: a multiple root of a derivative
forces a root of its parent. The existing derivative-interlacing multiplicity
bounds give exactly the implication needed to exclude an internal double zero.
-/

public section

open Polynomial

namespace RealRooted.Newton

/-- A splitting polynomial with nonzero constant coefficient cannot have its
first two nonconstant coefficients zero unless it is constant. -/
private theorem derivative_eq_zero_of_coeff_one_two_eq_zero {p : ℝ[X]} (hs : p.Splits)
    (h0 : p.coeff 0 ≠ 0) (h1 : p.coeff 1 = 0) (h2 : p.coeff 2 = 0) :
    p.derivative = 0 := by
  by_contra hd
  have hdeg : p.natDegree ≠ 0 := derivative_ne_zero.mp hd
  have hdiv : (X - C (0 : ℝ)) ^ 2 ∣ p.derivative := by
    simp only [map_zero, sub_zero, X_pow_dvd_iff]
    intro i hi
    interval_cases i <;> simp [coeff_derivative, h1, h2]
  have hmult : 2 ≤ p.derivative.rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hd).mpr hdiv
  have hparent : p.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero (by
    simpa only [Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero] using h0)
  have hbound := (derivative_interlaces_of_natDegree_ne_zero hs hdeg).toStrictInterl
    |>.rootMultiplicity_bounds 0
  lia

/-- A nonzero coefficient immediately before two adjacent zero coefficients
forces all subsequent coefficients of a real splitting polynomial to vanish. -/
theorem coeff_eq_zero_of_adj_eq_zero {p : ℝ[X]} (hs : p.Splits) {q : ℕ} (hq : 0 < q)
    (hprev : p.coeff (q - 1) ≠ 0) (h0 : p.coeff q = 0) (h1 : p.coeff (q + 1) = 0)
    {r : ℕ} (hqr : q ≤ r) : p.coeff r = 0 := by
  let P := derivative^[q - 1] p
  have hPs : P.Splits := by
    exact (NewtonAux.iterate_derivative_rr hs.natDegree_eq_card_roots.symm (q - 1)).1
      |> Polynomial.splits_iff_card_roots.mpr
  have hP0 : P.coeff 0 ≠ 0 := by
    simp only [P, coeff_iterate_derivative, zero_add, nsmul_eq_mul, Nat.descFactorial_self]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hprev
  have hP1 : P.coeff 1 = 0 := by
    simp only [P, coeff_iterate_derivative, show 1 + (q - 1) = q by lia, h0, smul_zero]
  have hP2 : P.coeff 2 = 0 := by
    simp only [P, coeff_iterate_derivative, show 2 + (q - 1) = q + 1 by lia, h1, smul_zero]
  have hd := derivative_eq_zero_of_coeff_one_two_eq_zero hPs hP0 hP1 hP2
  have hc : P.coeff (r - (q - 1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [derivative_eq_zero.mp hd]; lia)
  have hf : (r.descFactorial (q - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by lia)).ne'
  simp only [P, coeff_iterate_derivative, Nat.sub_add_cancel (by lia : q - 1 ≤ r),
    nsmul_eq_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left hf

/-- An adjacent double zero in the weighted range propagates toward larger indices. -/
theorem weightedMean_eq_zero_of_adj_eq_zero (t : Multiset ℝ) (as : List ℝ) {q r : ℕ}
    (hq : as.length < q) (hprev : weightedMean t as (q - 1) ≠ 0)
    (h0 : weightedMean t as q = 0) (h1 : weightedMean t as (q + 1) = 0)
    (hqr : q ≤ r) (hr : r ≤ t.card) : weightedMean t as r = 0 := by
  by_cases hqn : q + 1 ≤ t.card
  · obtain ⟨p, hp, hs, hc⟩ := exists_weightedMean_polynomial t as (by lia)
    have he (j : ℕ) (hj : as.length ≤ j) (hjn : j ≤ t.card) :
        p.coeff (j - as.length) / ((t.card - as.length).choose (j - as.length) : ℝ) =
          weightedMean t as j := by
      simpa only [Nat.sub_add_cancel hj] using hc (j - as.length) (by lia)
    have hn (j : ℕ) (hj : j ≤ t.card) :
        ((t.card - as.length).choose (j - as.length) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
    have hp0 : p.coeff (q - as.length) = 0 := by
      exact (div_eq_zero_iff.mp ((he q (by lia) (by lia)).trans h0)).resolve_right (hn q (by lia))
    have hp1 : p.coeff (q - as.length + 1) = 0 := by
      rw [show q - as.length + 1 = q + 1 - as.length by lia]
      exact (div_eq_zero_iff.mp ((he (q + 1) (by lia) hqn).trans h1)).resolve_right (hn _ hqn)
    have hp_prev : p.coeff (q - as.length - 1) ≠ 0 := by
      intro hzero
      apply hprev
      rw [← he (q - 1) (by lia) (by lia),
        show q - 1 - as.length = q - as.length - 1 by lia, hzero, zero_div]
    have hz := coeff_eq_zero_of_adj_eq_zero hs (by lia) hp_prev hp0 hp1
      (r := r - as.length) (by lia)
    rw [← he r (by lia) hr, hz, zero_div]
  · have : r = q := by lia
    rwa [this]

end RealRooted.Newton
