/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.RingTheory.Polynomial.Jacobi
import RealRooted.Basic.Coefficients
import RealRooted.Bezoutian.WronskianConverse
public import RealRooted.Legendre.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.Legendre.Roots
import RealRooted.Legendre.CubicEnergy
import RealRooted.Legendre.CubicCentral
import RealRooted.Mathlib.Algebra.Ring.Parity
import RealRooted.SameDegreeDerivative
import RealRooted.Bezoutian.RootEvaluation
import RealRooted.Wronskian.Successor.Signs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# The sign grid at Legendre extrema

The interior Legendre extrema, together with the two endpoints, form a
strict sign grid. This implements the final root-counting step of Theorem 1
in the unpublished manuscript `short-proofs/A176331/REPORT.md`.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted.LegendrePerturbation

/-- The left endpoint value of the shifted Legendre polynomial. -/
theorem shiftedLegendreReal_eval_zero (n : ℕ) : (shiftedLegendreReal n).eval 0 = 1 := by
  rw [shiftedLegendreReal_eq_shiftedJacobi, shiftedJacobi_eval_zero]
  simp [Ring.choose_natCast]

/-- The right endpoint value of the shifted Legendre polynomial. -/
theorem shiftedLegendreReal_eval_one (n : ℕ) :
    (shiftedLegendreReal n).eval 1 = (-1 : ℝ) ^ n := by
  rw [shiftedLegendreReal_eq_shiftedJacobi, shiftedJacobi_eval_one]
  simp [Ring.choose_natCast]

/-- Every stationary point of a shifted Legendre polynomial of degree at
least two lies in the open unit interval. -/
theorem shiftedLegendreReal_derivative_isRoot_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : (shiftedLegendreReal n).derivative.IsRoot x) : x ∈ Ioo (0 : ℝ) 1 := by
  have hd : (shiftedLegendreReal n).natDegree ≠ 0 := by
    rw [shiftedLegendreReal_natDegree]
    lia
  have hm := (mem_roots (derivative_ne_zero.mpr hd)).mpr hx
  have hdeg : 2 ≤ (shiftedLegendreReal n).natDegree := by rwa [shiftedLegendreReal_natDegree]
  exact ⟨lt_roots_derivative_of_lt_roots (shiftedLegendreReal_splits n) hdeg
    (fun r hr => (shiftedLegendreReal_isRoot_mem_Ioo n (isRoot_of_mem_roots hr)).1) x hm,
    roots_derivative_lt_of_roots_lt (shiftedLegendreReal_splits n) hdeg
      (fun r hr => (shiftedLegendreReal_isRoot_mem_Ioo n (isRoot_of_mem_roots hr)).2) x hm⟩

private theorem eval_mul_neg_of_stationary {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : (shiftedLegendreReal n).derivative.IsRoot x) :
    (shiftedLegendreReal n).derivative.derivative.eval x *
      (shiftedLegendreReal n).eval x < 0 := by
  have hb := shiftedLegendreReal_derivative_isRoot_mem_Ioo hn hx
  have he := shiftedLegendreReal_sq_eval_ge (by lia : n ≠ 0) hx
  have hx0 : (shiftedLegendreReal n).derivative.eval x = 0 := hx
  have ho := congrArg (fun q : ℝ[X] => q.eval x)
    (shiftedLegendreReal_differential_equation n)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_ofNat, eval_X, eval_C,
    eval_zero, hx0, mul_zero, add_zero] at ho
  have hp : (0 : ℝ) < (n : ℝ) * (n + 1) := by positivity
  have hL : 0 < (shiftedLegendreReal n).eval x ^ 2 := by
    have hn0 : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have heq : x * (1 - x) * ((shiftedLegendreReal n).derivative.derivative.eval x *
      (shiftedLegendreReal n).eval x) =
        -((n : ℝ) * (n + 1)) * (shiftedLegendreReal n).eval x ^ 2 := by
    linear_combination (shiftedLegendreReal n).eval x * ho
  have hneg : -((n : ℝ) * (n + 1)) * (shiftedLegendreReal n).eval x ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hL
  nlinarith [mul_pos hb.1 (sub_pos.mpr hb.2)]

/-- An increasing grid of `n+1` points, from zero to one, with interior points
at stationary points and strict sign changes of the shifted Legendre polynomial. -/
theorem exists_shiftedLegendreReal_sign_grid (k : ℕ) :
    ∃ r : Fin (k + 3) → ℝ, StrictMono r ∧ r 0 = 0 ∧ r (Fin.last (k + 2)) = 1 ∧
      (∀ i : Fin (k + 1), (shiftedLegendreReal (k + 2)).derivative.IsRoot
        (r i.succ.castSucc)) ∧
      ∀ i : Fin (k + 2),
        (shiftedLegendreReal (k + 2)).eval (r i.castSucc) *
          (shiftedLegendreReal (k + 2)).eval (r i.succ) < 0 := by
  let sgn : ℝ := (-1) ^ (k + 2)
  let f := C sgn * (shiftedLegendreReal (k + 2)).derivative
  let g := C sgn * shiftedLegendreReal (k + 2)
  have hsgn : sgn ^ 2 = 1 := by
    exact Parity.neg_one_pow_sq (k + 2)
  have hsgn0 : sgn ≠ 0 := by dsimp [sgn]; positivity
  have hfdeg : f.natDegree = k + 1 := by
    rw [natDegree_C_mul hsgn0, natDegree_derivative, shiftedLegendreReal_natDegree]
    lia
  have hfpos : HasPosLeadingCoeff f := by
    change 0 < f.leadingCoeff
    simp only [f, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_derivative,
      shiftedLegendreReal_leadingCoeff, shiftedLegendreReal_natDegree]
    have hb : (0 : ℝ) < Nat.choose (2 * (k + 2)) (k + 2) := by
      exact_mod_cast Nat.choose_pos (by lia : k + 2 ≤ 2 * (k + 2))
    change 0 < sgn * (sgn * (Nat.choose (2 * (k + 2)) (k + 2) : ℝ) *
      ((k + 2 : ℕ) : ℝ))
    calc
      _ = sgn ^ 2 * (Nat.choose (2 * (k + 2)) (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) :=
        by ring
      _ > 0 := by rw [hsgn]; positivity
  have hfr {x : ℝ} (hx : f.IsRoot x) :
      (shiftedLegendreReal (k + 2)).derivative.IsRoot x := by
    have h := hx
    change (C sgn * (shiftedLegendreReal (k + 2)).derivative).eval x = 0 at h
    rw [eval_mul, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left hsgn0
  have hW (x : ℝ) (hx : f.IsRoot x) : f.derivative.eval x * g.eval x < 0 := by
    have hneg := eval_mul_neg_of_stationary (by lia : 2 ≤ k + 2) (hfr hx)
    simp only [f, g, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_mul, eval_C]
    calc
      _ = sgn ^ 2 * ((shiftedLegendreReal (k + 2)).derivative.derivative.eval x *
          (shiftedLegendreReal (k + 2)).eval x) := by ring
      _ < 0 := by rwa [hsgn, one_mul]
  have hfsplit : f.Splits := ((shiftedLegendreReal_splits (k + 2)).derivative).C_mul _
  have hfnodup : f.roots.Nodup := by
    apply Polynomial.roots_nodup_of_splits_and_simple
    intro x hx hd
    simpa [hd.eq_zero] using hW x hx
  obtain ⟨s, hsmono, hsroot⟩ := Polynomial.exists_strictMono_roots hfsplit hfdeg hfnodup
  have hsbound (i : Fin (k + 1)) : 0 < s i ∧ s i < 1 :=
    shiftedLegendreReal_derivative_isRoot_mem_Ioo (by lia : 2 ≤ k + 2) (hfr (hsroot i))
  have hsign := eval_mul_neg_one_pow_neg_of_derivative_mul_neg
    hfpos hfdeg hW s hsmono hsroot
  let r : Fin (k + 3) → ℝ := Fin.cons 0 (Fin.snoc s 1)
  have hsnoc : StrictMono (Fin.snoc s 1) := by
    rw [← Fin.insertNth_last' 1 s]
    apply (Fin.strictMono_insertNth_iff (Fin.last (k + 1)) 1 s).mpr
    refine ⟨hsmono, fun i _ => (hsbound i).2, ?_⟩
    intro i hi
    exact (not_le_of_gt i.castSucc_lt_last hi).elim
  have hrmono : StrictMono r := by
    apply Fin.strictMono_cons.mpr
    refine ⟨?_, hsnoc⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.snoc_castSucc] using (hsbound j).1
  have hrcritical (i : Fin (k + 1)) : r i.succ.castSucc = s i := by
    simp [r]
  have hgzero : g.eval 0 = (-1 : ℝ) ^ k := by
    simp only [g, eval_mul, eval_C, shiftedLegendreReal_eval_zero, mul_one, sgn,
      pow_add, pow_two]
    ring
  have hgone : g.eval 1 = 1 := by
    simp only [g, eval_mul, eval_C, shiftedLegendreReal_eval_one]
    change sgn * sgn = 1
    nlinarith only [hsgn]
  have hrzero : r 0 = 0 := by simp [r]
  have hrlast : r (Fin.last (k + 2)) = 1 := by simp [r]
  have hsigng : ∀ i : Fin (k + 2), g.eval (r i.castSucc) * g.eval (r i.succ) < 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := hsign 0
      change g.eval (r 0) * g.eval (r (0 : Fin (k + 1)).succ.castSucc) < 0
      rw [hrzero, hrcritical, hgzero]
      simpa only [Fin.val_zero, Nat.sub_zero, mul_comm] using h
    · refine Fin.lastCases ?_ (fun h => ?_) j
      · have h := hsign (Fin.last k)
        change g.eval (r (Fin.last k).succ.castSucc) * g.eval (r (Fin.last (k + 2))) < 0
        rw [hrcritical, hrlast, hgone, mul_one]
        simpa using h
      · have ha := hsign h.castSucc
        have hb := hsign h.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
        have hn : k - h.val = k - (h.val + 1) + 1 := by lia
        rw [hn, pow_succ] at ha
        have hprod : g.eval (s h.castSucc) * g.eval (s h.succ) < 0 := by
          rcases neg_one_pow_eq_or ℝ (k - (h.val + 1)) with hp | hp
          · rw [hp] at ha hb
            exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
          · rw [hp] at ha hb
            exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
        change g.eval (r h.castSucc.succ.castSucc) * g.eval (r h.succ.succ.castSucc) < 0
        rw [hrcritical, hrcritical]
        exact hprod
  refine ⟨r, hrmono, by simp [r], by simp [r], ?_, ?_⟩
  · intro i
    rw [hrcritical]
    exact hfr (hsroot i)
  · intro i
    have h := hsigng i
    simp only [g, eval_mul, eval_C] at h
    have heq : (sgn * (shiftedLegendreReal (k + 2)).eval (r i.castSucc)) *
        (sgn * (shiftedLegendreReal (k + 2)).eval (r i.succ)) =
      (shiftedLegendreReal (k + 2)).eval (r i.castSucc) *
        (shiftedLegendreReal (k + 2)).eval (r i.succ) := by
      calc
        _ = sgn ^ 2 * ((shiftedLegendreReal (k + 2)).eval (r i.castSucc) *
          (shiftedLegendreReal (k + 2)).eval (r i.succ)) := by ring
        _ = _ := by rw [hsgn, one_mul]
    rwa [heq] at h

/-- Agreement of signs at the Legendre extrema and endpoints forces all roots
to be simple and in the open unit interval. -/
theorem splits_nodup_of_sign_at_legendre_extrema (k : ℕ) {q : ℝ[X]}
    (hqdeg : q.natDegree ≤ k + 2) (hq0 : q.eval 0 = 1)
    (hq1 : q.eval 1 = (-1 : ℝ) ^ (k + 2))
    (hcritical : ∀ x, (shiftedLegendreReal (k + 2)).derivative.IsRoot x →
      0 < q.eval x * (shiftedLegendreReal (k + 2)).eval x) :
    q.natDegree = k + 2 ∧ q.Splits ∧ q.roots.Nodup ∧
      ∀ x ∈ q.roots, 0 < x ∧ x < 1 := by
  obtain ⟨r, hrmono, hr0, hr1, hrcritical, hsign⟩ :=
    exists_shiftedLegendreReal_sign_grid k
  have hpos (i : Fin (k + 3)) :
      0 < q.eval (r i) * (shiftedLegendreReal (k + 2)).eval (r i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hr0, hq0, shiftedLegendreReal_eval_zero, one_mul]
      norm_num
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · change 0 < q.eval (r (Fin.last (k + 2))) *
          (shiftedLegendreReal (k + 2)).eval (r (Fin.last (k + 2)))
        rw [hr1, hq1, shiftedLegendreReal_eval_one, ← sq]
        exact sq_pos_of_ne_zero (by positivity)
      · change 0 < q.eval (r j.succ.castSucc) *
          (shiftedLegendreReal (k + 2)).eval (r j.succ.castSucc)
        exact hcritical _ (hrcritical j)
  have hsignq (i : Fin (k + 2)) : q.eval (r i.castSucc) * q.eval (r i.succ) < 0 := by
    have hmul := mul_pos (hpos i.castSucc) (hpos i.succ)
    have heq : (q.eval (r i.castSucc) * (shiftedLegendreReal (k + 2)).eval (r i.castSucc)) *
        (q.eval (r i.succ) * (shiftedLegendreReal (k + 2)).eval (r i.succ)) =
      (q.eval (r i.castSucc) * q.eval (r i.succ)) *
        ((shiftedLegendreReal (k + 2)).eval (r i.castSucc) *
          (shiftedLegendreReal (k + 2)).eval (r i.succ)) := by ring
    rw [heq] at hmul
    rcases mul_pos_iff.mp hmul with h | h
    · exact (not_lt_of_ge (hsign i).le h.2).elim
    · exact h.1
  have hqne : q ≠ 0 := by
    intro hq
    simp [hq] at hq0
  have h := Polynomial.splits_nodup_roots_of_strict_sign_changes hqne hqdeg r hrmono hsignq
  simpa only [hr0, hr1] using h

end RealRooted.LegendrePerturbation
