module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
import RealRooted.IteratedDerivativeShift
import RealRooted.RootContinuity
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Repeated-root perturbations of monic real-rooted polynomials

At a repeated root of multiplicity `m`, rescaling space by `ε` and time by
`ε ^ m` leaves only the constant term of the first variation. The resulting
limit is `X ^ m + C c`. For `m ≥ 3`, splitting forces `c = 0`; at `m = 2`,
it forces `c ≤ 0`. These are the local obstructions in the necessity proof
of the generator classification.
Source: the repeated-root perturbation argument in RealRooted issue #2173,
unpublished manuscript. The coefficient limits in this file are hypotheses;
this file does not establish them for a general operator exponential.
-/

public section

noncomputable section

open Polynomial Filter Topology

namespace RealRooted.GeneratorClassification

/-- A real binomial of degree at least three splits only when its constant term vanishes. -/
theorem splits_X_pow_add_C_iff {m : ℕ} (hm : 3 ≤ m) (c : ℝ) :
    (X ^ m + C c : ℝ[X]).Splits ↔ c = 0 := by
  constructor
  · intro hs
    by_contra hc
    have hdeg : 1 ≤ (X ^ m + C c : ℝ[X]).natDegree := by
      have hcoeff : (X ^ m + C c : ℝ[X]).coeff m = 1 := by
        simp only [coeff_add, coeff_X_pow_self, coeff_C, ite_eq_right (by lia : m ≠ 0), add_zero]
      have := le_natDegree_of_ne_zero
        (show (X ^ m + C c : ℝ[X]).coeff m ≠ 0 by rw [hcoeff]; norm_num)
      lia
    have hd : (X ^ m + C c : ℝ[X]).derivative.eval 0 = 0 := by
      simp [derivative_X_pow, show m - 1 ≠ 0 by lia]
    have hdd : (X ^ m + C c : ℝ[X]).derivative.derivative.eval 0 = 0 := by
      simp [derivative_X_pow, derivative_mul, show m - 1 - 1 ≠ 0 by lia]
    have hstrict := deriv2_mul_lt_deriv_sq_at_non_root hs hdeg
      (a := 0) (by simpa [show m ≠ 0 by lia] using hc)
    rw [hd, hdd] at hstrict
    norm_num at hstrict
  · rintro rfl
    simpa only [map_zero, add_zero] using (Splits.X (R := ℝ)).pow m

/-- A split quadratic `X² + c` has nonpositive constant term. -/
theorem constant_nonpos_of_splits_X_sq_add_C {c : ℝ}
    (hs : (X ^ 2 + C c : ℝ[X]).Splits) : c ≤ 0 := by
  by_contra hc
  have hdeg : 1 ≤ (X ^ 2 + C c : ℝ[X]).natDegree := by
    have hcoeff : (X ^ 2 + C c : ℝ[X]).coeff 2 = 1 := by simp
    have := le_natDegree_of_ne_zero (show (X ^ 2 + C c : ℝ[X]).coeff 2 ≠ 0 by rw [hcoeff]; norm_num)
    lia
  have hstrict := deriv2_mul_lt_deriv_sq_at_non_root hs hdeg
    (a := 0) (by simp; linarith)
  norm_num [derivative_X_pow, derivative_mul] at hstrict
  linarith

/-- Under the repeated-root coefficient scaling, the limiting binomial splits.
All inputs are monic of degree `m`; the perturbation scale is arbitrary and tends to zero. -/
theorem splits_X_pow_add_C_of_scaled_coeff_tendsto
    {m : ℕ} (hm : m ≠ 0) (P : ℕ → ℝ[X]) (ε : ℕ → ℝ) (v : ℕ → ℝ)
    (hmonic : ∀ n, (P n).Monic) (hdegree : ∀ n, (P n).natDegree = m)
    (hsplits : ∀ n, (P n).Splits) (hε : ∀ n, ε n ≠ 0)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hcoeff : ∀ k < m, Tendsto (fun n => (P n).coeff k / ε n ^ m) atTop (𝓝 (v k))) :
    (X ^ m + C (v 0) : ℝ[X]).Splits := by
  let Q : ℕ → ℝ[X] := fun n => C ((ε n ^ m)⁻¹) * (P n).comp (C (ε n) * X)
  have hQdeg (n : ℕ) : (Q n).natDegree ≤ m := by
    apply (natDegree_C_mul_le _ _).trans
    calc
      ((P n).comp (C (ε n) * X)).natDegree ≤
          (P n).natDegree * (C (ε n) * X).natDegree := natDegree_comp_le
      _ ≤ m * 1 := Nat.mul_le_mul (hdegree n).le
        ((natDegree_C_mul_le _ _).trans (by simp))
      _ = m := mul_one m
  have hQcoeff (n k : ℕ) : (Q n).coeff k = (P n).coeff k / ε n ^ m * ε n ^ k := by
    simp only [Q, coeff_C_mul, comp_C_mul_X_coeff, div_eq_mul_inv]
    ring
  have hQtop (n : ℕ) : (Q n).coeff m = 1 := by
    rw [hQcoeff, ← hdegree n, (hmonic n).coeff_natDegree, hdegree]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (hε n))
  have hQmonic (n : ℕ) : (Q n).Monic :=
    monic_of_natDegree_le_of_coeff_eq_one m (hQdeg n) (hQtop n)
  have hQexact (n : ℕ) : (Q n).natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero (hQdeg n) (by rw [hQtop]; norm_num)
  have hfdeg : (X ^ m + C (v 0) : ℝ[X]).natDegree = m := natDegree_X_pow_add_C
  apply splits_of_monic_of_coeff_tendsto (monic_X_pow_add_C (v 0) hm) hQmonic
    (fun n => (hQexact n).trans hfdeg.symm)
    (fun n => (Splits.C _).mul ((hsplits n).comp_of_natDegree_le_one
      ((natDegree_C_mul_le _ _).trans (by simp))))
  intro k
  by_cases hkm : k < m
  · simp only [coeff_add, coeff_X_pow, coeff_C, ite_eq_right (ne_of_lt hkm), zero_add]
    simp_rw [hQcoeff]
    by_cases hk : k = 0
    · subst k
      simpa only [pow_zero, mul_one, ite_true] using hcoeff 0 (Nat.pos_of_ne_zero hm)
    · have hpow : Tendsto (fun n => ε n ^ k) atTop (𝓝 0) := by
        simpa only [zero_pow hk] using hεlim.pow k
      simpa only [mul_zero, ite_eq_right hk] using (hcoeff k hkm).mul hpow
  · by_cases hkeq : k = m
    · subst k
      simp_rw [hQtop]
      simpa only [coeff_add, coeff_X_pow_self, coeff_C, ite_eq_right hm, add_zero]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · have hmk : m < k := by lia
      have hzero (n : ℕ) : (Q n).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt ((hQdeg n).trans_lt hmk)
      simp_rw [hzero]
      have hfzero : (X ^ m + C (v 0) : ℝ[X]).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hfdeg]; exact hmk)
      rw [hfzero]
      exact tendsto_const_nhds

/-- A real-rooted perturbation of a repeated root of order at least three has zero
constant first variation at the `ε ^ m` time scale. -/
theorem constant_eq_zero_of_scaled_coeff_tendsto
    {m : ℕ} (hm : 3 ≤ m) (P : ℕ → ℝ[X]) (ε : ℕ → ℝ) (v : ℕ → ℝ)
    (hmonic : ∀ n, (P n).Monic) (hdegree : ∀ n, (P n).natDegree = m)
    (hsplits : ∀ n, (P n).Splits) (hε : ∀ n, ε n ≠ 0)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hcoeff : ∀ k < m, Tendsto (fun n => (P n).coeff k / ε n ^ m) atTop (𝓝 (v k))) :
    v 0 = 0 :=
  (splits_X_pow_add_C_iff hm _).mp
    (splits_X_pow_add_C_of_scaled_coeff_tendsto (by lia) P ε v hmonic hdegree
      hsplits hε hεlim hcoeff)

/-- A real-rooted double-root perturbation has nonpositive constant first variation
at the `ε²` time scale. -/
theorem constant_nonpos_of_scaled_coeff_tendsto
    (P : ℕ → ℝ[X]) (ε : ℕ → ℝ) (v : ℕ → ℝ)
    (hmonic : ∀ n, (P n).Monic) (hdegree : ∀ n, (P n).natDegree = 2)
    (hsplits : ∀ n, (P n).Splits) (hε : ∀ n, ε n ≠ 0)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hcoeff : ∀ k < 2, Tendsto (fun n => (P n).coeff k / ε n ^ 2) atTop (𝓝 (v k))) :
    v 0 ≤ 0 :=
  constant_nonpos_of_splits_X_sq_add_C
    (splits_X_pow_add_C_of_scaled_coeff_tendsto (by norm_num) P ε v hmonic hdegree
      hsplits hε hεlim hcoeff)

end RealRooted.GeneratorClassification
