module

import RealRooted.DerivativeProduct.DiamondPower
import RealRooted.DerivativeProduct.ProductPowerRoots
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import RealRooted.DerivativeProduct.DiamondInterlacing
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.Chebyshev.Levels
import RealRooted.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Higher-order diamond examples

We record the quadratic recurrences from RealRooted issue #2363, the sharp scaling threshold,
and the Chebyshev kernels realizing every positive differential order. A completed-square
counterexample distinguishes iterates of a preserving operator from the sequence map they define.

Source: P. Brändén, *On linear transformations preserving the Pólya frequency property*,
Theorem 3.13 and Section 4; the all-degree consequences in RealRooted issue #2363.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The order-two differential action of the repeated-root kernel `(2X + 1)^2`. -/
theorem betaProduct_one_two_X_add_one_sq (p : ℝ[X]) :
    betaProduct 1 ((C 2 * X + 1) ^ 2) p =
      (C 4 * X ^ 2 + C 4 * X + 1) * p +
        C 4 * (C 2 * X + 1) * (X * (X + 1)) * p.derivative +
          C 2 * (X * (X + 1)) ^ 2 * p.derivative.derivative := by
  rw [betaProduct_one_eq, derivProduct_eq_sum_range (N := 3) (by compute_degree!)]
  norm_num [Finset.sum_range_succ, Function.iterate_succ_apply', derivative_mul,
    derivative_pow, derivative_add]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

/-- The quadratic scaling kernel `c X(X + 1)` gives a uniform order-two recurrence. -/
theorem betaProduct_one_C_mul_X_mul_X_add_one (c : ℝ) (p : ℝ[X]) :
    betaProduct 1 (C c * (X * (X + 1))) p =
      C c * (X * (X + 1)) * p +
        C c * (C 2 * X + 1) * (X * (X + 1)) * p.derivative +
          C (c / 2) * (X * (X + 1)) ^ 2 * p.derivative.derivative := by
  rw [betaProduct_one_eq, derivProduct_eq_sum_range (N := 3) (by compute_degree!)]
  norm_num [Finset.sum_range_succ, Function.iterate_succ_apply', derivative_mul,
    derivative_add]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_ofNat]
  ring

/-- The sequence map of `(2X + 1)^2` fails real-rootedness already on `X + 1/2`. -/
theorem not_splits_diamondPowMap_two_X_add_one_sq :
    ¬ (derivProductPowMap (X * (X + 1)) (betaCoeff 1) ((C 2 * X + 1) ^ 2)
      (X - C (-1 / 2))).Splits := by
  rw [derivProductPowMap_X_sub_C (betaCoeff_zero 1)]
  intro hs
  have hd : (((C 2 * X + 1) ^ 2 - C (-1 / 2) : ℝ[X])).natDegree = 2 := by
    compute_degree!
  obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hd]; norm_num))
  have he : (2 * r + 1) ^ 2 + 1 / 2 = 0 := by
    norm_num only [eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_one] at hr
    linarith
  nlinarith [sq_nonneg (2 * r + 1)]

/-- Each finite interval level of the scaling kernel is interval-rooted exactly between its
minimum `-c/4` and its endpoint value zero. -/
theorem isRealRootedIn_scaling_level_iff {c r : ℝ} (hc : 0 < c) :
    IsRealRootedIn (Icc (-1) 0) (C c * (X * (X + 1)) - C r) ↔ r ∈ Icc (-c / 4) 0 := by
  have hd : (C c * (X * (X + 1)) - C r : ℝ[X]).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_C_mul hc.ne']
    compute_degree!
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := hp.splits.exists_eval_eq_zero (by
      rw [degree_eq_natDegree hp.ne_zero, hd]
      norm_num)
    have hl := hp.mem_of_isRoot hx
    have he : c * (x * (x + 1)) = r := by
      simpa only [eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_one, sub_eq_zero] using hx
    constructor
    · nlinarith [mul_nonneg hc.le (sq_nonneg (x + 1 / 2))]
    · have hprod : x * (x + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.2 (by linarith [hl.1])
      nlinarith
  · intro hr
    let s := Real.sqrt (1 / 4 + r / c)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hrad : 0 ≤ 1 / 4 + r / c := by
      have hrc : -1 / 4 ≤ r / c := (le_div_iff₀ hc).mpr (by nlinarith [hr.1])
      linarith
    have hs2 : s ^ 2 = 1 / 4 + r / c := Real.sq_sqrt hrad
    have hshi : s ≤ 1 / 2 := by
      have hrc : r / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr.2 hc.le
      nlinarith
    have heq : C c * (X * (X + 1)) - C r =
        C c * ((X - C (-1 / 2 - s)) * (X - C (-1 / 2 + s))) := by
      have hrel : c * s ^ 2 = c / 4 + r := by rw [hs2]; field_simp
      apply Polynomial.funext
      intro x
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_one]
      linear_combination hrel
    rw [heq]
    exact ((IsRealRootedIn.X_sub_C (by constructor <;> linarith :
      -1 / 2 - s ∈ Icc (-1 : ℝ) 0)).mul
      (IsRealRootedIn.X_sub_C (by constructor <;> linarith :
        -1 / 2 + s ∈ Icc (-1 : ℝ) 0))).C_mul hc.ne'

/-- The exact maximal source interval for the scaling kernel is `[-c/4, 0]`. -/
theorem forall_isRealRootedIn_scaling_diamondPowMap_iff {c a b : ℝ} (hc : 0 < c)
    (hab : a ≤ b) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc a b) p → IsRealRootedIn (Icc (-1) 0)
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) (C c * (X * (X + 1))) p)) ↔
        -c / 4 ≤ a ∧ b ≤ 0 := by
  have hd : (C c * (X * (X + 1)) : ℝ[X]).natDegree ≠ 0 := by
    have hw : (X * (X + 1) : ℝ[X]).natDegree = 2 := by compute_degree!
    rw [natDegree_C_mul hc.ne', hw]
    norm_num
  rw [forall_isRealRootedIn_diamondPowMap_Icc_iff hd hab,
    isRealRootedIn_scaling_level_iff hc, isRealRootedIn_scaling_level_iff hc]
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩

/-- The sharp threshold for interval self-preservation of the scaling sequence map is `4`. -/
theorem forall_isRealRootedIn_scaling_diamondPowMap_Icc_iff {c : ℝ} (hc : 0 < c) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc (-1) 0) p → IsRealRootedIn (Icc (-1) 0)
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) (C c * (X * (X + 1))) p)) ↔
        4 ≤ c := by
  rw [forall_isRealRootedIn_scaling_diamondPowMap_iff hc (by norm_num)]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

private theorem isRealRootedIn_chebyshev_level {d : ℕ} (hd : d ≠ 0) {h : ℝ}
    (hh : h ∈ Icc (-1 : ℝ) 1) :
    IsRealRootedIn (Icc (-1) 0)
      (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ (d : ℤ) - C h).comp (1 + C 2 * X))) := by
  have hne : Polynomial.Chebyshev.T ℝ (d : ℤ) - C h ≠ 0 := by
    intro hz
    have he := Chebyshev.natDegree_T_sub_C (n := d) h
    rw [hz, natDegree_zero] at he
    exact hd he.symm
  have hbase : IsRealRootedIn (Icc (-1 : ℝ) 1)
      (Polynomial.Chebyshev.T ℝ (d : ℤ) - C h) :=
    ⟨hne, Chebyshev.T_sub_C_splits hd hh, Chebyshev.T_sub_C_roots_mem_Icc hd hh⟩
  have hcomp := hbase.comp_C_mul_X_add_C_Icc_of_pos 1 (by norm_num : (0 : ℝ) < 2)
  norm_num at hcomp
  simpa only [C_1, add_comm, sub_comp, C_comp] using hcomp.C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)

/-- The Chebyshev kernels `(T_d(2X + 1) - 1)/2` pass both endpoint tests in every positive
degree, so their diamond power maps preserve the interval in all source degrees. -/
theorem isRealRootedIn_chebyshev_diamondPowMap {d : ℕ} (hd : d ≠ 0) {p : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1) 0) p) :
    IsRealRootedIn (Icc (-1) 0) (derivProductPowMap (X * (X + 1)) (betaCoeff 1)
      ((C (1 / 2) * ((Polynomial.Chebyshev.T ℝ (d : ℤ) - C 1).comp (1 + C 2 * X)))) p) := by
  have hdeg : (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ (d : ℤ) - C 1).comp
      (1 + C 2 * X))).natDegree ≠ 0 := by
    have hlin : (1 + C 2 * X : ℝ[X]).natDegree = 1 := by compute_degree!
    rw [natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0), natDegree_comp,
      Chebyshev.natDegree_T_sub_C, hlin, mul_one]
    exact hd
  have heq : (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ (d : ℤ) - C 1).comp (1 + C 2 * X))) - C (-1) =
      (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ (d : ℤ) - C (-1)).comp (1 + C 2 * X))) := by
    apply Polynomial.funext
    intro x
    simp only [eval_sub, eval_mul, eval_C, eval_comp]
    ring
  apply (forall_isRealRootedIn_diamondPowMap_Icc_iff hdeg (by norm_num)).mpr ?_ p hp
  constructor
  · rw [heq]
    exact isRealRootedIn_chebyshev_level hd (by norm_num)
  · simpa only [C_0, sub_zero] using isRealRootedIn_chebyshev_level hd (h := 1) (by norm_num)

/-- Degree two in the Chebyshev construction is the sharp scaling kernel `4X(X + 1)`. -/
theorem chebyshev_diamond_kernel_two :
    (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ 2 - C 1).comp (1 + C 2 * X))) =
      C 4 * (X * (X + 1)) := by
  rw [Polynomial.Chebyshev.T_two]
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_ofNat, eval_pow, eval_X,
    eval_add, eval_one]
  ring

/-- The degree-two Chebyshev kernel plus one is `(2X + 1)^2`. -/
theorem chebyshev_diamond_kernel_two_add_one :
    (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ 2 - C 1).comp (1 + C 2 * X))) + 1 =
      (C 2 * X + 1) ^ 2 := by
  rw [chebyshev_diamond_kernel_two]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  ring

/-- The cubic Chebyshev kernel factors as `X(4X + 3)^2`. -/
theorem chebyshev_diamond_kernel_three :
    (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ 3 - C 1).comp (1 + C 2 * X))) =
      X * (C 4 * X + C 3) ^ 2 := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.T_add_two]
  norm_num only
  rw [Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_ofNat, eval_pow, eval_X,
    eval_add, eval_one]
  ring

/-- The cubic Chebyshev kernel plus one factors as `(X + 1)(4X + 1)^2`. -/
theorem chebyshev_diamond_kernel_three_add_one :
    (C (1 / 2) * ((Polynomial.Chebyshev.T ℝ 3 - C 1).comp (1 + C 2 * X))) + 1 =
      (X + 1) * (C 4 * X + 1) ^ 2 := by
  rw [chebyshev_diamond_kernel_three]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  ring

/-- A linear interval kernel gives ordinary interlacing between consecutive diamond powers. -/
theorem interlaces_derivProductPow_betaCoeff_one_succ {g : ℝ[X]}
    (hg : IsRealRootedIn (Icc (-1) 0) g) (hd : g.natDegree = 1) (n : ℕ) :
    Interlaces (derivProductPow (X * (X + 1)) (betaCoeff 1) g n)
      (derivProductPow (X * (X + 1)) (betaCoeff 1) g (n + 1)) := by
  have hbase : StrictInterl (1 : ℝ[X]) g :=
    (interlaces_one_linear hd).toStrictInterl
  have hstrict : ∀ n : ℕ,
      StrictInterl (derivProductPow (X * (X + 1)) (betaCoeff 1) g n)
        (derivProductPow (X * (X + 1)) (betaCoeff 1) g (n + 1)) := by
    intro n
    induction n with
    | zero => simpa only [derivProductPow_zero, derivProductPow_one (betaCoeff_zero 1)] using hbase
    | succ n ih =>
      simpa only [derivProductPow_succ, betaProduct] using ih.betaProduct_one hg
  apply (hstrict n).toInterlaces
  rw [natDegree_derivProductPow_betaCoeff_one hg.ne_zero,
    natDegree_derivProductPow_betaCoeff_one hg.ne_zero, hd]
  simp

/-- Higher-degree kernels have a degree gap larger than one, so ordinary adjacent
interlacing of their diamond powers is impossible. -/
theorem not_interl_derivProductPow_betaCoeff_one_succ {g : ℝ[X]} (hg : g ≠ 0)
    (hd : 1 < g.natDegree) (n : ℕ) :
    ¬ Interl (derivProductPow (X * (X + 1)) (betaCoeff 1) g n)
      (derivProductPow (X * (X + 1)) (betaCoeff 1) g (n + 1)) := by
  have hne (m : ℕ) : derivProductPow (X * (X + 1)) (betaCoeff 1) g m ≠ 0 :=
    derivProductPow_ne_zero natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hg m
  rintro (h0 | h0 | hi)
  · exact hne n h0
  · exact hne (n + 1) h0
  · have hdeg := hi.natDegree_eq_or_eq_succ
    rw [natDegree_derivProductPow_betaCoeff_one hg,
      natDegree_derivProductPow_betaCoeff_one hg] at hdeg
    rcases hdeg with h | h <;> nlinarith

/-- Two constant inputs cannot retain coprime images under a kernel having a real root.
This explains the positive-degree condition in the genuine strictness theorem. -/
theorem not_isCoprime_diamond_constant_images {g : ℝ[X]} {r : ℝ} (hr : g.IsRoot r) :
    ¬ IsCoprime (betaProduct 1 g 1) (betaProduct 1 g 1) := by
  simp only [betaProduct_one_right]
  exact fun h => h.not_isRoot_right hr hr

end RealRooted
