module

import RealRooted.BasisTransform.GeneratorClassificationTriangular
public import RealRooted.BasisTransform.SemigroupClassification
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic

/-!
# Degree filtrations for triangular logarithms and finite powers

The logarithm of an arbitrary monic triangular map strictly lowers degree,
and all its finite real powers retain the leading term of every nonzero input.
Source: the finite-logarithm argument in RealRooted issue #2173,
unpublished manuscript.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.GeneratorClassification

private theorem sub_one_pow_succ_mem_degreeLT
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) (j : ℕ) :
    ((T - 1) ^ (j + 1)) p ∈ degreeLT ℝ n := by
  induction j with
  | zero => simpa only [zero_add, pow_one] using sub_one_mem_degreeLT T N hT hn hp
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact sub_one_mem_degreeLT T N hT hn (degreeLT_mono n.le_succ ih)

/-- The finite logarithm of any monic triangular map strictly lowers degree. -/
theorem finiteEndomorphismLog_mem_degreeLT
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    finiteEndomorphismLog N T p ∈ degreeLT ℝ n := by
  rw [finiteEndomorphismLog_apply]
  apply Submodule.sum_mem
  intro j hj
  rw [← smul_eq_C_mul]
  apply Submodule.smul_mem
  have hjpos := (mem_Icc.mp hj).1
  have h := sub_one_pow_succ_mem_degreeLT T N hT hn hp (j - 1)
  simpa only [Nat.sub_add_cancel hjpos] using h

private theorem finiteEndomorphismLog_pow_succ_mem_degreeLT
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) (j : ℕ) :
    (finiteEndomorphismLog N T ^ (j + 1)) p ∈ degreeLT ℝ n := by
  induction j with
  | zero =>
      simpa only [zero_add, pow_one] using finiteEndomorphismLog_mem_degreeLT T N hT hn hp
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact finiteEndomorphismLog_mem_degreeLT T N hT hn (degreeLT_mono n.le_succ ih)

/-- Every finite real power differs from the identity by a strictly degree-lowering map. -/
theorem finiteEndomorphismPower_sub_mem_degreeLT
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    finiteEndomorphismPower N t T p - p ∈ degreeLT ℝ n := by
  rw [finiteEndomorphismPower_apply, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_apply_eq_self,
    map_one, one_mul, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro j _
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (finiteEndomorphismLog_pow_succ_mem_degreeLT T N hT hn hp j)

/-- Every finite real power of a monic triangular map sends monic inputs to monic outputs. -/
theorem finiteEndomorphismPower_monic
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree ≤ N) :
    (finiteEndomorphismPower N t T p).Monic := by
  have hpin : p ∈ degreeLT ℝ (p.natDegree + 1) :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have hdiff := mem_degreeLT.mp
    (finiteEndomorphismPower_sub_mem_degreeLT T N hT t hpdeg hpin)
  have hcoeff : (finiteEndomorphismPower N t T p).coeff p.natDegree = 1 := by
    have hc := coeff_eq_zero_of_degree_lt hdiff
    rw [coeff_sub, hp.coeff_natDegree] at hc
    exact sub_eq_zero.mp hc
  apply monic_of_natDegree_le_of_coeff_eq_one p.natDegree
  · apply natDegree_le_of_degree_le
    have hsum : finiteEndomorphismPower N t T p =
        (finiteEndomorphismPower N t T p - p) + p := by abel
    rw [hsum]
    exact (degree_add_le _ _).trans (max_le hdiff.le degree_le_natDegree)
  · exact hcoeff

/-- Every finite real power of a monic triangular map preserves the degree of monic inputs. -/
theorem finiteEndomorphismPower_natDegree
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree ≤ N) :
    (finiteEndomorphismPower N t T p).natDegree = p.natDegree := by
  have hpin : p ∈ degreeLT ℝ (p.natDegree + 1) :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have hdiff := mem_degreeLT.mp
    (finiteEndomorphismPower_sub_mem_degreeLT T N hT t hpdeg hpin)
  have hsum : finiteEndomorphismPower N t T p =
      (finiteEndomorphismPower N t T p - p) + p := by abel
  apply natDegree_eq_of_degree_eq
  conv_lhs => rw [hsum]
  exact degree_add_eq_right_of_degree_lt (by
    rwa [degree_eq_natDegree hp.ne_zero])

end RealRooted.GeneratorClassification
