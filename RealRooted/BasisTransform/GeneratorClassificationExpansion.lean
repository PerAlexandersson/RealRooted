module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import RealRooted.Mathlib.Algebra.Polynomial.DifferentialEquation.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# Differential expansions of filtration-preserving polynomial operators

We recover the differential coefficients of an arbitrary linear map successively
from its monomial images. On each finite degree space the expansion is unique,
and preservation of the degree filtration gives the sharp coefficient bounds.
Source: the differential-expansion argument in RealRooted issue #2173,
unpublished manuscript.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.GeneratorClassification

/-- The coefficient of `Dⁿ` in the differential expansion of a polynomial linear map. -/
def differentialCoefficient (L : Module.End ℝ ℝ[X]) (n : ℕ) : ℝ[X] :=
  (n.factorial : ℝ)⁻¹ •
    (L (X ^ n) - ∑ k : Fin n, differentialCoefficient L k * derivative^[k.val] (X ^ n))
termination_by n

private theorem iterate_derivative_X_pow_self (n : ℕ) :
    derivative^[n] (X ^ n : ℝ[X]) = C (n.factorial : ℝ) := by
  simp [iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self]

/-- The recursive differential coefficients reconstruct each monomial image. -/
theorem sum_differentialCoefficient_X_pow (L : Module.End ℝ ℝ[X]) (n : ℕ) :
    (∑ k : Fin (n + 1), differentialCoefficient L k * derivative^[k.val] (X ^ n)) =
      L (X ^ n) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, iterate_derivative_X_pow_self]
  rw [differentialCoefficient, smul_eq_C_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [mul_comm (C _ * _), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]
  abel

private theorem sum_range_differentialCoefficient_X_pow
    (L : Module.End ℝ ℝ[X]) (n : ℕ) :
    (∑ k ∈ range (n + 1), differentialCoefficient L k * derivative^[k] (X ^ n)) =
      L (X ^ n) := by
  simpa only [← Fin.sum_univ_eq_sum_range] using sum_differentialCoefficient_X_pow L n

/-- Every linear map has its canonical differential expansion on each finite degree space. -/
theorem differentialOperator_differentialCoefficient_apply
    (L : Module.End ℝ ℝ[X]) (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    differentialOperator (differentialCoefficient L) N p = L p := by
  have hmonomial (n : ℕ) (hn : n ≤ N) (c : ℝ) :
      differentialOperator (differentialCoefficient L) N (monomial n c) = L (monomial n c) := by
    have hsum :
        (∑ k ∈ range (N + 1), differentialCoefficient L k * derivative^[k] (X ^ n)) =
          L (X ^ n) := by
      rw [← sum_range_differentialCoefficient_X_pow L n]
      symm
      apply Finset.sum_subset (Finset.range_mono (by lia))
      intro k hk hkn
      rw [iterate_derivative_eq_zero (by
        simp only [natDegree_X_pow]
        simp only [mem_range] at hk hkn
        lia), mul_zero]
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul]
    exact congrArg (c • ·) hsum
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [C_mul_X_pow_eq_monomial]
  exact hmonomial n (by have := Finset.mem_range.mp hn; lia) _

/-- A filtration-preserving map has differential coefficient `qₙ` of degree at most `n`. -/
theorem natDegree_differentialCoefficient_le
    (L : Module.End ℝ ℝ[X]) (N : ℕ)
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree)
    {n : ℕ} (hn : n ≤ N) : (differentialCoefficient L n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [differentialCoefficient, smul_eq_C_mul]
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · simpa only [natDegree_X_pow] using hL (X ^ n) (by simp; lia)
      · apply natDegree_sum_le_of_forall_le
        intro k _
        have hk := k.isLt
        have hd := natDegree_iterate_derivative (X ^ n : ℝ[X]) k.val
        have hq := ih k hk (by lia)
        exact natDegree_mul_le.trans (by simp only [natDegree_X_pow] at hd; lia)

/-- The finite differential expansion is unique, with no degree hypotheses on the coefficients. -/
theorem differentialCoefficient_eq_of_differentialOperator
    (L : Module.End ℝ ℝ[X]) (N : ℕ) (q : ℕ → ℝ[X])
    (hq : ∀ p : ℝ[X], p.natDegree ≤ N → differentialOperator q N p = L p)
    {n : ℕ} (hn : n ≤ N) : q n = differentialCoefficient L n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      have hsum :
          (∑ k ∈ range (n + 1), q k * derivative^[k] (X ^ n)) = L (X ^ n) := by
        rw [← hq (X ^ n) (by simp; lia)]
        change _ = ∑ k ∈ range (N + 1), q k * derivative^[k] (X ^ n)
        apply Finset.sum_subset (Finset.range_mono (by lia))
        intro k hk hkn
        rw [iterate_derivative_eq_zero (by
          simp only [natDegree_X_pow]
          simp only [mem_range] at hk hkn
          lia), mul_zero]
      rw [sum_range_succ, iterate_derivative_X_pow_self] at hsum
      have heq : ∀ k ∈ range n, q k = differentialCoefficient L k := by
        intro k hk
        exact ih k (mem_range.mp hk) (by have := mem_range.mp hk; lia)
      rw [Finset.sum_congr rfl (fun k hk => by rw [heq k hk])] at hsum
      rw [differentialCoefficient, smul_eq_C_mul]
      simp only [Fin.sum_univ_eq_sum_range (fun k =>
        differentialCoefficient L k * derivative^[k] (X ^ n))]
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hsub : L (X ^ n) - ∑ k ∈ range n,
          differentialCoefficient L k * derivative^[k] (X ^ n) = q n * C (n.factorial : ℝ) := by
        rw [← hsum]
        abel
      rw [hsub, mul_comm (q n), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn,
        map_one, one_mul]

/-- Every filtration-preserving map has a unique degree-bounded differential expansion. -/
theorem existsUnique_differential_expansion
    (L : Module.End ℝ ℝ[X]) (N : ℕ)
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) :
    ∃! q : Fin (N + 1) → ℝ[X],
      (∀ k, (q k).natDegree ≤ k.val) ∧
        ∀ p : ℝ[X], p.natDegree ≤ N →
          (∑ k, q k * derivative^[k.val] p) = L p := by
  refine ⟨fun k => differentialCoefficient L k, ⟨?_, ?_⟩, ?_⟩
  · intro k
    exact natDegree_differentialCoefficient_le L N hL (by have := k.isLt; lia)
  · intro p hp
    have h := differentialOperator_differentialCoefficient_apply L N hp
    change (∑ k ∈ range (N + 1),
      differentialCoefficient L k * derivative^[k] p) = L p at h
    simpa only [← Fin.sum_univ_eq_sum_range] using h
  · intro q hq
    let Q : ℕ → ℝ[X] := fun n => if h : n < N + 1 then q ⟨n, h⟩ else 0
    have hQ : ∀ p : ℝ[X], p.natDegree ≤ N → differentialOperator Q N p = L p := by
      intro p hp
      change (∑ k ∈ range (N + 1), Q k * derivative^[k] p) = L p
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [Q, dite_eq_left, Fin.isLt] using hq.2 p hp
    funext k
    have heq := differentialCoefficient_eq_of_differentialOperator L N Q hQ
      (n := k.val) (by have := k.isLt; lia)
    simpa only [Q, dite_eq_left k.isLt] using heq

/-- The coefficient degree bounds ensure that a differential operator does not raise degree. -/
theorem natDegree_differentialOperator_le
    (q : ℕ → ℝ[X]) (N : ℕ) (hq : ∀ k ≤ N, (q k).natDegree ≤ k) (p : ℝ[X]) :
    (differentialOperator q N p).natDegree ≤ p.natDegree := by
  change (∑ k ∈ range (N + 1), q k * derivative^[k] p).natDegree ≤ p.natDegree
  apply natDegree_sum_le_of_forall_le
  intro k hk
  by_cases hkp : k ≤ p.natDegree
  · have hqk := hq k (by have := mem_range.mp hk; lia)
    have hd := natDegree_iterate_derivative p k
    exact natDegree_mul_le.trans (by lia)
  · rw [iterate_derivative_eq_zero (by lia), mul_zero, natDegree_zero]
    exact Nat.zero_le _

/-- Preservation of the degree filtration is equivalent to the canonical coefficient bounds. -/
theorem filtration_iff_natDegree_differentialCoefficient_le
    (L : Module.End ℝ ℝ[X]) (N : ℕ) :
    (∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) ↔
      ∀ k ≤ N, (differentialCoefficient L k).natDegree ≤ k := by
  constructor
  · intro hL k hk
    exact natDegree_differentialCoefficient_le L N hL hk
  · intro hq p hp
    rw [← differentialOperator_differentialCoefficient_apply L N hp]
    exact natDegree_differentialOperator_le _ N hq p

end RealRooted.GeneratorClassification
