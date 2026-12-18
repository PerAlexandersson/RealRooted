module

public import RealRooted.AissenSchoenbergWhitneyBase
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Finite Toeplitz truncations

This file gives the shared finite lower-Toeplitz truncation and its
power-series multiplication formula.
-/

@[expose] public section

open Matrix BigOperators

namespace RealRooted

noncomputable section

/-- The finite principal truncation of a lower-Toeplitz matrix. -/
def toeplitzFin {R : Type*} [Zero R]
    (a : ℕ → R) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  (toeplitz a).submatrix Fin.val Fin.val

@[simp]
theorem toeplitzFin_apply {R : Type*} [Zero R]
    (a : ℕ → R) (N : ℕ) (i j : Fin (N + 1)) :
    toeplitzFin a N i j = if j ≤ i then a (i.val - j.val) else 0 := by
  simp [toeplitzFin, toeplitz_apply]

/-- Finite Toeplitz truncation commutes exactly with Cauchy multiplication. -/
theorem toeplitzFin_mul_coeff {R : Type*} [CommSemiring R]
    (a b : ℕ → R) (N : ℕ) :
    toeplitzFin a N * toeplitzFin b N =
      toeplitzFin
        (fun n => PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b)) N := by
  ext i j
  rw [Matrix.mul_apply, toeplitzFin_apply]
  split
  next hji =>
    let f (k : ℕ) := (if k ≤ i.val then a (i.val - k) else 0) *
      if j.val ≤ k then b (k - j.val) else 0
    change (∑ k : Fin (N + 1), f k.val) = _
    rw [Fin.sum_univ_eq_sum_range f, mul_comm (PowerSeries.mk a), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine Finset.sum_of_injOn (fun k => j.val + k) (add_right_injective _).injOn ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢
      lia
    · intro k _ hk
      by_cases h : j.val ≤ k ∧ k ≤ i.val
      · exact (hk ⟨k - j.val, Finset.mem_range.mpr (by lia), by lia⟩).elim
      · rcases not_and_or.mp h with h | h <;> simp [f, h]
    · intro k hk
      have := Finset.mem_range.mp hk
      simp [f, show j.val + k ≤ i.val by lia, Nat.sub_sub, mul_comm]
  next hji =>
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k ≤ i
    · simp [show ¬ j ≤ k from fun hj => hji (hj.trans h)]
    · simp [h]

end

end RealRooted
