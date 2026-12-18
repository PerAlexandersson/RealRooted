module

public import RealRooted.GammaPencil.Basic
import RealRooted.GammaPencil.Invariants
public import RealRooted.GammaTransform.Basic

/-!
# Intertwining the Eulerian step and the gamma operator

The gamma transform carries the rank-`m` gamma operator to the differential
step on palindromic polynomials of ambient degree `m`. This is the reusable
algebraic bridge behind lagged gamma recurrences.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators

noncomputable section

namespace RealRooted

/-- The rank-`m` Eulerian differential step on the original polynomial. -/
def gammaEulerianStep (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  oreAffineDerivativeLinearMap
    (C 1 + C ((m : ℝ) + 1) * X) (X - X ^ 2)

@[simp]
theorem gammaEulerianStep_apply (m : ℕ) (p : ℝ[X]) :
    gammaEulerianStep m p =
      (X - X ^ 2) * p.derivative +
        (C 1 + C ((m : ℝ) + 1) * X) * p := by
  simp [gammaEulerianStep]
  ring

private lemma gammaEulerianStep_basis_zero_succ (r : ℕ) :
    (X - X ^ 2) * derivative ((X + 1 : ℝ[X]) ^ (r + 1)) +
        (C 1 + C (((r + 1 : ℕ) : ℝ) + 1) * X) * (X + 1) ^ (r + 1) =
      C (1 : ℝ) * (X + 1) ^ (r + 2) +
        C (2 * (((r + 1 : ℕ) : ℝ) - 0)) * (X * (X + 1) ^ r) := by
  rw [derivative_pow]
  simp only [Nat.add_sub_cancel, derivative_add, derivative_X, derivative_one,
    add_zero, mul_one]
  rw [show r + 2 = (r + 1) + 1 by lia, pow_succ]
  push_cast
  norm_num [map_ofNat, map_add, map_mul, map_natCast]
  ring

private lemma gammaEulerianStep_basis_top (i : ℕ) :
    (X - X ^ 2) * derivative ((X : ℝ[X]) ^ (i + 1)) +
        (C 1 + C (((2 * (i + 1) : ℕ) : ℝ) + 1) * X) * X ^ (i + 1) =
      C (((i + 1 : ℕ) : ℝ) + 1) * (X ^ (i + 1) * (X + 1)) := by
  rw [derivative_X_pow_succ]
  push_cast
  norm_num [map_ofNat, map_add, map_mul, map_natCast]
  ring

private lemma gammaEulerianStep_basis_middle (i r : ℕ) :
    (X - X ^ 2) *
          derivative ((X : ℝ[X]) ^ (i + 1) * (X + 1) ^ (r + 1)) +
        (C 1 + C (((2 * (i + 1) + (r + 1) : ℕ) : ℝ) + 1) * X) *
          (X ^ (i + 1) * (X + 1) ^ (r + 1)) =
      C (((i + 1 : ℕ) : ℝ) + 1) * (X ^ (i + 1) * (X + 1) ^ (r + 2)) +
        C (2 * (((r + 1 : ℕ) : ℝ))) * (X ^ (i + 2) * (X + 1) ^ r) := by
  rw [derivative_mul, derivative_X_pow_succ, derivative_pow]
  simp only [Nat.add_sub_cancel, derivative_add, derivative_X, derivative_one,
    add_zero, mul_one]
  rw [show r + 2 = (r + 1) + 1 by lia, pow_succ]
  push_cast
  norm_num [map_ofNat, map_add, map_mul, map_natCast]
  ring

/-- One gamma basis vector is carried to the two adjacent basis vectors in
the next ambient degree. -/
theorem gammaEulerianStep_gammaBasisTerm (m i : ℕ) (hi : 2 * i ≤ m) :
    gammaEulerianStep m (gammaBasisTerm m i) =
      C ((i : ℝ) + 1) * gammaBasisTerm (m + 1) i +
        C (2 * ((m : ℝ) - 2 * i)) * gammaBasisTerm (m + 1) (i + 1) := by
  rw [gammaEulerianStep_apply]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rcases i with _ | i
  · rcases r with _ | r
    · simp [gammaBasisTerm, add_comm]
    · simpa [gammaBasisTerm] using gammaEulerianStep_basis_zero_succ r
  · rcases r with _ | r
    · simpa [gammaBasisTerm] using gammaEulerianStep_basis_top i
    · have hleft :
          2 * (i + 1) + (r + 1) + 1 - 2 * (i + 1) = r + 2 := by lia
      have hright :
          2 * (i + 1) + (r + 1) + 1 - 2 * (i + 1 + 1) = r := by lia
      have hcurrent :
          2 * (i + 1) + (r + 1) - 2 * (i + 1) = r + 1 := by lia
      have hreal :
          ((2 * (i + 1) + (r + 1) : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ) =
            ((r + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      simp only [gammaBasisTerm]
      rw [hcurrent, hleft, hright, hreal]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.add_assoc] using
        gammaEulerianStep_basis_middle i r

private lemma gammaEulerianStep_gammaTransform_sum (m : ℕ) (γ : ℝ[X]) :
    gammaEulerianStep m (gammaTransform m γ) =
      ∑ i ∈ range (m / 2 + 1),
        C (γ.coeff i) *
          (C ((i : ℝ) + 1) * gammaBasisTerm (m + 1) i +
            C (2 * ((m : ℝ) - 2 * i)) * gammaBasisTerm (m + 1) (i + 1)) := by
  unfold gammaTransform
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
    Polynomial.smul_eq_C_mul, gammaEulerianStep_gammaBasisTerm]
  lia

/-- The gamma transform intertwines `gammaOperator m` with the Eulerian
differential step from ambient degree `m` to `m + 1`. -/
theorem gammaEulerianStep_gammaTransform (m : ℕ) (γ : ℝ[X])
    (hγ : γ.natDegree ≤ m / 2) :
    gammaEulerianStep m (gammaTransform m γ) =
      gammaTransform (m + 1) (gammaOperator m γ) := by
  rw [gammaEulerianStep_gammaTransform_sum]
  let A : ℕ → ℝ[X] := fun i => C (γ.coeff i) * C ((i : ℝ) + 1) * gammaBasisTerm (m + 1) i
  let B : ℕ → ℝ[X] := fun i =>
    C (γ.coeff i) * C (2 * ((m : ℝ) - 2 * i)) * gammaBasisTerm (m + 1) (i + 1)
  have hsucc (k : ℕ) : C ((gammaOperator m γ).coeff (k + 1)) *
      gammaBasisTerm (m + 1) (k + 1) = A (k + 1) + B k := by
    rw [gammaOperator_coeff]
    simp only [A, B, map_add, map_mul]
    push_cast
    norm_num [map_ofNat, map_add, map_mul, map_natCast]
    ring
  have hA : A (m / 2 + 1) = 0 := by simp [A, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hγ)]
  have h0 : C ((gammaOperator m γ).coeff 0) * gammaBasisTerm (m + 1) 0 = A 0 := by simp [A]
  have key : ∑ k ∈ range (m / 2 + 1 + 1), C ((gammaOperator m γ).coeff k) *
      gammaBasisTerm (m + 1) k = ∑ i ∈ range (m / 2 + 1), (A i + B i) := by
    rw [Finset.sum_range_succ' _ (m / 2 + 1)]
    simp only [hsucc]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ (fun k => A (k + 1)),
      hA, Finset.sum_range_succ' A, h0]
    ring
  calc _ = ∑ i ∈ range (m / 2 + 1), (A i + B i) :=
        Finset.sum_congr rfl fun i _ => by simp only [A, B]; ring
    _ = _ := by
      rw [← key, gammaTransform]
      rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
      · rw [show 2 * s / 2 = s by lia] at hA ⊢
        rw [show (2 * s + 1) / 2 = s by lia, Finset.sum_range_succ _ (s + 1), hsucc, hA]
        simp [B]
      · rw [show (2 * s + 1) / 2 + 1 + 1 = (2 * s + 1 + 1) / 2 + 1 by lia]

end RealRooted
