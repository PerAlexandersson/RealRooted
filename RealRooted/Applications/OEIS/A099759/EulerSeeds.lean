module

public import RealRooted.Applications.OEIS.A099759.EulerRows
public import RealRooted.GammaTransform.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Algebraic seed identities for A099759

Exact recurrence and gamma-basis identities used in the initial interlacing
certificate and in the referee-corrected low-degree endpoint argument.
These identify the seed polynomials; the root assertions are proved separately.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A099759

/-- The equal-endpoint deformation, counting the sole rank-zero coefficient once. -/
def endpointRow : ℕ → ℝ → ℝ[X]
  | 0, c => C c
  | n + 1, c => X * interiorRow (n + 1) + C c * (1 + X ^ (n + 1))

/-- The endpoint deformation expressed as an affine pencil in the ordinary row. -/
theorem endpointRow_eq {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    endpointRow n c = row n + C (c - 1) * (1 + X ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  change X * interiorRow (k + 1) + C c * (1 + X ^ (k + 1)) =
    row (k + 1) + C (c - 1) * (1 + X ^ (k + 1))
  have he := row_eq_endpoints_add_X_mul (n := k + 1) (by lia)
  simp only [map_sub, map_one]
  linear_combination -he

/-- Endpoint weight one recovers the ordinary row at every rank. -/
theorem endpointRow_one (n : ℕ) : endpointRow n 1 = row n := by
  cases n with
  | zero => rfl
  | succ n => rw [endpointRow_eq (by lia)]; simp

private def seedRow : ℕ → ℝ[X]
  | 0 => C 1
  | 1 => C 1 + C 1 * X
  | 2 => C 1 + C 4 * X + C 1 * X ^ 2
  | 3 => C 1 + C 12 * X + C 12 * X ^ 2 +
      C 1 * X ^ 3
  | 4 => C 1 + C 30 * X + C 96 * X ^ 2 +
      C 30 * X ^ 3 + C 1 * X ^ 4
  | 5 => C 1 + C 68 * X + C 564 * X ^ 2 +
      C 564 * X ^ 3 + C 68 * X ^ 4 + C 1 * X ^ 5
  | 6 => C 1 + C 146 * X + C 2800 * X ^ 2 +
      C 6768 * X ^ 3 + C 2800 * X ^ 4 + C 146 * X ^ 5 +
      C 1 * X ^ 6
  | 7 => C 1 + C 304 * X + C 12660 * X ^ 2 +
      C 63008 * X ^ 3 + C 63008 * X ^ 4 + C 12660 * X ^ 5 +
      C 304 * X ^ 6 + C 1 * X ^ 7
  | 8 => C 1 + C 622 * X + C 54288 * X ^ 2 +
      C 504648 * X ^ 3 + C 1008128 * X ^ 4 + C 504648 * X ^ 5 +
      C 54288 * X ^ 6 + C 622 * X ^ 7 + C 1 * X ^ 8
  | 9 => C 1 + C 1260 * X + C 225860 * X ^ 2 +
      C 3679344 * X ^ 3 + C 13111504 * X ^ 4 + C 13111504 * X ^ 5 +
      C 3679344 * X ^ 6 + C 225860 * X ^ 7 + C 1260 * X ^ 8 +
      C 1 * X ^ 9
  | _ => 0

private theorem row_eq_seed {n : ℕ} (hn : n ≤ 9) : row n = seedRow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row, ih (by lia)]
    have hn' : n ≤ 8 := by lia
    interval_cases n <;> norm_num [seedRow, map_ofNat, map_one, map_natCast] <;> ring

/-- The rank-8 interior polynomial in the initial strict-interlacing certificate. -/
theorem interiorRow_eight :
    interiorRow 8 = C 622 + C 54288 * X + C 504648 * X ^ 2 +
      C 1008128 * X ^ 3 + C 504648 * X ^ 4 + C 54288 * X ^ 5 +
      C 622 * X ^ 6 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  have he := row_eq_endpoints_add_X_mul (n := 8) (by decide)
  rw [row_eq_seed (by decide)] at he
  norm_num only [seedRow, map_ofNat, map_one, map_natCast] at he ⊢
  linear_combination -he

/-- The rank-9 interior polynomial in the initial strict-interlacing certificate. -/
theorem interiorRow_nine :
    interiorRow 9 = C 1260 + C 225860 * X + C 3679344 * X ^ 2 +
      C 13111504 * X ^ 3 + C 13111504 * X ^ 4 + C 3679344 * X ^ 5 +
      C 225860 * X ^ 6 + C 1260 * X ^ 7 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  have he := row_eq_endpoints_add_X_mul (n := 9) (by decide)
  rw [row_eq_seed (by decide)] at he
  norm_num only [seedRow, map_ofNat, map_one, map_natCast] at he ⊢
  linear_combination -he

/-- Gamma coordinates of the finite endpoint-restoration seed family. -/
def endpointGamma : ℕ → ℝ → ℝ[X]
  | 0, c => C c
  | 1, c => C c
  | 2, c => C c + C (4 - 2 * c) * X
  | 3, c => C c + C (12 - 3 * c) * X
  | 4, c => C c + C (30 - 4 * c) * X + C (2 * c + 36) * X ^ 2
  | 5, c => C c + C (68 - 5 * c) * X + C (5 * c + 360) * X ^ 2
  | 6, c => C c + C (146 - 6 * c) * X + C (9 * c + 2216) * X ^ 2 +
      C (1460 - 2 * c) * X ^ 3
  | 7, c => C c + C (304 - 7 * c) * X + C (14 * c + 11140) * X ^ 2 +
      C (26548 - 7 * c) * X ^ 3
  | 8, c => C c + C (622 - 8 * c) * X + C (20 * c + 50556) * X ^ 2 +
      C (293094 - 16 * c) * X ^ 3 + C (2 * c + 106164) * X ^ 4
  | 9, c => C c + C (1260 - 9 * c) * X + C (27 * c + 217040) * X ^ 2 +
      C (2567684 - 30 * c) * X ^ 3 + C (9 * c + 3193952) * X ^ 4
  | _, _ => 0

private theorem gammaTransform_constant (d : ℕ) (a : ℝ) :
    gammaTransform d (C a) = C a * (X + 1) ^ d := by
  simpa only [pow_zero, mul_one, gammaBasisTerm_zero] using
    gammaTransform_C_mul_X_pow (D := d) (i := 0) a (by lia)

private theorem gammaTransform_power (d i : ℕ) (hi : i ≤ d / 2) :
    gammaTransform d (X ^ i) = gammaBasisTerm d i := by
  simpa only [C_1, one_mul] using gammaTransform_C_mul_X_pow (D := d) (i := i) 1 hi

private theorem gammaTransform_variable (d : ℕ) (hd : 1 ≤ d / 2) :
    gammaTransform d X = gammaBasisTerm d 1 := by
  simpa only [pow_one] using gammaTransform_power d 1 hd

/-- The seed gamma identities hold symbolically for every real endpoint weight. -/
theorem endpointRow_eq_gammaTransform {n : ℕ} (hn : n ≤ 9) (c : ℝ) :
    endpointRow n c = gammaTransform n (endpointGamma n c) := by
  cases n with
  | zero => simp [endpointRow, endpointGamma, gammaTransform_constant]
  | succ n =>
    rw [endpointRow_eq (by lia), row_eq_seed hn]
    have hn' : n ≤ 8 := by lia
    interval_cases n <;>
      norm_num only [endpointGamma, gammaTransform_add, gammaTransform_C_mul,
        gammaTransform_constant, gammaTransform_power, gammaTransform_variable] <;>
      norm_num [seedRow, gammaBasisTerm, map_ofNat, map_one, map_add, map_sub, map_mul] <;> ring

end RealRooted.Applications.OEIS.A099759
