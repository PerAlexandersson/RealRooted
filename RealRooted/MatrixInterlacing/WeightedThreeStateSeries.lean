module

public import RealRooted.MatrixInterlacing.WeightedThreeStateRows
public import RealRooted.MatrixInterlacing.WeightedThreeStateStrip
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational generating series of the weighted three-state rows

The series identities in RealRooted issues #2088 and #2089 follow from the
third-order recurrence, over the polynomial coefficient ring.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private theorem mk_mul_cubic {R : Type*} [CommRing R]
    (p : ℕ → R) (a b c : R)
    (h : ∀ n, p (n + 3) = a * p (n + 2) + b * p (n + 1) + c * p n) :
    (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2 -
        PowerSeries.C c * PowerSeries.X ^ 3) * PowerSeries.mk p =
      PowerSeries.C (p 0) + PowerSeries.C (p 1 - a * p 0) * PowerSeries.X +
        PowerSeries.C (p 2 - a * p 1 - b * p 0) * PowerSeries.X ^ 2 := by
  have hexpand :
      (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2 -
        PowerSeries.C c * PowerSeries.X ^ 3) * PowerSeries.mk p =
      PowerSeries.mk p - PowerSeries.C a * (PowerSeries.X * PowerSeries.mk p) -
        PowerSeries.C b * (PowerSeries.X ^ 2 * PowerSeries.mk p) -
        PowerSeries.C c * (PowerSeries.X ^ 3 * PowerSeries.mk p) := by ring
  rw [hexpand]
  apply PowerSeries.ext
  intro n
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_X_pow']
  rcases n with _ | n
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_X_pow']
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C]
  simp only [Nat.reduceSubDiff, show 2 ≤ n + 1 + 1 + 1 by lia,
    show 3 ≤ n + 1 + 1 + 1 by lia, ite_true,
    show n + 1 + 1 ≠ 0 by lia, show n + 1 + 1 + 1 ≠ 0 by lia,
    ite_false, sub_zero, add_zero]
  rw [show n + 1 + 1 + 1 = n + 3 by lia, h]
  ring_nf
  simp

/-- The normalized row series has the numerator and denominator of equation (1)
in issue #2089. This is an identity of formal series with polynomial coefficients. -/
theorem weightedStripRow_series_mul (rho e : ℝ) :
    ((1 - PowerSeries.X) ^ 3 - PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 2 *
        (1 + PowerSeries.C (C (rho - 1)) * PowerSeries.X)) *
        PowerSeries.mk (weightedStripRow rho e) =
      (1 - PowerSeries.X) ^ 2 - PowerSeries.C (C e * X) * PowerSeries.X ^ 2 := by
  have h := mk_mul_cubic (weightedStripRow rho e) 3 (X - 3)
    (1 + C (rho - 1) * X) (weightedStripRow_add_three rho e)
  rcases weightedStripRow_initial rho e with ⟨h0, h1, h2⟩
  rw [h0, h1, h2] at h
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat] at h
  simp only [map_sub, map_mul, map_one]
  convert h using 1 <;> ring

/-- The rational-series identification of the normalized strip rows, with the
constant-one denominator inverted in the formal power series ring. -/
theorem weightedStripRow_series (rho e : ℝ) :
    PowerSeries.mk (weightedStripRow rho e) =
      ((1 - PowerSeries.X) ^ 2 - PowerSeries.C (C e * X) * PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) ^ 3 - PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 2 *
            (1 + PowerSeries.C (C (rho - 1)) * PowerSeries.X)) 1 := by
  have h := weightedStripRow_series_mul rho e
  have hi := PowerSeries.mul_invOfUnit
    ((1 - PowerSeries.X) ^ 3 - PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 2 *
      (1 + PowerSeries.C (C (rho - 1)) * PowerSeries.X)) 1 (by simp)
  calc
    _ = _ := by
      rw [← h, mul_right_comm, hi, one_mul]

/-- The physical weighted rows satisfy the scalar recurrence obtained by scaling
both the argument and the row index. -/
theorem weightedThreeStateRow_add_three {a b c eta : ℝ} (hc : c ≠ 0) (n : ℕ) :
    weightedThreeStateRow a b c eta (n + 3) =
      C (3 * c) * weightedThreeStateRow a b c eta (n + 2) +
        (C a * X - C (3 * c ^ 2)) * weightedThreeStateRow a b c eta (n + 1) +
        (C (c ^ 3) + C (b - a * c) * X) * weightedThreeStateRow a b c eta n := by
  let A := a / c ^ 2
  let B := b / c ^ 3
  let d := min A B
  let p := fun n => (weightedThreeState B (A - d) d (eta / c ^ 2) n).P
  let k := C c
  have h2 : k ^ 2 * C A = C a := by
    rw [← C_pow, ← C_mul]
    congr 1
    dsimp [A]
    field_simp [hc]
  have h3 : k ^ 3 * C (B - A) = C (b - a * c) := by
    rw [← C_pow, ← C_mul]
    congr 1
    dsimp [A, B]
    field_simp [hc]
  have hp : p (n + 3) = 3 * p (n + 2) + (C A * X - 3) * p (n + 1) +
      (1 + C (B - A) * X) * p n := by
    simpa only [p, sub_add_cancel] using
      weightedThreeState_P_add_three B (A - d) d (eta / c ^ 2) n
  change C (c ^ (n + 3)) * p (n + 3) =
    C (3 * c) * (C (c ^ (n + 2)) * p (n + 2)) +
      (C a * X - C (3 * c ^ 2)) * (C (c ^ (n + 1)) * p (n + 1)) +
      (C (c ^ 3) + C (b - a * c) * X) * (C (c ^ n) * p n)
  rw [hp]
  simp only [C_pow, C_mul, map_ofNat, pow_add]
  change k ^ n * k ^ 3 * (3 * p (n + 2) + (C A * X - 3) * p (n + 1) +
    (1 + C (B - A) * X) * p n) = _
  linear_combination k ^ n * k * X * p (n + 1) * h2 + k ^ n * X * p n * h3

/-- The denominator-cleared rational-series identity for the physical weighted
family of issues #2088 and #2089. -/
theorem weightedThreeStateRow_series_mul {a b c eta : ℝ} (hc : c ≠ 0) :
    ((1 - PowerSeries.C (C c) * PowerSeries.X) ^ 3 -
      PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 2 *
        (PowerSeries.C (C a) * (1 - PowerSeries.C (C c) * PowerSeries.X) +
          PowerSeries.C (C b) * PowerSeries.X)) *
        PowerSeries.mk (weightedThreeStateRow a b c eta) =
      (1 - PowerSeries.C (C c) * PowerSeries.X) ^ 2 -
        PowerSeries.C (C eta * X) * PowerSeries.X ^ 2 := by
  have h := mk_mul_cubic (weightedThreeStateRow a b c eta) (C (3 * c))
    (C a * X - C (3 * c ^ 2)) (C (c ^ 3) + C (b - a * c) * X)
    (weightedThreeStateRow_add_three hc)
  rcases weightedThreeStateRow_initial a b c eta hc with ⟨h0, h1, h2⟩
  rw [h0, h1, h2] at h
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow] at h
  simp only [map_mul]
  convert h using 1 <;> ring

/-- The rational-series identification inherited from issue #2088, in its
original `u = z / (1-cz)` form. All inverses are formal inverses with constant
coefficient one; the identity holds in the polynomial coefficient ring. -/
theorem weightedThreeStateRow_series {a b c eta : ℝ} (hc : c ≠ 0) :
    let v : PowerSeries ℝ[X] :=
      PowerSeries.invOfUnit (1 - PowerSeries.C (C c) * PowerSeries.X) 1
    let u := PowerSeries.X * v
    PowerSeries.mk (weightedThreeStateRow a b c eta) =
      v * (1 - PowerSeries.C (C eta * X) * u ^ 2) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (X : ℝ[X]) * u ^ 2 *
            (PowerSeries.C (C a) + PowerSeries.C (C b) * u)) 1 := by
  let H : PowerSeries ℝ[X] := 1 - PowerSeries.C (C c) * PowerSeries.X
  let v := PowerSeries.invOfUnit H 1
  let u := PowerSeries.X * v
  let D := H ^ 3 - PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 2 *
    (PowerSeries.C (C a) * H + PowerSeries.C (C b) * PowerSeries.X)
  let N := H ^ 2 - PowerSeries.C (C eta * X) * PowerSeries.X ^ 2
  let d := 1 - PowerSeries.C (X : ℝ[X]) * u ^ 2 *
    (PowerSeries.C (C a) + PowerSeries.C (C b) * u)
  let p := 1 - PowerSeries.C (C eta * X) * u ^ 2
  let F := PowerSeries.mk (weightedThreeStateRow a b c eta)
  have hv : H * v = 1 := PowerSeries.mul_invOfUnit H 1 (by simp [H])
  have hv2 : (H * v) ^ 2 = 1 := by rw [hv, one_pow]
  have hv3 : (H * v) ^ 3 = 1 := by rw [hv, one_pow]
  have hD : H ^ 3 * d = D := by
    dsimp [d, D, u]
    linear_combination -PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 2 *
      PowerSeries.C (C a) * H * hv2 -
      PowerSeries.C (X : ℝ[X]) * PowerSeries.X ^ 3 * PowerSeries.C (C b) * hv3
  have hN : H ^ 2 * p = N := by
    dsimp [p, N, u]
    linear_combination -PowerSeries.C (C eta * X) * PowerSeries.X ^ 2 * hv2
  have hunit : IsUnit H :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [H])
  have hred : d * (H * F) = p := by
    apply (hunit.pow 2).mul_left_cancel
    calc
      H ^ 2 * (d * (H * F)) = D * F := by rw [← hD]; ring
      _ = N := weightedThreeStateRow_series_mul hc
      _ = H ^ 2 * p := hN.symm
  have hd : d * PowerSeries.invOfUnit d 1 = 1 :=
    PowerSeries.mul_invOfUnit d 1 (by simp [d, u])
  change F = v * p * PowerSeries.invOfUnit d 1
  calc
    F = v * (d * (H * F)) * PowerSeries.invOfUnit d 1 := by
      rw [show v * (d * (H * F)) * PowerSeries.invOfUnit d 1 =
        (H * v) * (d * PowerSeries.invOfUnit d 1) * F by ring, hv, hd, one_mul, one_mul]
    _ = _ := by rw [hred]

end RealRooted
