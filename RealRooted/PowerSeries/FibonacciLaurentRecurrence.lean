module

public import RealRooted.PowerSeries.FibonacciLaurentRows
public import Mathlib.RingTheory.PowerSeries.Derivative
import RealRooted.PowerSeries.FibonacciLaurent
import RealRooted.PowerSeries.FibonacciLaurentCoefficients
import Mathlib.Tactic

/-!
# The order-four recurrence of the Fibonacci Laurent rows

Let `F = 1 + r z F + z²(1 - y) F + z² y F²` be a quadratic equation for a power series
`F` in `z` over `ℝ[X]`, with arbitrary polynomial parameters `r` and `y`.  Eliminating `F²`
against the derivative of the equation gives a first-order linear differential equation
(`ode_of_quadratic`), and extracting coefficients gives an order-four recurrence with
polynomial coefficients (`coeff_recurrence_of_ode`).

For `r = w` and `y = X` the series `1 + H` with `H = generatingFunction w` satisfies the
quadratic equation, so the rows `row w n` satisfy one complete recurrence for every real
`w` (`row_recurrence`).  Together with the four seeds this identifies any sequence with a
scalar multiple of an affine substitution `row w n ∘ z`, which is real-rooted for `w ≥ 0`
(`splits_of_recurrence`).  The A114690 file is the case `w = 1`, `z = X`, scale `1`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowLaurentRecurrence.lean`).
-/

public section

open Polynomial

namespace RealRooted.FibonacciLaurent

noncomputable section

local notation "Z" => (PowerSeries.X : PowerSeries ℝ[X])
local notation "S" => (PowerSeries.C : ℝ[X] →+* PowerSeries ℝ[X])

/-- A quadratic series equation with arbitrary polynomial parameters gives a linear ODE. -/
theorem ode_of_quadratic (r y : ℝ[X]) (F : PowerSeries ℝ[X])
    (hquad : F = 1 + S r * Z * F + Z ^ 2 * (1 - S y) * F +
      Z ^ 2 * S y * F ^ 2) :
    Z * (1 - 2 * S r * Z + ((S r) ^ 2 - 2 - 2 * S y) * Z ^ 2 +
        2 * S r * (1 - S y) * Z ^ 3 + (1 - S y) ^ 2 * Z ^ 4) *
      PowerSeries.derivative F =
    (-2 + 3 * S r * Z + (2 + 2 * S y - (S r) ^ 2) * Z ^ 2 +
        S r * (S y - 1) * Z ^ 3) * F + (2 + 2 * (1 - S y) * Z ^ 2) := by
  let A := S y * Z ^ 2
  let B := S r * Z + Z ^ 2 * (1 - S y) - 1
  let D := B ^ 2 - 4 * A
  let Q := -2 + 3 * S r * Z + (2 + 2 * S y - (S r) ^ 2) * Z ^ 2 +
    S r * (S y - 1) * Z ^ 3
  let R := 2 + 2 * (1 - S y) * Z ^ 2
  let L := Z * D * PowerSeries.derivative F - Q * F - R
  have hq : A * F ^ 2 + B * F + 1 = 0 := by
    dsimp [A, B]
    linear_combination -hquad
  have hq' : (2 * A * F + B) * PowerSeries.derivative F +
      (2 * S y * Z) * F ^ 2 + (S r + 2 * Z * (1 - S y)) * F = 0 := by
    have h := congrArg (PowerSeries.derivative) hq
    simp only [map_zero] at h
    simp [A, B, pow_two, Derivation.leibniz, smul_eq_mul] at h
    dsimp [A, B] at h ⊢
    ring_nf at h ⊢
    exact h
  have hid : (2 * A * F + B) * L - Z * D *
      ((2 * A * F + B) * PowerSeries.derivative F +
        (2 * S y * Z) * F ^ 2 + (S r + 2 * Z * (1 - S y)) * F) =
      -2 * (S y * Z ^ 2 - Z ^ 2 - 1) *
        (S y * Z ^ 2 - Z ^ 2 - S r * Z + 1) * (A * F ^ 2 + B * F + 1) := by
    dsimp [A, B, D, Q, R, L]
    ring
  rw [hq, hq'] at hid
  simp only [mul_zero, sub_zero] at hid
  have hfactor : 2 * A * F + B ≠ 0 := by
    intro hz
    have hc := congrArg
      (PowerSeries.constantCoeff : PowerSeries ℝ[X] →+* ℝ[X]) hz
    simp [A, B] at hc
  have hL : L = 0 := (mul_eq_zero.mp hid).resolve_left hfactor
  dsimp [A, B, D, Q, R, L] at hL ⊢
  linear_combination hL

/-- Coefficients of the general quadratic-series ODE satisfy an order-four recurrence. -/
theorem coeff_recurrence_of_ode (r y : ℝ[X]) (F : PowerSeries ℝ[X])
    (hode :
      Z * (1 - 2 * S r * Z + ((S r) ^ 2 - 2 - 2 * S y) * Z ^ 2 +
          2 * S r * (1 - S y) * Z ^ 3 + (1 - S y) ^ 2 * Z ^ 4) *
        PowerSeries.derivative F =
      (-2 + 3 * S r * Z + (2 + 2 * S y - (S r) ^ 2) * Z ^ 2 +
          S r * (S y - 1) * Z ^ 3) * F + (2 + 2 * (1 - S y) * Z ^ 2))
    (n : ℕ) :
    C ((n : ℝ) + 7) * PowerSeries.coeff (n + 5) F =
      C (2 * (n : ℝ) + 11) * r * PowerSeries.coeff (n + 4) F +
      C ((n : ℝ) + 4) * (2 + 2 * y - r ^ 2) * PowerSeries.coeff (n + 3) F +
      C (2 * (n : ℝ) + 5) * r * (y - 1) * PowerSeries.coeff (n + 2) F -
      C ((n : ℝ) + 1) * (y - 1) ^ 2 * PowerSeries.coeff (n + 1) F := by
  have hode' :
      Z ^ 1 * PowerSeries.derivative F - S (2 * r) * (Z ^ 2 * PowerSeries.derivative F) +
      S (r ^ 2 - 2 - 2 * y) * (Z ^ 3 * PowerSeries.derivative F) +
      S (2 * r * (1 - y)) * (Z ^ 4 * PowerSeries.derivative F) +
      S ((1 - y) ^ 2) * (Z ^ 5 * PowerSeries.derivative F) =
      S (-2) * F + S (3 * r) * (Z ^ 1 * F) +
      S (2 + 2 * y - r ^ 2) * (Z ^ 2 * F) + S (r * (y - 1)) * (Z ^ 3 * F) +
      S 2 + S (2 * (1 - y)) * Z ^ 2 := by
    simp only [map_mul, map_pow, map_neg, map_ofNat, map_add, map_sub, map_one] at hode ⊢
    linear_combination hode
  have h := congrArg (PowerSeries.coeff (n + 5)) hode'
  simp only [map_add (PowerSeries.coeff (n + 5)),
    map_sub (PowerSeries.coeff (n + 5))] at h
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  simp only [ite_eq_left (by lia : 1 ≤ n + 5), ite_eq_left (by lia : 2 ≤ n + 5),
    ite_eq_left (by lia : 3 ≤ n + 5), ite_eq_left (by lia : 4 ≤ n + 5),
    ite_eq_left (by lia : 5 ≤ n + 5)] at h
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C,
    PowerSeries.coeff_X_pow, ite_eq_right (by lia : n + 5 ≠ 0),
    ite_eq_right (by lia : n + 5 ≠ 2)] at h
  push_cast at h ⊢
  norm_num only [map_add, map_mul, map_ofNat, map_natCast, map_one, Nat.add_assoc] at h ⊢
  linear_combination h

/-- The weighted Laurent rows have the same complete recurrence for every real weight. -/
theorem row_recurrence (w : ℝ) (n : ℕ) :
    C ((n : ℝ) + 7) * row w (n + 4) =
      C (2 * (n : ℝ) + 11) * C w * row w (n + 3) +
      C ((n : ℝ) + 4) * (2 + 2 * X - (C w) ^ 2) * row w (n + 2) +
      C (2 * (n : ℝ) + 5) * C w * (X - 1) * row w (n + 1) -
      C ((n : ℝ) + 1) * (X - 1) ^ 2 * row w n := by
  let H := generatingFunction w
  let F : PowerSeries ℝ[X] := 1 + H
  have hH := generatingFunction_eq w
  change H = (1 + H) * (S (C w) * Z + Z ^ 2 * (1 + S X * H)) at hH
  have hq : F = 1 + S (C w) * Z * F + Z ^ 2 * (1 - S X) * F + Z ^ 2 * S X * F ^ 2 := by
    dsimp only [F]
    linear_combination hH
  have hc (j : ℕ) : PowerSeries.coeff (j + 1) F = row w j := by
    change PowerSeries.coeff (j + 1) (1 + generatingFunction w) = _
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (by lia : j + 1 ≠ 0), zero_add,
      coeff_generatingFunction_succ]
  have hr := coeff_recurrence_of_ode (C w) X F (ode_of_quadratic (C w) X F hq) n
  rw [show n + 5 = (n + 4) + 1 by lia, hc,
    show n + 4 = (n + 3) + 1 by lia, hc,
    show n + 3 = (n + 2) + 1 by lia, hc,
    show n + 2 = (n + 1) + 1 by lia, hc, hc] at hr
  exact hr

/-- The first Laurent row is the constant `w`. -/
theorem row_zero (w : ℝ) : row w 0 = C w := by
  norm_num [row, rowCoefficient, Finset.sum_range_succ,
    ← C_mul_X_pow_eq_monomial]

/-- The second Laurent row is the constant `w ^ 2 + 1`. -/
theorem row_one (w : ℝ) : row w 1 = (C w) ^ 2 + 1 := by
  norm_num [row, rowCoefficient, Finset.sum_range_succ,
    ← C_mul_X_pow_eq_monomial]

/-- The third Laurent row. -/
theorem row_two (w : ℝ) : row w 2 = (C w) ^ 3 + 2 * C w + C w * X := by
  apply Polynomial.funext
  intro x
  norm_num [row, rowCoefficient, Finset.sum_range_succ,
    ← C_mul_X_pow_eq_monomial]

/-- The fourth Laurent row. -/
theorem row_three (w : ℝ) : row w 3 =
    (C w) ^ 4 + 3 * (C w) ^ 2 + 1 + (3 * (C w) ^ 2 + 1) * X := by
  apply Polynomial.funext
  intro x
  norm_num [row, rowCoefficient, Finset.sum_range_succ,
    ← C_mul_X_pow_eq_monomial]
  ring_nf
  simp

/-- Four seeds and the full recurrence identify an arbitrary scalar and affine copy. -/
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (w scale : ℝ) (z : ℝ[X])
    (hw : 0 ≤ w) (hz : z.natDegree ≤ 1)
    (h0 : P 0 = C scale * C w)
    (h1 : P 1 = C scale * ((C w) ^ 2 + 1))
    (h2 : P 2 = C scale * ((C w) ^ 3 + 2 * C w + C w * z))
    (h3 : P 3 = C scale * ((C w) ^ 4 + 3 * (C w) ^ 2 + 1 + (3 * (C w) ^ 2 + 1) * z))
    (hrec : ∀ n : ℕ, C ((n : ℝ) + 7) * P (n + 4) =
      C (2 * (n : ℝ) + 11) * C w * P (n + 3) +
      C ((n : ℝ) + 4) * (2 + 2 * z - (C w) ^ 2) * P (n + 2) +
      C (2 * (n : ℝ) + 5) * C w * (z - 1) * P (n + 1) -
      C ((n : ℝ) + 1) * (z - 1) ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  let M := fun j => C scale * (row w j).comp z
  have hM : ∀ j : ℕ, C ((j : ℝ) + 7) * M (j + 4) =
      C (2 * (j : ℝ) + 11) * C w * M (j + 3) +
      C ((j : ℝ) + 4) * (2 + 2 * z - (C w) ^ 2) * M (j + 2) +
      C (2 * (j : ℝ) + 5) * C w * (z - 1) * M (j + 1) -
      C ((j : ℝ) + 1) * (z - 1) ^ 2 * M j := by
    intro j
    have h := congrArg (fun p : ℝ[X] => C scale * p.comp z) (row_recurrence w j)
    simp only [mul_comp, add_comp, sub_comp, pow_comp, C_comp, X_comp, ofNat_comp, one_comp] at h
    dsimp only [M]
    linear_combination h
  have link : ∀ j, P j = M j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
        match j with
        | 0 => simpa [M, row_zero] using h0
        | 1 => simpa [M, row_one] using h1
        | 2 => simpa [M, row_two] using h2
        | 3 => simpa [M, row_three] using h3
        | j + 4 =>
            apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : (j : ℝ) + 7 ≠ 0))
            rw [hrec, hM, ih (j + 3) (by lia), ih (j + 2) (by lia),
              ih (j + 1) (by lia), ih j (by lia)]
  rw [link]
  exact ((row_isPF hw n).splits.comp_of_natDegree_le_one hz).C_mul scale

end

end RealRooted.FibonacciLaurent
