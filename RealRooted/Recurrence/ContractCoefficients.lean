module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Mathlib.RingTheory.PowerSeries.ContractQuadratic
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.ContractSign
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating coefficients from a contracting quadratic cofactor

The coefficient criterion following Theorem 1 of the unpublished manuscript
«A272471 — a short proof for every row» (refereed version, December 2026).
We specify a rational generating function by its denominator identity, avoiding
any choice of analytic expansion or convergence assumptions.
-/

public section

namespace RealRooted

open PowerSeries

private theorem partial_fraction_bounds {a b c q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hab : a + b < 1) (hbq : b ≤ q) (hq1 : q ≤ 1) (hq0 : 0 < q) :
    let d := 1 - b
    let s := a + 2 * b * c
    let A := s + d * q
    0 < A ∧ |a * A - b * (d - (a + 2 * c) * q)| ≤ A := by
  dsimp
  have hb1 : b < 1 := by linarith
  have ha1 : a ≤ 1 - b := by linarith
  have haLt : a < 1 := by linarith
  have hdpos : 0 < 1 - b := by linarith
  have hs0 : 0 ≤ a + 2 * b * c := by positivity
  have hs1 : a + 2 * b * c ≤ 1 + b := by nlinarith
  have hA : 0 < a + 2 * b * c + (1 - b) * q := by positivity
  have hend0 : 0 ≤ (1 - a) * (a + 2 * b * c) + b * (1 - b) := by positivity
  have has : a * (a + 2 * b * c) ≤ (1 - b) * (1 + b) :=
    mul_le_mul ha1 hs1 hs0 (by linarith)
  have hend1 : 0 ≤ 1 - b ^ 2 - a * (a + 2 * b * c) := by nlinarith
  refine ⟨hA, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hpos : 0 ≤ (a + 2 * b * c) * (1 + a + q) + (1 - b) * (q - b) :=
      add_nonneg (mul_nonneg hs0 (by positivity)) (mul_nonneg (by linarith) (by linarith))
    nlinarith only [hpos]
  · have hpos := add_nonneg
      (mul_nonneg (sub_nonneg.mpr hq1) hend0)
      (mul_nonneg hq0.le hend1)
    nlinarith only [hpos]

/-- The coefficient form of the contraction theorem. The numerator parameter
includes both endpoints `b ≤ q ≤ 1`; the constant term of the cofactor is one.
For any interior node, the coefficient has the strict sign `(-1)^j`. -/
theorem coeff_sign_pos_of_quadratic_contract
    {F : PowerSeries ℝ} {θ a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 < Real.cos θ) (hc1 : Real.cos θ < 1)
    (hab : a + b < 1) (hbq : b ≤ q) (hq1 : q ≤ 1) (hq0 : 0 < q)
    (hF : (1 - C (2 * Real.cos θ) * X + X ^ 2) *
      (1 + C a * X + C b * X ^ 2) * F = X * (1 - C q * X))
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {N j : ℕ} (hN : 2 ≤ N) (hnode : (N : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * coeff N F := by
  let c := Real.cos θ
  let d := 1 - b
  let s := a + 2 * b * c
  let h := a + 2 * c
  let K := d ^ 2 + s * h
  let A := s + d * q
  let B := d - h * q
  let Q : PowerSeries ℝ := 1 - C (2 * c) * X + X ^ 2
  let R : PowerSeries ℝ := 1 + C a * X + C b * X ^ 2
  let D := (C A + C B * X) * Q⁻¹
  let S := (-C A - C (b * B) * X) * R⁻¹
  have hQ : constantCoeff Q ≠ 0 := by simp [Q]
  have hR : constantCoeff R ≠ 0 := by simp [R]
  have hD : Q * D = C A + C B * X := by
    dsimp [D]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hQ, mul_one]
  have hS : R * S = C (-A) + C (-(b * B)) * X := by
    dsimp [S]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hR, mul_one]
    simp only [map_neg, neg_mul, sub_eq_add_neg]
  have hD' : (1 + C (-(2 * c)) * X + C 1 * X ^ 2) * D = C A + C B * X := by
    simpa only [Q, map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg] using hD
  have hsum : C K * F = D + S := by
    apply mul_left_cancel₀ (a := Q * R) (by
      intro hz
      have := congrArg constantCoeff hz
      simp [Q, R] at this)
    calc
      Q * R * (C K * F) = C K * (X * (1 - C q * X)) := by
        calc
          _ = C K * (Q * R * F) := by ring
          _ = _ := congrArg (C K * ·) hF
      _ = (C A + C B * X) * R +
          (C (-A) + C (-(b * B)) * X) * Q := by
        dsimp [A, B, K, d, s, h, Q, R]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
        ring
      _ = Q * R * (D + S) := by rw [← hD, ← hS]; ring
  have hinitD := coeff_zero_one_of_quadratic_mul_eq_linear hD'
  have hinitS := coeff_zero_one_of_quadratic_mul_eq_linear hS
  have hbounds := partial_fraction_bounds ha hb hc0.le hc1.le hab hbq hq1 hq0
  change 0 < A ∧ |a * A - b * B| ≤ A at hbounds
  have hpos := LinearRecurrence.sign_add_pos_of_quadratic_cos_of_contract
    (D := fun n ↦ coeff n D) (S := fun n ↦ coeff n S)
    (by simpa only [neg_neg] using coeff_isSolution_of_quadratic_mul_eq_linear hD')
    (coeff_isSolution_of_quadratic_mul_eq_linear hS)
    (by rw [hinitD.1]; exact hbounds.1)
    (by rw [hinitS.1, hinitD.1, abs_neg, abs_of_pos hbounds.1])
    (by rw [hinitS.2, hinitD.1]; convert hbounds.2 using 1; ring)
    (by simpa only [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb] using hab)
    hθ0 hθπ hN hnode
  have hK : 0 < K := by
    have hb1 : b < 1 := by linarith
    dsimp [K, d, s, h]
    positivity
  have heq := congrArg (coeff N) hsum
  simp only [coeff_C_mul, map_add] at heq
  rw [← heq] at hpos
  nlinarith

end RealRooted
