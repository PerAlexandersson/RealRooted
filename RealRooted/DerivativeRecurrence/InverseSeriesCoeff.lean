module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Basic.Real.Basic
import RealRooted.TuranHurwitz.BinomialComposition
import RealRooted.TuranHurwitz.CoefficientDerivation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative coefficients of the positive inverse series

This module formalizes the coefficient statement of the positive inverse-series lemma of
RealRooted issue #2736 (Section 3).  For real `p`, let `w` be the small solution of
`w = z (1 + w)^p`, where `(1 + w)^p` is the binomial series, and put `g_c = w / (1 + c w)`.
Then, for `p ≥ 1` and `c ≥ 0`,

`[zⁿ] g_c ≥ 0` for every `n` if and only if `c ≤ p`.

## Proof

The series `w` is the compositional inverse of `z = w (1 + w)^{-p}`.  Differentiating gives
`z w' (1 - (p - 1) w) = w (1 + w)`, and hence the functional equation

`z g_c' = E(g_c)`,  `E(g) = g + (p - c) g² + p (p - 1) g³ / (1 - (p + c - 1) g)`,

with the Euler operator `E = RealRooted.InverseDerivative.eulerE p c` of
`RealRooted.DerivativeRecurrence.InverseDerivativeCert`.  For `p ≥ 1` and `0 ≤ c ≤ p` all
Taylor coefficients of `E` are nonnegative, and comparing the coefficients of `zⁿ` gives
`(n - 1) [zⁿ] g = [zⁿ] (E(g) - g)`, where the right side is a polynomial with nonnegative
coefficients in `[z¹] g, …, [z^{n-1}] g`.  Necessity follows from
`g_c = z + (p - c) z² + O(z³)`.

The issue proves sufficiency by Lagrange inversion for `c ≤ 1` and by a logarithmic
substitution for `1 ≤ c ≤ p`; the functional equation treats both ranges at once.

## Main results

* `invSeriesW`, `invSeriesW_eq`, `eq_invSeriesW`: the small solution of `w = z (1 + w)^p`,
  its defining equation and its uniqueness.
* `invSeriesG`: the series `g_c = w / (1 + c w)`.
* `X_mul_derivative_invSeriesG`: the functional equation `z g_c' = E(g_c)`.
* `coeff_nonneg_of_X_mul_derivative_eq`: any solution of `z g' = E(g)` with `[z⁰] g = 0` and
  `[z¹] g ≥ 0` has nonnegative coefficients when `p ≥ 1` and `0 ≤ c ≤ p`.
* `coeff_invSeriesG_nonneg_iff`: `[zⁿ] g_c ≥ 0` for all `n` if and only if `c ≤ p`.
-/

@[expose] public section

open PowerSeries Finset

noncomputable section

namespace RealRooted.InverseDerivative

/-- The series `z (1 + z)^{-p}`, whose compositional inverse is `invSeriesW p`. -/
def invSeriesKernel (p : ℝ) : PowerSeries ℝ := X * binomialSeries ℝ (-p)

private lemma constantCoeff_invSeriesKernel (p : ℝ) : constantCoeff (invSeriesKernel p) = 0 := by
  simp [invSeriesKernel]

/-- The linear coefficient of `z (1 + z)^{-p}` is a unit, so the kernel has a compositional
inverse. -/
theorem isUnit_coeff_one_invSeriesKernel (p : ℝ) :
    IsUnit (coeff 1 (invSeriesKernel p)) := by
  rw [invSeriesKernel, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    binomialSeries_constantCoeff]
  exact isUnit_one

/-- The small solution `w` of `w = z (1 + w)^p` (issue #2736, Section 3), defined as the
compositional inverse of `z (1 + z)^{-p}`.  See `invSeriesW_eq` and `eq_invSeriesW`. -/
def invSeriesW (p : ℝ) : PowerSeries ℝ :=
  (invSeriesKernel p).substInvOfIsUnit (isUnit_coeff_one_invSeriesKernel p)

/-- The series `g_c = w / (1 + c w)` of issue #2736, Section 3, for `w = invSeriesW p`. -/
def invSeriesG (p c : ℝ) : PowerSeries ℝ := invSeriesW p * (1 + C c * invSeriesW p)⁻¹

/-- The small solution has no constant term. -/
@[simp]
theorem constantCoeff_invSeriesW (p : ℝ) : constantCoeff (invSeriesW p) = 0 := by
  simp [invSeriesW]

/-- The kernel evaluated at `w` is `w (1 + w)^{-p}`. -/
private lemma invSeriesKernel_subst (p : ℝ) {w : PowerSeries ℝ} (hw : constantCoeff w = 0) :
    (invSeriesKernel p).subst w = w * (binomialSeries ℝ (-p)).subst w := by
  rw [invSeriesKernel, subst_mul (HasSubst.of_constantCoeff_zero' hw),
    subst_X (HasSubst.of_constantCoeff_zero' hw)]

/-- `w (1 + w)^{-p} = z` for the small solution. -/
private lemma invSeriesW_mul_binomial (p : ℝ) :
    invSeriesW p * (binomialSeries ℝ (-p)).subst (invSeriesW p) = X := by
  rw [← invSeriesKernel_subst p (constantCoeff_invSeriesW p), invSeriesW,
    subst_substInvOfIsUnit_right _ (constantCoeff_invSeriesKernel p)]

/-- **The defining equation** `w = z (1 + w)^p` of the small solution (issue #2736,
Section 3), with `(1 + w)^p` the binomial series. -/
theorem invSeriesW_eq (p : ℝ) :
    invSeriesW p = X * (binomialSeries ℝ p).subst (invSeriesW p) := by
  have h := RealRooted.TuranHurwitz.binomial_subst_mul_neg p (invSeriesW p)
    (constantCoeff_invSeriesW p)
  linear_combination (binomialSeries ℝ p).subst (invSeriesW p) * invSeriesW_mul_binomial p -
    invSeriesW p * h

/-- **Uniqueness of the small solution**: every power series without constant term solving
`w = z (1 + w)^p` is `invSeriesW p`. -/
theorem eq_invSeriesW {p : ℝ} {w : PowerSeries ℝ} (hw0 : constantCoeff w = 0)
    (hw : w = X * (binomialSeries ℝ p).subst w) : w = invSeriesW p := by
  refine (invSeriesKernel p).eq_substInvOfIsUnit_of_subst_eq_X
    (constantCoeff_invSeriesKernel p) _ (HasSubst.of_constantCoeff_zero' hw0) ?_
  have h := RealRooted.TuranHurwitz.binomial_subst_mul_neg p w hw0
  rw [invSeriesKernel_subst p hw0]
  linear_combination (binomialSeries ℝ (-p)).subst w * hw + X * h

/-- The differential equation `z w' (1 - (p - 1) w) = w (1 + w)` of the small solution. -/
theorem X_mul_derivative_invSeriesW (p : ℝ) :
    X * derivative (invSeriesW p) * (1 - C (p - 1) * invSeriesW p) =
      invSeriesW p * (1 + invSeriesW p) := by
  set w := invSeriesW p with hw
  have hw0 : constantCoeff w = 0 := constantCoeff_invSeriesW p
  set u : PowerSeries ℝ := (binomialSeries ℝ (-p)).subst w with hu
  have hX : w * u = X := invSeriesW_mul_binomial p
  have hE := RealRooted.TuranHurwitz.binomial_subst_euler (-p) w hw0
  have hD := congrArg derivative hX
  rw [Derivation.leibniz, derivative_X] at hD
  simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at hE hD
  have hCp : C (-p) = -C p := by simp
  have hC1 : C (p - 1) = C p - 1 := by simp
  rw [hCp] at hE
  rw [hC1]
  linear_combination (derivative w * (1 + w - C p * w)) * hX.symm + w * (1 + w) * hD -
    w * w * hE

/-- `g_c` has no constant term. -/
@[simp]
theorem constantCoeff_invSeriesG (p c : ℝ) : constantCoeff (invSeriesG p c) = 0 := by
  simp [invSeriesG]

/-- **The functional equation** `z g_c' = E(g_c)` (issue #2736, Section 3), where
`E(g) = g + (p - c) g² + p (p - 1) g³ / (1 - (p + c - 1) g)` is the Euler operator
`RealRooted.InverseDerivative.eulerE p c` written as a power series. -/
theorem X_mul_derivative_invSeriesG (p c : ℝ) :
    X * derivative (invSeriesG p c) = invSeriesG p c + C (p - c) * invSeriesG p c ^ 2 +
      C (p * (p - 1)) * invSeriesG p c ^ 3 * (1 - C (p + c - 1) * invSeriesG p c)⁻¹ := by
  have E1 := X_mul_derivative_invSeriesW p
  have hw0 := constantCoeff_invSeriesW p
  have hg0 := constantCoeff_invSeriesG p c
  have hV : (1 + C c * invSeriesW p) * (1 + C c * invSeriesW p)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hw0])
  have hU : (1 - C (p + c - 1) * invSeriesG p c) * (1 - C (p + c - 1) * invSeriesG p c)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hg0])
  generalize (1 - C (p + c - 1) * invSeriesG p c)⁻¹ = U at hU ⊢
  have hdV : derivative (1 + C c * invSeriesW p)⁻¹ =
      -(1 + C c * invSeriesW p)⁻¹ ^ 2 * (C c * derivative (invSeriesW p)) := by
    rw [derivative_inv', map_add, derivative_one, zero_add, Derivation.leibniz, derivative_C,
      smul_zero, add_zero, smul_eq_mul]
  have hdg : derivative (invSeriesG p c) =
      (1 + C c * invSeriesW p)⁻¹ ^ 2 * derivative (invSeriesW p) := by
    rw [invSeriesG, Derivation.leibniz, hdV, smul_eq_mul, smul_eq_mul]
    linear_combination (-((1 + C c * invSeriesW p)⁻¹ * derivative (invSeriesW p))) * hV
  rw [hdg]
  rw [invSeriesG] at hU ⊢
  generalize (1 + C c * invSeriesW p)⁻¹ = V at hV hU ⊢
  generalize invSeriesW p = w at E1 hV hU ⊢
  simp only [map_sub, map_add, map_mul, map_one] at E1 hU ⊢
  have hU' : (1 - (C p - 1) * w) * V * U = 1 := by
    linear_combination hU + U * hV
  linear_combination V ^ 3 * U * E1 + (V ^ 2 * w * (C p * w + 1) - V ^ 2 * X * derivative w) * hU' +
    V * w * hV

private lemma coeff_mul_nonneg_of_forall {f h : PowerSeries ℝ} {n : ℕ}
    (H : ∀ i j, i + j = n → 0 ≤ coeff i f * coeff j h) : 0 ≤ coeff n (f * h) := by
  rw [coeff_mul]
  exact sum_nonneg fun x hx ↦ H x.1 x.2 (mem_antidiagonal.mp hx)

private lemma coeff_mul_nonneg_lt {f h : PowerSeries ℝ} {n : ℕ} (hf : ∀ m < n, 0 ≤ coeff m f)
    (hh : ∀ m < n, 0 ≤ coeff m h) : ∀ m < n, 0 ≤ coeff m (f * h) := fun _ hm ↦
  coeff_mul_nonneg_of_forall fun i j hij ↦ mul_nonneg (hf i (by lia)) (hh j (by lia))

/-- The coefficient of `zⁿ` in a product of two series without constant term only involves
coefficients below `n`. -/
private lemma coeff_mul_nonneg_of_constantCoeff {f h : PowerSeries ℝ} {n : ℕ}
    (hf0 : constantCoeff f = 0) (hh0 : constantCoeff h = 0) (hf : ∀ m < n, 0 ≤ coeff m f)
    (hh : ∀ m < n, 0 ≤ coeff m h) : 0 ≤ coeff n (f * h) := by
  refine coeff_mul_nonneg_of_forall fun i j hij ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hf0]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hh0]
  exact mul_nonneg (hf i (by lia)) (hh j (by lia))

/-- **Nonnegative coefficients from the functional equation** (issue #2736, Section 3).

Let `p ≥ 1` and `0 ≤ c ≤ p`, so that `E(g) = g + (p - c) g² + p (p - 1) g³ / (1 - (p + c - 1) g)`
has nonnegative Taylor coefficients.  Every power series `g` without constant term, with
`[z¹] g ≥ 0`, solving `z g' = E(g)` has nonnegative coefficients. -/
theorem coeff_nonneg_of_X_mul_derivative_eq {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hcp : c ≤ p)
    {g : PowerSeries ℝ} (hg0 : constantCoeff g = 0) (hg1 : 0 ≤ coeff 1 g)
    (hE : X * derivative g = g + C (p - c) * g ^ 2 +
      C (p * (p - 1)) * g ^ 3 * (1 - C (p + c - 1) * g)⁻¹) (n : ℕ) : 0 ≤ coeff n g := by
  have hinv := PowerSeries.mul_inv_cancel (1 - C (p + c - 1) * g) (by simp [hg0])
  generalize (1 - C (p + c - 1) * g)⁻¹ = U at hinv hE
  have hU : U = 1 + C (p + c - 1) * g * U := by linear_combination hinv
  have hβ : 0 ≤ p + c - 1 := by linarith
  have hpp : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have hUnn : ∀ n, (∀ m < n, 0 ≤ coeff m g) → ∀ m < n, 0 ≤ coeff m U := by
    intro n hgn m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rw [hU, map_add, mul_assoc, coeff_C_mul, coeff_one]
      refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg hβ ?_)
      refine coeff_mul_nonneg_of_forall fun i j hij ↦ ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [hg0]
      exact mul_nonneg (hgn i (by lia)) (ih j (by lia) (by lia))
  suffices h : ∀ n, ∀ m < n, 0 ≤ coeff m g from h (n + 1) n (by lia)
  intro n
  induction n with
  | zero => exact fun m hm ↦ absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact ih m hm
    subst hm
    rcases m with _ | _ | k
    · simp [hg0]
    · exact hg1
    have hA : 0 ≤ coeff (k + 2) (g ^ 2) := by
      rw [sq]
      exact coeff_mul_nonneg_of_constantCoeff hg0 hg0 ih ih
    have hB : 0 ≤ coeff (k + 2) (g ^ 3 * U) := by
      rw [show g ^ 3 * U = g * (g * (g * U)) by ring]
      exact coeff_mul_nonneg_of_constantCoeff hg0 (by simp [hg0]) ih
        (coeff_mul_nonneg_lt ih (coeff_mul_nonneg_lt ih (hUnn _ ih)))
    have hk := congrArg (coeff (k + 2)) hE
    rw [coeff_succ_X_mul, coeff_derivative] at hk
    simp only [map_add, mul_assoc, coeff_C_mul] at hk
    push_cast at hk
    have e : coeff (k + 1 + 1) g = coeff (k + 2) g := rfl
    have hA' := mul_nonneg (sub_nonneg.mpr hcp) hA
    have hB' := mul_nonneg hpp hB
    by_contra hneg
    push Not at hneg
    nlinarith

/-- The coefficient of `z²` of a solution of `z g' = E(g)` without constant term:
`[z²] g = (p - c) ([z¹] g)²`.  This gives the necessity of `c ≤ p`. -/
theorem coeff_two_of_X_mul_derivative_eq {p c : ℝ} {g : PowerSeries ℝ}
    (hg0 : constantCoeff g = 0)
    (hE : X * derivative g = g + C (p - c) * g ^ 2 +
      C (p * (p - 1)) * g ^ 3 * (1 - C (p + c - 1) * g)⁻¹) :
    coeff 2 g = (p - c) * coeff 1 g ^ 2 := by
  have hk := congrArg (coeff 2) hE
  obtain ⟨h, rfl⟩ : X ∣ g := X_dvd_iff.mpr hg0
  generalize (1 - C (p + c - 1) * (X * h))⁻¹ = U at hk
  rw [show (X * h) ^ 2 = X ^ 2 * h ^ 2 by ring, show (X * h) ^ 3 = X ^ 3 * h ^ 3 by ring,
    coeff_succ_X_mul, coeff_derivative] at hk
  simp only [map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul] at hk
  simp only [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hk ⊢
  norm_num at hk
  linarith

/-- `[z¹] g_c = 1`. -/
theorem coeff_one_invSeriesG (p c : ℝ) : coeff 1 (invSeriesG p c) = 1 := by
  have hb : constantCoeff ((binomialSeries ℝ p).subst (invSeriesW p)) = 1 :=
    RealRooted.TuranHurwitz.constantCoeff_binomial_subst p _ (constantCoeff_invSeriesW p)
  rw [invSeriesG, invSeriesW_eq p, mul_assoc, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply]
  simp [hb]

/-- `[z²] g_c = p - c`, i.e. `g_c = z + (p - c) z² + O(z³)`. -/
theorem coeff_two_invSeriesG (p c : ℝ) : coeff 2 (invSeriesG p c) = p - c := by
  rw [coeff_two_of_X_mul_derivative_eq (constantCoeff_invSeriesG p c)
    (X_mul_derivative_invSeriesG p c), coeff_one_invSeriesG]
  ring

/-- **Positive inverse series**, coefficient form (issue #2736, Section 3): for `p ≥ 1` and
`0 ≤ c ≤ p`, all Taylor coefficients of `g_c = w / (1 + c w)` are nonnegative, where `w` is
the small solution of `w = z (1 + w)^p`. -/
theorem coeff_invSeriesG_nonneg {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hcp : c ≤ p) (n : ℕ) :
    0 ≤ coeff n (invSeriesG p c) :=
  coeff_nonneg_of_X_mul_derivative_eq hp hc hcp (constantCoeff_invSeriesG p c)
    (by rw [coeff_one_invSeriesG]; norm_num) (X_mul_derivative_invSeriesG p c) n

/-- **Positive inverse series** (issue #2736, Section 3): for `p ≥ 1` and `c ≥ 0`, the Taylor
coefficients of `g_c = w / (1 + c w)` are all nonnegative **if and only if** `c ≤ p`. -/
theorem coeff_invSeriesG_nonneg_iff {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) :
    (∀ n, 0 ≤ coeff n (invSeriesG p c)) ↔ c ≤ p := by
  refine ⟨fun h ↦ ?_, coeff_invSeriesG_nonneg hp hc⟩
  have h2 := h 2
  rw [coeff_two_invSeriesG] at h2
  linarith

/-- The small solution of `w = z (1 + w)^p` has nonnegative coefficients for `p ≥ 1` (the case
`c = 0`). -/
theorem coeff_invSeriesW_nonneg {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : 0 ≤ coeff n (invSeriesW p) := by
  have h := coeff_invSeriesG_nonneg hp le_rfl (by linarith) n
  simpa [invSeriesG] using h

end RealRooted.InverseDerivative
