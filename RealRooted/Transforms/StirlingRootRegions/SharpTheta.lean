module

public import RealRooted.EulerOperator
public import RealRooted.PFPolynomial
import RealRooted.NarayanaTransformation.Basis
import RealRooted.Transforms.StirlingRootRegions.Parabolic
import RealRooted.Transforms.StirlingRootRegions.Normalization
import RealRooted.MultiplierSequence.PolyaSchur.Schur
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# A sharp θ-recurrence family under the Stirling transform

Issue #2515 (A261139/A261318 cluster) considers, for a real parameter `r`, the family
`Q 0 = X`, `Q 1 = 0` and
`Q (n + 2) = (X - 2 + r θ) Q (n + 1) + (X - 1 + r θ) Q n`, where `θ = X d/dX`.
Then `Q 2 = X (X + r - 1)`, as in the issue.  We prove that every `Q n` has only real
nonpositive zeros (equivalently, is PF) if and only if `r = 1` or `2 ≤ r`.

The proof follows the issue.  Let `𝒮` be the Touchard (Stirling) transform, so that
`𝒮(x_{(k)}) = u^k`.  Let `χ_n = (x - 1)^n + (-1)^n (x - 1)` be the chromatic polynomial of
the `n`-cycle.  For `r ≠ 0` we have `Q n (u) = 𝒮(χ_n(r x))(u / r)`.  For `r = 1` this is the
Brenti--Royle--Wagner cycle theorem (Proposition 4.10).  For `2 ≤ r`, every zero `z` of
`χ_n(r x)` satisfies `|r z - 1| ≤ 1`.  Hence the parabolic criterion of
Brenti--Royle--Wagner, Theorem 4.7, applies with falling-factorial prefix `m = 1`.
Conversely, the coefficient of `X` is `r - 1` in `Q 2` and `(r - 1)(r - 2)` in `Q 3`.
We also record the triangularized form
`Q (n + 1) - (X - 1 + r θ) Q n = (-1)^(n + 1) X (X + r - 1)`.
-/

@[expose] public section

open Polynomial

namespace RealRooted.StirlingRootRegion

noncomputable section

/-- The sharp θ-family of issue #2515: `Q 0 = X`, `Q 1 = 0` and
`Q (n + 2) = (X - 2 + r θ) Q (n + 1) + (X - 1 + r θ) Q n`. -/
def sharpThetaFamily (r : ℝ) : ℕ → ℝ[X]
  | 0 => X
  | 1 => 0
  | n + 2 =>
      (X - 2) * sharpThetaFamily r (n + 1) + C r * theta (sharpThetaFamily r (n + 1)) +
        ((X - 1) * sharpThetaFamily r n + C r * theta (sharpThetaFamily r n))

end

end RealRooted.StirlingRootRegion

end

public section

open Polynomial

namespace RealRooted.StirlingRootRegion

noncomputable section

/-- The initial value `Q 0 = X` of the sharp θ-family. -/
@[simp] theorem sharpThetaFamily_zero (r : ℝ) : sharpThetaFamily r 0 = X := rfl

/-- The initial value `Q 1 = 0` of the sharp θ-family. -/
@[simp] theorem sharpThetaFamily_one (r : ℝ) : sharpThetaFamily r 1 = 0 := rfl

/-- The defining recurrence of the sharp θ-family. -/
theorem sharpThetaFamily_succ_succ (r : ℝ) (n : ℕ) :
    sharpThetaFamily r (n + 2) =
      (X - 2) * sharpThetaFamily r (n + 1) + C r * theta (sharpThetaFamily r (n + 1)) +
        ((X - 1) * sharpThetaFamily r n + C r * theta (sharpThetaFamily r n)) := rfl

/-- The second member is `Q 2 = X (X + r - 1)`. -/
theorem sharpThetaFamily_two (r : ℝ) :
    sharpThetaFamily r 2 = X ^ 2 + C (r - 1) * X := by
  rw [sharpThetaFamily_succ_succ]
  simp [theta, map_sub]
  ring

/-- The third member is `Q 3 = X (X ^ 2 + 3 (r - 1) X + (r - 1) (r - 2))`. -/
theorem sharpThetaFamily_three (r : ℝ) :
    sharpThetaFamily r 3 =
      X ^ 3 + C (3 * (r - 1)) * X ^ 2 + C ((r - 1) * (r - 2)) * X := by
  rw [sharpThetaFamily_succ_succ, sharpThetaFamily_two]
  simp only [sharpThetaFamily_one, theta, derivative_add, derivative_X_pow, derivative_mul,
    derivative_C, derivative_X, map_sub, map_mul, map_ofNat, map_one, mul_zero, add_zero,
    Nat.cast_ofNat, derivative_zero, derivative_one]
  ring

/-- Triangularized form of the sharp θ-family (issue #2515, with `h n = -1`):
`Q (n + 1) - (X - 1 + r θ) Q n = (-1)^(n + 1) X (X + r - 1)`. -/
theorem sharpThetaFamily_sub_lag (r : ℝ) (n : ℕ) :
    sharpThetaFamily r (n + 1) -
        ((X - 1) * sharpThetaFamily r n + C r * theta (sharpThetaFamily r n)) =
      (-1) ^ (n + 1) * (X ^ 2 + C (r - 1) * X) := by
  induction n with
  | zero =>
      simp [theta, map_sub]
      ring
  | succ n ih =>
      rw [sharpThetaFamily_succ_succ, pow_succ]
      linear_combination (-1 : ℝ[X]) * ih

/-! ## The Stirling-transform model -/

/-- The chromatic polynomial `(X - 1)^n + (-1)^n (X - 1)` of the `n`-cycle. -/
private def cyclePoly (n : ℕ) : ℝ[X] :=
  (X - C 1) ^ n + C ((-1 : ℝ) ^ n) * (X - C 1)

private theorem cyclePoly_succ_succ (n : ℕ) :
    cyclePoly (n + 2) = (X - C 2) * cyclePoly (n + 1) + (X - C 1) * cyclePoly n := by
  simp only [cyclePoly, pow_succ, map_mul, map_neg, map_one, map_ofNat]
  ring

private theorem cyclePoly_monic {n : ℕ} (hn : 2 ≤ n) : (cyclePoly n).Monic :=
  (((isMonicOfDegree_X_sub_one (1 : ℝ)).pow n).add_right
    (lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (by rw [natDegree_X_sub_C, one_mul]; lia))).monic

/-- The scaled Stirling transform `f ↦ 𝒮(f(r x))(u / r)`. -/
private def scaledStirling (r : ℝ) (f : ℝ[X]) : ℝ[X] :=
  (basisTransformₗ touchard (f.comp (C r * X))).comp (C r⁻¹ * X)

private theorem scaledStirling_add (r : ℝ) (f g : ℝ[X]) :
    scaledStirling r (f + g) = scaledStirling r f + scaledStirling r g := by
  rw [scaledStirling, scaledStirling, scaledStirling, add_comp, map_add, add_comp]

private theorem scaledStirling_C_mul (r a : ℝ) (f : ℝ[X]) :
    scaledStirling r (C a * f) = C a * scaledStirling r f := by
  simp [scaledStirling, mul_comp, linearMap_C_mul]

/-- Multiplication by `x` becomes `u + r θ` under the scaled Stirling transform. -/
private theorem scaledStirling_X_mul {r : ℝ} (hr : r ≠ 0) (f : ℝ[X]) :
    scaledStirling r (X * f) = X * scaledStirling r f + C r * theta (scaledStirling r f) := by
  have hC : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, map_one]
  simp only [scaledStirling, basisTransformₗ_apply, mul_comp, X_comp, theta, derivative_comp,
    derivative_C_mul_X]
  rw [mul_assoc, ← basisTransformₗ_apply, linearMap_C_mul, basisTransformₗ_apply,
    basisTransform_touchard_X_mul]
  simp only [mul_comp, add_comp, C_comp, X_comp]
  linear_combination (X * (basisTransform touchard (f.comp (C r * X))).comp (C r⁻¹ * X)) * hC

private theorem scaledStirling_X_sub_mul {r : ℝ} (hr : r ≠ 0) (a : ℝ) (f : ℝ[X]) :
    scaledStirling r ((X - C a) * f) =
      (X - C a) * scaledStirling r f + C r * theta (scaledStirling r f) := by
  rw [sub_mul, sub_eq_add_neg, ← neg_mul, ← map_neg, scaledStirling_add, scaledStirling_X_mul hr,
    scaledStirling_C_mul, map_neg]
  ring

/-- The sharp θ-family is the scaled Stirling transform of the cycle polynomials. -/
private theorem sharpThetaFamily_eq_scaledStirling {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    sharpThetaFamily r n = scaledStirling r (cyclePoly n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
        have h1 : scaledStirling r 1 = 1 := by
          rw [scaledStirling, one_comp, ← C_1, basisTransformₗ_apply, basisTransform_C]
          simp
        have h0 : cyclePoly 0 = X * 1 := by simp [cyclePoly]
        rw [h0, scaledStirling_X_mul hr, h1]
        simp [theta]
    | 1, _ =>
        have h0 : cyclePoly 1 = 0 := by simp [cyclePoly]
        simp [h0, scaledStirling]
    | n + 2, ih =>
        rw [sharpThetaFamily_succ_succ, show (X - 2 : ℝ[X]) = X - C 2 by rw [map_ofNat],
          show (X - 1 : ℝ[X]) = X - C 1 by rw [map_one], cyclePoly_succ_succ,
          scaledStirling_add, scaledStirling_X_sub_mul hr, scaledStirling_X_sub_mul hr,
          ← ih (n + 1) (by lia), ← ih n (by lia)]

/-! ## Root location -/

/-- Every zero `w` of `w ^ n + (-1) ^ n w` with `2 ≤ n` has `‖w‖ ≤ 1`. -/
private theorem norm_le_one_of_cycle_root {n : ℕ} (hn : 2 ≤ n) {w : ℂ}
    (hw : w ^ n + (-1) ^ n * w = 0) : ‖w‖ ≤ 1 := by
  by_contra h
  refine (lt_self_pow₀ (not_le.1 h) (by lia : 1 < n)).ne' ?_
  simpa using congrArg norm (eq_neg_of_add_eq_zero_left hw)

/-- Zeros of the scaled cycle polynomial lie in the disk `|r z - 1| ≤ 1`. -/
private theorem cycle_root_disk {n : ℕ} (hn : 2 ≤ n) (r : ℝ) {z : ℂ}
    (hz : aeval z ((cyclePoly n).comp (C r * X)) = 0) :
    (r * z.re - 1) ^ 2 + (r * z.im) ^ 2 ≤ 1 := by
  have hw : ((r : ℂ) * z - 1) ^ n + (-1) ^ n * ((r : ℂ) * z - 1) = 0 := by
    simpa [cyclePoly, aeval_comp] using hz
  have hsq := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_le_one_of_cycle_root hn hw)
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simpa [pow_two] using hsq

/-- For `2 ≤ r`, the disk `|r z - 1| ≤ 1` lies in the Brenti--Royle--Wagner parabola with
`m = 1`. -/
private theorem parabola_of_disk {r s t : ℝ} (hr : 2 ≤ r)
    (h : (r * s - 1) ^ 2 + (r * t) ^ 2 ≤ 1) :
    s ≤ 1 ∧ 4 * t ^ 2 ≤ 1 + 4 * 1 - 4 * s := by
  have h1 : r * (s ^ 2 + t ^ 2) ≤ 2 * s := by nlinarith
  have h2 : s ^ 2 + t ^ 2 ≤ s := by nlinarith [sq_nonneg s, sq_nonneg t]
  constructor <;> nlinarith [sq_nonneg (s - 1), sq_nonneg t]

/-- For `2 ≤ r` and `2 ≤ n`, the Stirling transform of `χ_n(r x)` is PF. -/
private theorem isPFPolynomial_touchard_cyclePoly_comp {r : ℝ} (hr : 2 ≤ r) {n : ℕ}
    (hn : 2 ≤ n) :
    IsPFPolynomial (basisTransform touchard ((cyclePoly n).comp (C r * X))) := by
  set P := (cyclePoly n).comp (C r * X) with hP
  have hroot : P.IsRoot 0 := by simp [hP, cyclePoly, IsRoot.def]
  obtain ⟨p, hp⟩ := (dvd_iff_isRoot).mpr hroot
  rw [map_zero, sub_zero] at hp
  have hlc : 0 ≤ p.leadingCoeff := by
    have hlP : P.leadingCoeff = r ^ (cyclePoly n).natDegree := by
      rw [hP, leadingCoeff_comp (by rw [natDegree_C_mul_X r (by linarith)]; lia),
        (cyclePoly_monic hn).leadingCoeff, leadingCoeff_C_mul_X, one_mul]
    rw [hp, leadingCoeff_mul, leadingCoeff_X, one_mul] at hlP
    rw [hlP]
    positivity
  have hdisk : ∀ z : ℂ, aeval z p = 0 → (r * z.re - 1) ^ 2 + (r * z.im) ^ 2 ≤ 1 :=
    fun z hz ↦ cycle_root_disk hn r (by rw [← hP, hp, map_mul, hz, mul_zero])
  have hff : fallingFactorialPolynomial 1 = X := by simp [fallingFactorialPolynomial]
  rw [hp, ← hff]
  refine isPFPolynomial_fallingFactorial_mul_of_leadingCoeff_nonneg 1 hlc
    (fun _ x hx ↦ ?_) (fun _ z hz _ ↦ ?_)
  · have hz : aeval (x : ℂ) p = 0 := by
      simpa [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] using
        hx.eq_zero
    simpa using (parabola_of_disk hr (hdisk _ hz)).1
  · simpa using (parabola_of_disk hr (hdisk z hz)).2

/-- Sufficiency in issue #2515: for `r = 1` or `2 ≤ r`, every member of the sharp θ-family
is PF. -/
theorem isPFPolynomial_sharpThetaFamily {r : ℝ} (hr : r = 1 ∨ 2 ≤ r) (n : ℕ) :
    IsPFPolynomial (sharpThetaFamily r n) := by
  match n with
  | 0 => simpa using IsPFPolynomial.one.X_mul
  | 1 => simpa using IsPFPolynomial.zero
  | n + 2 =>
    have hr0 : r ≠ 0 := by rcases hr with rfl | hr <;> [norm_num; linarith]
    rw [sharpThetaFamily_eq_scaledStirling hr0, scaledStirling, basisTransformₗ_apply]
    rcases hr with rfl | hr
    · simpa [cyclePoly] using isPFPolynomial_cycle (n + 2) (by lia)
    · simpa using
        (isPFPolynomial_touchard_cyclePoly_comp hr (by lia : 2 ≤ n + 2)).comp_C_mul_X_add_C
          (inv_pos.mpr (by linarith : (0 : ℝ) < r)) le_rfl

/-- Necessity in issue #2515: nonnegativity of the coefficients of `X` in `Q 2` and `Q 3`
already forces `r = 1` or `2 ≤ r`. -/
private theorem param_of_coeff_nonneg {r : ℝ}
    (h2 : 0 ≤ (sharpThetaFamily r 2).coeff 1) (h3 : 0 ≤ (sharpThetaFamily r 3).coeff 1) :
    r = 1 ∨ 2 ≤ r := by
  rw [sharpThetaFamily_two, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_one] at h2
  rw [sharpThetaFamily_three, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow,
    coeff_X_pow, coeff_X_one] at h3
  norm_num at h2 h3
  by_contra h
  push Not at h
  have : 1 < r := lt_of_le_of_ne (by linarith) (Ne.symm h.1)
  nlinarith

/-- The sharp parameter classification of issue #2515: every member of the θ-family
`Q (n + 2) = (X - 2 + r θ) Q (n + 1) + (X - 1 + r θ) Q n`, `Q 0 = X`, `Q 1 = 0`, is PF
if and only if `r ∈ {1} ∪ [2, ∞)`. -/
theorem isPFPolynomial_sharpThetaFamily_iff (r : ℝ) :
    (∀ n, IsPFPolynomial (sharpThetaFamily r n)) ↔ r = 1 ∨ 2 ≤ r :=
  ⟨fun h ↦ param_of_coeff_nonneg ((h 2).hasNonnegCoeffs 1) ((h 3).hasNonnegCoeffs 1),
    isPFPolynomial_sharpThetaFamily⟩

/-- The sharp parameter classification of issue #2515, stated with zeros: every member of
the θ-family has only real nonpositive zeros if and only if `r ∈ {1} ∪ [2, ∞)`.  The
member `Q 1 = 0` imposes no condition. -/
theorem sharpThetaFamily_roots_nonpos_iff (r : ℝ) :
    (∀ n, (sharpThetaFamily r n).Splits ∧ ∀ x ∈ (sharpThetaFamily r n).roots, x ≤ 0) ↔
      r = 1 ∨ 2 ≤ r := by
  refine ⟨fun h ↦ ?_, fun hr n ↦ ⟨(isPFPolynomial_sharpThetaFamily hr n).splits,
    (isPFPolynomial_sharpThetaFamily hr n).roots_nonpos⟩⟩
  have hm2 : (sharpThetaFamily r 2).Monic := by
    rw [sharpThetaFamily_two]
    monicity!
  have hm3 : (sharpThetaFamily r 3).Monic := by
    rw [sharpThetaFamily_three]
    monicity!
  have hpf : ∀ n, (sharpThetaFamily r n).Monic → IsPFPolynomial (sharpThetaFamily r n) :=
    fun n hm ↦ isPFPolynomial_of_splits_of_roots_nonpos (h n).1 (h n).2
      (by rw [hm.leadingCoeff]; exact zero_le_one)
  exact param_of_coeff_nonneg ((hpf 2 hm2).hasNonnegCoeffs 1) ((hpf 3 hm3).hasNonnegCoeffs 1)

end

end RealRooted.StirlingRootRegion
