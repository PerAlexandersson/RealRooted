module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Negative coefficients of the inverse of `z - 2 s z ^ 2 + 3 z ^ 3` for `4 s ^ 2 < 9`

Let `s` satisfy `0 ≤ s` and `4 s ^ 2 < 9`, and let `D` be the formal inverse of
`z ↦ z - 2 s z ^ 2 + 3 z ^ 3`, so that `D - 2 s D ^ 2 + 3 D ^ 3 = X`. The depressed cubic
satisfied by a translate of `D` gives a linear differential equation and hence a three-term
recurrence for the coefficients of `D`. A positive sequence cannot satisfy the resulting
recurrence inequality, so `D` has a strictly negative coefficient. The same holds for the
moment series `M` with `X * M = D - s D ^ 2 + D ^ 3`.

Source: RealRooted #2415, comment of 29 November 2026,
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721; ported from
https://github.com/silverdolphin863/realrooted-cubic-threshold (commit e6460452).
The same boundary `4 s ^ 2 ≥ 9` appears in Liszewska and Młotkowski, *Some relatives of the
Catalan sequence* (arXiv:1907.10725), Theorem 6.5, which classifies positive definiteness of the
inverse-cubic coefficient sequence. The argument here does not rely on that theorem.
-/

public section

namespace RealRooted.ExponentialRows

/-- No positive sequence satisfies a three-term recurrence inequality whose
normalized middle coefficient is strictly below twice the square root of
the lower coefficient. No convergence or analytic theorem is assumed. -/
private theorem impossible_positive_three_term {u : ℕ → ℝ} {b c : ℝ}
    (hc : 0 < c) (hb : b < 2 * Real.sqrt c)
    (hu : ∀ n, 0 < u n)
    (hrec : ∀ n, u (n + 2) ≤ b * u (n + 1) - c * u n) : False := by
  let r (n : ℕ) := u (n + 1) / u n
  let δ := 2 * Real.sqrt c - b
  have hδ : 0 < δ := sub_pos.mpr hb
  have hr (n : ℕ) : 0 < r n := div_pos (hu _) (hu _)
  have hrec' (n : ℕ) : r (n + 1) ≤ b - c / r n := by
    dsimp [r]
    apply (div_le_iff₀ (hu (n + 1))).mpr
    have h := hrec n
    convert h using 1
    field_simp [(hu n).ne', (hu (n + 1)).ne']
  have ham (n : ℕ) : 2 * Real.sqrt c ≤ r n + c / r n := by
    have h : 2 * Real.sqrt c * r n ≤ (r n) ^ 2 + c := by
      nlinarith [sq_nonneg (r n - Real.sqrt c), Real.sq_sqrt hc.le]
    apply (le_div_iff₀ (hr n)).mpr at h
    convert h using 1
    field_simp
  have hdec (n : ℕ) : r (n + 1) + δ ≤ r n := by
    dsimp [δ]
    linarith [hrec' n, ham n]
  have hsum (n : ℕ) : r n + (n : ℝ) * δ ≤ r 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      nlinarith [hdec n]
  obtain ⟨n, hn⟩ := exists_nat_gt (r 0 / δ)
  have hn' := (div_lt_iff₀ hδ).mp hn
  nlinarith [hsum n, hr n]

open PowerSeries

/-- Implicit differentiation of the depressed cubic, with all denominators cleared. -/
private theorem inverse_cubic_ode {Y : ℝ⟦X⟧} {p d : ℝ}
    (heq : 3 * Y ^ 3 + 3 * C p * Y = X - C d) :
    (9 * (X - C d) ^ 2 + 12 * (C p) ^ 3) * derivative (derivative Y) +
      9 * (X - C d) * derivative Y - Y = 0 := by
  have h₃ : derivative (3 : ℝ⟦X⟧) = 0 := by
    rw [show (3 : ℝ⟦X⟧) = C (3 : ℝ) by exact (map_ofNat C _).symm, derivative_C]
  have h₉ : derivative (9 : ℝ⟦X⟧) = 0 := by
    rw [show (9 : ℝ⟦X⟧) = C (9 : ℝ) by exact (map_ofNat C _).symm, derivative_C]
  have h₁ : (9 * Y ^ 2 + 3 * C p) * derivative Y = 1 := by
    have h := congrArg (fun f : ℝ⟦X⟧ => derivative f) heq
    simp only [map_add, map_sub, Derivation.leibniz, derivative_pow, derivative_X, derivative_C,
      h₃, smul_eq_mul, mul_zero, zero_add, sub_zero] at h
    norm_num at h
    linear_combination h
  have h₂ : (9 * Y ^ 2 + 3 * C p) * derivative (derivative Y) +
      18 * Y * (derivative Y) ^ 2 = 0 := by
    have h := congrArg (fun f : ℝ⟦X⟧ => derivative f) h₁
    simp only [map_add, Derivation.leibniz, derivative_pow, derivative_C, derivative_one,
      h₃, h₉, smul_eq_mul, mul_zero, add_zero] at h
    norm_num at h
    linear_combination h
  rw [← heq]
  linear_combination (3 * Y ^ 2 + C p) * (3 * Y ^ 2 + 4 * C p) * h₂ +
    (Y - 6 * (3 * Y ^ 2 + 4 * C p) * Y * derivative Y) * h₁

/-- The ordinary coefficients of a depressed cubic inverse obey a linear
three-term recurrence, including the two lowest orders. -/
private theorem inverse_cubic_recurrence {Y : ℝ⟦X⟧} {p d : ℝ}
    (heq : 3 * Y ^ 3 + 3 * C p * Y = X - C d) (n : ℕ) :
    (9 * d ^ 2 + 12 * p ^ 3) * (n + 1) * (n + 2) * coeff (n + 2) Y -
      9 * d * (n + 1) * (2 * n + 1) * coeff (n + 1) Y +
      (9 * (n : ℝ) ^ 2 - 1) * coeff n Y = 0 := by
  have hh := inverse_cubic_ode heq
  have hex :
      C (9 : ℝ) * (X * (X * derivative (derivative Y))) -
      C (18 * d) * (X * derivative (derivative Y)) +
      C (9 * d ^ 2 + 12 * p ^ 3) * derivative (derivative Y) +
      C (9 : ℝ) * (X * derivative Y) - C (9 * d) * derivative Y - Y = 0 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination hh
  have h := congrArg (fun f : ℝ⟦X⟧ => coeff n f) hex
  simp only [map_add (coeff n), map_sub (coeff n), map_zero, coeff_C_mul] at h
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul, coeff_derivative] at h
    norm_num at h ⊢
    linear_combination h
  | succ n =>
    cases n with
    | zero =>
      simp only [coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative] at h
      norm_num at h ⊢
      linear_combination h
    | succ n =>
      simp only [coeff_succ_X_mul, coeff_derivative] at h ⊢
      push_cast at h ⊢
      linear_combination h

/-- Translating `D` by the constant `2 s / 9` turns its cubic equation into a depressed cubic. -/
private theorem shift_inverse_cubic {D : ℝ⟦X⟧} {s : ℝ}
    (hD : D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X) :
    let h := 2 * s / 9
    let p := (9 - 4 * s ^ 2) / 27
    let d := 2 * s * (27 - 8 * s ^ 2) / 243
    3 * (D - C h) ^ 3 + 3 * C p * (D - C h) = X - C d := by
  let h := 2 * s / 9
  let p := (9 - 4 * s ^ 2) / 27
  let d := 2 * s * (27 - 8 * s ^ 2) / 243
  change 3 * (D - C h) ^ 3 + 3 * C p * (D - C h) = X - C d
  have h₁ : 9 * h = 2 * s := by dsimp [h]; ring
  have h₂ : 9 * h ^ 2 + 3 * p = 1 := by dsimp [h, p]; ring
  have h₃ : 3 * h ^ 3 + 3 * p * h = d := by dsimp [h, p, d]; ring
  replace h₁ := congrArg (C (R := ℝ)) h₁
  replace h₂ := congrArg (C (R := ℝ)) h₂
  replace h₃ := congrArg (C (R := ℝ)) h₃
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at h₁ h₂ h₃
  rw [map_mul, map_ofNat] at hD
  linear_combination hD - D ^ 2 * h₁ + D * h₂ - h₃

/-- The coefficients of `D` satisfy the recurrence of `inverse_cubic_recurrence` for every
order `n ≠ 0`. -/
private theorem normalized_inverse_recurrence {D : ℝ⟦X⟧} {s : ℝ}
    (hD : D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X) {n : ℕ} (hn : n ≠ 0) :
    let p := (9 - 4 * s ^ 2) / 27
    let d := 2 * s * (27 - 8 * s ^ 2) / 243
    (9 * d ^ 2 + 12 * p ^ 3) * (n + 1) * (n + 2) * coeff (n + 2) D -
      9 * d * (n + 1) * (2 * n + 1) * coeff (n + 1) D +
      (9 * (n : ℝ) ^ 2 - 1) * coeff n D = 0 := by
  have hh := inverse_cubic_recurrence (shift_inverse_cubic hD) n
  simpa only [map_sub (coeff _), coeff_C_of_ne_zero hn,
    coeff_C_of_ne_zero (Nat.succ_ne_zero _), sub_zero] using hh

/-- If `d ≥ 0`, `d ^ 2 < ρ` and `u 1 > 0`, no sequence satisfying this recurrence has all
terms nonnegative. -/
private theorem inverse_recurrence_not_nonnegative {u : ℕ → ℝ} {d ρ : ℝ}
    (hd : 0 ≤ d) (hρ : d ^ 2 < ρ) (hu₁ : 0 < u 1)
    (hrec : ∀ n : ℕ, n ≠ 0 →
      9 * ρ * (n + 1) * (n + 2) * u (n + 2) - 9 * d * (n + 1) * (2 * n + 1) * u (n + 1)
        + (9 * (n : ℝ) ^ 2 - 1) * u n = 0) :
    ¬ ∀ n, 0 ≤ u n := by
  intro hnn
  have ρpos : 0 < ρ := lt_of_le_of_lt (sq_nonneg d) hρ
  let b := 2 * d / ρ
  let c := (d ^ 2 + ρ) / (2 * ρ ^ 2)
  have cpos : 0 < c := by dsimp [c]; positivity
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have hbc : b ^ 2 < 4 * c := by
    dsimp [b, c]
    field_simp
    nlinarith
  have hb : b < 2 * Real.sqrt c := by
    nlinarith [Real.sq_sqrt cpos.le, Real.sqrt_nonneg c]
  have hqc : ρ * c < 1 := by
    dsimp [c]
    field_simp
    nlinarith [mul_pos ρpos (sub_pos.mpr hρ)]
  have hrb : ρ * b = 2 * d := by dsimp [b]; field_simp
  have hpos : ∀ m : ℕ, 0 < u (m + 1) := by
    intro m
    induction m with
    | zero => exact hu₁
    | succ m ih =>
      by_contra! hz
      have hzero : u ((m + 1) + 1) = 0 := le_antisymm hz (hnn _)
      have hh := hrec (m + 1) (Nat.succ_ne_zero m)
      rw [hzero, mul_zero, sub_zero] at hh
      have hn : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      have hpc : 0 < 9 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        nlinarith [sq_nonneg (((m + 1 : ℕ) : ℝ) - 1)]
      have hA : 0 ≤ 9 * ρ * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
          u ((m + 1) + 2) := mul_nonneg (by positivity) (hnn _)
      linarith [mul_pos hpc ih]
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / (1 - ρ * c))
  have hδ : 0 < 1 - ρ * c := sub_pos.mpr hqc
  have hN' : 8 < (N : ℝ) * (1 - ρ * c) := (div_lt_iff₀ hδ).mp hN
  have hNpos : 0 < N := by
    by_contra! h
    have hzero : N = 0 := Nat.eq_zero_of_le_zero h
    norm_num [hzero] at hN'
  apply impossible_positive_three_term (u := fun n => u (N + n)) cpos hb
  · intro n
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show N + n ≠ 0 by lia)
    simpa only [hk] using hpos k
  · intro n
    let m := N + n
    have hm : N ≤ m := Nat.le_add_right _ _
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by lia)
    have hmc : 8 ≤ (m : ℝ) * (1 - ρ * c) :=
      hN'.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hδ.le)
    have hm_square : 8 * (m : ℝ) ≤ (m : ℝ) ^ 2 * (1 - ρ * c) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmc) (show 0 ≤ (m : ℝ) by positivity)]
    have hqm : (ρ * c) * (m : ℝ) ≤ m :=
      by nlinarith [mul_nonneg hδ.le (show 0 ≤ (m : ℝ) by positivity)]
    let A := 9 * ρ * ((m : ℝ) + 1) * ((m : ℝ) + 2)
    have hA : 0 < A := by dsimp [A]; positivity
    have hlow : A * c ≤ 9 * (m : ℝ) ^ 2 - 1 := by dsimp [A]; nlinarith
    have hmid : 9 * d * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ A * b := by
      change _ ≤ 9 * ρ * ((m : ℝ) + 1) * ((m : ℝ) + 2) * b
      calc
        _ ≤ 9 * d * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 2)) := by gcongr; linarith
        _ = _ := by linear_combination -9 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * hrb
    have h := hrec m (by lia)
    change u (m + 2) ≤ b * u (m + 1) - c * u m
    apply (mul_le_mul_iff_right₀ hA).mp
    change A * u (m + 2) - 9 * d * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * u (m + 1) +
      (9 * (m : ℝ) ^ 2 - 1) * u m = 0 at h
    linarith only [h, mul_le_mul_of_nonneg_right hlow (hnn m),
      mul_le_mul_of_nonneg_right hmid (hnn (m + 1)),
      show A * (b * u (m + 1) - c * u m) = (A * b) * u (m + 1) - (A * c) * u m by ring]


/-- Let `0 ≤ s` and `4 s ^ 2 < 9`. If `D - 2 s D ^ 2 + 3 D ^ 3 = X` and the linear coefficient
of `D` is positive, then some coefficient of `D` is negative. -/
theorem exists_coeff_neg_of_cubic_inverse {s : ℝ} (hs : 0 ≤ s) (hy : 4 * s ^ 2 < 9)
    {D : ℝ⟦X⟧} (hD : D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X) (h₁ : 0 < coeff 1 D) :
    ∃ n, coeff n D < 0 := by
  let p := (9 - 4 * s ^ 2) / 27
  let d := 2 * s * (27 - 8 * s ^ 2) / 243
  let ρ := d ^ 2 + 4 * p ^ 3 / 3
  have hp : 0 < p := by dsimp [p]; linarith
  have hd : 0 ≤ d := by
    have hnon : 0 ≤ 27 - 8 * s ^ 2 := by linarith
    dsimp [d]
    positivity
  have hρ : d ^ 2 < ρ := by dsimp [ρ]; linarith [show 0 < 4 * p ^ 3 / 3 by positivity]
  by_contra! h
  apply inverse_recurrence_not_nonnegative (u := fun n => coeff n D) hd hρ h₁ _ h
  intro n hn
  have hh := normalized_inverse_recurrence hD hn
  change (9 * d ^ 2 + 12 * p ^ 3) * (n + 1) * (n + 2) * coeff (n + 2) D -
    9 * d * (n + 1) * (2 * n + 1) * coeff (n + 1) D + (9 * (n : ℝ) ^ 2 - 1) * coeff n D = 0 at hh
  dsimp only [ρ]
  linear_combination hh

private theorem coeffs_nonneg_from_euler {E A : ℝ⟦X⟧}
    (h₀ : 0 ≤ coeff 0 E) (hA₀ : coeff 0 A = 0)
    (hA : ∀ n, 0 ≤ coeff n A) (h : X * derivative E = A * E) :
    ∀ n, 0 ≤ coeff n E := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h₀
    | succ k =>
      have heq := congrArg (fun F : ℝ⟦X⟧ => coeff (k + 1) F) h
      change coeff (k + 1) (X * derivative E) = coeff (k + 1) (A * E) at heq
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mul] at heq
      have hs : 0 ≤ coeff (k + 1) E * ((k : ℝ) + 1) := by
        rw [heq]
        apply Finset.sum_nonneg
        intro v hv
        have hv' := Finset.mem_antidiagonal.mp hv
        by_cases hz : v.1 = 0
        · simp [hz, hA₀]
        · exact mul_nonneg (hA _) (ih _ (by lia))
      exact nonneg_of_mul_nonneg_left hs (by positivity)

private theorem moment_euler_identity {E M : ℝ⟦X⟧} {s : ℝ}
    (hD : X * E - C (2 * s) * (X * E) ^ 2 + 3 * (X * E) ^ 3 = X)
    (hM : X * M = X * E - C s * (X * E) ^ 2 + (X * E) ^ 3) :
    X * derivative E = (M + X * derivative M - 1) * E := by
  let D := X * E
  change D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X at hD
  change X * M = D - C s * D ^ 2 + D ^ 3 at hM
  have h := congrArg (fun f : ℝ⟦X⟧ => derivative f) hM
  simp only [map_add, map_sub, Derivation.leibniz, derivative_pow, derivative_X,
    derivative_C, smul_eq_mul, mul_zero] at h
  norm_num at h
  rw [map_mul, map_ofNat] at hD
  have hchain : D * (M + X * derivative M) = X * derivative D := by
    linear_combination D * h + derivative D * hD
  dsimp only [D] at hchain
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one] at hchain
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
  linear_combination -hchain

private theorem coeffs_nonneg_of_moment {D M : ℝ⟦X⟧} {s : ℝ}
    (hD0 : constantCoeff D = 0) (hD1 : coeff 1 D = 1)
    (hM0 : coeff 0 M = 1) (hm : ∀ n, 0 ≤ coeff n M)
    (hD : D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X)
    (hM : X * M = D - C s * D ^ 2 + D ^ 3) : ∀ n, 0 ≤ coeff n D := by
  obtain ⟨E, rfl⟩ := X_dvd_iff.mpr hD0
  have hE : 0 ≤ coeff 0 E := by
    rw [← coeff_succ_X_mul, hD1]
    positivity
  let A := M + X * derivative M - 1
  have hA0 : coeff 0 A = 0 := by
    simp only [A, map_sub, map_add, coeff_zero_X_mul, coeff_zero_one, hM0, add_zero, sub_self]
  have hA (n : ℕ) : 0 ≤ coeff n A := by
    cases n with
    | zero => exact hA0.ge
    | succ n =>
      simp only [A, map_sub, map_add, coeff_succ_X_mul, coeff_derivative, coeff_one,
        Nat.succ_ne_zero, ite_false, sub_zero]
      exact add_nonneg (hm _) (mul_nonneg (hm _) (by positivity))
  have hpos := coeffs_nonneg_from_euler hE hA0 hA (moment_euler_identity hD hM)
  intro n
  cases n with
  | zero => simp only [coeff_zero_X_mul, le_refl]
  | succ n => exact (coeff_succ_X_mul n E).symm ▸ hpos n

/-- Let `0 ≤ s`, `4 s ^ 2 < 9`, `D - 2 s D ^ 2 + 3 D ^ 3 = X` with `D(0) = 0` and linear
coefficient `1`, and `X * M = D - s D ^ 2 + D ^ 3` with `M(0) = 1`. Then some coefficient of `M`
is negative. -/
theorem exists_coeff_neg_of_cubic_moment {s : ℝ} (hs : 0 ≤ s) (hy : 4 * s ^ 2 < 9)
    {D M : ℝ⟦X⟧} (hD0 : constantCoeff D = 0) (hD1 : coeff 1 D = 1)
    (hM0 : coeff 0 M = 1) (hD : D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X)
    (hM : X * M = D - C s * D ^ 2 + D ^ 3) : ∃ n, coeff n M < 0 := by
  by_contra! hn
  obtain ⟨n, hh⟩ := exists_coeff_neg_of_cubic_inverse hs hy hD (by rw [hD1]; norm_num)
  exact hh.not_ge (coeffs_nonneg_of_moment hD0 hD1 hM0 hn hD hM n)

end RealRooted.ExponentialRows
