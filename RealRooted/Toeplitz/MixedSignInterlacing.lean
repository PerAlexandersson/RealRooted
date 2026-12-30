module

public import RealRooted.Toeplitz.MixedSignCorner
public import Mathlib.Algebra.Polynomial.Splits
import all RealRooted.Toeplitz.NegativeConeCorner
import all RealRooted.Toeplitz.NegativeConeInterlacing
import RealRooted.Toeplitz.BandedNormBound
import Mathlib.Tactic

/-!
# All-size interlacing in an explicit mixed-sign seven-diagonal region

Let `b₀(z) = -a z⁻³ + z⁻¹ + z + β z³` with `0 < a ≤ 1/1024` and `0 < β ≤ 1/5`
(RealRooted issue #2157, comment of 2026-11-02, "Further paper theorem: a factored generating
function"). This file proves that every finite Toeplitz section `T_n(b₀)` has simple real
eigenvalues in `(-9/4, 9/4)`, and that consecutive characteristic polynomials strictly interlace
(`mixedSignCharpoly_strictInterlacing`). The steps are:

* `mixedSignCharpoly_turan`: condensation,
  `P_{n+1}(x)² - P_n(x) P_{n+2}(x) = H_{n+1}(x) F_{n+1}(x)`, where
  `H_n(x) = det T_n(z (b₀(z) - x))` is the first corner (`mixedSignFirstCorner`) and
  `F_n(x) = det T_n(1 + z⁻² + β z² - a z⁻⁴ - x z⁻¹)` is the transposed corner (`mixedCorner`,
  from `RealRooted.Toeplitz.MixedSignCorner`);
* `mixedSignFirstCorner_neg`: the first corner is even in `x`;
* `mixedSignFirstCorner_pos_of_factor`: `H_n(x) > 0` for `x ≥ 0` whenever `z³ (b₀(z) - x)`
  factors as `-a (1 + R z)(1 - P z) K(z)` with `R > 0`, a quartic `K(0) = 1` whose coefficients
  satisfy `Σ |kᵢ| / μⁱ ≤ 1`, and `P ≥ 2μ`. The proof is the two-row Schur identity, renewal
  positivity of `(-1)ʲ hⱼ`, positivity of the complete homogeneous coefficients after deleting the
  negative outer inverse root `-R`, and the alternating ratio bounds;
* `mixedSignFirstCorner_pos`: `H_n(x) > 0` for `|x| ≤ 9/4`. The two real roots of
  `z³ (b₀(z) - x)` of modulus below `1/24` are found by the intermediate value theorem; the
  remaining quartic has coefficients close to those of `1 - x z + z² + β z⁴`, which gives the
  coefficient condition with `μ = 6` and `P > 24`;
* `exists_mixedSign_cubic_roots`: the cubic `-a + w + w² + β w³` has the real roots
  `-r, -s, h` with `h > 0`, so the transposed corner is positive on the whole real line;
* `abs_lt_of_isRoot_mixedSignCharpoly`: the row-sum bound `a + 2 + β < 9/4` puts every
  eigenvalue in the disk `|x| < 9/4`;
* `charpoly_mixedSignSexticSwap`: transposition, which gives the same result for the
  exchanged-sign symbol `β z⁻³ + z⁻¹ + z - a z³`.

The issue's first-corner sketch locates all six inverse roots (Rouche) and uses the bound
`(8/7)⁴ < 2` for the complete homogeneous coefficients of the four inner inverse roots. Here the
inner quartic is controlled by a coefficient recursion instead, so no complex root location is
needed.
-/

public section

noncomputable section

namespace RealRooted.Toeplitz

/-! ### Condensation -/

section Condensation

open Polynomial

private theorem coeff_mixedSignSextic (a β : ℝ) (m : ℕ) :
    (mixedSignSextic a β).coeff m =
      if m = 0 then -a else if m = 2 then 1 else if m = 4 then 1 else if m = 6 then β else 0 := by
  simp only [mixedSignSextic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

/-- The Laurent coefficients of the mixed-sign symbol `b₀`. -/
private theorem bandedSymbol_mixedSign (a β : ℝ) (k : ℤ) :
    bandedSymbol (mixedSignSextic a β) 3 k =
      if k = -3 then -a else if k = -1 then 1 else if k = 1 then 1 else
      if k = 3 then β else 0 := by
  unfold bandedSymbol
  by_cases hk : k < -((3 : ℕ) : ℤ)
  · rw [ite_eq_left hk]
    split_ifs <;> lia
  · rw [ite_eq_right hk]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ k + ((3 : ℕ) : ℤ))
    rw [hm, Int.toNat_natCast, coeff_mixedSignSextic]
    obtain rfl : k = m - 3 := by lia
    split_ifs <;> lia

/-- The Laurent coefficients of the first corner symbol `z (b₀(z) - x)`. -/
private theorem bandedSymbol_mixedSignFirst (a β x : ℝ) (k : ℤ) :
    bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2 k =
      if k = -2 then -a else if k = 0 then 1 else if k = 1 then -x else
      if k = 2 then 1 else if k = 4 then β else 0 := by
  unfold bandedSymbol
  by_cases hk : k < -((2 : ℕ) : ℤ)
  · rw [ite_eq_left hk]
    split_ifs <;> lia
  · rw [ite_eq_right hk]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ k + ((2 : ℕ) : ℤ))
    rw [hm, Int.toNat_natCast, coeff_sub, coeff_mixedSignSextic, coeff_C_mul, coeff_X_pow]
    obtain rfl : k = m - 2 := by lia
    split_ifs <;> first | lia | ring

/-- The characteristic polynomial of the `n`th finite section `T_n(b₀)` of the mixed-sign symbol
`b₀(z) = -a z⁻³ + z⁻¹ + z + β z³` (RealRooted issue #2157). -/
def mixedSignCharpoly (a β : ℝ) (n : ℕ) : ℝ[X] :=
  (laurentSection (bandedSymbol (mixedSignSextic a β) 3) n).charpoly

/-- The first corner `H_n(x) = det T_n(z (b₀(z) - x))` of the mixed-sign symbol
`b₀(z) = -a z⁻³ + z⁻¹ + z + β z³`: the Toeplitz section of `(z³ (b₀(z) - x)) / z²`
(RealRooted issue #2157). -/
@[expose] def mixedSignFirstCorner (a β x : ℝ) (n : ℕ) : ℝ :=
  (laurentSection (bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2) n).det

private theorem mixedSignShifted_sub_one (a β x : ℝ) (k : ℤ) :
    mixedSignShifted a β x (k - 1) = -bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2 k := by
  rw [mixedSignShifted, bandedSymbol_mixedSign, bandedSymbol_mixedSignFirst]
  split_ifs <;> first | lia | ring

/-- **Condensation for the mixed-sign symbol** (RealRooted issue #2157). The Turan expression of
consecutive characteristic polynomials is the product of the first corner and the transposed
corner: `P_{n+1}(x)² - P_n(x) P_{n+2}(x) = H_{n+1}(x) F_{n+1}(x)`. -/
theorem mixedSignCharpoly_turan (a β x : ℝ) (n : ℕ) :
    (mixedSignCharpoly a β (n + 1)).eval x ^ 2 -
        (mixedSignCharpoly a β n).eval x * (mixedSignCharpoly a β (n + 2)).eval x =
      mixedSignFirstCorner a β x (n + 1) * mixedCorner a β x (n + 1) := by
  have h := det_laurentSection_condensation (mixedSignShifted a β x) n
  have hL : laurentSection (fun k => mixedSignShifted a β x (k - 1)) (n + 1) =
      -laurentSection (bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2) (n + 1) := by
    ext i j
    rw [Matrix.neg_apply]
    exact mixedSignShifted_sub_one a β x _
  rw [hL, Matrix.det_neg, det_mixedSign_transposedCorner] at h
  simp only [mixedSignCharpoly, eval_charpoly_mixedSign]
  rw [mixedSignFirstCorner]
  have hs : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ Fintype.card (Fin (n + 1)) = 1 := by
    rw [Fintype.card_fin, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination -h +
    ((laurentSection (bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2) (n + 1)).det *
      mixedCorner a β x (n + 1)) * hs

private theorem neg_one_zpow_mul_bandedSymbol_mixed (a β x : ℝ) (k : ℤ) :
    (-1 : ℝ) ^ k * bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2 k =
      bandedSymbol (mixedSignSextic a β - C (-x) * X ^ 3) 2 k := by
  rw [bandedSymbol_mixedSignFirst, bandedSymbol_mixedSignFirst]
  split_ifs <;> subst_vars <;> norm_num

/-- **Checkerboard symmetry.** The first corner of the mixed-sign symbol is even in `x`. -/
theorem mixedSignFirstCorner_neg (a β x : ℝ) (n : ℕ) :
    mixedSignFirstCorner a β (-x) n = mixedSignFirstCorner a β x n := by
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (-1) ^ (i : ℕ) with hD
  have hDD : D.det * D.det = 1 := by
    rw [hD, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hM : laurentSection (bandedSymbol (mixedSignSextic a β - C (-x) * X ^ 3) 2) n =
      D * laurentSection (bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2) n * D := by
    ext i j
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, laurentSection, laurentSection,
      mul_comm _ ((-1 : ℝ) ^ (j : ℕ)), ← mul_assoc, mul_comm ((-1 : ℝ) ^ (j : ℕ)),
      neg_one_pow_mul_neg_one_pow]
    exact (neg_one_zpow_mul_bandedSymbol_mixed a β x _).symm
  rw [mixedSignFirstCorner, mixedSignFirstCorner, hM, Matrix.det_mul, Matrix.det_mul]
  linear_combination
    (laurentSection (bandedSymbol (mixedSignSextic a β - C x * X ^ 3) 2) n).det * hDD

end Condensation

/-! ### Coefficient bounds for reciprocal series -/

section Series

open PowerSeries

private theorem abs_mul_ite_le {μ k : ℝ} (hμ : 0 < μ) {φ : ℝ⟦X⟧} {n i : ℕ}
    (ih : ∀ j < n, |coeff j φ| ≤ μ ^ j) (hi : 0 < i) :
    |k * (if i ≤ n then coeff (n - i) φ else 0)| ≤ |k| / μ ^ i * μ ^ n := by
  split_ifs with h
  · rw [abs_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    calc |coeff (n - i) φ| * μ ^ i ≤ μ ^ (n - i) * μ ^ i :=
          mul_le_mul_of_nonneg_right (ih _ (by lia)) (by positivity)
      _ = μ ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
  · rw [mul_zero, abs_zero]
    positivity

/-- **Coefficient growth of the inner quartic.** If `K = 1 + k₁ t + k₂ t² + k₃ t³ + k₄ t⁴` satisfies
`Σ |kᵢ| / μⁱ ≤ 1`, then every coefficient of `1 / K` is bounded by `|cₙ| ≤ μⁿ`. -/
private theorem abs_coeff_inv_quartic_le {k₁ k₂ k₃ k₄ μ : ℝ} (hμ : 0 < μ)
    (hk : |k₁| / μ + |k₂| / μ ^ 2 + |k₃| / μ ^ 3 + |k₄| / μ ^ 4 ≤ 1) (n : ℕ) :
    |coeff n ((1 + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3 + C k₄ * X ^ 4 : ℝ⟦X⟧)⁻¹)| ≤
      μ ^ n := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ⟦X⟧,
      φ = (1 + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3 + C k₄ * X ^ 4 : ℝ⟦X⟧)⁻¹ := ⟨_, rfl⟩
  rw [← hφ]
  have hK : (1 + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3 + C k₄ * X ^ 4 : ℝ⟦X⟧) * φ = 1 := by
    rw [hφ]
    exact PowerSeries.mul_inv_cancel _ (by simp)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [hφ, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
      simp
    · have h := congrArg (coeff (m + 1)) hK
      simp only [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul,
        coeff_X_pow_mul', coeff_one, Nat.add_one_ne_zero, ↓reduceIte] at h
      have t₁ := abs_mul_ite_le (k := k₁) hμ ih one_pos
      rw [ite_eq_left (by lia : 1 ≤ m + 1), Nat.add_sub_cancel, pow_one] at t₁
      have t₂ := abs_mul_ite_le (k := k₂) hμ ih two_pos
      have t₃ := abs_mul_ite_le (k := k₃) hμ ih three_pos
      have t₄ := abs_mul_ite_le (k := k₄) hμ ih four_pos
      have hsum := mul_le_of_le_one_left (pow_nonneg hμ.le (m + 1)) hk
      rw [abs_le] at t₁ t₂ t₃ t₄ ⊢
      constructor <;> linarith [t₁.1, t₁.2, t₂.1, t₂.2, t₃.1, t₃.2, t₄.1, t₄.2]

/-- **The dominant positive inverse root.** If `|cₙ| ≤ μⁿ` with `c₀ = 1` and `P ≥ 2μ`, then the
`n`-th coefficient of `(1 - P t)⁻¹ Σ cₖ tᵏ` is at least `μⁿ`. -/
private theorem coeff_inv_one_sub_mul_ge {P μ : ℝ} {φ : ℝ⟦X⟧} (hμ : 0 < μ) (hP : 2 * μ ≤ P)
    (hφ0 : coeff 0 φ = 1) (hφ : ∀ n, |coeff n φ| ≤ μ ^ n) (n : ℕ) :
    μ ^ n ≤ coeff n ((1 - C P * X)⁻¹ * φ) := by
  have hD : (1 - C P * X) * ((1 - C P * X)⁻¹ * φ) = φ := by
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), one_mul]
  induction n with
  | zero =>
    rw [pow_zero, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply φ, hφ0]
    simp
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) hD
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul] at h
    have h₁ := (abs_le.mp (hφ (n + 1))).1
    have hpos := pow_pos hμ n
    rw [pow_succ] at h₁ ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (hpos.le.trans ih),
      mul_nonneg hμ.le (sub_nonneg.mpr ih)]

end Series

/-! ### The first corner -/

section FirstCorner

open Polynomial

/-- The determinant formula of the first corner in terms of the normalized reciprocal `N` of
`z³ (b₀(z) - x)`: `H_{m+1} = a^{m+1} (-1)^{m+1} (N_{m+1}² - N_m N_{m+2})`. -/
private theorem mixedSignFirstCorner_succ_eq {a β x : ℝ} (ha : a ≠ 0) (m : ℕ) :
    mixedSignFirstCorner a β x (m + 1) = a ^ (m + 1) * ((-1) ^ (m + 1) *
      (PowerSeries.coeff (m + 1) (PowerSeries.C (-a)⁻¹ *
          ((mixedSignSextic a β - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ))⁻¹ ^ 2 -
        PowerSeries.coeff m (PowerSeries.C (-a)⁻¹ *
          ((mixedSignSextic a β - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ))⁻¹ *
        PowerSeries.coeff (m + 2) (PowerSeries.C (-a)⁻¹ *
          ((mixedSignSextic a β - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ))⁻¹)) := by
  set f := mixedSignSextic a β - C x * X ^ 3 with hf
  have hf0 : f.coeff 0 = -a := by simp [hf, mixedSignSextic]
  have hNg (k : ℕ) : PowerSeries.coeff k (PowerSeries.C (-a)⁻¹ * (f : PowerSeries ℝ))⁻¹ =
      PowerSeries.coeff k (f : PowerSeries ℝ)⁻¹ * (-a) := by
    rw [PowerSeries.mul_inv_rev, PowerSeries.C_inv, inv_inv, PowerSeries.coeff_mul_C]
  rw [mixedSignFirstCorner, ← hf, det_laurentSection_bandedSymbol_two f
    (by rw [hf0]; exact neg_ne_zero.mpr ha) m, hf0, hNg, hNg, hNg]
  rw [show (-a) ^ (m + 3) = (-1) ^ (m + 1) * a ^ (m + 1) * a ^ 2 by rw [neg_pow]; ring]
  ring

/-- The normalized reciprocal of `z³ (b₀(z) - x)`, as a power series. -/
private theorem normalized_mixedSign (a β x : ℝ) (ha : a ≠ 0) :
    PowerSeries.C (-a)⁻¹ * ((mixedSignSextic a β - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ) =
      1 - PowerSeries.C (1 / a) * PowerSeries.X ^ 2 +
        PowerSeries.C (x / a) * PowerSeries.X ^ 3 -
        PowerSeries.C (1 / a) * PowerSeries.X ^ 4 +
        PowerSeries.C (-β / a) * PowerSeries.X ^ 6 := by
  simp only [mixedSignSextic, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have e (t : ℝ) : PowerSeries.C (-a)⁻¹ * PowerSeries.C t = PowerSeries.C (-(t / a)) := by
    rw [← map_mul]
    congr 1
    rw [← neg_inv, div_eq_mul_inv]
    ring
  have e0 : PowerSeries.C (-a)⁻¹ * PowerSeries.C (-a) = (1 : PowerSeries ℝ) := by
    rw [← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr ha), map_one]
  have e1 : PowerSeries.C (-a)⁻¹ = PowerSeries.C (-(1 / a)) := by
    rw [one_div, neg_inv]
  have eB : PowerSeries.C (-β / a) = PowerSeries.C (-(β / a)) := by
    rw [neg_div]
  simp only [map_neg] at e e1 eB
  linear_combination e0 + PowerSeries.X ^ 2 * e1 + PowerSeries.X ^ 4 * e1 +
    PowerSeries.X ^ 6 * e β - PowerSeries.X ^ 6 * eB - PowerSeries.X ^ 3 * e x

/-- **Positivity of the first corner from a factorization** (RealRooted issue #2157, comment of
2026-11-02). Let `a > 0`, `β ≥ 0` and `x ≥ 0`, and suppose that `z³ (b₀(z) - x)` factors as
`-a (1 + R z)(1 - P z) K(z)` with `K(z) = 1 + k₁ z + k₂ z² + k₃ z³ + k₄ z⁴`, `R > 0`,
`Σ |kᵢ| / μⁱ ≤ 1` and `P ≥ 2μ > 0`. Then `H_n(x) = det T_n(z (b₀(z) - x)) > 0` for every `n`.

The proof is the two-row Schur identity, renewal positivity of `(-1)ʲ hⱼ`, positivity of the
complete homogeneous coefficients of `(1 - P z)⁻¹ K(z)⁻¹` (the reciprocal after removing the
negative outer inverse root `-R`), and the alternating ratio bounds. -/
theorem mixedSignFirstCorner_pos_of_factor {a β x : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hx : 0 ≤ x)
    {R P μ k₁ k₂ k₃ k₄ : ℝ} (hR : 0 < R) (hμ : 0 < μ) (hP : 2 * μ ≤ P)
    (hk : |k₁| / μ + |k₂| / μ ^ 2 + |k₃| / μ ^ 3 + |k₄| / μ ^ 4 ≤ 1)
    (hfac : mixedSignSextic a β - C x * X ^ 3 = C (-a) * ((1 + C R * X) * ((1 - C P * X) *
      (1 + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3 + C k₄ * X ^ 4)))) (n : ℕ) :
    0 < mixedSignFirstCorner a β x n := by
  rcases n with _ | m
  · simp [mixedSignFirstCorner]
  rw [mixedSignFirstCorner_succ_eq ha.ne']
  set f := mixedSignSextic a β - C x * X ^ 3 with hf
  set N : PowerSeries ℝ := (PowerSeries.C (-a)⁻¹ * (f : PowerSeries ℝ))⁻¹ with hN
  have hcc : PowerSeries.constantCoeff (PowerSeries.C (-a)⁻¹ * (f : PowerSeries ℝ)) ≠ 0 := by
    rw [normalized_mixedSign a β x ha.ne']
    simp
  have hsign (j : ℕ) : 0 ≤ (-1) ^ j * PowerSeries.coeff j N := by
    rw [← PowerSeries.coeff_rescale, hN, rescale_inv _ hcc, normalized_mixedSign a β x ha.ne',
      rescale_normalized]
    refine (coeff_inv_renewal (by positivity) (by positivity) (by positivity) ?_ j).1
    rw [neg_div]
    exact (neg_nonpos.mpr (div_nonneg hβ ha.le)).trans (by positivity)
  obtain ⟨Ku, hKu⟩ : ∃ Ku : PowerSeries ℝ, Ku = 1 + PowerSeries.C k₁ * PowerSeries.X +
      PowerSeries.C k₂ * PowerSeries.X ^ 2 + PowerSeries.C k₃ * PowerSeries.X ^ 3 +
      PowerSeries.C k₄ * PowerSeries.X ^ 4 := ⟨_, rfl⟩
  have hps : PowerSeries.C (-a)⁻¹ * (f : PowerSeries ℝ) =
      (1 + PowerSeries.C R * PowerSeries.X) * ((1 - PowerSeries.C P * PowerSeries.X) * Ku) := by
    rw [hfac, hKu]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    have hCA : PowerSeries.C (-a)⁻¹ * PowerSeries.C (-a) = (1 : PowerSeries ℝ) := by
      rw [← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr ha.ne'), map_one]
    rw [← mul_assoc, hCA, one_mul]
  have hK : (1 + PowerSeries.C R * PowerSeries.X) * N =
      (1 - PowerSeries.C P * PowerSeries.X)⁻¹ * Ku⁻¹ := by
    rw [hN, hps, PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev, mul_comm, mul_assoc,
      PowerSeries.inv_mul_cancel _ (by simp), mul_one, mul_comm]
  have hKu0 : PowerSeries.coeff 0 Ku⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hKu]
    simp
  have hKub (k : ℕ) : |PowerSeries.coeff k Ku⁻¹| ≤ μ ^ k := by
    rw [hKu]
    exact abs_coeff_inv_quartic_le hμ hk k
  have hstep (j : ℕ) : 0 < PowerSeries.coeff (j + 1) N + R * PowerSeries.coeff j N := by
    have h := congrArg (PowerSeries.coeff (j + 1)) hK
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] at h
    rw [h]
    exact (pow_pos hμ _).trans_le (coeff_inv_one_sub_mul_ge hμ hP hKu0 hKub _)
  exact mul_pos (pow_pos ha _) (ratio_pos hR hsign hstep m)

/-- The first corner is positive for `0 ≤ x ≤ 9/4`: the inverse roots `P = 1/p` and `-R = -1/r`
come from the real roots `p ∈ (0, 1/24]` and `-r ∈ [-1/24, 0)` of `z³ (b₀(z) - x)`, and the
quotient quartic `g(z)/g(0)` satisfies the coefficient condition with `μ = 6`. -/
private theorem mixedSignFirstCorner_pos_of_nonneg {a β x : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / 1024) (hβ : 0 < β) (hβ' : β ≤ 1 / 5) (hx : 0 ≤ x) (hx' : x ≤ 9 / 4)
    (n : ℕ) : 0 < mixedSignFirstCorner a β x n := by
  have hc₁ : Continuous fun w : ℝ => -a + w ^ 2 - x * w ^ 3 + w ^ 4 + β * w ^ 6 := by fun_prop
  have hc₂ : Continuous fun w : ℝ => -a + w ^ 2 + x * w ^ 3 + w ^ 4 + β * w ^ 6 := by fun_prop
  obtain ⟨p, ⟨hp0, hp1⟩, hp⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 24)
    hc₁.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 24)
    hc₂.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
  replace hp : -a + p ^ 2 - x * p ^ 3 + p ^ 4 + β * p ^ 6 = 0 := hp
  replace hr : -a + r ^ 2 + x * r ^ 3 + r ^ 4 + β * r ^ 6 = 0 := hr
  replace hp0 : 0 < p := lt_of_le_of_ne hp0 (by rintro rfl; norm_num at hp; linarith)
  replace hr0 : 0 < r := lt_of_le_of_ne hr0 (by rintro rfl; norm_num at hr; linarith)
  -- the quotient `g = β z⁴ + g₃ z³ + g₂ z² + g₁ z + g₀` of `z³ (b₀(z) - x)` by `(z - p)(z + r)`
  obtain ⟨g₃, hg₃⟩ : ∃ g : ℝ, g = -(r - p) * β := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : ℝ, g = 1 - (r - p) * g₃ + p * r * β := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g : ℝ, g = -x - (r - p) * g₂ + p * r * g₃ := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g : ℝ, g = 1 - (r - p) * g₁ + p * r * g₂ := ⟨_, rfl⟩
  have hE₁ : -((r - p) * g₀ - p * r * g₁) * p + (p * r * g₀ - a) = 0 := by
    subst hg₀ hg₁ hg₂ hg₃
    linear_combination hp
  have hE₂ : ((r - p) * g₀ - p * r * g₁) * r + (p * r * g₀ - a) = 0 := by
    subst hg₀ hg₁ hg₂ hg₃
    linear_combination hr
  have he₁ : (r - p) * g₀ - p * r * g₁ = 0 := by
    have h : ((r - p) * g₀ - p * r * g₁) * (p + r) = 0 := by linear_combination hE₂ - hE₁
    exact (mul_eq_zero.mp h).resolve_right (by linarith)
  have he₀ : p * r * g₀ = a := by linear_combination hE₁ + p * he₁
  -- coefficient bounds
  have hs : |r - p| ≤ 1 / 24 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq₀ : 0 < p * r := mul_pos hp0 hr0
  have hq : p * r ≤ 1 / 576 := by nlinarith
  have hb₃ : |g₃| ≤ 1 / 120 := by
    rw [hg₃, abs_mul, abs_neg, abs_of_pos hβ]
    calc |r - p| * β ≤ 1 / 24 * (1 / 5) := mul_le_mul hs hβ' hβ.le (by norm_num)
      _ = 1 / 120 := by norm_num
  have hb₂ : |g₂| ≤ 1001 / 1000 := by
    have h₁ : |(r - p) * g₃| ≤ 1 / 24 * (1 / 120) := by
      rw [abs_mul]
      exact mul_le_mul hs hb₃ (abs_nonneg _) (by norm_num)
    have h₂ : p * r * β ≤ 1 / 576 * (1 / 5) := mul_le_mul hq hβ' hβ.le (by norm_num)
    have h₃ := mul_pos hq₀ hβ
    obtain ⟨h₄, h₅⟩ := abs_le.mp h₁
    rw [hg₂, abs_le]
    constructor <;> linarith
  have hb₁ : |g₁| ≤ 23 / 10 := by
    have h₁ : |(r - p) * g₂| ≤ 1 / 24 * (1001 / 1000) := by
      rw [abs_mul]
      exact mul_le_mul hs hb₂ (abs_nonneg _) (by norm_num)
    have h₂ : |p * r * g₃| ≤ 1 / 576 * (1 / 120) := by
      rw [abs_mul, abs_of_pos hq₀]
      exact mul_le_mul hq hb₃ (abs_nonneg _) (by norm_num)
    obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
    obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
    rw [hg₁, abs_le]
    constructor <;> linarith
  have hb₀ : 9 / 10 ≤ g₀ := by
    have h₁ : |(r - p) * g₁| ≤ 1 / 24 * (23 / 10) := by
      rw [abs_mul]
      exact mul_le_mul hs hb₁ (abs_nonneg _) (by norm_num)
    have h₂ : |p * r * g₂| ≤ 1 / 576 * (1001 / 1000) := by
      rw [abs_mul, abs_of_pos hq₀]
      exact mul_le_mul hq hb₂ (abs_nonneg _) (by norm_num)
    obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
    obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
    rw [hg₀]
    linarith
  have hg₀p : 0 < g₀ := by linarith
  have hk : |g₁ / g₀| / 6 + |g₂ / g₀| / 6 ^ 2 + |g₃ / g₀| / 6 ^ 3 + |β / g₀| / 6 ^ 4 ≤ 1 := by
    rw [abs_div, abs_div, abs_div, abs_div, abs_of_pos hg₀p, abs_of_pos hβ,
      show |g₁| / g₀ / 6 + |g₂| / g₀ / 6 ^ 2 + |g₃| / g₀ / 6 ^ 3 + β / g₀ / 6 ^ 4 =
        (|g₁| / 6 + |g₂| / 36 + |g₃| / 216 + β / 1296) / g₀ by ring, div_le_one hg₀p]
    linarith
  have hP : 2 * 6 ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  refine mixedSignFirstCorner_pos_of_factor ha hβ.le hx (one_div_pos.mpr hr0)
    (by norm_num : (0 : ℝ) < 6) hP hk ?_ n
  -- the factorization `z³ (b₀(z) - x) = -a (1 + z / r)(1 - z / p) g(z) / g₀`
  have hp' := hp0.ne'
  have hr' := hr0.ne'
  have hg₀' := hg₀p.ne'
  refine Polynomial.funext fun w => ?_
  simp only [mixedSignSextic, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  have key : -a + w ^ 2 + w ^ 4 + β * w ^ 6 - x * w ^ 3 =
      (w - p) * (w + r) * (β * w ^ 4 + g₃ * w ^ 3 + g₂ * w ^ 2 + g₁ * w + g₀) := by
    subst hg₀ hg₁ hg₂ hg₃
    linear_combination (-w) * he₁ + he₀
  have rhs : -a * ((1 + 1 / r * w) * ((1 - 1 / p * w) * (1 + g₁ / g₀ * w + g₂ / g₀ * w ^ 2 +
      g₃ / g₀ * w ^ 3 + β / g₀ * w ^ 4))) =
      (w - p) * (w + r) * (β * w ^ 4 + g₃ * w ^ 3 + g₂ * w ^ 2 + g₁ * w + g₀) := by
    rw [← he₀]
    field_simp
    ring
  linear_combination key - rhs

/-- **Positivity of the first corner** (RealRooted issue #2157, comment of 2026-11-02). For
`0 < a ≤ 1/1024`, `0 < β ≤ 1/5` and `|x| ≤ 9/4`, the first corner
`H_n(x) = det T_n(z (b₀(z) - x))` of `b₀(z) = -a z⁻³ + z⁻¹ + z + β z³` is positive for every
`n`. -/
theorem mixedSignFirstCorner_pos {a β x : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 1024) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 5) (hx : |x| ≤ 9 / 4) (n : ℕ) : 0 < mixedSignFirstCorner a β x n := by
  rcases le_total 0 x with h | h
  · exact mixedSignFirstCorner_pos_of_nonneg ha ha' hβ hβ' h (le_of_abs_le hx) n
  · rw [← neg_neg x, mixedSignFirstCorner_neg]
    rw [abs_le] at hx
    exact mixedSignFirstCorner_pos_of_nonneg ha ha' hβ hβ' (neg_nonneg.mpr h) (by linarith) n

end FirstCorner

/-! ### The cubic root condition for the transposed corner -/

/-- **The cubic root condition** (RealRooted issue #2157, comment of 2026-11-02). For
`0 < a ≤ 1/1024` and `0 < β ≤ 1/5`, the cubic `R(w) = -a + w + w² + β w³` has the real roots
`-r, -s, h` with `h > 0`; this is the hypothesis of `mixedCorner_pos`. -/
theorem exists_mixedSign_cubic_roots {a β : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 1024) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 5) :
    ∃ r s h : ℝ, 0 < h ∧
      ∀ w : ℝ, -a + w + w ^ 2 + β * w ^ 3 = β * (w + r) * (w + s) * (w - h) := by
  have hc : Continuous fun w : ℝ => -a + w + w ^ 2 + β * w ^ 3 := by fun_prop
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / β := ⟨_, rfl⟩
  have hβt : β * t = 1 := by
    rw [ht]
    field_simp
  have ht5 : 5 ≤ t := by
    rw [ht, le_div_iff₀ hβ]
    linarith
  have hft : -a + -t + (-t) ^ 2 + β * (-t) ^ 3 ≤ 0 := by
    have e : -a + -t + (-t) ^ 2 + β * (-t) ^ 3 = -a - t := by
      linear_combination (-t ^ 2) * hβt
    rw [e]
    linarith
  obtain ⟨y₁, ⟨h₁₀, -⟩, hy₁⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
  obtain ⟨y₂, ⟨h₂₀, h₂₁⟩, hy₂⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1)
    hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
  obtain ⟨y₃, ⟨-, h₃₁⟩, hy₃⟩ := intermediate_value_Icc (by linarith : -t ≤ -2)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hft, by norm_num; linarith⟩)
  replace hy₁ : -a + y₁ + y₁ ^ 2 + β * y₁ ^ 3 = 0 := hy₁
  replace hy₂ : -a + y₂ + y₂ ^ 2 + β * y₂ ^ 3 = 0 := hy₂
  replace hy₃ : -a + y₃ + y₃ ^ 2 + β * y₃ ^ 3 = 0 := hy₃
  have hy₁0 : 0 < y₁ := lt_of_le_of_ne h₁₀ (by rintro rfl; norm_num at hy₁; linarith)
  have hy₂2 : -2 < y₂ := lt_of_le_of_ne h₂₀ (by rintro rfl; norm_num at hy₂; linarith)
  have hy₃2 : y₃ < -2 := lt_of_le_of_ne h₃₁ (by rintro rfl; norm_num at hy₃; linarith)
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = 1 + β * (y₁ + y₂ + y₃) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 1 - β * (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = -a + β * (y₁ * y₂ * y₃) := ⟨_, rfl⟩
  have hid (w : ℝ) : -a + w + w ^ 2 + β * w ^ 3 - β * (w - y₁) * (w - y₂) * (w - y₃) =
      c₂ * w ^ 2 + c₁ * w + c₀ := by
    rw [hc₂, hc₁, hc₀]
    ring
  have e₁ : c₂ * y₁ ^ 2 + c₁ * y₁ + c₀ = 0 := by linear_combination hy₁ - hid y₁
  have e₂ : c₂ * y₂ ^ 2 + c₁ * y₂ + c₀ = 0 := by linear_combination hy₂ - hid y₂
  have e₃ : c₂ * y₃ ^ 2 + c₁ * y₃ + c₀ = 0 := by linear_combination hy₃ - hid y₃
  have f₁₂ : c₂ * (y₁ + y₂) + c₁ = 0 := by
    have h : (y₁ - y₂) * (c₂ * (y₁ + y₂) + c₁) = 0 := by linear_combination e₁ - e₂
    exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr (by linarith)).ne'
  have f₁₃ : c₂ * (y₁ + y₃) + c₁ = 0 := by
    have h : (y₁ - y₃) * (c₂ * (y₁ + y₃) + c₁) = 0 := by linear_combination e₁ - e₃
    exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr (by linarith)).ne'
  have hc₂0 : c₂ = 0 := by
    have h : (y₂ - y₃) * c₂ = 0 := by linear_combination f₁₂ - f₁₃
    exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr (by linarith)).ne'
  have hc₁0 : c₁ = 0 := by linear_combination f₁₂ - (y₁ + y₂) * hc₂0
  have hc₀0 : c₀ = 0 := by linear_combination e₁ - y₁ ^ 2 * hc₂0 - y₁ * hc₁0
  refine ⟨-y₂, -y₃, y₁, hy₁0, fun w => ?_⟩
  linear_combination hid w + w ^ 2 * hc₂0 + w * hc₁0 + hc₀0

/-! ### The disk bound and interlacing -/

section Interlacing

open Polynomial

/-- **The row-sum bound.** For `0 < a ≤ 1/1024` and `0 < β ≤ 1/5`, every real root of the
characteristic polynomial `P_n` of `T_n(b₀)` lies in `(-9/4, 9/4)`, since
`|b₀| ≤ a + 2 + β < 9/4` on the unit circle. -/
theorem abs_lt_of_isRoot_mixedSignCharpoly {a β : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 1024)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 5) (n : ℕ) {x : ℝ} (hx : (mixedSignCharpoly a β n).IsRoot x) :
    |x| < 9 / 4 := by
  set Q : ℂ[X] := (mixedSignSextic a β).map Complex.ofRealHom with hQ
  have hdeg : Q.natDegree ≤ 2 * 3 := by
    refine natDegree_map_le.trans ?_
    unfold mixedSignSextic
    compute_degree
  have hbound (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ < 9 / 4 := by
    have he : Q.eval z = -(a : ℂ) + z ^ 2 + z ^ 4 + (β : ℂ) * z ^ 6 := by
      simp [hQ, mixedSignSextic]
    rw [he]
    calc ‖-(a : ℂ) + z ^ 2 + z ^ 4 + (β : ℂ) * z ^ 6‖
        ≤ ‖-(a : ℂ) + z ^ 2 + z ^ 4‖ + ‖(β : ℂ) * z ^ 6‖ := norm_add_le _ _
      _ ≤ ‖-(a : ℂ)‖ + ‖z ^ 2‖ + ‖z ^ 4‖ + ‖(β : ℂ) * z ^ 6‖ := by
          gcongr
          exact norm_add₃_le
      _ = a + 1 + 1 + β := by
          simp only [norm_neg, norm_mul, norm_pow, hz, one_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hβ, mul_one]
      _ < 9 / 4 := by linarith
  have hmap : (laurentSection (bandedSymbol (mixedSignSextic a β) 3) n).map Complex.ofRealHom =
      laurentSection (bandedSymbol Q 3) n := by
    ext i j
    simp only [Matrix.map_apply, laurentSection, bandedSymbol, hQ, coeff_map]
    split_ifs <;> simp
  have hroot : (x : ℂ) ∈ (laurentSection (bandedSymbol Q 3) n).charpoly.roots := by
    rw [← hmap, Matrix.charpoly_map, mem_roots_map (Matrix.charpoly_monic _).ne_zero,
      show (x : ℂ) = Complex.ofRealHom x from rfl, eval₂_at_apply]
    rw [IsRoot, mixedSignCharpoly] at hx
    rw [hx, map_zero]
  have h := norm_lt_of_mem_roots_charpoly_banded Q hdeg one_ne_zero
    (fun z hz => (hbound z hz).le) (fun z hz _ => hbound z hz) n _ hroot
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-- **All-size strict interlacing in an explicit mixed-sign region** (RealRooted issue #2157,
comment of 2026-11-02). Let `b₀(z) = -a z⁻³ + z⁻¹ + z + β z³` with `0 < a ≤ 1/1024` and
`0 < β ≤ 1/5`. Then every characteristic polynomial `P_{n+1}` of a finite section `T_{n+1}(b₀)`
splits over `ℝ` with simple roots `s` in `(-9/4, 9/4)`, and the roots `t` of `P_n` strictly
interlace them. -/
theorem mixedSignCharpoly_strictInterlacing {a β : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 1024)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 5) (n : ℕ) :
    (mixedSignCharpoly a β (n + 1)).Splits ∧ (mixedSignCharpoly a β (n + 1)).roots.Nodup ∧
      ∃ s : Fin (n + 1) → ℝ, ∃ t : Fin n → ℝ, StrictMono s ∧
        (∀ i, |s i| < 9 / 4 ∧ (mixedSignCharpoly a β (n + 1)).IsRoot (s i)) ∧
        (∀ i, (mixedSignCharpoly a β n).IsRoot (t i)) ∧
        ∀ i : Fin n, s i.castSucc < t i ∧ t i < s i.succ := by
  obtain ⟨r₁, s₁, h₁, hh₁, hR⟩ := exists_mixedSign_cubic_roots ha ha' hβ hβ'
  refine strictInterlacing_of_turan (p := mixedSignCharpoly a β) (by norm_num)
    (fun m => Matrix.charpoly_monic _) (fun m => by simp [mixedSignCharpoly])
    (fun m y hy => abs_lt_of_isRoot_mixedSignCharpoly ha ha' hβ hβ' m hy) (fun m y hy => ?_) n
  have h1 := mixedSignFirstCorner_pos ha ha' hβ hβ' hy.le (m + 1)
  have h2 := mixedCorner_pos (x := y) ha hβ hh₁ hR (m + 1)
  have h := mixedSignCharpoly_turan a β y m
  nlinarith [mul_pos h1 h2]

/-- The sextic `z³ b₁(z) = β + z² + z⁴ - a z⁶` of the exchanged-sign symbol
`b₁(z) = β z⁻³ + z⁻¹ + z - a z³`, the transpose of `b₀` (RealRooted issue #2157). -/
@[expose] def mixedSignSexticSwap (a β : ℝ) : ℝ[X] :=
  C β + X ^ 2 + X ^ 4 + C (-a) * X ^ 6

private theorem coeff_mixedSignSexticSwap (a β : ℝ) (m : ℕ) :
    (mixedSignSexticSwap a β).coeff m =
      if m = 0 then β else if m = 2 then 1 else if m = 4 then 1 else if m = 6 then -a else 0 := by
  simp only [mixedSignSexticSwap, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem bandedSymbol_mixedSignSwap (a β : ℝ) (k : ℤ) :
    bandedSymbol (mixedSignSexticSwap a β) 3 k =
      if k = -3 then β else if k = -1 then 1 else if k = 1 then 1 else
      if k = 3 then -a else 0 := by
  unfold bandedSymbol
  by_cases hk : k < -((3 : ℕ) : ℤ)
  · rw [ite_eq_left hk]
    split_ifs <;> lia
  · rw [ite_eq_right hk]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ k + ((3 : ℕ) : ℤ))
    rw [hm, Int.toNat_natCast, coeff_mixedSignSexticSwap]
    obtain rfl : k = m - 3 := by lia
    split_ifs <;> lia

/-- **Transposition** (RealRooted issue #2157). The sections of the exchanged-sign symbol
`b₁(z) = β z⁻³ + z⁻¹ + z - a z³` are the transposes of those of `b₀`, so they have the same
characteristic polynomials. Hence `mixedSignCharpoly_strictInterlacing` also covers `b₁` in the
region `0 < a ≤ 1/1024`, `0 < β ≤ 1/5`. -/
theorem charpoly_mixedSignSexticSwap (a β : ℝ) (n : ℕ) :
    (laurentSection (bandedSymbol (mixedSignSexticSwap a β) 3) n).charpoly =
      mixedSignCharpoly a β n := by
  rw [mixedSignCharpoly, ← Matrix.charpoly_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, laurentSection, laurentSection, bandedSymbol_mixedSignSwap,
    bandedSymbol_mixedSign]
  split_ifs <;> lia

end Interlacing

end RealRooted.Toeplitz
