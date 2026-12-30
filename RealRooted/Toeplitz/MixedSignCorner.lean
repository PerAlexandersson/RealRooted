module

public import RealRooted.Toeplitz.NegativeConeCorner
import all RealRooted.Toeplitz.NegativeConeCorner
import RealRooted.PositiveInverseAverage.Series
import TauCeti.RingTheory.PowerSeries.Geometric
import Mathlib.Tactic

/-!
# The transposed corner of the mixed-sign seven-diagonal symbol

For `a, b > 0` and real `x`, let
`F_n(x) = det T_n(1 + z⁻² + b z² - a z⁻⁴ - x z⁻¹)` (`mixedCorner`), the transposed corner minor
of the condensation for the mixed-sign symbol `b₀(z) = -a z⁻³ + z⁻¹ + z + b z³`
(RealRooted issue #2157, comment of 2026-11-02). With `c = a b²`,
`A(t) = 1 - t + b t² + c t³` and `B(t) = 1 - b t² - c t⁴ - c² t⁶`, this file proves:

* `mixedCorner_gf`: the generating function identity
  `Σ F_n(x) tⁿ = (1 + c t³) B / (A B² - b x² t³ (1 + c t³)³)`;
* `coeff_inv_mixedCornerA_pos` and `coeff_inv_mixedCornerB_nonneg`: if
  `R(w) = -a + w + w² + b w³` has the real roots `-r, -s, h` with `h > 0`, then
  `A = (1 - b r t)(1 - b s t)(1 + b h t)` with `h < r`, every coefficient of `1 / A` is positive,
  and `1 / B` is a nonnegative renewal series;
* `mixedCorner_pos_of_gf` and `mixedCorner_pos`: under the same root condition,
  `F_n(x) > 0` for every real `x` and every `n`;
* `det_mixedSign_transposedCorner` and `mixedSign_transposedCorner_pos`: `F_n(x)` is, up to the
  sign `(-1)ⁿ`, the transposed corner `det T_n(z⁻¹ (x - b₀(z)))` of the shifted sections
  `x - T_n(b₀)`, so that corner has the constant sign `(-1)ⁿ` on the whole real line.

The generating function is proved as in the issue's finite certificate, in a division-free
form. The two-row Schur identity `det_laurentSection_bandedSymbol_two` writes `F_{n+1}` as a
`2 × 2` minor of the reciprocal series of `Q'(z) = b + z² - x z³ + z⁴ - a z⁶`. The fifteen
Plucker coordinates of consecutive state vectors of its order-six recurrence (the exterior
square of the companion matrix) satisfy a linear transfer relation. Their generating functions
are certified by explicit numerators over the common denominator `D(b t)`, and a coefficient
induction shows that the certificate is the unique solution.

The condensation formula, the first corner and the explicit all-size interlacing region
`0 < a ≤ 1/1024`, `0 < β ≤ 1/5` are in `RealRooted.Toeplitz.MixedSignInterlacing`.
-/

public section

noncomputable section

namespace RealRooted.Toeplitz

open PowerSeries

/-- The sextic `z⁴ φ(z)` of the mixed-sign corner symbol
`φ(z) = 1 + z⁻² + b z² - a z⁻⁴ - x z⁻¹` (RealRooted issue #2157). -/
@[expose] def mixedCornerSextic (a b x : ℝ) : Polynomial ℝ :=
  Polynomial.C (-a) + Polynomial.X ^ 2 - Polynomial.C x * Polynomial.X ^ 3 + Polynomial.X ^ 4 +
    Polynomial.C b * Polynomial.X ^ 6

/-- The transposed corner `F_n(x) = det T_n(1 + z⁻² + b z² - a z⁻⁴ - x z⁻¹)` of the mixed-sign
seven-diagonal symbol (RealRooted issue #2157). -/
@[expose] def mixedCorner (a b x : ℝ) (n : ℕ) : ℝ :=
  (laurentSection (bandedSymbol (mixedCornerSextic a b x) 4) n).det

/-- The cubic factor `A(t) = 1 - t + b t² + c t³`, `c = a b²`, of the denominator. -/
@[expose] def mixedCornerA (a b : ℝ) : ℝ⟦X⟧ :=
  1 - X + C b * X ^ 2 + C (a * b ^ 2) * X ^ 3

/-- The renewal factor `B(t) = 1 - b t² - c t⁴ - c² t⁶`, `c = a b²`, of the denominator. -/
@[expose] def mixedCornerB (a b : ℝ) : ℝ⟦X⟧ :=
  1 - C b * X ^ 2 - C (a * b ^ 2) * X ^ 4 - C ((a * b ^ 2) ^ 2) * X ^ 6

/-- The denominator `A B² - b x² t³ (1 + c t³)³` of the generating function of `F_n(x)`. -/
@[expose] def mixedCornerDen (a b x : ℝ) : ℝ⟦X⟧ :=
  mixedCornerA a b * mixedCornerB a b ^ 2 -
    C (b * x ^ 2) * X ^ 3 * (1 + C (a * b ^ 2) * X ^ 3) ^ 3

/-- The numerator `(1 + c t³) B` of the generating function of `F_n(x)`. -/
@[expose] def mixedCornerNum (a b : ℝ) : ℝ⟦X⟧ :=
  (1 + C (a * b ^ 2) * X ^ 3) * mixedCornerB a b

section Positivity

private theorem coeff_le_coeff_mul_of_nonneg {φ ψ : ℝ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ)
    (hψ : ∀ n, 0 ≤ coeff n ψ) (hψ0 : coeff 0 ψ = 1) (n : ℕ) :
    coeff n φ ≤ coeff n (φ * ψ) := by
  rw [coeff_mul]
  calc coeff n φ = coeff (n, 0).1 φ * coeff (n, 0).2 ψ := by rw [hψ0, mul_one]
    _ ≤ _ := Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 φ * coeff p.2 ψ)
        (fun p _ => mul_nonneg (hφ _) (hψ _)) (by simp)

/-- **Pairing an inverse root with a smaller opposite one.** For `0 ≤ q < p` every coefficient of
`1 / ((1 - p t)(1 + q t))` is positive: it is `(pⁿ⁺¹ - (-q)ⁿ⁺¹) / (p + q)`. -/
private theorem coeff_inv_pair_pos {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p) (n : ℕ) :
    0 < coeff n (((1 - C p * X) * (1 + C q * X) : ℝ⟦X⟧)⁻¹) := by
  have h1 : (1 + C q * X : ℝ⟦X⟧) = 1 - C (-q) * X := by
    rw [map_neg]
    ring
  rw [PowerSeries.mul_inv_rev, h1, inv_one_sub_C_mul_X, inv_one_sub_C_mul_X,
    coeff_mul]
  simp only [coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (-q) ^ i * p ^ j)]
  have hg := geom_sum₂_mul (-q) p (n + 1)
  have hidx : ∀ i ∈ Finset.range (n + 1),
      (-q) ^ i * p ^ (n + 1 - 1 - i) = (-q) ^ i * p ^ (n - i) := fun i _ => by
    rw [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hidx] at hg
  have hle : (-q) ^ (n + 1) < p ^ (n + 1) := by
    calc (-q) ^ (n + 1) ≤ |(-q) ^ (n + 1)| := le_abs_self _
      _ = q ^ (n + 1) := by rw [abs_pow, abs_neg, abs_of_nonneg hq]
      _ < p ^ (n + 1) := pow_lt_pow_left₀ hqp hq (Nat.succ_ne_zero n)
  nlinarith

/-- **Positivity of `1 / A`** (RealRooted issue #2157, comment of 2026-11-02). If
`R(w) = -a + w + w² + b w³` has the real roots `-r, -s, h` with `h > 0`, then
`A = (1 - b r t)(1 - b s t)(1 + b h t)` with `h < min(r, s)`, and every coefficient of `1 / A` is
positive. -/
theorem coeff_inv_mixedCornerA_pos {a b r s h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hR : ∀ w : ℝ, -a + w + w ^ 2 + b * w ^ 3 = b * (w + r) * (w + s) * (w - h)) (n : ℕ) :
    0 < coeff n (mixedCornerA a b)⁻¹ := by
  have h0 := hR 0
  have h1 := hR 1
  have hm := hR (-1)
  have e1 : b * (r + s - h) = 1 := by linear_combination h0 - h1 / 2 - hm / 2
  have e2 : b * (r * s - r * h - s * h) = 1 := by linear_combination (hm - h1) / 2
  have e3 : b * (r * s * h) = a := by linear_combination h0
  have hrs : 0 < r * s := by
    have : 0 < r * s * (b * h) := by nlinarith
    exact (pos_iff_pos_of_mul_pos this).mpr (mul_pos hb hh)
  have hsum : 0 < r + s := by nlinarith
  have hr : 0 < r := by
    by_contra hr
    nlinarith
  have hs : 0 < s := by
    by_contra hs
    nlinarith
  have key : 0 < r * s - r * h - s * h :=
    (pos_iff_pos_of_mul_pos (e2 ▸ one_pos : 0 < b * (r * s - r * h - s * h))).mp hb
  have hhr : h < r := by
    by_contra hhr
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (not_lt.mp hhr)), mul_pos hr hh]
  have hfac : mixedCornerA a b =
      ((1 - C (b * r) * X) * (1 + C (b * h) * X)) * (1 - C (b * s) * X) := by
    have k1 := congrArg (C (R := ℝ)) e1
    have k2 := congrArg (C (R := ℝ)) e2
    have k3 := congrArg (C (R := ℝ)) e3
    simp only [map_mul, map_sub, map_add, map_one] at k1 k2 k3
    simp only [mixedCornerA, map_mul, map_pow]
    linear_combination X * k1 - C b * X ^ 2 * k2 - C b ^ 2 * X ^ 3 * k3
  rw [hfac, PowerSeries.mul_inv_rev, mul_comm, inv_one_sub_C_mul_X]
  have hpair := coeff_inv_pair_pos (mul_nonneg hb.le hh.le) (mul_lt_mul_of_pos_left hhr hb)
  refine (hpair n).trans_le (coeff_le_coeff_mul_of_nonneg (fun k => (hpair k).le)
    (fun k => ?_) (by simp) n)
  rw [coeff_mk]
  positivity

/-- **Renewal positivity of `1 / B`** (RealRooted issue #2157): for `a, b ≥ 0` every coefficient
of `1 / (1 - b t² - c t⁴ - c² t⁶)` is nonnegative. -/
theorem coeff_inv_mixedCornerB_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ coeff n (mixedCornerB a b)⁻¹ := by
  refine PositiveInverseAverage.coeff_inv_nonneg_of_coeff_nonpos (by simp [mixedCornerB])
    (fun k hk => ?_) n
  have hc : 0 ≤ a * b ^ 2 := by positivity
  simp only [mixedCornerB, map_sub, coeff_one, coeff_C_mul, coeff_X_pow, hk, ↓reduceIte]
  split_ifs <;> nlinarith [sq_nonneg (a * b ^ 2)]

/-- The abstract positivity step: if `F` has generating function `P B / (A B² - W)`, where
`1 / A` has positive coefficients, `1 / B`, `P` and `W` have nonnegative ones, `P(0) = 1`, and
`W(0) = 0`, then every `F n` is positive. -/
private theorem pos_of_gf {A B P W : ℝ⟦X⟧} (hA : ∀ n, 0 < coeff n A⁻¹)
    (hA0 : constantCoeff A ≠ 0) (hB : ∀ n, 0 ≤ coeff n B⁻¹) (hB0 : constantCoeff B = 1)
    (hP : ∀ n, 0 ≤ coeff n P) (hP0 : constantCoeff P = 1) (hW : ∀ n, 0 ≤ coeff n W)
    (hW0 : constantCoeff W = 0) {F : ℕ → ℝ} (hgf : mk F * (A * B ^ 2 - W) = P * B) (n : ℕ) :
    0 < F n := by
  have hAinv : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hA0
  have hBinv : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hB0]; exact one_ne_zero)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ⟦X⟧, Z = 1 - W * A⁻¹ * B⁻¹ ^ 2 := ⟨_, rfl⟩
  have hZ0 : constantCoeff Z = 1 := by simp [hZ, hW0]
  have hZinv : Z * Z⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hZ0]; exact one_ne_zero)
  have hZnn : ∀ k, 0 ≤ coeff k Z⁻¹ :=
    PositiveInverseAverage.coeff_inv_nonneg_of_coeff_nonpos hZ0 fun k hk => by
      simp only [hZ, map_sub, coeff_one, hk, ↓reduceIte, zero_sub, neg_nonpos]
      exact coeff_mul_nonneg (coeff_mul_nonneg hW fun j => (hA j).le)
        (coeff_pow_nonneg hB 2) k
  have hD : A * B ^ 2 - W = A * B ^ 2 * Z := by
    rw [hZ]
    linear_combination (W * (B * B⁻¹) ^ 2) * hAinv + (W * (B * B⁻¹ + 1)) * hBinv
  have hGD : A⁻¹ * (P * B⁻¹ * Z⁻¹) * (A * B ^ 2 - W) = P * B := by
    rw [hD]
    linear_combination (P * B * (B * B⁻¹) * (Z * Z⁻¹)) * hAinv + (P * B * (Z * Z⁻¹)) * hBinv +
      (P * B) * hZinv
  have hDne : A * B ^ 2 - W ≠ 0 := fun h0 => by
    have := congrArg constantCoeff h0
    rw [hD, map_mul, map_mul, hZ0, map_pow, hB0] at this
    simp only [one_pow, mul_one, map_zero] at this
    exact hA0 this
  have hFG := congrArg (coeff n) (mul_right_cancel₀ hDne (hgf.trans hGD.symm))
  rw [coeff_mk] at hFG
  rw [hFG]
  have hR0 : coeff 0 (P * B⁻¹ * Z⁻¹) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, constantCoeff_inv,
      constantCoeff_inv, hP0, hB0, hZ0]
    norm_num
  exact (hA n).trans_le (coeff_le_coeff_mul_of_nonneg (fun j => (hA j).le)
    (coeff_mul_nonneg (coeff_mul_nonneg hP hB) hZnn) hR0 n)

/-- **Positivity of the transposed corner from the generating function** (RealRooted issue
#2157, comment of 2026-11-02). Let `a, b > 0` and suppose `R(w) = -a + w + w² + b w³` has the
real roots `-r, -s, h` with `h > 0`. If `Σ Fₙ(x) tⁿ = (1 + c t³) B / (A B² - b x² t³ (1 + c t³)³)`,
then `F_n(x) > 0` for every `n`. -/
theorem mixedCorner_pos_of_gf {a b x r s h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hR : ∀ w : ℝ, -a + w + w ^ 2 + b * w ^ 3 = b * (w + r) * (w + s) * (w - h))
    (hgf : mk (mixedCorner a b x) * mixedCornerDen a b x = mixedCornerNum a b) (n : ℕ) :
    0 < mixedCorner a b x n := by
  have hc : 0 ≤ a * b ^ 2 := by positivity
  have hP : ∀ k, 0 ≤ coeff k (1 + C (a * b ^ 2) * X ^ 3 : ℝ⟦X⟧) := fun k => by
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X_pow]
    split_ifs <;> linarith
  have hX : ∀ k, 0 ≤ coeff k (C (b * x ^ 2) * X ^ 3 : ℝ⟦X⟧) := fun k => by
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs
    · positivity
    · rw [mul_zero]
  exact pos_of_gf (coeff_inv_mixedCornerA_pos ha hb hh hR) (by simp [mixedCornerA])
    (coeff_inv_mixedCornerB_nonneg ha.le hb.le) (by simp [mixedCornerB]) hP (by simp)
    (coeff_mul_nonneg hX (coeff_pow_nonneg hP 3)) (by simp) hgf n

end Positivity


/-! ### The generating function -/

section GeneratingFunction

/-- The reversed sextic `Q'(z) = b + z² - x z³ + z⁴ - a z⁶`. The transpose of
`T_n(1 + z⁻² + b z² - a z⁻⁴ - x z⁻¹)` is the section of `Q'(z) / z²`. -/
@[expose] def mixedCornerSexticRev (a b x : ℝ) : Polynomial ℝ :=
  Polynomial.C b + Polynomial.X ^ 2 - Polynomial.C x * Polynomial.X ^ 3 + Polynomial.X ^ 4 -
    Polynomial.C a * Polynomial.X ^ 6

private theorem coeff_mixedCornerSextic_of_le (a b x : ℝ) {k : ℕ} (hk : 7 ≤ k) :
    (mixedCornerSextic a b x).coeff k = 0 := by
  simp only [mixedCornerSextic, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  split_ifs <;> first | lia | ring

private theorem coeff_mixedCornerSexticRev_of_le (a b x : ℝ) {k : ℕ} (hk : 7 ≤ k) :
    (mixedCornerSexticRev a b x).coeff k = 0 := by
  simp only [mixedCornerSexticRev, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  split_ifs <;> first | lia | ring

private theorem bandedSymbol_mixedCornerSextic_neg (a b x : ℝ) (d : ℤ) :
    bandedSymbol (mixedCornerSextic a b x) 4 (-d) =
      bandedSymbol (mixedCornerSexticRev a b x) 2 d := by
  rw [bandedSymbol, bandedSymbol]
  by_cases h1 : d < -2
  · rw [ite_eq_right (by lia), ite_eq_left (by lia)]
    exact coeff_mixedCornerSextic_of_le a b x (by lia)
  · by_cases h2 : 4 < d
    · rw [ite_eq_left (by lia), ite_eq_right (by lia)]
      exact (coeff_mixedCornerSexticRev_of_le a b x (by lia)).symm
    · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
      interval_cases d <;> simp [mixedCornerSextic, mixedCornerSexticRev]

/-- **Transposition.** `F_n(x)` is the section determinant of `Q'(z) / z²`, where
`Q'(z) = b + z² - x z³ + z⁴ - a z⁶`. -/
theorem mixedCorner_eq_det_sexticRev (a b x : ℝ) (n : ℕ) :
    mixedCorner a b x n =
      (laurentSection (bandedSymbol (mixedCornerSexticRev a b x) 2) n).det := by
  rw [mixedCorner, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, laurentSection, laurentSection,
    show (j : ℤ) - i = -((i : ℤ) - j) by ring]
  exact bandedSymbol_mixedCornerSextic_neg a b x _

private theorem rescale_C_eq (c r : ℝ) : rescale c (C r : ℝ⟦X⟧) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

private theorem rescale_injective_of_ne_zero {c : ℝ} (hc : c ≠ 0) {φ ψ : ℝ⟦X⟧}
    (h : rescale c φ = rescale c ψ) : φ = ψ := by
  ext n
  have hn := congrArg (coeff n) h
  rw [coeff_rescale, coeff_rescale] at hn
  exact mul_left_cancel₀ (pow_ne_zero n hc) hn

/-- The scaled inverse coefficients `u_k = b^{k+1} [t^k] (1 / Q')`; they are the coefficients of
`1 / (1 + b t² - x b² t³ + b³ t⁴ - a b⁵ t⁶)`. -/
private def uSeq (a b x : ℝ) (k : ℕ) : ℝ :=
  b ^ (k + 1) * coeff k ((mixedCornerSexticRev a b x : Polynomial ℝ) : ℝ⟦X⟧)⁻¹

private theorem mk_uSeq_mul (a b x : ℝ) (hb : b ≠ 0) :
    mk (uSeq a b x) * (1 + C b * X ^ 2 - C (x * b ^ 2) * X ^ 3 + C (b ^ 3) * X ^ 4 -
      C (a * b ^ 5) * X ^ 6) = 1 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ⟦X⟧, Q = ((mixedCornerSexticRev a b x : Polynomial ℝ) : ℝ⟦X⟧) :=
    ⟨_, rfl⟩
  have hQ0 : constantCoeff Q ≠ 0 := by
    rw [hQ, ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    simpa [mixedCornerSexticRev] using hb
  have hU : mk (uSeq a b x) = C b * rescale b Q⁻¹ := by
    ext k
    rw [coeff_mk, coeff_C_mul, coeff_rescale, uSeq, hQ, pow_succ]
    ring
  have hR : rescale b Q = C b * (1 + C b * X ^ 2 - C (x * b ^ 2) * X ^ 3 + C (b ^ 3) * X ^ 4 -
      C (a * b ^ 5) * X ^ 6) := by
    simp only [hQ, mixedCornerSexticRev, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, map_add,
      map_sub, map_mul, map_pow, rescale_X, rescale_C_eq]
    ring
  rw [hU, mul_assoc, mul_left_comm, ← hR, ← map_mul, PowerSeries.inv_mul_cancel _ hQ0, map_one]

private theorem mk_uSeq_mul_expand (a b x : ℝ) (hb : b ≠ 0) :
    mk (uSeq a b x) + C b * (X ^ 2 * mk (uSeq a b x)) -
      C (x * b ^ 2) * (X ^ 3 * mk (uSeq a b x)) + C (b ^ 3) * (X ^ 4 * mk (uSeq a b x)) -
      C (a * b ^ 5) * (X ^ 6 * mk (uSeq a b x)) = 1 := by
  rw [← mk_uSeq_mul a b x hb]
  ring

/-- The recurrence `u_{m+6} = -b u_{m+4} + x b² u_{m+3} - b³ u_{m+2} + a b⁵ u_m`. -/
private theorem uSeq_add_six (a b x : ℝ) (hb : b ≠ 0) (m : ℕ) :
    uSeq a b x (m + 6) = -b * uSeq a b x (m + 4) + x * b ^ 2 * uSeq a b x (m + 3) -
      b ^ 3 * uSeq a b x (m + 2) + a * b ^ 5 * uSeq a b x m := by
  have h := congrArg (coeff (m + 6)) (mk_uSeq_mul_expand a b x hb)
  have e2 : coeff (m + 6) (X ^ 2 * mk (uSeq a b x)) = uSeq a b x (m + 4) :=
    (coeff_X_pow_mul (mk (uSeq a b x)) 2 (m + 4)).trans (coeff_mk _ _)
  have e3 : coeff (m + 6) (X ^ 3 * mk (uSeq a b x)) = uSeq a b x (m + 3) :=
    (coeff_X_pow_mul (mk (uSeq a b x)) 3 (m + 3)).trans (coeff_mk _ _)
  have e4 : coeff (m + 6) (X ^ 4 * mk (uSeq a b x)) = uSeq a b x (m + 2) :=
    (coeff_X_pow_mul (mk (uSeq a b x)) 4 (m + 2)).trans (coeff_mk _ _)
  have e6 : coeff (m + 6) (X ^ 6 * mk (uSeq a b x)) = uSeq a b x m :=
    (coeff_X_pow_mul (mk (uSeq a b x)) 6 m).trans (coeff_mk _ _)
  simp only [map_sub, map_add, coeff_C_mul, coeff_mk] at h
  rw [e2, e3, e4, e6, coeff_one, ite_eq_right (by lia)] at h
  linear_combination h

/-- The first values of `u`. -/
private theorem uSeq_init (a b x : ℝ) (hb : b ≠ 0) :
    uSeq a b x 0 = 1 ∧ uSeq a b x 1 = 0 ∧ uSeq a b x 2 = -b ∧ uSeq a b x 3 = b ^ 2 * x ∧
      uSeq a b x 4 = b ^ 2 - b ^ 3 ∧ uSeq a b x 5 = -2 * b ^ 3 * x := by
  have c (m : ℕ) := congrArg (coeff m) (mk_uSeq_mul_expand a b x hb)
  have h0 := c 0
  have h1 := c 1
  have h2 := c 2
  have h3 := c 3
  have h4 := c 4
  have h5 := c 5
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
    coeff_one] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  have e0 : uSeq a b x 0 = 1 := by linear_combination h0
  have e1 : uSeq a b x 1 = 0 := by linear_combination h1
  have e2 : uSeq a b x 2 = -b := by linear_combination h2 - b * e0
  have e3 : uSeq a b x 3 = b ^ 2 * x := by linear_combination h3 - b * e1 + x * b ^ 2 * e0
  have e4 : uSeq a b x 4 = b ^ 2 - b ^ 3 := by
    linear_combination h4 - b * e2 + x * b ^ 2 * e1 - b ^ 3 * e0
  have e5 : uSeq a b x 5 = -2 * b ^ 3 * x := by
    linear_combination h5 - b * e3 + x * b ^ 2 * e2 - b ^ 3 * e1
  exact ⟨e0, e1, e2, e3, e4, e5⟩

/-- The values `u_0, …, u_6` as polynomials in `a, b, x`, in any commutative ring. -/
private def uInit {R : Type*} [CommRing R] (a b x : R) : ℕ → R
  | 0 => 1
  | 1 => 0
  | 2 => -b
  | 3 => b ^ 2 * x
  | 4 => b ^ 2 - b ^ 3
  | 5 => -2 * b ^ 3 * x
  | 6 => a * b ^ 5 + b ^ 4 * x ^ 2 + 2 * b ^ 4 - b ^ 3
  | _ => 0

private theorem map_uInit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b x : R)
    (k : ℕ) : f (uInit a b x k) = uInit (f a) (f b) (f x) k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [uInit, map_ofNat]

private theorem uSeq_eq_uInit (a b x : ℝ) (hb : b ≠ 0) {k : ℕ} (hk : k ≤ 6) :
    uSeq a b x k = uInit a b x k := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := uSeq_init a b x hb
  interval_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · have h6 := uSeq_add_six a b x hb 0
    simp only [zero_add] at h6
    rw [h6, e4, e3, e2, e0]
    simp only [uInit]
    ring

/-- The Plucker coordinates `π_{ij}(n) = u_{n+i} u_{n+j+1} - u_{n+j} u_{n+i+1}` of two consecutive
state vectors of `u`. -/
private def plSeq (a b x : ℝ) (i j n : ℕ) : ℝ :=
  uSeq a b x (n + i) * uSeq a b x (n + j + 1) - uSeq a b x (n + j) * uSeq a b x (n + i + 1)

/-- The generating functions of the Plucker coordinates. -/
private def plSeries (a b x : ℝ) (i j : ℕ) : ℝ⟦X⟧ := mk (plSeq a b x i j)

private theorem plSeries_swap (a b x : ℝ) (i j : ℕ) :
    plSeries a b x j i = -plSeries a b x i j := by
  ext n
  simp only [plSeries, coeff_mk, map_neg, plSeq]
  ring

private theorem plSeries_self (a b x : ℝ) (i : ℕ) : plSeries a b x i i = 0 := by
  ext n
  simp only [plSeries, coeff_mk, map_zero, plSeq]
  ring

/-- The shift `π_{ij}(n + 1) = π_{i+1, j+1}(n)`. -/
private theorem plSeries_shift (a b x : ℝ) (i j : ℕ) :
    plSeries a b x i j = C (plSeq a b x i j 0) + X * plSeries a b x (i + 1) (j + 1) := by
  ext n
  rcases n with _ | n
  · simp [plSeries]
  · rw [map_add, coeff_C, coeff_succ_X_mul, plSeries, plSeries, coeff_mk, coeff_mk,
      ite_eq_right (by lia), zero_add, plSeq, plSeq, show n + 1 + i = n + (i + 1) by ring,
      show n + 1 + j = n + (j + 1) by ring]

/-- The recurrence of `u` in the second Plucker index. -/
private theorem plSeries_add_six (a b x : ℝ) (hb : b ≠ 0) (k l : ℕ) :
    plSeries a b x k (l + 6) = -(C b * plSeries a b x k (l + 4)) +
      C (x * b ^ 2) * plSeries a b x k (l + 3) - C (b ^ 3) * plSeries a b x k (l + 2) +
      C (a * b ^ 5) * plSeries a b x k l := by
  ext n
  have r1 := uSeq_add_six a b x hb (n + l + 1)
  have r0 := uSeq_add_six a b x hb (n + l)
  simp only [plSeries, map_add, map_sub, map_neg, coeff_mk, coeff_C_mul, plSeq]
  rw [show n + (l + 6) + 1 = n + l + 1 + 6 by ring, show n + (l + 6) = n + l + 6 by ring, r1, r0,
    show n + (l + 4) + 1 = n + l + 1 + 4 by ring, show n + (l + 3) + 1 = n + l + 1 + 3 by ring,
    show n + (l + 2) + 1 = n + l + 1 + 2 by ring, show n + (l + 4) = n + l + 4 by ring,
    show n + (l + 3) = n + l + 3 by ring, show n + (l + 2) = n + l + 2 by ring]
  ring

/-- The denominator `A(t) B(t)² - b x² t³ (1 + c t³)³`, `c = a b²`, in any commutative ring. -/
private def denGen {R : Type*} [CommRing R] (a b x t : R) : R :=
  (1 - t + b * t ^ 2 + a * b ^ 2 * t ^ 3) *
      (1 - b * t ^ 2 - a * b ^ 2 * t ^ 4 - (a * b ^ 2) ^ 2 * t ^ 6) ^ 2 -
    b * x ^ 2 * t ^ 3 * (1 + a * b ^ 2 * t ^ 3) ^ 3

/-! The numerators `N_{ij} = D(b t) Π_{ij}(t)` of the fifteen Plucker generating functions,
computed exactly; the transfer relations below certify them. -/

/-- The numerator `N_{01}`. -/
private def plN01 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b) + (-b^4*(x^2 - 2)) * t ^ 2 + (-b^6*(a + 1)) * t ^ 3 + (-b^7*(a*b - 2*a + 1)) * t ^ 4 +
    (-b^9*(a^2*b + 3*a*x^2 - 1)) * t ^ 5 + (a*b^10*(a*b + b - 2)) * t ^ 6 + (a*b^12*(a + 2)) * t ^ 7
    + (-a^2*b^13*(a*b^2 + 3*b*x^2 + 1)) * t ^ 8 + (a^2*b^15*(2*a*b + 2*b + 1)) * t ^ 9 +
    (a^3*b^17*(2*b - 1)) * t ^ 10 + (-a^3*b^19*(-a*b + x^2 - 2)) * t ^ 11 + (a^4*b^21) * t ^ 12 +
    (a^4*b^23) * t ^ 13 + (a^5*b^25) * t ^ 14

/-- The numerator `N_{02}`. -/
private def plN02 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (b^2*x) + (2*a*b^7*x) * t ^ 3 + (a^2*b^12*x) * t ^ 6

/-- The numerator `N_{03}`. -/
private def plN03 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b^2*(b - 1)) + (b^5*(-a*b + b + x^2 - 2)) * t ^ 2 + (b^7*(a + 1)) * t ^ 3 + (b^8*(3*a*b - 2*a +
    1)) * t ^ 4 + (b^10*(a^2*b + 3*a*x^2 - 1)) * t ^ 5 + (a*b^11*(a*b^2 - b + 2)) * t ^ 6 +
    (-a*b^13*(a + 2)) * t ^ 7 + (a^2*b^14*(2*a*b^2 + 3*b*x^2 + 1)) * t ^ 8 + (-a^2*b^16*(2*a*b + 2*b
    + 1)) * t ^ 9 + (-a^3*b^18*(2*b - 1)) * t ^ 10 + (a^3*b^20*(-a*b + x^2 - 2)) * t ^ 11 +
    (-a^4*b^22) * t ^ 12 + (-a^4*b^24) * t ^ 13 + (-a^5*b^26) * t ^ 14

/-- The numerator `N_{04}`. -/
private def plN04 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-2*b^3*x) + (-b^6*x*(a*b + x^2 - 2)) * t ^ 2 + (-b^8*x*(3*a + 1)) * t ^ 3 + (-b^9*x*(a*b - 2*a +
    1)) * t ^ 4 + (-b^11*x*(3*a^2*b + 3*a*x^2 - 1)) * t ^ 5 + (a*b^12*x*(b - 2)) * t ^ 6 +
    (a*b^14*x*(a + 2)) * t ^ 7 + (-a^2*b^15*x*(2*a*b^2 + 3*b*x^2 + 1)) * t ^ 8 + (a^2*b^17*x*(2*a*b
    + 2*b + 1)) * t ^ 9 + (a^3*b^19*x*(2*b - 1)) * t ^ 10 + (-a^3*b^21*x*(-a*b + x^2 - 2)) * t ^ 11
    + (a^4*b^23*x) * t ^ 12 + (a^4*b^25*x) * t ^ 13 + (a^5*b^27*x) * t ^ 14

/-- The numerator `N_{05}`. -/
private def plN05 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (b^3*(a*b^2 + b*x^2 + 2*b - 1)) + (b^6*(-a*b^2 + a*b + b*x^2 - 3*b - x^2 + 2)) * t ^ 2 +
    (b^8*(a^2*b^2 + 2*a*b*x^2 + a*b - a + b - 1)) * t ^ 3 + (-b^9*(a^2*b^2 - a*b^2 + 5*a*b - 2*a - b
    + 1)) * t ^ 4 + (b^11*(-a^2*b + 3*a*b*x^2 - 3*a*x^2 - b + 1)) * t ^ 5 + (a*b^12*(-a^2*b^3 +
    a*b^2*x^2 - 2*a*b^2 - b^2 + 3*b - 2)) * t ^ 6 + (-a*b^14*(a^2*b^2 + a*b - a + 2*b - 2)) * t ^ 7
    + (a^2*b^15*(a*b^3 - 2*a*b^2 + 3*b^2*x^2 - 3*b*x^2 + b - 1)) * t ^ 8 + (-a^2*b^17*(a^2*b^3 +
    2*a*b^2 - 2*a*b + 2*b^2 - b - 1)) * t ^ 9 + (-a^3*b^19*(b - 1)*(2*b - 1)) * t ^ 10 +
    (a^3*b^21*(b - 1)*(-a*b + x^2 - 2)) * t ^ 11 + (-a^4*b^23*(b - 1)) * t ^ 12 + (-a^4*b^25*(b -
    1)) * t ^ 13 + (-a^5*b^27*(b - 1)) * t ^ 14

/-- The numerator `N_{12}`. -/
private def plN12 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b^2) + (-b^4*(x - 1)*(x + 1)) * t + (-b^5*(b + x^2 - 2)) * t ^ 2 + (-b^7*(a*b + 2)) * t ^ 3 +
    (-b^8*(a^2*b^2 + 3*a*b*x^2 + 2*a*b - 2*a - b + 1)) * t ^ 4 + (-b^10*(a^2*b - a*b + 3*a*x^2 + 2*a
    - 1)) * t ^ 5 + (a*b^11*(a*b + 3*b - 2)) * t ^ 6 + (-a*b^13*(a^2*b^2 + 3*a*b*x^2 - 2)) * t ^ 7 +
    (-a^2*b^14*(-2*b^2 + 3*b*x^2 - b + 1)) * t ^ 8 + (a^2*b^16*(2*b + 1)*(a*b + 1)) * t ^ 9 +
    (-a^3*b^18*(-a*b^2 + b*x^2 - 4*b + 1)) * t ^ 10 + (-a^3*b^20*(-2*a*b + x^2 - 2)) * t ^ 11 +
    (a^4*b^22*(b + 1)) * t ^ 12 + (a^4*b^24*(a*b + 1)) * t ^ 13 + (a^5*b^26) * t ^ 14

/-- The numerator `N_{13}`. -/
private def plN13 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (b^3*x) + (b^5*x) * t + (b^6*x*(a*b + x^2 - 2)) * t ^ 2 + (b^8*x*(2*a + 1)) * t ^ 3 +
    (b^9*x*(2*a*b - 2*a + 1)) * t ^ 4 + (b^11*x*(3*a^2*b + 3*a*x^2 - 1)) * t ^ 5 + (-a*b^12*x*(b -
    2)) * t ^ 6 + (-a*b^14*x*(a + 2)) * t ^ 7 + (a^2*b^15*x*(2*a*b^2 + 3*b*x^2 + 1)) * t ^ 8 +
    (-a^2*b^17*x*(2*a*b + 2*b + 1)) * t ^ 9 + (-a^3*b^19*x*(2*b - 1)) * t ^ 10 + (a^3*b^21*x*(-a*b +
    x^2 - 2)) * t ^ 11 + (-a^4*b^23*x) * t ^ 12 + (-a^4*b^25*x) * t ^ 13 + (-a^5*b^27*x) * t ^ 14

/-- The numerator `N_{14}`. -/
private def plN14 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b^3*(b - 1)) + (b^5*(-a*b + x^2 - 1)) * t + (-b^6*(-a*b^2 + b*x^2 - 3*b - x^2 + 2)) * t ^ 2 +
    (b^8*(a*b - b + 2)) * t ^ 3 + (b^9*(a^2*b^2 - 2*a*b^2 + 3*a*b*x^2 + 4*a*b - 2*a - 2*b + 1)) * t
    ^ 4 + (-b^11*(a^2*b^2 - 2*a^2*b + 3*a*b*x^2 + a*b - 3*a*x^2 - 2*a - b + 1)) * t ^ 5 +
    (-a*b^12*(a*b - b^2 + 5*b - 2)) * t ^ 6 + (a*b^14*(2*a^2*b^2 + 3*a*b*x^2 + a*b + 2*b - 2)) * t ^
    7 + (-a^2*b^15*(2*a*b^3 + 3*b^2*x^2 + 2*b^2 - 3*b*x^2 + 2*b - 1)) * t ^ 8 + (-a^2*b^17*(a*b -
    2*b^2 + b + 1)) * t ^ 9 + (a^3*b^19*(-a*b^2 + 2*b^2 + b*x^2 - 5*b + 1)) * t ^ 10 +
    (-a^3*b^21*(-a*b^2 + 2*a*b + b*x^2 - 2*b - x^2 + 2)) * t ^ 11 + (-a^4*b^23) * t ^ 12 +
    (-a^4*b^25*(a*b - b + 1)) * t ^ 13 + (a^5*b^27*(b - 1)) * t ^ 14

/-- The numerator `N_{15}`. -/
private def plN15 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-2*b^4*x) + (-b^6*x*(a*b + x^2)) * t + (-b^7*x*(a*b + b + 2*x^2 - 4)) * t ^ 2 + (-b^9*x*(a*b +
    2*a + 3)) * t ^ 3 + (-b^10*x*(3*a^2*b^2 + 3*a*b*x^2 + 4*a*b - 4*a - b + 2)) * t ^ 4 +
    (-b^12*x*(4*a^2*b - a*b + 6*a*x^2 + 2*a - 2)) * t ^ 5 + (a*b^13*x*(a*b + 4*b - 4)) * t ^ 6 +
    (-a*b^15*x*(2*a^2*b^2 + 3*a*b*x^2 - a - 4)) * t ^ 7 + (-a^2*b^16*x*(2*a*b^2 - 2*b^2 + 6*b*x^2 -
    b + 2)) * t ^ 8 + (a^2*b^18*x*(2*a*b^2 + 3*a*b + 4*b + 2)) * t ^ 9 + (-a^3*b^20*x*(-a*b^2 +
    b*x^2 - 6*b + 2)) * t ^ 10 + (-a^3*b^22*x*(-3*a*b + 2*x^2 - 4)) * t ^ 11 + (a^4*b^24*x*(b + 2))
    * t ^ 12 + (a^4*b^26*x*(a*b + 2)) * t ^ 13 + (2*a^5*b^28*x) * t ^ 14

/-- The numerator `N_{23}`. -/
private def plN23 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b^3*(b*x^2 - b + 1)) + (-b^5*(b + x^2 - 1)) * t + (-b^6*(a*b^2 - a*b + 2*b + x^2 - 2)) * t ^ 2 +
    (-b^8*(a^2*b^2 + 3*a*b*x^2 + 2*a*b - b + 2)) * t ^ 3 + (-b^9*(a^2*b^2 - a*b^2 + 3*a*b*x^2 +
    4*a*b - 2*a - b + 1)) * t ^ 4 + (-b^11*(a^2*b - 3*a*b + 3*a*x^2 + 2*a - 1)) * t ^ 5 +
    (-a*b^12*(a^2*b^3 + 3*a*b^2*x^2 - 3*b + 2)) * t ^ 6 + (-a*b^14*(-2*a*b^2 + 3*a*b*x^2 - a*b - 2))
    * t ^ 7 + (-a^2*b^15*(-2*a*b^3 + a*b^2 - 2*b^2 + 3*b*x^2 - b + 1)) * t ^ 8 +
    (-a^2*b^17*(-a^2*b^3 + a*b^2*x^2 - 4*a*b^2 - a*b - 2*b - 1)) * t ^ 9 + (-a^3*b^19*(-2*a*b^2 +
    b*x^2 - 4*b + 1)) * t ^ 10 + (-a^3*b^21*(-a*b^2 - 2*a*b + x^2 - 2)) * t ^ 11 + (a^4*b^23*(a*b^2
    + b + 1)) * t ^ 12 + (a^4*b^25*(a*b + 1)) * t ^ 13 + (a^5*b^27) * t ^ 14

/-- The numerator `N_{24}`. -/
private def plN24 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (b^4*x*(b + 1)) + (b^6*x*(a*b + x^2 - 1)) * t + (b^7*x*(a*b + b + x^2 - 2)) * t ^ 2 +
    (2*b^9*x*(a*b + 1)) * t ^ 3 + (b^10*x*(3*a^2*b^2 + 3*a*b*x^2 + 2*a*b - 2*a - b + 1)) * t ^ 4 +
    (b^12*x*(2*a^2*b - a*b + 3*a*x^2 + 2*a - 1)) * t ^ 5 + (-a*b^13*x*(a*b + 3*b - 2)) * t ^ 6 +
    (a*b^15*x*(2*a^2*b^2 + 3*a*b*x^2 - 2)) * t ^ 7 + (a^2*b^16*x*(-2*b^2 + 3*b*x^2 - b + 1)) * t ^ 8
    + (-a^2*b^18*x*(2*b + 1)*(a*b + 1)) * t ^ 9 + (a^3*b^20*x*(-a*b^2 + b*x^2 - 4*b + 1)) * t ^ 10 +
    (a^3*b^22*x*(-2*a*b + x^2 - 2)) * t ^ 11 + (-a^4*b^24*x*(b + 1)) * t ^ 12 + (-a^4*b^26*x*(a*b +
    1)) * t ^ 13 + (-a^5*b^28*x) * t ^ 14

/-- The numerator `N_{25}`. -/
private def plN25 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (b^4*(-a*b^2 + b*x^2 - 2*b + 1)) + (-b^6*(-a*b^2 + b*x^2 - 2*b - x^2 + 1)) * t + (-b^7*(-2*a*b^2 +
    a*b + b^2 + b*x^2 - 4*b - x^2 + 2)) * t ^ 2 + (b^9*(a^2*b^2 - 2*a*b^2 + 3*a*b*x^2 + 2*a*b - 3*b
    + 2)) * t ^ 3 + (-b^10*(a^2*b^3 - 2*a^2*b^2 + 3*a*b^2*x^2 + 3*a*b^2 - 3*a*b*x^2 - 6*a*b + 2*a -
    b^2 + 2*b - 1)) * t ^ 4 + (-b^12*(2*a^2*b^2 - a^2*b - a*b^2 + 3*a*b*x^2 + 5*a*b - 3*a*x^2 - 2*a
    - b + 1)) * t ^ 5 + (a*b^13*(2*a^2*b^3 + 3*a*b^2*x^2 + a*b^2 + 3*b^2 - 5*b + 2)) * t ^ 6 +
    (-a*b^15*(2*a^2*b^3 + 3*a*b^2*x^2 + 2*a*b^2 - 3*a*b*x^2 + a*b - 2*b + 2)) * t ^ 7 +
    (-a^2*b^16*(2*a*b^3 - a*b^2 - 2*b^3 + 3*b^2*x^2 + b^2 - 3*b*x^2 + 2*b - 1)) * t ^ 8 +
    (a^2*b^18*(-a^2*b^3 + 2*a*b^3 + a*b^2*x^2 - 3*a*b^2 - a*b + 2*b^2 - b - 1)) * t ^ 9 +
    (-a^3*b^20*(-a*b^3 + 2*a*b^2 + b^2*x^2 - 4*b^2 - b*x^2 + 5*b - 1)) * t ^ 10 + (-a^3*b^22*(-a*b^2
    + 2*a*b + b*x^2 - 2*b - x^2 + 2)) * t ^ 11 + (-a^4*b^24*(a*b^2 - b^2 + 1)) * t ^ 12 +
    (a^4*b^26*(b - 1)*(a*b + 1)) * t ^ 13 + (a^5*b^28*(b - 1)) * t ^ 14

/-- The numerator `N_{34}`. -/
private def plN34 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b^4*(b^2 + 2*b*x^2 - 2*b + 1)) + (-b^6*(a*b^2 - a*b + b*x^2 + b + x^2 - 1)) * t + (-b^7*(a^2*b^3
    + 2*a*b^2*x^2 + 3*a*b^2 - a*b - b^2 + b*x^4 - 3*b*x^2 + 4*b + x^2 - 2)) * t ^ 2 + (-b^9*(a^2*b^2
    - a*b^2 + 5*a*b*x^2 + 2*a*b + b*x^2 - 2*b + 2)) * t ^ 3 + (-b^10*(a^2*b^2 + 2*a*b^2*x^2 -
    5*a*b^2 + a*b*x^2 + 6*a*b - 2*a + b*x^2 - 2*b + 1)) * t ^ 4 + (-b^12*(a^3*b^3 + 5*a^2*b^2*x^2 -
    2*a^2*b^2 + 2*a^2*b + 3*a*b*x^4 - 3*a*b*x^2 - 3*a*b + 3*a*x^2 + 2*a - b*x^2 + b - 1)) * t ^ 5 +
    (-a*b^13*(-2*a*b^3 + 3*a*b^2*x^2 - a*b^2 - b^2*x^2 + b^2 + 2*b*x^2 - 5*b + 2)) * t ^ 6 +
    (-a*b^15*(-2*a^2*b^3 + a^2*b^2 - 2*a*b^2 + 2*a*b*x^2 - 2*b*x^2 + 2*b - 2)) * t ^ 7 +
    (-a^2*b^16*(-a^2*b^4 + 3*a*b^3*x^2 - 6*a*b^3 + a*b^2 + 3*b^2*x^4 - 3*b^2*x^2 - 2*b^2 + 4*b*x^2 -
    2*b + 1)) * t ^ 8 + (a^2*b^18*(2*a^2*b^3 + a*b^2*x^2 + 2*a*b^2 + a*b + 2*b^2*x^2 - 2*b^2 + b*x^2
    + b + 1)) * t ^ 9 + (a^3*b^20*(a*b^3 + 2*a*b^2 + 2*b^2*x^2 - 2*b^2 - 2*b*x^2 + 5*b - 1)) * t ^
    10 + (-a^3*b^22*(-a^2*b^3 - a*b^2*x^2 - 2*a*b + b*x^4 - 3*b*x^2 + 2*b + x^2 - 2)) * t ^ 11 +
    (a^4*b^24*(a*b^2 + b*x^2 + 1)) * t ^ 12 + (a^4*b^26*(a*b + b*x^2 - b + 1)) * t ^ 13 +
    (a^5*b^28*(b*x^2 - b + 1)) * t ^ 14

/-- The numerator `N_{35}`. -/
private def plN35 {R : Type*} [CommRing R] (a b x t : R) : R :=
  (b^5*x*(a*b^2 + b*x^2 + 1)) + (b^7*x*(a*b + 2*b + x^2 - 1)) * t + (b^8*x*(a*b^2 - a*b + b*x^2 +
    x^2 - 2)) * t ^ 2 + (b^10*x*(3*a^2*b^2 + 3*a*b*x^2 + 4*a*b + 2)) * t ^ 3 + (b^11*x*(2*a^2*b^2 +
    a*b^2 + 3*a*b*x^2 + 2*a*b - 2*a + 1)) * t ^ 4 + (b^13*x*(2*a^2*b^2 + a^2*b + 3*a*b*x^2 - 3*a*b +
    3*a*x^2 + 2*a - b - 1)) * t ^ 5 + (a*b^14*x*(2*a^2*b^3 + 3*a*b^2*x^2 - b^2 - b + 2)) * t ^ 6 +
    (a*b^16*x*(-2*a*b^2 + 3*a*b*x^2 - 2*a*b - 2*b - 2)) * t ^ 7 + (a^2*b^17*x*(a*b^2 + 3*b^2*x^2 -
    2*b^2 + 3*b*x^2 + 1)) * t ^ 8 + (a^2*b^19*x*(-a^2*b^3 + a*b^2*x^2 - 6*a*b^2 - a*b - 2*b^2 - 3*b
    - 1)) * t ^ 9 + (a^3*b^21*x*(-2*a*b^2 - 2*b^2 + b*x^2 - 3*b + 1)) * t ^ 10 + (a^3*b^23*x*(b +
    1)*(-2*a*b + x^2 - 2)) * t ^ 11 + (-a^4*b^25*x*(a*b^2 + 2*b + 1)) * t ^ 12 + (-a^4*b^27*x*(a*b +
    b + 1)) * t ^ 13 + (-a^5*b^29*x*(b + 1)) * t ^ 14

/-- Part of the numerator `N_{45}`. -/
private def plN45a {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-b^5*(a*b^3 - a*b^2 + b^2*x^2 + 2*b^2 + 3*b*x^2 - 3*b + 1)) + (-b^7*(a^2*b^3 + 2*a*b^2*x^2 +
    3*a*b^2 - a*b + b*x^4 - b*x^2 + 2*b + x^2 - 1)) * t + (-b^8*(a^2*b^3 - 2*a*b^3 + 3*a*b^2*x^2 +
    4*a*b^2 - a*b + 2*b^2*x^2 - 4*b^2 + 2*b*x^4 - 6*b*x^2 + 6*b + x^2 - 2)) * t ^ 2 +
    (-b^10*(a^2*b^2 + 2*a*b^2*x^2 - 3*a*b^2 + 5*a*b*x^2 + 2*a*b + b^2 + 3*b*x^2 - 4*b + 2)) * t ^ 3
    + (-b^11*(a^3*b^4 + 5*a^2*b^3*x^2 - 2*a^2*b^3 + 2*a^2*b^2 + 2*a*b^3 + 3*a*b^2*x^4 + a*b^2*x^2 -
    9*a*b^2 - a*b*x^2 + 8*a*b - 2*a - b^2*x^2 + 2*b^2 + 2*b*x^2 - 3*b + 1)) * t ^ 4 +
    (-b^13*(7*a^2*b^2*x^2 - 5*a^2*b^2 + 2*a^2*b + 2*a*b^2*x^2 + a*b^2 + 6*a*b*x^4 - 4*a*b*x^2 -
    5*a*b + 3*a*x^2 + 2*a - b^2 - 2*b*x^2 + 2*b - 1)) * t ^ 5 + (-a*b^14*(-2*a^2*b^4 + a^2*b^3 -
    2*a*b^3 + 2*a*b^2*x^2 - b^3 - 4*b^2*x^2 + 6*b^2 + 4*b*x^2 - 7*b + 2)) * t ^ 6

/-- Part of the numerator `N_{45}`. -/
private def plN45b {R : Type*} [CommRing R] (a b x t : R) : R :=
  (-a*b^16*(-a^3*b^4 + 3*a^2*b^3*x^2 - 6*a^2*b^3 + a^2*b^2 + 3*a*b^2*x^4 - 3*a*b^2*x^2 - 3*a*b^2 +
    2*a*b*x^2 - 2*b^2 - 4*b*x^2 + 4*b - 2)) * t ^ 7 + (-a^2*b^17*(-2*a^2*b^4 + 2*a*b^4 + 3*a*b^3*x^2
    - 6*a*b^3 + a*b^2 + b^3*x^2 + 2*b^3 + 6*b^2*x^4 - 7*b^2*x^2 + 5*b*x^2 - 3*b + 1)) * t ^ 8 +
    (a^2*b^19*(a^2*b^4 + 2*a^2*b^3 + 2*a*b^3*x^2 + 2*a*b^2*x^2 + a*b^2 + a*b + 2*b^3 + 4*b^2*x^2 -
    3*b^2 + 2*b*x^2 + 1)) * t ^ 9 + (-a^3*b^21*(-a^2*b^4 - a*b^3*x^2 - 2*a*b^2 - 2*b^3 + b^2*x^4 -
    7*b^2*x^2 + 7*b^2 + 3*b*x^2 - 6*b + 1)) * t ^ 10 + (-a^3*b^23*(-a^2*b^3 - a*b^3 - 3*a*b^2*x^2 +
    2*a*b^2 - 2*a*b + b^2*x^2 - 2*b^2 + 2*b*x^4 - 6*b*x^2 + 4*b + x^2 - 2)) * t ^ 11 +
    (a^4*b^25*(a*b^2 + b^2*x^2 + 2*b*x^2 - b + 1)) * t ^ 12 + (a^4*b^27*(a*b^2*x^2 - a*b^2 + a*b +
    b^2 + 2*b*x^2 - 2*b + 1)) * t ^ 13 + (a^5*b^29*(b^2 + 2*b*x^2 - 2*b + 1)) * t ^ 14

/-- The numerator `N_{45}`. -/
private def plN45 {R : Type*} [CommRing R] (a b x t : R) : R :=
  plN45a a b x t + plN45b a b x t

/-- The numerators `N_{ij}` for `i < j ≤ 5`. -/
private def plNum {R : Type*} [CommRing R] (a b x t : R) : ℕ → ℕ → R
  | 0, 1 => plN01 a b x t
  | 0, 2 => plN02 a b x t
  | 0, 3 => plN03 a b x t
  | 0, 4 => plN04 a b x t
  | 0, 5 => plN05 a b x t
  | 1, 2 => plN12 a b x t
  | 1, 3 => plN13 a b x t
  | 1, 4 => plN14 a b x t
  | 1, 5 => plN15 a b x t
  | 2, 3 => plN23 a b x t
  | 2, 4 => plN24 a b x t
  | 2, 5 => plN25 a b x t
  | 3, 4 => plN34 a b x t
  | 3, 5 => plN35 a b x t
  | 4, 5 => plN45 a b x t
  | _, _ => 0

/-- The antisymmetric extension of `plNum`. -/
private def plNumA {R : Type*} [CommRing R] (a b x t : R) (i j : ℕ) : R :=
  if i < j then plNum a b x t i j else if j < i then -plNum a b x t j i else 0

/-- The initial Plucker coordinates `π_{ij}(0)`. -/
private def pl0 {R : Type*} [CommRing R] (a b x : R) (i j : ℕ) : R :=
  uInit a b x i * uInit a b x (j + 1) - uInit a b x j * uInit a b x (i + 1)

private theorem plN01_row {R : Type*} [CommRing R] (a b x t : R) :
    plN01 a b x t = denGen a b x (b * t) * pl0 a b x 0 1 +
      t * plN12 a b x t := by
  simp only [plN01, plN12, denGen, pl0, uInit]
  ring

private theorem plN02_row {R : Type*} [CommRing R] (a b x t : R) :
    plN02 a b x t = denGen a b x (b * t) * pl0 a b x 0 2 +
      t * plN13 a b x t := by
  simp only [plN02, plN13, denGen, pl0, uInit]
  ring

private theorem plN03_row {R : Type*} [CommRing R] (a b x t : R) :
    plN03 a b x t = denGen a b x (b * t) * pl0 a b x 0 3 +
      t * plN14 a b x t := by
  simp only [plN03, plN14, denGen, pl0, uInit]
  ring

private theorem plN04_row {R : Type*} [CommRing R] (a b x t : R) :
    plN04 a b x t = denGen a b x (b * t) * pl0 a b x 0 4 +
      t * plN15 a b x t := by
  simp only [plN04, plN15, denGen, pl0, uInit]
  ring

private theorem plN05_row {R : Type*} [CommRing R] (a b x t : R) :
    plN05 a b x t = denGen a b x (b * t) * pl0 a b x 0 5 +
      t * (-(b * (plN14 a b x t)) + x * b ^ 2 * (plN13 a b x t) -
        b ^ 3 * (plN12 a b x t) + a * b ^ 5 * (-plN01 a b x t)) := by
  simp only [plN01, plN05, plN12, plN13, plN14, denGen, pl0, uInit]
  ring

private theorem plN12_row {R : Type*} [CommRing R] (a b x t : R) :
    plN12 a b x t = denGen a b x (b * t) * pl0 a b x 1 2 +
      t * plN23 a b x t := by
  simp only [plN12, plN23, denGen, pl0, uInit]
  ring

private theorem plN13_row {R : Type*} [CommRing R] (a b x t : R) :
    plN13 a b x t = denGen a b x (b * t) * pl0 a b x 1 3 +
      t * plN24 a b x t := by
  simp only [plN13, plN24, denGen, pl0, uInit]
  ring

private theorem plN14_row {R : Type*} [CommRing R] (a b x t : R) :
    plN14 a b x t = denGen a b x (b * t) * pl0 a b x 1 4 +
      t * plN25 a b x t := by
  simp only [plN14, plN25, denGen, pl0, uInit]
  ring

private theorem plN15_row {R : Type*} [CommRing R] (a b x t : R) :
    plN15 a b x t = denGen a b x (b * t) * pl0 a b x 1 5 +
      t * (-(b * (plN24 a b x t)) + x * b ^ 2 * (plN23 a b x t) -
        b ^ 3 * (0) + a * b ^ 5 * (-plN02 a b x t)) := by
  simp only [plN02, plN15, plN23, plN24, denGen, pl0, uInit]
  ring

private theorem plN23_row {R : Type*} [CommRing R] (a b x t : R) :
    plN23 a b x t = denGen a b x (b * t) * pl0 a b x 2 3 +
      t * plN34 a b x t := by
  simp only [plN23, plN34, denGen, pl0, uInit]
  ring

private theorem plN24_row {R : Type*} [CommRing R] (a b x t : R) :
    plN24 a b x t = denGen a b x (b * t) * pl0 a b x 2 4 +
      t * plN35 a b x t := by
  simp only [plN24, plN35, denGen, pl0, uInit]
  ring

private theorem plN25_row {R : Type*} [CommRing R] (a b x t : R) :
    plN25 a b x t = denGen a b x (b * t) * pl0 a b x 2 5 +
      t * (-(b * (plN34 a b x t)) + x * b ^ 2 * (0) -
        b ^ 3 * (-plN23 a b x t) + a * b ^ 5 * (-plN03 a b x t)) := by
  simp only [plN03, plN23, plN25, plN34, denGen, pl0, uInit]
  ring

private theorem plN34_row {R : Type*} [CommRing R] (a b x t : R) :
    plN34 a b x t = denGen a b x (b * t) * pl0 a b x 3 4 +
      t * plN45 a b x t := by
  simp only [plN34, plN45, plN45a, plN45b, denGen, pl0, uInit]
  ring

private theorem plN35_row {R : Type*} [CommRing R] (a b x t : R) :
    plN35 a b x t = denGen a b x (b * t) * pl0 a b x 3 5 +
      t * (-(b * (0)) + x * b ^ 2 * (-plN34 a b x t) -
        b ^ 3 * (-plN24 a b x t) + a * b ^ 5 * (-plN04 a b x t)) := by
  simp only [plN04, plN24, plN34, plN35, denGen, pl0, uInit]
  ring

private theorem plN45_row {R : Type*} [CommRing R] (a b x t : R) :
    plN45 a b x t = denGen a b x (b * t) * pl0 a b x 4 5 +
      t * (-(b * (-plN45 a b x t)) + x * b ^ 2 * (-plN35 a b x t) -
        b ^ 3 * (-plN25 a b x t) + a * b ^ 5 * (-plN05 a b x t)) := by
  simp only [plN05, plN25, plN35, plN45, plN45a, plN45b, denGen, pl0, uInit]
  ring

/-- The certificate rows for `j ≤ 4`: `N_{ij} = D(b t) π_{ij}(0) + t N_{i+1, j+1}`. -/
private theorem plNum_shift {R : Type*} [CommRing R] (a b x t : R) {i j : ℕ} (hij : i < j)
    (hj : j ≤ 4) :
    plNum a b x t i j =
      denGen a b x (b * t) * pl0 a b x i j + t * plNum a b x t (i + 1) (j + 1) := by
  interval_cases j <;> interval_cases i
  · simpa only [plNum] using plN01_row a b x t
  · simpa only [plNum] using plN02_row a b x t
  · simpa only [plNum] using plN12_row a b x t
  · simpa only [plNum] using plN03_row a b x t
  · simpa only [plNum] using plN13_row a b x t
  · simpa only [plNum] using plN23_row a b x t
  · simpa only [plNum] using plN04_row a b x t
  · simpa only [plNum] using plN14_row a b x t
  · simpa only [plNum] using plN24_row a b x t
  · simpa only [plNum] using plN34_row a b x t

/-- The certificate rows for `j = 5`, from the recurrence of `u`. -/
private theorem plNum_five {R : Type*} [CommRing R] (a b x t : R) {i : ℕ} (hi : i < 5) :
    plNum a b x t i 5 = denGen a b x (b * t) * pl0 a b x i 5 +
      t * (-(b * plNumA a b x t (i + 1) 4) + x * b ^ 2 * plNumA a b x t (i + 1) 3 -
        b ^ 3 * plNumA a b x t (i + 1) 2 + a * b ^ 5 * plNumA a b x t (i + 1) 0) := by
  interval_cases i
  · simpa only [plNum, plNumA, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] using
      plN05_row a b x t
  · simpa only [plNum, plNumA, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] using
      plN15_row a b x t
  · simpa only [plNum, plNumA, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] using
      plN25_row a b x t
  · simpa only [plNum, plNumA, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] using
      plN35_row a b x t
  · simpa only [plNum, plNumA, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] using
      plN45_row a b x t

/-- The last certificate identity: `D(b t) - t N_{01} = (1 + c (b t)³) B(b t)`. -/
private theorem denGen_sub_plNum {R : Type*} [CommRing R] (a b x t : R) :
    denGen a b x (b * t) - t * plN01 a b x t =
      (1 + a * b ^ 2 * (b * t) ^ 3) * (1 - b * (b * t) ^ 2 - a * b ^ 2 * (b * t) ^ 4 -
        (a * b ^ 2) ^ 2 * (b * t) ^ 6) := by
  simp only [denGen, plN01]
  ring

private theorem plSeq_zero (a b x : ℝ) (hb : b ≠ 0) {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) :
    C (plSeq a b x i j 0) = pl0 (C a) (C b) (C x) i j := by
  rw [plSeq, zero_add, zero_add, uSeq_eq_uInit a b x hb (by lia),
    uSeq_eq_uInit a b x hb (by lia), uSeq_eq_uInit a b x hb (by lia),
    uSeq_eq_uInit a b x hb (by lia), pl0, map_sub, map_mul, map_mul, map_uInit, map_uInit,
    map_uInit, map_uInit]

/-- The error series `D(b t) Π_{ij} - N_{ij}`. -/
private def errSeries (a b x : ℝ) (p : ℕ × ℕ) : ℝ⟦X⟧ :=
  denGen (C a) (C b) (C x) (C b * X) * plSeries a b x p.1 p.2 - plNumA (C a) (C b) (C x) X p.1 p.2

private theorem errSeries_swap (a b x : ℝ) (i j : ℕ) :
    errSeries a b x (j, i) = -errSeries a b x (i, j) := by
  simp only [errSeries, plSeries_swap a b x i j, plNumA]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, ↓reduceIte, lt_asymm h]
    ring
  · simp only [lt_irrefl, ↓reduceIte]
    ring
  · simp only [h, ↓reduceIte, lt_asymm h]
    ring

private theorem errSeries_self (a b x : ℝ) (i : ℕ) : errSeries a b x (i, i) = 0 := by
  simp only [errSeries, plSeries_self, plNumA, lt_irrefl, ↓reduceIte, mul_zero, sub_zero]

private theorem errSeries_shift (a b x : ℝ) (hb : b ≠ 0) {i j : ℕ} (hij : i < j) (hj : j ≤ 4) :
    errSeries a b x (i, j) = X * errSeries a b x (i + 1, j + 1) := by
  have h1 := plSeries_shift a b x i j
  have h2 := plNum_shift (C a) (C b) (C x) X hij hj
  have h3 := plSeq_zero a b x hb (i := i) (j := j) (by lia) (by lia)
  have hA : plNumA (C a) (C b) (C x) X i j = plNum (C a) (C b) (C x) X i j := by
    simp [plNumA, hij]
  have hA' : plNumA (C a) (C b) (C x) X (i + 1) (j + 1) =
      plNum (C a) (C b) (C x) X (i + 1) (j + 1) := by
    simp [plNumA, hij]
  simp only [errSeries]
  rw [hA, hA']
  linear_combination denGen (C a) (C b) (C x) (C b * X) * h1 - h2 +
    denGen (C a) (C b) (C x) (C b * X) * h3

private theorem errSeries_five (a b x : ℝ) (hb : b ≠ 0) {i : ℕ} (hi : i < 5) :
    errSeries a b x (i, 5) = X * (-(C b * errSeries a b x (i + 1, 4)) +
      C (x * b ^ 2) * errSeries a b x (i + 1, 3) - C (b ^ 3) * errSeries a b x (i + 1, 2) +
      C (a * b ^ 5) * errSeries a b x (i + 1, 0)) := by
  have h1 := plSeries_shift a b x i 5
  have h6 := plSeries_add_six a b x hb (i + 1) 0
  have h2 := plNum_five (C a) (C b) (C x) X hi
  have h3 := plSeq_zero a b x hb (i := i) (j := 5) (by lia) le_rfl
  have hA : plNumA (C a) (C b) (C x) X i 5 = plNum (C a) (C b) (C x) X i 5 := by
    simp [plNumA, hi]
  simp only [zero_add, Nat.reduceAdd] at h1 h6
  simp only [errSeries, map_mul, map_pow] at h6 ⊢
  rw [hA]
  linear_combination denGen (C a) (C b) (C x) (C b * X) * h1 +
    X * denGen (C a) (C b) (C x) (C b * X) * h6 - h2 + denGen (C a) (C b) (C x) (C b * X) * h3

/-- A family of power series with `E_p = t L_p`, each `L_p` a linear combination of the family,
vanishes. -/
private theorem eq_zero_of_forall_eq_X_mul {ι : Type*} {S : Set ι} {E : ι → ℝ⟦X⟧}
    (h : ∀ p ∈ S, ∃ L ∈ Submodule.span ℝ (E '' S), E p = X * L) : ∀ p ∈ S, E p = 0 := by
  have key : ∀ n, ∀ p ∈ S, coeff n (E p) = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hp
      obtain ⟨L, -, hL⟩ := h p hp
      rw [hL, coeff_zero_X_mul]
    | succ n ih =>
      intro p hp
      obtain ⟨L, hLmem, hL⟩ := h p hp
      rw [hL, coeff_succ_X_mul]
      have hle : Submodule.span ℝ (E '' S) ≤ LinearMap.ker (coeff (R := ℝ) n) := by
        rw [Submodule.span_le]
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq
      exact hle hLmem
  intro p hp
  ext n
  rw [key n p hp, map_zero]

private theorem errSeries_eq_zero (a b x : ℝ) (hb : b ≠ 0) :
    errSeries a b x (0, 1) = 0 := by
  set S : Set (ℕ × ℕ) := {p | p.1 ≤ 5 ∧ p.2 ≤ 5}
  have hmem (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
      errSeries a b x (i, j) ∈ Submodule.span ℝ (errSeries a b x '' S) :=
    Submodule.subset_span ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  have hCmem (r : ℝ) (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
      C r * errSeries a b x (i, j) ∈ Submodule.span ℝ (errSeries a b x '' S) := by
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ r (hmem i j hi hj)
  have canon (i j : ℕ) (hij : i < j) (hj : j ≤ 5) :
      ∃ L ∈ Submodule.span ℝ (errSeries a b x '' S), errSeries a b x (i, j) = X * L := by
    rcases Nat.lt_or_ge j 5 with hj4 | hj5
    · exact ⟨_, hmem (i + 1) (j + 1) (by lia) (by lia), errSeries_shift a b x hb hij (by lia)⟩
    · obtain rfl : j = 5 := by lia
      refine ⟨_, ?_, errSeries_five a b x hb hij⟩
      exact add_mem (sub_mem (add_mem (neg_mem (hCmem _ _ _ (by lia) (by lia)))
        (hCmem _ _ _ (by lia) (by lia))) (hCmem _ _ _ (by lia) (by lia)))
        (hCmem _ _ _ (by lia) (by lia))
  refine eq_zero_of_forall_eq_X_mul (S := S) (fun p hp => ?_) (0, 1)
    (show (0, 1).1 ≤ 5 ∧ (0, 1).2 ≤ 5 from ⟨by norm_num, by norm_num⟩)
  obtain ⟨i, j⟩ := p
  obtain ⟨hi, hj⟩ : i ≤ 5 ∧ j ≤ 5 := hp
  rcases lt_trichotomy i j with h | rfl | h
  · exact canon i j h hj
  · exact ⟨0, zero_mem _, by rw [errSeries_self, mul_zero]⟩
  · obtain ⟨L, hL, hEL⟩ := canon j i h hi
    exact ⟨-L, neg_mem hL, by rw [errSeries_swap, hEL, mul_neg]⟩

/-- `b^{n+1} F_{n+1} = -π_{01}(n)`, from the two-row Schur identity. -/
private theorem mixedCorner_succ_mul (a b x : ℝ) (hb : b ≠ 0) (n : ℕ) :
    b ^ (n + 1) * mixedCorner a b x (n + 1) = -plSeq a b x 0 1 n := by
  have h0 : (mixedCornerSexticRev a b x).coeff 0 = b := by simp [mixedCornerSexticRev]
  rw [mixedCorner_eq_det_sexticRev, det_laurentSection_bandedSymbol_two _ (by rw [h0]; exact hb),
    h0]
  simp only [plSeq, uSeq, add_zero, show n + 1 + 1 = n + 2 from rfl]
  ring

/-- **The generating function of the transposed corner** (RealRooted issue #2157, comment of
2026-11-02). For `b ≠ 0`,
`Σ F_n(x) tⁿ = (1 + c t³) B / (A B² - b x² t³ (1 + c t³)³)`, `c = a b²`. The proof writes
`F_{n+1}` as a two-row minor of `1 / Q'`, follows the fifteen Plucker coordinates of
consecutive state vectors of the order-six recurrence (the exterior square of its companion
matrix), and certifies their generating functions by exact numerators. -/
theorem mixedCorner_gf (a b x : ℝ) (hb : b ≠ 0) :
    mk (mixedCorner a b x) * mixedCornerDen a b x = mixedCornerNum a b := by
  have hF : rescale b (mk (mixedCorner a b x)) = 1 - X * plSeries a b x 0 1 := by
    ext n
    rcases n with _ | n
    · simp [mixedCorner]
    · rw [coeff_rescale, coeff_mk, map_sub, coeff_one, coeff_succ_X_mul, plSeries, coeff_mk,
        ite_eq_right (by lia), zero_sub, mixedCorner_succ_mul a b x hb]
  have hE := errSeries_eq_zero a b x hb
  have hA : plNumA (C a) (C b) (C x) X 0 1 = plN01 (C a) (C b) (C x) X := by
    simp [plNumA, plNum]
  rw [errSeries, hA] at hE
  have hD : rescale b (mixedCornerDen a b x) = denGen (C a) (C b) (C x) (C b * X) := by
    simp only [mixedCornerDen, mixedCornerA, mixedCornerB, denGen, map_sub, map_add, map_mul,
      map_pow, map_one, rescale_X, rescale_C_eq]
  have hN := denGen_sub_plNum (C a) (C b) (C x) X
  refine rescale_injective_of_ne_zero hb ?_
  rw [map_mul, hF, hD]
  simp only [mixedCornerNum, mixedCornerB, map_sub, map_add, map_mul, map_pow, map_one,
    rescale_X, rescale_C_eq]
  linear_combination hN - X * hE

/-- **Positivity of the transposed corner** (RealRooted issue #2157, comment of 2026-11-02).
Let `a, b > 0` and suppose `R(w) = -a + w + w² + b w³` has the real roots `-r, -s, h` with
`h > 0`. Then `F_n(x) = det T_n(1 + z⁻² + b z² - a z⁻⁴ - x z⁻¹) > 0` for every real `x` and every
`n`. -/
theorem mixedCorner_pos {a b x r s h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hR : ∀ w : ℝ, -a + w + w ^ 2 + b * w ^ 3 = b * (w + r) * (w + s) * (w - h)) (n : ℕ) :
    0 < mixedCorner a b x n :=
  mixedCorner_pos_of_gf ha hb hh hR (mixedCorner_gf a b x hb.ne') n

end GeneratingFunction

/-! ### The transposed corner of the shifted sections -/

section TransposedCorner

/-- The sextic `z³ b₀(z) = -a + z² + z⁴ + b z⁶` of the mixed-sign seven-diagonal symbol
`b₀(z) = -a z⁻³ + z⁻¹ + z + b z³` (RealRooted issue #2157). Its sections are
`laurentSection (bandedSymbol _ 3) n`. -/
@[expose] def mixedSignSextic (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C (-a) + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 6

/-- The Laurent coefficients of `x - b₀(z)`, the symbol of the shifted sections
`x - T_n(b₀)`. -/
@[expose] def mixedSignShifted (a b x : ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then x else 0) - bandedSymbol (mixedSignSextic a b) 3 k

/-- The characteristic polynomial of `T_n(b₀)` at `x` is the section determinant of
`x - b₀(z)`. -/
theorem eval_charpoly_mixedSign (a b x : ℝ) (n : ℕ) :
    (laurentSection (bandedSymbol (mixedSignSextic a b) 3) n).charpoly.eval x =
      (laurentSection (mixedSignShifted a b x) n).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, laurentSection,
    mixedSignShifted, sub_eq_zero, Int.natCast_inj, Fin.val_inj]

private theorem mixedSignShifted_add_one (a b x : ℝ) (k : ℤ) :
    mixedSignShifted a b x (k + 1) = -bandedSymbol (mixedCornerSextic a b x) 4 k := by
  by_cases hk : k < -4
  · simp only [mixedSignShifted, bandedSymbol]
    rw [ite_eq_right (by lia), ite_eq_left (by lia), ite_eq_left (by lia)]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m - 4 := ⟨(k + 4).toNat, by lia⟩
    have e1 : ((m : ℤ) - 4 + 1 + ((3 : ℕ) : ℤ)).toNat = m := by lia
    have e2 : ((m : ℤ) - 4 + ((4 : ℕ) : ℤ)).toNat = m := by lia
    have e3 : ((m : ℤ) - 4 + 1 = 0) ↔ m = 3 := by lia
    have e4 : ¬((m : ℤ) - 4 + 1 < -((3 : ℕ) : ℤ)) := by lia
    have e5 : ¬((m : ℤ) - 4 < -((4 : ℕ) : ℤ)) := by lia
    simp only [mixedSignShifted, bandedSymbol, e1, e2, e3, e4, e5, ↓reduceIte, mixedSignSextic,
      mixedCornerSextic, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
    split_ifs <;> first | lia | ring

/-- **The transposed corner** (RealRooted issue #2157). The section of `z⁻¹ (x - b₀(z))`, the
transposed corner minor of the condensation for `x - T_n(b₀)`, is `(-1)ⁿ F_n(x)`. -/
theorem det_mixedSign_transposedCorner (a b x : ℝ) (n : ℕ) :
    (laurentSection (fun k => mixedSignShifted a b x (k + 1)) n).det =
      (-1) ^ n * mixedCorner a b x n := by
  have hM : laurentSection (fun k => mixedSignShifted a b x (k + 1)) n =
      -laurentSection (bandedSymbol (mixedCornerSextic a b x) 4) n := by
    ext i j
    rw [Matrix.neg_apply]
    exact mixedSignShifted_add_one a b x _
  rw [hM, Matrix.det_neg, Fintype.card_fin, mixedCorner]

/-- **The transposed corner has constant sign** (RealRooted issue #2157, comment of
2026-11-02). Let `a, b > 0` and suppose `R(w) = -a + w + w² + b w³` has the real roots
`-r, -s, h` with `h > 0`. Then `(-1)ⁿ det T_n(z⁻¹ (x - b₀(z))) > 0` for every real `x` and every
`n`, where `b₀(z) = -a z⁻³ + z⁻¹ + z + b z³`. -/
theorem mixedSign_transposedCorner_pos {a b x r s h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hR : ∀ w : ℝ, -a + w + w ^ 2 + b * w ^ 3 = b * (w + r) * (w + s) * (w - h)) (n : ℕ) :
    0 < (-1) ^ n * (laurentSection (fun k => mixedSignShifted a b x (k + 1)) n).det := by
  rw [det_mixedSign_transposedCorner, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
  exact mixedCorner_pos ha hb hh hR n

end TransposedCorner

end RealRooted.Toeplitz
