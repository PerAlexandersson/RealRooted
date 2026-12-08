/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.CombinatorialExamples.BigDescents132.Envelopes

/-!
# Boxes for big-descents polynomials

Exact fixed-scale interval certificates for the compact parameter range.

The thirteen boxes are checked by kernel reduction; their original rational bounds are retained.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

public section

namespace RealRooted.BigDescents132.Lee

open Complex Real

/-! ### 1. Extended Pure-`Int` Fixed-Scale Interval Operations (`ZIv`) & Soundness -/

/-- The negation of a fixed-scale interval. -/
def ZIv.neg (I : ZIv) : ZIv := ⟨-I.hi, -I.lo⟩

/-- An outward-rounded rational singleton at scale `S`. -/
def ZIv.constQ (S : ℕ) (num den : ℤ) : ZIv :=
  ⟨zDivLo (num * (S : ℤ)) den, zDivHi (num * (S : ℤ)) den⟩

/-- Outward-rounded division by an interval with positive endpoints. -/
def ZIv.divPos (S : ℕ) (I J : ZIv) : ZIv :=
  let lo := zDivLo (I.lo * (S : ℤ)) (if 0 ≤ I.lo then J.hi else J.lo)
  let hi := zDivHi (I.hi * (S : ℤ)) (if 0 ≤ I.hi then J.lo else J.hi)
  ⟨lo, hi⟩

private theorem isqrtBits_sq_le (n : ℕ) :
    ∀ (b acc : ℕ), acc * acc ≤ n → isqrtBits n b acc * isqrtBits n b acc ≤ n
  | 0, _, h => h
  | b + 1, acc, h => by
    unfold isqrtBits
    dsimp only
    split_ifs with hc
    · exact isqrtBits_sq_le n b (acc + 2 ^ b) hc
    · exact isqrtBits_sq_le n b acc h

/-- A fixed-scale lower bound for the nonnegative square root. -/
def zSqrtLo (S : ℕ) (x : ℤ) : ℤ :=
  if x ≤ 0 then 0 else (isqrtBits (x * (S : ℤ)).toNat 28 0 : ℤ)

/-- A fixed-scale upper bound for the nonnegative square root. -/
def zSqrtHi (S : ℕ) (x : ℤ) : ℤ :=
  if x ≤ 0 then 0
  else
    let n := (x * (S : ℤ)).toNat
    let r := isqrtBits n 28 0 + 1
    if n ≤ r * r then (r : ℤ) else (n : ℤ)

/-- An interval enclosing the square roots of nonnegative members. -/
def ZIv.sqrtPos (S : ℕ) (I : ZIv) : ZIv :=
  ⟨zSqrtLo S I.lo, zSqrtHi S I.hi⟩

/-- An interval enclosing a complex norm from real and imaginary intervals. -/
def ZIv.cNorm (S : ℕ) (Re Im : ZIv) : ZIv :=
  ((Re.sq S).add (Im.sq S)).sqrtPos S

theorem ZIv.mem_neg {S : ℕ} {I : ZIv} {x : ℝ} (hx : I.Mem S x) :
    I.neg.Mem S (-x) := by
  unfold ZIv.Mem ZIv.neg
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem ZIv.mem_constQ {S : ℕ} (hS : 0 < S) {num den : ℤ} (hden : 0 < den) :
    (ZIv.constQ S num den).Mem S ((num : ℝ) / (den : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold ZIv.Mem ZIv.constQ
  constructor
  · rw [div_le_iff₀ hSR]
    refine le_trans (zDivLo_le hden) ?_
    push_cast; rw [mul_div_right_comm]
  · rw [le_div_iff₀ hSR]
    refine le_trans ?_ (le_zDivHi hden)
    push_cast; rw [mul_div_right_comm]

theorem ZIv.mem_divPos {S : ℕ} (hS : 0 < S) {I J : ZIv} {x y : ℝ}
    (hJpos : 0 < J.lo) (hx : I.Mem S x) (hy : J.Mem S y) :
    (I.divPos S J).Mem S (x / y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hJloR : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJpos
  have hy_lo : (J.lo : ℝ) ≤ y * (S : ℝ) := (div_le_iff₀ hSR).mp hy.1
  have hy_hi : y * (S : ℝ) ≤ (J.hi : ℝ) := (le_div_iff₀ hSR).mp hy.2
  have hJhi_pos : 0 < J.hi := by
    have : (J.lo : ℝ) ≤ (J.hi : ℝ) := le_trans hy_lo hy_hi
    have hZ : J.lo ≤ J.hi := by exact_mod_cast this
    lia
  have hJhiR : (0 : ℝ) < (J.hi : ℝ) := by exact_mod_cast hJhi_pos
  have hy_pos : 0 < y := by nlinarith only [hy_lo, hJloR, hSR]
  have hx_lo : (I.lo : ℝ) ≤ x * (S : ℝ) := (div_le_iff₀ hSR).mp hx.1
  have hx_hi : x * (S : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hSR).mp hx.2
  unfold ZIv.Mem ZIv.divPos
  dsimp only
  constructor
  · rw [div_le_iff₀ hSR]
    split_ifs with h0
    · have h0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h0
      refine le_trans (zDivLo_le hJhi_pos) ?_
      rw [div_le_iff₀ hJhiR]; push_cast
      have hx0 : 0 ≤ x * (S : ℝ) := le_trans h0R hx_lo
      have h1 : (I.lo : ℝ) * (y * (S : ℝ)) ≤ (x * (S : ℝ)) * (J.hi : ℝ) :=
        mul_le_mul hx_lo hy_hi (mul_nonneg hy_pos.le hSR.le) hx0
      have hrew : x / y * (S : ℝ) * (J.hi : ℝ) = ((x * (S : ℝ)) * (J.hi : ℝ)) / y := by
        field_simp [hy_pos.ne']
      rw [hrew, le_div_iff₀ hy_pos]; linarith
    · have h0R : (I.lo : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      refine le_trans (zDivLo_le hJpos) ?_
      rw [div_le_iff₀ hJloR]; push_cast
      have h1 : (I.lo : ℝ) * (y * (S : ℝ)) ≤ (x * (S : ℝ)) * (J.lo : ℝ) := by
        have ha : (I.lo : ℝ) * (y * (S : ℝ)) ≤ (I.lo : ℝ) * (J.lo : ℝ) :=
          mul_le_mul_of_nonpos_left hy_lo h0R.le
        have hb : (I.lo : ℝ) * (J.lo : ℝ) ≤ (x * (S : ℝ)) * (J.lo : ℝ) :=
          mul_le_mul_of_nonneg_right hx_lo hJloR.le
        linarith
      have hrew : x / y * (S : ℝ) * (J.lo : ℝ) = ((x * (S : ℝ)) * (J.lo : ℝ)) / y := by
        field_simp [hy_pos.ne']
      rw [hrew, le_div_iff₀ hy_pos]; linarith
  · rw [le_div_iff₀ hSR]
    split_ifs with h0
    · have h0R : (0 : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast h0
      refine le_trans ?_ (le_zDivHi hJpos)
      rw [le_div_iff₀ hJloR]; push_cast
      have h1 : (x * (S : ℝ)) * (J.lo : ℝ) ≤ (I.hi : ℝ) * (y * (S : ℝ)) := by
        have ha : (x * (S : ℝ)) * (J.lo : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) :=
          mul_le_mul_of_nonneg_right hx_hi hJloR.le
        have hb : (I.hi : ℝ) * (J.lo : ℝ) ≤ (I.hi : ℝ) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hy_lo h0R
        linarith
      have hrew : x / y * (S : ℝ) * (J.lo : ℝ) = ((x * (S : ℝ)) * (J.lo : ℝ)) / y := by
        field_simp [hy_pos.ne']
      rw [hrew, div_le_iff₀ hy_pos]; linarith
    · have h0R : (I.hi : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      refine le_trans ?_ (le_zDivHi hJhi_pos)
      rw [le_div_iff₀ hJhiR]; push_cast
      have h1 : (x * (S : ℝ)) * (J.hi : ℝ) ≤ (I.hi : ℝ) * (y * (S : ℝ)) := by
        have ha : (x * (S : ℝ)) * (J.hi : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) :=
          mul_le_mul_of_nonneg_right hx_hi hJhiR.le
        have hb : (I.hi : ℝ) * (J.hi : ℝ) ≤ (I.hi : ℝ) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonpos_left hy_hi h0R.le
        linarith
      have hrew : x / y * (S : ℝ) * (J.hi : ℝ) = ((x * (S : ℝ)) * (J.hi : ℝ)) / y := by
        field_simp [hy_pos.ne']
      rw [hrew, div_le_iff₀ hy_pos]; linarith

theorem ZIv.mem_sqrtPos {S : ℕ} (hS : 0 < S) {I : ZIv} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : I.Mem S x) :
    (I.sqrtPos S).Mem S (Real.sqrt x) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hSR
  unfold ZIv.Mem ZIv.sqrtPos
  constructor
  · unfold zSqrtLo
    split_ifs with h0
    · simp only [Int.cast_zero, zero_div]; exact Real.sqrt_nonneg x
    · have hpos : 0 < I.lo * (S : ℤ) := mul_pos (lt_of_not_ge h0) (Int.natCast_pos.mpr hS)
      set n := (I.lo * (S : ℤ)).toNat
      set r := isqrtBits n 28 0
      have hr2 : r * r ≤ n := isqrtBits_sq_le n 28 0 (Nat.zero_le n)
      have hnZ : (n : ℤ) = I.lo * (S : ℤ) := Int.toNat_of_nonneg hpos.le
      have hrR : ((r : ℝ)) ^ 2 ≤ (I.lo : ℝ) * (S : ℝ) := by
        have h1 : ((r * r : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr2
        have h2 : (n : ℝ) = (I.lo : ℝ) * (S : ℝ) := by exact_mod_cast hnZ
        push_cast at h1; linarith
      have hsq : ((r : ℝ) / (S : ℝ)) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hx0, div_le_iff₀ hS2]
        have hxlo : (I.lo : ℝ) ≤ x * (S : ℝ) := (div_le_iff₀ hSR).mp hx.1
        nlinarith only [hrR, hxlo, hSR]
      have hnn : 0 ≤ ((r : ℤ) : ℝ) / (S : ℝ) := div_nonneg (by positivity) hSR.le
      simp only [Int.cast_natCast] at hnn ⊢
      nlinarith only [hsq, hnn, Real.sqrt_nonneg x]
  · unfold zSqrtHi
    split_ifs with h0
    · have hxle : x ≤ 0 := le_trans hx.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0)
      hSR.le)
      have hx_eq : x = 0 := le_antisymm hxle hx0
      rw [hx_eq, Real.sqrt_zero]; simp
    · have hpos : 0 < I.hi * (S : ℤ) := mul_pos (lt_of_not_ge h0) (Int.natCast_pos.mpr hS)
      set n := (I.hi * (S : ℤ)).toNat
      have hnZ : (n : ℤ) = I.hi * (S : ℤ) := Int.toNat_of_nonneg hpos.le
      have hn1 : 1 ≤ n := by lia
      set r := isqrtBits n 28 0 + 1
      have hhi_sq : (n : ℝ) ≤ ((if n ≤ r * r then (r : ℤ) else (n : ℤ) : ℤ) : ℝ) ^ 2 := by
        split_ifs with hc
        · have h1 : (n : ℝ) ≤ ((r * r : ℕ) : ℝ) := Nat.cast_le.mpr hc
          push_cast at h1 ⊢; linarith
        · have h1 : n ≤ n * n := Nat.le_mul_self n
          have h2 : (n : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr h1
          push_cast at h2 ⊢; linarith
      have hhi_nn : 0 ≤ ((if n ≤ r * r then (r : ℤ) else (n : ℤ) : ℤ) : ℝ) / (S : ℝ) := by
        split_ifs <;> positivity
      have hnR : (n : ℝ) = (I.hi : ℝ) * (S : ℝ) := by exact_mod_cast hnZ
      have hsq : (Real.sqrt x) ^ 2 ≤ (((if n ≤ r * r then (r : ℤ) else (n : ℤ) : ℤ) : ℝ) / (S : ℝ))
        ^ 2 := by
        rw [div_pow, Real.sq_sqrt hx0, le_div_iff₀ hS2]
        have hxhi : x * (S : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hSR).mp hx.2
        nlinarith only [hhi_sq, hnR, hxhi, hSR]
      nlinarith only [hsq, hhi_nn, Real.sqrt_nonneg x]

theorem ZIv.mem_scaleN {S : ℕ} (hS : 0 < S) {n : ℤ} (hn : 0 ≤ n) {I : ZIv} {x : ℝ} (hx : I.Mem S x)
  :
    (I.scaleQ n 1).Mem S ((n : ℝ) * x) := by
  have h := ZIv.mem_scaleQ hS hn (by norm_num : (0 : ℤ) < 1) hx
  simpa only [Int.cast_one, div_one] using h

theorem ZIv.mem_cNorm {S : ℕ} (hS : 0 < S) {Re Im : ZIv} {z : ℂ}
    (hre : Re.Mem S z.re) (him : Im.Mem S z.im) :
    (ZIv.cNorm S Re Im).Mem S ‖z‖ := by
  have hnorm_eq : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    have hsq : ‖z‖ ^ 2 = (Real.sqrt (z.re ^ 2 + z.im ^ 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]; ring
    nlinarith only [hsq, norm_nonneg z, Real.sqrt_nonneg (z.re ^ 2 + z.im ^ 2)]
  rw [hnorm_eq]
  exact ZIv.mem_sqrtPos hS (by positivity) (ZIv.mem_add (ZIv.mem_sq hS hre) (ZIv.mem_sq hS him))

theorem ZIv.mem_sqrt3 {S : ℕ} (hS : 0 < S) :
    ((ZIv.const S 3).sqrtPos S).Mem S (Real.sqrt 3) :=
  ZIv.mem_sqrtPos hS (by norm_num) (ZIv.mem_const hS 3)

theorem ZIv.mem_le_of_mul_le {S : ℕ} (hS : 0 < S) {I : ZIv} {x : ℝ} (hx : I.Mem S x)
    {num den : ℤ} (hden : 0 < den) (hchk : I.hi * den ≤ num * (S : ℤ)) :
    x ≤ (num : ℝ) / (den : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hR : (I.hi : ℝ) * (den : ℝ) ≤ (num : ℝ) * (S : ℝ) := by exact_mod_cast hchk
  have h1 : (I.hi : ℝ) / (S : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    rw [div_le_div_iff₀ hSR hdenR]; linarith
  exact le_trans hx.2 h1

theorem ZIv.ge_of_mul_le {S : ℕ} (hS : 0 < S) {I : ZIv} {x : ℝ} (hx : I.Mem S x)
    {num den : ℤ} (hden : 0 < den) (hchk : num * (S : ℤ) ≤ I.lo * den) :
    (num : ℝ) / (den : ℝ) ≤ x := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hR : (num : ℝ) * (S : ℝ) ≤ (I.lo : ℝ) * (den : ℝ) := by exact_mod_cast hchk
  have h1 : (num : ℝ) / (den : ℝ) ≤ (I.lo : ℝ) / (S : ℝ) := by
    rw [div_le_div_iff₀ hdenR hSR]; linarith
  exact le_trans h1 hx.1

/-! ### 2. Exact `V`-Free Real/Imaginary Identities for Negative-`σ` Box Evaluation (`a = -σ ≥ 0`)
-/

private theorem neg_delta_eq (a : ℝ) :
    fc a - ftau a - 1 / 2 = 3 / (4 * (fc a + ftau a + 1 / 2)) := by
  have hc2 := fc_sq a
  have hden : 0 < 4 * (fc a + ftau a + 1 / 2) := by linarith [fc_pos a, ftau_pos a]
  rw [eq_div_iff hden.ne']
  nlinarith only [hc2]

private theorem neg_dr_sub_eq {a : ℝ} (ha : 0 ≤ a) :
    fdr a - a = 2 * (fc a - ftau a - 1 / 2) / (fdr a + a) := by
  have hden : 0 < fdr a + a := by linarith [fdr_pos a]
  rw [eq_div_iff hden.ne']
  have hdr2 := fdr_sq a
  have htau : ftau a = 1 + a ^ 2 := rfl
  nlinarith only [hdr2, htau]

private theorem neg_kap_mul_sin {σ : ℝ} :
    let a := -σ
    let V := fsu a
    let Yre := V⁻¹ - a
    let Ysq := Yre ^ 2 + (fdc a) ^ 2
    let sR := fs σ * fR σ
    (fkap σ * (Real.sin (fth σ) : ℂ)).re = sR * fdc a * Yre / Ysq ∧
    (fkap σ * (Real.sin (fth σ) : ℂ)).im = -(sR * (fdc a) ^ 2) / Ysq := by
  intro a V Yre Ysq sR
  have hsu : fsu σ = V⁻¹ := by
    have h1 := fsu_neg a; rw [show -a = σ by dsimp only [a]; ring] at h1; exact h1
  have hdc_eq : fdc σ = fdc a := (fdc_neg σ).symm
  have hYre : (fY σ).re = Yre := by rw [fY_re, hsu]; dsimp only [Yre, a]; ring
  have hYim : (fY σ).im = fdc a := by rw [fY_im, hdc_eq]
  have hYsq : Complex.normSq (fY σ) = Ysq := by
    rw [Complex.normSq_apply, hYre, hYim]; dsimp only [Ysq]; ring
  have hprod : fkap σ * (Real.sin (fth σ) : ℂ) = ((sR * fdc a : ℝ) : ℂ) / fY σ := by
    rw [fkap_eq, sin_fth, hdc_eq]; push_cast
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hY_ne : fY σ ≠ 0 := fY_ne_zero σ
    dsimp only [sR]; push_cast; field_simp [hsu_ne, hY_ne]
  rw [hprod, div_eq_mul_inv]
  have hinv_re : (fY σ)⁻¹.re = Yre / Ysq := by rw [Complex.inv_re, hYre, hYsq]
  have hinv_im : (fY σ)⁻¹.im = -(fdc a) / Ysq := by rw [Complex.inv_im, hYim, hYsq]
  constructor
  · simp [Complex.mul_re, hinv_re]; ring
  · simp [Complex.mul_im, hinv_im]; ring

private theorem neg_T0_mul_sin {σ : ℝ} :
    let a := -σ
    let V := fsu a
    let Yre := V⁻¹ - a
    let Ysq := Yre ^ 2 + (fdc a) ^ 2
    let wre := -(3 / 2 + (fc a - ftau a - 1 / 2))
    let wim := -(a * fdc a)
    let yw_re := Yre * wre - fdc a * wim
    let yw_im := Yre * wim + fdc a * wre
    let sR := fs σ * fR σ
    let den := 3 * Real.sqrt (ftau a) * Ysq
    (fT0 σ * (Real.sin (fth σ) : ℂ)).re = -(sR * yw_im) / den ∧
    (fT0 σ * (Real.sin (fth σ) : ℂ)).im = -(sR * yw_re) / den := by
  intro a V Yre Ysq wre wim yw_re yw_im sR den
  have hsu : fsu σ = V⁻¹ := by
    have h1 := fsu_neg a; rw [show -a = σ by dsimp only [a]; ring] at h1; exact h1
  have hta : ftau σ = ftau a := (ftau_neg σ).symm
  have hca : fc σ = fc a := (fc_neg σ).symm
  have hdc_eq : fdc σ = fdc a := (fdc_neg σ).symm
  have hYre : (fY σ).re = Yre := by rw [fY_re, hsu]; dsimp only [Yre, a]; ring
  have hYim : (fY σ).im = fdc a := by rw [fY_im, hdc_eq]
  have hwre : (fw σ).re = wre := by
    have : (fw σ).re = σ ^ 2 - fc σ := by
      unfold fw; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [this, hca]; dsimp only [wre, a]; unfold ftau; ring
  have hwim : (fw σ).im = wim := by
    have : (fw σ).im = σ * fdc σ := by
      unfold fw; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    rw [this, hdc_eq]; dsimp only [wim, a]; ring
  have hYw_re : (fY σ * fw σ).re = yw_re := by rw [Complex.mul_re, hYre, hYim, hwre, hwim]
  have hYw_im : (fY σ * fw σ).im = yw_im := by rw [Complex.mul_im, hYre, hYim, hwre, hwim]
  have hYw_nsq : Complex.normSq (fY σ * fw σ) = 3 * (ftau a) ^ 2 * Ysq := by
    rw [map_mul, Complex.normSq_apply (fY σ), hYre, hYim, ← Complex.sq_norm (fw σ), fw_norm, hta]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp only [Ysq]; ring
  have hfs_su : (fs σ : ℂ) = 2 * (ftau a : ℂ) * (Real.sqrt (ftau a) : ℂ) * (fsu σ : ℂ) := by
    have h1 := fs_div_fsu σ; rw [hta] at h1
    have h2 : fs σ = 2 * ftau a * Real.sqrt (ftau a) * fsu σ := by
      field_simp [(fsu_pos σ).ne'] at h1 ⊢; linarith
    exact_mod_cast h2
  have hprod : fT0 σ * (Real.sin (fth σ) : ℂ) =
      (((sR * ftau a * Real.sqrt (ftau a) : ℝ) : ℂ)) / (Complex.I * (fY σ * fw σ)) := by
    unfold fT0; rw [sin_fth]
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hdc_ne : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
    have hY_ne : fY σ ≠ 0 := fY_ne_zero σ
    have hw_ne : fw σ ≠ 0 := fw_ne_zero σ
    have h1 : (fs σ : ℂ) ^ 2 = (fs σ : ℂ) * (2 * (ftau a : ℂ) * (Real.sqrt (ftau a) : ℂ) * (fsu σ :
      ℂ)) := by
      rw [sq, ← hfs_su]
    rw [h1]; dsimp only [sR]; push_cast
    field_simp [hsu_ne, hdc_ne, hY_ne, hw_ne, Complex.I_ne_zero]
  set Q := (fY σ * fw σ)⁻¹
  have hinv_re : Q.re = yw_re / (3 * (ftau a) ^ 2 * Ysq) := by
    dsimp only [Q]; rw [Complex.inv_re, hYw_re, hYw_nsq]
  have hinv_im : Q.im = -yw_im / (3 * (ftau a) ^ 2 * Ysq) := by
    dsimp only [Q]; rw [Complex.inv_im, hYw_im, hYw_nsq]
  have hprod2 : fT0 σ * (Real.sin (fth σ) : ℂ) =
      (((sR * ftau a * Real.sqrt (ftau a) : ℝ) : ℂ)) * (-Complex.I * Q) := by
    rw [hprod, div_eq_mul_inv, mul_inv, Complex.inv_I]
  rw [hprod2]
  have htau_ne : ftau a ≠ 0 := (ftau_pos a).ne'
  have hst_ne : Real.sqrt (ftau a) ≠ 0 := (Real.sqrt_pos.mpr (ftau_pos a)).ne'
  have hYsq_ne : Ysq ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (fdc_pos a))).ne'
  have hst2 : (Real.sqrt (ftau a)) ^ 2 = ftau a := Real.sq_sqrt (ftau_pos a).le
  constructor
  · simp [Complex.mul_re, hinv_im]; dsimp only [den]
    field_simp [htau_ne, hst_ne, hYsq_ne]; rw [hst2]
  · simp [Complex.mul_im, hinv_re]; dsimp only [den]
    field_simp [htau_ne, hst_ne, hYsq_ne]; rw [hst2]

private theorem neg_d3t_mul_sin_sq {σ : ℝ} :
    let a := -σ
    let V := fsu a
    let Yre := V⁻¹ - a
    let wre := -(3 / 2 + (fc a - ftau a - 1 / 2))
    let wim := -(a * fdc a)
    let Zcre := 1 + a / V
    let Zcim := fdc a / V
    let YZ_re := Yre * Zcre - fdc a * Zcim
    let YZ_im := Yre * Zcim + fdc a * Zcre
    let F_re := YZ_re * wre + YZ_im * wim
    let F_im := YZ_im * wre - YZ_re * wim
    let fac3 := fs σ * (fR σ) ^ 4 * fdc a
    let den3 := 24 * (ftau a) ^ 2
    let d3t := ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
      σ)
    (d3t * (Real.sin (fth σ) : ℂ) ^ 2).re = fac3 * F_im / den3 ∧
    (d3t * (Real.sin (fth σ) : ℂ) ^ 2).im = -(fac3 * F_re) / den3 := by
  intro a V Yre wre wim Zcre Zcim YZ_re YZ_im F_re F_im fac3 den3 d3t
  have hsu : fsu σ = V⁻¹ := by
    have h1 := fsu_neg a; rw [show -a = σ by dsimp only [a]; ring] at h1; exact h1
  have hta : ftau σ = ftau a := (ftau_neg σ).symm
  have hca : fc σ = fc a := (fc_neg σ).symm
  have hdc_eq : fdc σ = fdc a := (fdc_neg σ).symm
  have hYre : (fY σ).re = Yre := by rw [fY_re, hsu]; dsimp only [Yre, a]; ring
  have hYim : (fY σ).im = fdc a := by rw [fY_im, hdc_eq]
  have hwre : (fw σ).re = wre := by
    have : (fw σ).re = σ ^ 2 - fc σ := by
      unfold fw; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [this, hca]; dsimp only [wre, a]; unfold ftau; ring
  have hwim : (fw σ).im = wim := by
    have : (fw σ).im = σ * fdc σ := by
      unfold fw; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    rw [this, hdc_eq]; dsimp only [wim, a]; ring
  have hZre : (starRingEnd ℂ (fzcInv σ)).re = Zcre := by
    simp only [fzcInv, hsu, conj_re]; dsimp only [Zcre, a]; rw [div_eq_mul_inv]; ring
  have hZim : (starRingEnd ℂ (fzcInv σ)).im = Zcim := by
    simp only [fzcInv, hsu, hdc_eq, conj_im, neg_neg]; dsimp only [Zcim]; rw [div_eq_mul_inv]; ring
  have hZ_nsq : Complex.normSq (fzcInv σ) = (fR σ)⁻¹ ^ 2 := by
    rw [← Complex.sq_norm, show ‖fzcInv σ‖ = (fR σ)⁻¹ by unfold fR fzc; rw [norm_inv, inv_inv]]
  have hw_nsq : Complex.normSq (fw σ) = 3 * (ftau a) ^ 2 := by
    rw [← Complex.sq_norm, fw_norm, hta, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hinvZ : (fzcInv σ)⁻¹ = ((fR σ) ^ 2 : ℂ) * starRingEnd ℂ (fzcInv σ) := by
    rw [Complex.inv_def, hZ_nsq]; push_cast; field_simp [(fR_pos σ).ne']
  have hinvw : (fw σ)⁻¹ = ((3 * (ftau a) ^ 2 : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (fw σ) := by
    rw [Complex.inv_def, hw_nsq]; push_cast; ring
  have hprod : d3t * (Real.sin (fth σ) : ℂ) ^ 2 =
      -Complex.I * (((fac3 / den3 : ℝ) : ℂ) * (fY σ * starRingEnd ℂ (fzcInv σ) * starRingEnd ℂ (fw
        σ))) := by
    dsimp only [d3t]; rw [sin_fth, hdc_eq]
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hdc_ne : (fdc a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos a).ne'
    have hZ_ne : fzcInv σ ≠ 0 := fzcInv_ne_zero σ
    have hw_ne : fw σ ≠ 0 := fw_ne_zero σ
    have ht_ne : (ftau a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ftau_pos a).ne'
    have h1 : ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc a : ℂ) * fzcInv σ * fw
      σ) *
        ((fsu σ * fdc a * fR σ : ℝ) : ℂ) ^ 2 =
        (-Complex.I) * ((fs σ : ℂ) * (fR σ : ℂ) ^ 2 * (fdc a : ℂ) / 8) * fY σ * (fzcInv σ)⁻¹ * (fw
          σ)⁻¹ := by
      have hI : (-Complex.I : ℂ) = 1 / Complex.I := by rw [one_div, Complex.inv_I]
      rw [hI, inv_eq_one_div (fzcInv σ), inv_eq_one_div (fw σ)]; push_cast
      field_simp [hsu_ne, hdc_ne, hZ_ne, hw_ne, Complex.I_ne_zero]
    rw [h1, hinvZ, hinvw]; dsimp only [fac3, den3]; push_cast
    field_simp [ht_ne]; ring
  have hF_re : (fY σ * starRingEnd ℂ (fzcInv σ) * starRingEnd ℂ (fw σ)).re = F_re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hYre, hYim, hZre, hZim, hwre, hwim]
    dsimp only [F_re, YZ_re, YZ_im]; ring
  have hF_im : (fY σ * starRingEnd ℂ (fzcInv σ) * starRingEnd ℂ (fw σ)).im = F_im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hYre, hYim, hZre, hZim, hwre, hwim]
    dsimp only [F_im, YZ_re, YZ_im]; ring
  rw [hprod]
  constructor
  · simp [Complex.mul_re, hF_im]; ring
  · simp [Complex.mul_im, hF_re]; ring

private structure NegBoxCtx where
  a : ZIv
  tau : ZIv
  st : ZIv
  c : ZIv
  V : ZIv
  dr : ZIv
  dc : ZIv
  invV : ZIv
  den_d : ZIv
  delta : ZIv
  wre : ZIv
  wim : ZIv
  Yre : ZIv
  Ysq : ZIv
  aV : ZIv
  dcV : ZIv
  Rinv : ZIv
  R : ZIv
  sth : ZIv
  sth2 : ZIv
  s : ZIv
  sR : ZIv
  kRe_s : ZIv
  kIm_s : ZIv
  denT : ZIv
  TRe_s : ZIv
  TIm_s : ZIv
  den3 : ZIv
  Qs2 : ZIv
  r2inv : ZIv
  dc2 : ZIv
  denKB : ZIv
  KB2 : ZIv
  KAs2 : ZIv
  dr_plus_a : ZIv
  r1inv : ZIv

private def mkNegBoxCtx (S : ℕ) (B : FerrariZBox) : NegBoxCtx :=
  let a := B.sigIv; let tau := B.tauIv S; let st := tau.sqrtPos S
  let c := B.cIv; let V := B.suIv; let dr := B.drIv; let dc := B.dcIv
  let one := ZIv.const S 1
  let invV := one.divPos S V
  let den_d := ((c.add tau).add (ZIv.constQ S 1 2)).scaleQ 4 1
  let delta := (ZIv.const S 3).divPos S den_d
  let wre := ((ZIv.constQ S 3 2).add delta).neg
  let wim := (a.mul S dc).neg
  let Yre := invV.sub a; let Ysq := (Yre.sq S).add (dc.sq S)
  let aV := a.divPos S V; let dcV := dc.divPos S V
  let Rinv := ZIv.cNorm S (one.add aV) dcV; let R := one.divPos S Rinv
  let sth := (dc.mul S R).divPos S V; let sth2 := sth.sq S
  let s := one.add (invV.sq S); let sR := s.mul S R
  let kRe_s := ((sR.mul S dc).mul S Yre).divPos S Ysq
  let kIm_s := ((sR.mul S (dc.sq S)).neg).divPos S Ysq
  let yw_re := (Yre.mul S wre).sub (dc.mul S wim)
  let yw_im := (Yre.mul S wim).add (dc.mul S wre)
  let denT := (st.scaleQ 3 1).mul S Ysq
  let TRe_s := ((sR.mul S yw_im).neg).divPos S denT
  let TIm_s := ((sR.mul S yw_re).neg).divPos S denT
  let kRe_p := kRe_s.add sth
  let prod_re := (kRe_p.mul S TRe_s).sub (kIm_s.mul S TIm_s)
  let prod_im := (kRe_p.mul S TIm_s).add (kIm_s.mul S TRe_s)
  let d2Re_s2 := ((sth2.neg).sub ((kRe_s.mul S sth).scaleQ 4 1)).add prod_re
  let d2Im_s2 := prod_im.sub ((kIm_s.mul S sth).scaleQ 4 1)
  let d2n_s2 := ZIv.cNorm S d2Re_s2 d2Im_s2
  let Zcre := one.add aV
  let YZ_re := (Yre.mul S Zcre).sub (dc.mul S dcV)
  let YZ_im := (Yre.mul S dcV).add (dc.mul S Zcre)
  let F_re := (YZ_re.mul S wre).add (YZ_im.mul S wim)
  let F_im := (YZ_im.mul S wre).sub (YZ_re.mul S wim)
  let fac3 := (sR.mul S (R.sq S)).mul S (R.mul S dc)
  let den3 := (tau.sq S).scaleQ 24 1
  let d3tRe_s2 := (fac3.mul S F_im).divPos S den3
  let d3tIm_s2 := ((fac3.mul S F_re).neg).divPos S den3
  let d3Re_s2 := (((sth2.scaleQ 2 1).neg).sub ((kRe_s.mul S sth).scaleQ 2 1)).add d3tRe_s2
  let d3Im_s2 := d3tIm_s2.sub ((kIm_s.mul S sth).scaleQ 2 1)
  let d3n_s2 := ZIv.cNorm S d3Re_s2 d3Im_s2
  let Qs2 := ((d2n_s2.scaleQ 4 3).add d3n_s2).add (sth2.scaleQ 4 3)
  let r2inv := one.sub ((a.add dr).divPos S V)
  let dc2 := dc.sq S
  let denKB := (dc2.scaleQ 16 1).mul S r2inv
  let KB2 := (R.mul S Ysq).divPos S denKB
  let sd2 := ((dr.sub (a.scaleQ 2 1)).sq S).add dc2
  let KAs2 := (KB2.mul S sd2).divPos S dc2
  let dr_plus_a := dr.add a
  let dr_sub_a := (delta.scaleQ 2 1).divPos S dr_plus_a
  let r1inv := one.add (dr_sub_a.divPos S V)
  ⟨a, tau, st, c, V, dr, dc, invV, den_d, delta, wre, wim, Yre, Ysq, aV, dcV, Rinv, R,
   sth, sth2, s, sR, kRe_s, kIm_s, denT, TRe_s, TIm_s, den3, Qs2, r2inv, dc2, denKB,
   KB2, KAs2, dr_plus_a, r1inv⟩

/-- Certified pure-`Int` checker for negative-`σ` boxes evaluated at `a = -σ ≥ 0`. -/
def negBoxCheckZ (S : ℕ) (mode : ℕ) (A_lim Q_lim Q2_lim Q1_lim KA_lim KB_lim gl_lim gh_lim rl_lim
  rh_lim : ℤ)
    (B : FerrariZBox) : Bool :=
  let Sz : ℤ := (S : ℤ)
  let C := mkNegBoxCtx S B
  let okA :=
    if mode = 2 then
      let Ynorm := C.Ysq.sqrtPos S
      let sqrt3_iv := (ZIv.const S 3).sqrtPos S
      let td := C.tau.mul S C.delta
      let reN := (((((C.invV.sq S).scaleQ 3 1).add C.tau).sub
          (((C.a.mul S C.invV).scaleQ 6 1).mul S (((C.tau.scaleQ 2 1).add (ZIv.constQ S 5 2)).add
            C.delta))).sub
          (((C.tau.scaleQ 4 1).sub (ZIv.const S 2)).mul S td)).sub
          ((C.tau.scaleQ 4 1).add (C.delta.scaleQ 4 1)) |>.sub (ZIv.const S 9)
      let imN := C.dc.mul S (((C.invV.scaleQ 6 1).mul S ((ZIv.constQ S 3 2).add C.delta)).sub
          (C.a.mul S (((td.scaleQ 4 1).add (ZIv.const S 3)).add (C.delta.scaleQ 2 1))))
      let denA := ((C.dc.mul S Ynorm).scaleQ 2 1).mul S (sqrt3_iv.mul S C.tau)
      let t3n := (ZIv.cNorm S reN imN).divPos S denA
      let A_iv := (ZIv.const S 2).add (t3n.scaleQ 2 3)
      decide (0 < denA.lo) && decide (A_iv.hi * 100 ≤ A_lim * Sz)
    else
      let d1Re_s := (((C.sth.scaleQ 2 1).neg).sub (C.kRe_s.scaleQ 1 2)).add (C.TRe_s.scaleQ 3 2)
      let d1Im_s := (C.TIm_s.scaleQ 3 2).sub (C.kIm_s.scaleQ 1 2)
      let A_iv := ((ZIv.cNorm S d1Re_s d1Im_s).divPos S C.sth).scaleQ 4 3
      decide (A_iv.hi * 100 ≤ A_lim * Sz)
  let okQ :=
    if mode = 0 then
      let Q_iv := C.Qs2.divPos S C.sth2
      decide (0 < C.sth2.lo) && decide (Q_iv.hi * 10 ≤ Q_lim * Sz)
    else
      let rhs := (ZIv.constQ S Q2_lim 100).add (C.sth.scaleQ Q1_lim 100)
      decide (C.Qs2.hi ≤ rhs.lo)
  let okReal :=
    if mode = 0 then
      let KA2 := C.KAs2.mul S C.sth2
      let Rr1 := C.R.mul S C.r1inv
      decide (KA2.hi * 10000 ≤ KA_lim * KA_lim * Sz) &&
      decide (rl_lim * Sz ≤ Rr1.lo * 1000) &&
      decide (Rr1.hi * 1000 ≤ rh_lim * Sz)
    else
      let num_g := (((C.a.scaleQ 2 1).sub C.dr).scaleQ 2 1).add
        (C.invV.mul S ((((C.a.mul S C.dr).scaleQ 2 1).add (C.tau.scaleQ 2 1)).add (ZIv.const S 4)))
      let den_g := C.dc.mul S (C.Rinv.add C.r1inv)
      let gap_s := num_g.divPos S den_g
      decide (0 < den_g.lo) &&
      decide (C.KAs2.hi * 10000 ≤ KA_lim * KA_lim * Sz) &&
      decide (gl_lim * Sz ≤ gap_s.lo * 1000) &&
      decide (gap_s.hi * 1000 ≤ gh_lim * Sz)
  decide (0 < C.V.lo) && decide (0 < C.den_d.lo) && decide (0 < C.Ysq.lo) &&
  decide (0 < C.Rinv.lo) && decide (0 < C.sth.lo) && decide (0 < C.denT.lo) &&
  decide (0 < C.den3.lo) && decide (0 < C.denKB.lo) && decide (0 < C.dc2.lo) &&
  decide (0 < C.dr_plus_a.lo) &&
  decide (C.KB2.hi * 10000 ≤ KB_lim * KB_lim * Sz) &&
  okA && okQ && okReal

theorem negBoxCheckZ_sound {S : ℕ} (hS : 0 < S) {mode : ℕ}
    {A_lim Q_lim Q2_lim Q1_lim KA_lim KB_lim gl_lim gh_lim rl_lim rh_lim : ℤ}
    (hQ1_nn : 0 ≤ Q1_lim) (hKA_nn : 0 ≤ KA_lim) (hKB_nn : 0 ≤ KB_lim)
    {B : FerrariZBox} {σ : ℝ} (hσ_le : σ ≤ 0)
    (hB : B.Mem S (-σ))
    (hchk : negBoxCheckZ S mode A_lim Q_lim Q2_lim Q1_lim KA_lim KB_lim gl_lim gh_lim rl_lim rh_lim
      B = true) :
    fA σ ≤ (A_lim : ℝ) / 100 ∧
    fKB σ ≤ (KB_lim : ℝ) / 100 ∧
    (mode = 0 →
      fQ σ ≤ (Q_lim : ℝ) / 10 ∧
      fKA σ ≤ (KA_lim : ℝ) / 100 ∧
      (rl_lim : ℝ) / 1000 ≤ fR σ / fr1 σ ∧ fR σ / fr1 σ ≤ (rh_lim : ℝ) / 1000) ∧
    (mode ≠ 0 →
      fQ σ ≤ ((Q2_lim : ℝ) / 100) / (Real.sin (fth σ)) ^ 2 + ((Q1_lim : ℝ) / 100) / Real.sin (fth σ)
        ∧
      fKA σ ≤ ((KA_lim : ℝ) / 100) * Real.sin (fth σ) ∧
      ((gl_lim : ℝ) / 1000) * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ ∧
      1 - fR σ / fr1 σ ≤ ((gh_lim : ℝ) / 1000) * Real.sin (fth σ)) := by
  set a := -σ
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have hsu : fsu σ = (fsu a)⁻¹ := by
    have h1 := fsu_neg a; rw [show -a = σ by dsimp only [a]; ring] at h1; exact h1
  have hta : ftau σ = ftau a := (ftau_neg σ).symm
  have hca : fc σ = fc a := (fc_neg σ).symm
  have hdra : fdr σ = fdr a := (fdr_neg σ).symm
  have hdca : fdc σ = fdc a := (fdc_neg σ).symm
  have hsin_pos : 0 < Real.sin (fth σ) := sin_fth_pos σ
  have hV_pos : 0 < fsu a := fsu_pos a
  rcases hB with ⟨ma, mtau, mc, mV, mdr, mdc⟩
  set C := mkNegBoxCtx S B
  unfold negBoxCheckZ at hchk
  change (let Sz : ℤ := (S : ℤ); _) = true at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVlo, hden_d_lo⟩, hYsq_lo⟩, hRinv_lo⟩, hsth_lo⟩, hdenT_lo⟩,
    hden3_lo⟩, hdenKB_lo⟩, hdc2_lo⟩, hdrpa_lo⟩, hKB_chk⟩, hokA⟩, hokQ⟩, hokReal⟩
  have mst : C.st.Mem S (Real.sqrt (ftau a)) := ZIv.mem_sqrtPos hS (ftau_pos a).le mtau
  have mone : (ZIv.const S 1).Mem S (1 : ℝ) := by simpa using ZIv.mem_const hS 1
  have minvV : C.invV.Mem S (fsu a)⁻¹ := by
    simpa [C, mkNegBoxCtx, one_div] using ZIv.mem_divPos hS hVlo mone mV
  have mden_d : C.den_d.Mem S (4 * (fc a + ftau a + 1 / 2)) := by
    simpa [C, mkNegBoxCtx, div_one] using ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤ 4) (by norm_num
      : (0 : ℤ) < 1)
      (ZIv.mem_add (ZIv.mem_add mc mtau) (by
          simpa using
            ZIv.mem_constQ hS (num := 1) (by norm_num : (0 : ℤ) < 2)))
  have mdelta : C.delta.Mem S (fc a - ftau a - 1 / 2) := by
    rw [neg_delta_eq a]
    exact ZIv.mem_divPos hS hden_d_lo (by simpa using ZIv.mem_const hS 3) mden_d
  have mwre : C.wre.Mem S (-(3 / 2 + (fc a - ftau a - 1 / 2))) := by
    exact ZIv.mem_neg (ZIv.mem_add (by
        simpa using
          ZIv.mem_constQ hS (num := 3) (by norm_num : (0 : ℤ) < 2)) mdelta)
  have mwim : C.wim.Mem S (-(a * fdc a)) := ZIv.mem_neg (ZIv.mem_mul hS ma mdc)
  have mYre : C.Yre.Mem S ((fsu a)⁻¹ - a) := ZIv.mem_sub minvV ma
  have mYsq : C.Ysq.Mem S (((fsu a)⁻¹ - a) ^ 2 + (fdc a) ^ 2) := ZIv.mem_add (ZIv.mem_sq hS mYre)
    (ZIv.mem_sq hS mdc)
  have maV : C.aV.Mem S (a / fsu a) := ZIv.mem_divPos hS hVlo ma mV
  have mdcV : C.dcV.Mem S (fdc a / fsu a) := ZIv.mem_divPos hS hVlo mdc mV
  have mRinv : C.Rinv.Mem S (fR σ)⁻¹ := by
    set wR : ℂ := ((1 + a / fsu a : ℝ) : ℂ) + ((fdc a / fsu a : ℝ) : ℂ) * Complex.I
    have hwR_re : wR.re = 1 + a / fsu a := by
      dsimp only [wR]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    have hwR_im : wR.im = fdc a / fsu a := by
      dsimp only [wR]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    have hR_c : (fR σ)⁻¹ = ‖wR‖ := by
      have hsq : ((fR σ)⁻¹) ^ 2 = ‖wR‖ ^ 2 := by
        rw [fR_inv_sq, hsu, hdca, Complex.sq_norm, Complex.normSq_apply, hwR_re, hwR_im]
        dsimp only [a]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      nlinarith only [hsq, inv_pos.mpr (fR_pos σ), norm_nonneg wR]
    rw [hR_c]
    exact ZIv.mem_cNorm hS (by rw [hwR_re]; exact ZIv.mem_add mone maV) (by rw [hwR_im]; exact mdcV)
  have mR : C.R.Mem S (fR σ) := by
    have h1 : (1 : ℝ) / (fR σ)⁻¹ = fR σ := by rw [one_div, inv_inv]
    rw [← h1]; exact ZIv.mem_divPos hS hRinv_lo mone mRinv
  have msth : C.sth.Mem S (Real.sin (fth σ)) := by
    have h1 : Real.sin (fth σ) = fdc a * fR σ / fsu a := by
      rw [sin_fth, hsu, hdca, div_eq_mul_inv]; ring
    rw [h1]; exact ZIv.mem_divPos hS hVlo (ZIv.mem_mul hS mdc mR) mV
  have msth2 : C.sth2.Mem S ((Real.sin (fth σ)) ^ 2) := ZIv.mem_sq hS msth
  have ms : C.s.Mem S (fs σ) := by
    have h1 : fs σ = 1 + (fsu a)⁻¹ ^ 2 := by unfold fs fu; rw [hsu]
    rw [h1]; exact ZIv.mem_add mone (ZIv.mem_sq hS minvV)
  have msR : C.sR.Mem S (fs σ * fR σ) := ZIv.mem_mul hS ms mR
  have mkRe_s : C.kRe_s.Mem S (fkap σ * (Real.sin (fth σ) : ℂ)).re := by
    rw [(neg_kap_mul_sin (σ := σ)).1]
    exact ZIv.mem_divPos hS hYsq_lo (ZIv.mem_mul hS (ZIv.mem_mul hS msR mdc) mYre) mYsq
  have mkIm_s : C.kIm_s.Mem S (fkap σ * (Real.sin (fth σ) : ℂ)).im := by
    rw [(neg_kap_mul_sin (σ := σ)).2]
    exact ZIv.mem_divPos hS hYsq_lo (ZIv.mem_neg (ZIv.mem_mul hS msR (ZIv.mem_sq hS mdc))) mYsq
  have myw_re := ZIv.mem_sub (ZIv.mem_mul hS mYre mwre) (ZIv.mem_mul hS mdc mwim)
  have myw_im := ZIv.mem_add (ZIv.mem_mul hS mYre mwim) (ZIv.mem_mul hS mdc mwre)
  have mdenT : C.denT.Mem S (3 * Real.sqrt (ftau a) * (((fsu a)⁻¹ - a) ^ 2 + (fdc a) ^ 2)) :=
    ZIv.mem_mul hS (by
      simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using
        ZIv.mem_scaleN hS (n := 3) (by norm_num) mst) mYsq
  have mTRe_s : C.TRe_s.Mem S (fT0 σ * (Real.sin (fth σ) : ℂ)).re := by
    rw [(neg_T0_mul_sin (σ := σ)).1]
    exact ZIv.mem_divPos hS hdenT_lo (ZIv.mem_neg (ZIv.mem_mul hS msR myw_im)) mdenT
  have mTIm_s : C.TIm_s.Mem S (fT0 σ * (Real.sin (fth σ) : ℂ)).im := by
    rw [(neg_T0_mul_sin (σ := σ)).2]
    exact ZIv.mem_divPos hS hdenT_lo (ZIv.mem_neg (ZIv.mem_mul hS msR myw_re)) mdenT
  -- Bound fA σ ≤ A_lim / 100
  have hfA_le : fA σ ≤ (4 / 3 : ℝ) * ‖fd1 σ‖ := by
    unfold fA; split_ifs
    · exact le_rfl
    · nlinarith [norm_nonneg (fd1 σ)]
  have hfA : fA σ ≤ (A_lim : ℝ) / 100 := by
    by_cases hm2 : mode = 2
    · simp only [hm2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokA
      rcases hokA with ⟨hdenA_lo, hA_chk⟩
      have mYnorm : (C.Ysq.sqrtPos S).Mem S ‖fY σ‖ := by
        have h1 : ‖fY σ‖ = Real.sqrt (((fsu a)⁻¹ - a) ^ 2 + (fdc a) ^ 2) := by
          have hsq : ‖fY σ‖ ^ 2 = (Real.sqrt (((fsu a)⁻¹ - a) ^ 2 + (fdc a) ^ 2)) ^ 2 := by
            rw [fY_norm_sq, hsu, hdca, Real.sq_sqrt (by positivity)]; dsimp only [a]; ring
          nlinarith only [hsq, fY_norm_pos σ, Real.sqrt_nonneg (((fsu a)⁻¹ - a) ^ 2 + (fdc a) ^ 2)]
        rw [h1]; exact ZIv.mem_sqrtPos hS (by positivity) mYsq
      have mtd := ZIv.mem_mul hS mtau mdelta
      set reN : ℝ := 3 * (fsu σ) ^ 2 + 6 * σ * fsu σ * (ftau σ + fc σ + 2) +
          4 * (ftau σ) ^ 2 * (ftau σ - fc σ) + 2 * ftau σ * fc σ - 4 * fc σ - 7
      set imN : ℝ := fdc σ * (4 * σ * ftau σ * (fc σ - ftau σ - 1) + 2 * σ * (fc σ + 1) +
          6 * fsu σ * (fc σ - ftau σ + 1))
      have hreN_eq : reN = (3 * (fsu a)⁻¹ ^ 2 + ftau a -
          6 * (a * (fsu a)⁻¹) * (2 * ftau a + 5 / 2 + (fc a - ftau a - 1 / 2)) -
          (4 * ftau a - 2) * (ftau a * (fc a - ftau a - 1 / 2)) -
          (4 * ftau a + 4 * (fc a - ftau a - 1 / 2))) - 9 := by
        dsimp only [reN]; rw [hsu, hta, hca]; dsimp only [a]; ring
      have himN_eq : imN = fdc a * (6 * (fsu a)⁻¹ * (3 / 2 + (fc a - ftau a - 1 / 2)) -
          a * (4 * (ftau a * (fc a - ftau a - 1 / 2)) + 3 + 2 * (fc a - ftau a - 1 / 2))) := by
        dsimp only [imN]; rw [hsu, hta, hca, hdca]; dsimp only [a]; ring
      have mreN := ZIv.mem_sub (ZIv.mem_sub (ZIv.mem_sub (ZIv.mem_sub
          (ZIv.mem_add (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleN hS (n := 3) (by norm_num) (ZIv.mem_sq hS minvV)) mtau)
          (ZIv.mem_mul hS (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleN hS (n := 6) (by norm_num) (ZIv.mem_mul hS ma minvV))
            (ZIv.mem_add (ZIv.mem_add (by
                simpa only [Int.cast_ofNat] using
                  ZIv.mem_scaleN hS (n := 2) (by norm_num) mtau)
              (by
                  simpa only [Int.cast_ofNat] using
                    ZIv.mem_constQ hS (num := 5) (by norm_num : (0 : ℤ) < 2))) mdelta)))
          (ZIv.mem_mul hS (ZIv.mem_sub (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleN hS (n := 4) (by norm_num) mtau)
            (by simpa only [Int.cast_ofNat] using ZIv.mem_const hS 2)) mtd))
          (ZIv.mem_add (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleN hS (n := 4) (by norm_num) mtau)
            (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 4) (by norm_num) mdelta)))
          (by simpa only [Int.cast_ofNat] using ZIv.mem_const hS 9)
      rw [← hreN_eq] at mreN
      have mimN := ZIv.mem_mul hS mdc (ZIv.mem_sub
          (ZIv.mem_mul hS (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleN hS (n := 6) (by norm_num) minvV)
            (ZIv.mem_add (by
                simpa only [Int.cast_ofNat] using
                  ZIv.mem_constQ hS (num := 3) (by norm_num : (0 : ℤ) < 2)) mdelta))
          (ZIv.mem_mul hS ma (ZIv.mem_add (ZIv.mem_add
            (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 4) (by norm_num) mtd)
            (by simpa only [Int.cast_ofNat] using ZIv.mem_const hS 3))
            (by
                simpa only [Int.cast_ofNat] using
                  ZIv.mem_scaleN hS (n := 2) (by norm_num) mdelta))))
      rw [← himN_eq] at mimN
      have mdenA := ZIv.mem_mul hS
          (by
              simpa using
                ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤ 2) (by norm_num : (0 : ℤ) < 1)
                  (ZIv.mem_mul hS mdc mYnorm))
          (ZIv.mem_mul hS (ZIv.mem_sqrt3 hS) mtau)
      have hdenA_eq : ‖2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ‖ =
          2 * (fdc a * ‖fY σ‖) * (Real.sqrt 3 * ftau a) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fdc_pos σ), fw_norm, hdca, hta]; ring
      rw [← hdenA_eq] at mdenA
      have hri_re : ((reN : ℂ) + (imN : ℂ) * Complex.I).re = reN := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]; ring
      have hri_im : ((reN : ℂ) + (imN : ℂ) * Complex.I).im = imN := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.ofReal_re, Complex.I_im]; ring
      have mRI := ZIv.mem_cNorm hS (z := (reN : ℂ) + (imN : ℂ) * Complex.I)
        (by rw [hri_re]; exact mreN) (by rw [hri_im]; exact mimN)
      have mt3n := ZIv.mem_divPos hS hdenA_lo mRI mdenA
      have ht3_eq : ‖3 * fT0 σ - fkap σ - 1‖ = ‖(reN : ℂ) + (imN : ℂ) * Complex.I‖ /
          ‖2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ‖ := by
        have hid := three_fT0_sub_fkap_sub_one σ
        have hden_ne : ‖2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ‖ ≠ 0 := by
          rw [hdenA_eq]; have := fdc_pos a; have := fY_norm_pos σ; have := ftau_pos a
          have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); positivity
        rw [eq_div_iff hden_ne, ← norm_mul, hid]
      rw [← ht3_eq] at mt3n
      have mA := ZIv.mem_add (by simpa using ZIv.mem_const hS 2)
        (by
            simpa using
              ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤ 2) (by norm_num : (0 : ℤ) < 3) mt3n)
      have hA_tri : fA σ ≤ 2 + (2 / 3 : ℝ) * ‖3 * fT0 σ - fkap σ - 1‖ := by
        have hfd1 : fd1 σ = -(3 / 2 : ℂ) + (1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1) := by
          rw [fd1_eq_T0]; ring
        have htri : ‖fd1 σ‖ ≤ 3 / 2 + (1 / 2 : ℝ) * ‖3 * fT0 σ - fkap σ - 1‖ := by
          rw [hfd1]
          calc ‖-(3 / 2 : ℂ) + (1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1)‖
              ≤ ‖-(3 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1)‖ := norm_add_le _ _
            _ = 3 / 2 + (1 / 2 : ℝ) * ‖3 * fT0 σ - fkap σ - 1‖ := by
              rw [norm_neg, norm_mul]; norm_num
        linarith
      exact le_trans hA_tri (ZIv.mem_le_of_mul_le hS mA (by norm_num : (0 : ℤ) < 100) hA_chk)
    · simp only [hm2, ↓reduceIte, decide_eq_true_eq] at hokA
      have hd1_s : fd1 σ * (Real.sin (fth σ) : ℂ) =
          -(2 * (Real.sin (fth σ) : ℂ)) - (((1 / 2 : ℝ) : ℂ)) * (fkap σ * (Real.sin (fth σ) : ℂ)) +
          (((3 / 2 : ℝ) : ℂ)) * (fT0 σ * (Real.sin (fth σ) : ℂ)) := by
            rw [fd1_eq_T0]; push_cast; ring
      have md1Re := ZIv.mem_add (ZIv.mem_sub
          (ZIv.mem_neg (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleN hS (n := 2) (by norm_num) msth))
          (by
              simpa only [Int.cast_one, Int.cast_ofNat] using
                ZIv.mem_scaleQ hS (num := 1) (den := 2) (by norm_num) (by norm_num) mkRe_s))
          (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleQ hS (num := 3) (den := 2) (by norm_num) (by norm_num) mTRe_s)
      have hre1 : (fd1 σ * (Real.sin (fth σ) : ℂ)).re =
          -(2 * Real.sin (fth σ)) - (1 / 2 : ℝ) * (fkap σ * (Real.sin (fth σ) : ℂ)).re +
          (3 / 2 : ℝ) * (fT0 σ * (Real.sin (fth σ) : ℂ)).re := by
        rw [hd1_s]; simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
      rw [← hre1] at md1Re
      have md1Im := ZIv.mem_sub
          (by
              simpa only [Int.cast_ofNat] using
                ZIv.mem_scaleQ hS (num := 3) (den := 2) (by norm_num) (by norm_num) mTIm_s)
          (by
              simpa only [Int.cast_one, Int.cast_ofNat] using
                ZIv.mem_scaleQ hS (num := 1) (den := 2) (by norm_num) (by norm_num) mkIm_s)
      have him1 : (fd1 σ * (Real.sin (fth σ) : ℂ)).im =
          (3 / 2 : ℝ) * (fT0 σ * (Real.sin (fth σ) : ℂ)).im -
          (1 / 2 : ℝ) * (fkap σ * (Real.sin (fth σ) : ℂ)).im := by
        rw [hd1_s]; simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
      rw [← him1] at md1Im
      have mA := ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤ 4) (by norm_num : (0 : ℤ) < 3)
          (ZIv.mem_divPos hS hsth_lo (ZIv.mem_cNorm hS md1Re md1Im) msth)
      have hnorm : ((4 : ℝ) / (3 : ℝ)) * (‖fd1 σ * (Real.sin (fth σ) : ℂ)‖ / Real.sin (fth σ)) =
          (4 / 3 : ℝ) * ‖fd1 σ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos,
          mul_div_cancel_right₀ _ hsin_pos.ne']
      simp only [Int.cast_ofNat] at mA; rw [hnorm] at mA
      exact le_trans hfA_le (ZIv.mem_le_of_mul_le hS mA (by norm_num : (0 : ℤ) < 100) hokA)
  -- Bound Q * sin² θ
  have mkRe_p := ZIv.mem_add mkRe_s msth
  have mprod_re := ZIv.mem_sub (ZIv.mem_mul hS mkRe_p mTRe_s) (ZIv.mem_mul hS mkIm_s mTIm_s)
  have mprod_im := ZIv.mem_add (ZIv.mem_mul hS mkRe_p mTIm_s) (ZIv.mem_mul hS mkIm_s mTRe_s)
  have hd2_s2 : fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2 =
      -(((Real.sin (fth σ)) ^ 2 : ℝ) : ℂ) - 4 * ((fkap σ * (Real.sin (fth σ) : ℂ)) * (Real.sin (fth
        σ) : ℂ)) +
      (fkap σ * (Real.sin (fth σ) : ℂ) + (Real.sin (fth σ) : ℂ)) * (fT0 σ * (Real.sin (fth σ) : ℂ))
        := by
    rw [fd2_eq_T0]; push_cast; ring
  have md2Re := ZIv.mem_add (ZIv.mem_sub (ZIv.mem_neg msth2)
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 4) (by norm_num) (ZIv.mem_mul hS mkRe_s msth)))
      mprod_re
  have hre2 : (fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2).re =
      -((Real.sin (fth σ)) ^ 2) - 4 * ((fkap σ * (Real.sin (fth σ) : ℂ)).re * Real.sin (fth σ)) +
      (((fkap σ * (Real.sin (fth σ) : ℂ)).re + Real.sin (fth σ)) * (fT0 σ * (Real.sin (fth σ) :
        ℂ)).re -
        (fkap σ * (Real.sin (fth σ) : ℂ)).im * (fT0 σ * (Real.sin (fth σ) : ℂ)).im) := by
    rw [hd2_s2]; simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat];
        ring
  rw [← hre2] at md2Re
  have md2Im := ZIv.mem_sub mprod_im
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 4) (by norm_num) (ZIv.mem_mul hS mkIm_s msth))
  have him2 : (fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2).im =
      (((fkap σ * (Real.sin (fth σ) : ℂ)).re + Real.sin (fth σ)) * (fT0 σ * (Real.sin (fth σ) :
        ℂ)).im +
        (fkap σ * (Real.sin (fth σ) : ℂ)).im * (fT0 σ * (Real.sin (fth σ) : ℂ)).re) -
      4 * ((fkap σ * (Real.sin (fth σ) : ℂ)).im * Real.sin (fth σ)) := by
    rw [hd2_s2]; simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat];
        ring
  rw [← him2] at md2Im
  have md2n := ZIv.mem_cNorm hS md2Re md2Im
  have mZcre := ZIv.mem_add mone maV
  have mYZ_re := ZIv.mem_sub (ZIv.mem_mul hS mYre mZcre) (ZIv.mem_mul hS mdc mdcV)
  have mYZ_im := ZIv.mem_add (ZIv.mem_mul hS mYre mdcV) (ZIv.mem_mul hS mdc mZcre)
  have mF_re := ZIv.mem_add (ZIv.mem_mul hS mYZ_re mwre) (ZIv.mem_mul hS mYZ_im mwim)
  have mF_im := ZIv.mem_sub (ZIv.mem_mul hS mYZ_im mwre) (ZIv.mem_mul hS mYZ_re mwim)
  have mfac3 := ZIv.mem_mul hS (ZIv.mem_mul hS msR (ZIv.mem_sq hS mR)) (ZIv.mem_mul hS mR mdc)
  have hfac3_eq : fs σ * fR σ * (fR σ) ^ 2 * (fR σ * fdc a) = fs σ * (fR σ) ^ 4 * fdc a := by ring
  rw [hfac3_eq] at mfac3
  have mden3 : C.den3.Mem S (24 * (ftau a) ^ 2) := by
    simpa [C, mkNegBoxCtx] using ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤ 24) (by norm_num : (0 :
      ℤ) < 1) (ZIv.mem_sq hS mtau)
  set d3t := ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw σ)
  have md3tRe := ZIv.mem_divPos hS hden3_lo (ZIv.mem_mul hS mfac3 mF_im) mden3
  rw [← (neg_d3t_mul_sin_sq (σ := σ)).1] at md3tRe
  have md3tIm := ZIv.mem_divPos hS hden3_lo (ZIv.mem_neg (ZIv.mem_mul hS mfac3 mF_re)) mden3
  rw [← (neg_d3t_mul_sin_sq (σ := σ)).2] at md3tIm
  have hd3_s2 : (fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2 =
      -(2 * (((Real.sin (fth σ)) ^ 2 : ℝ) : ℂ)) - 2 * ((fkap σ * (Real.sin (fth σ) : ℂ)) * (Real.sin
        (fth σ) : ℂ)) +
      d3t * (Real.sin (fth σ) : ℂ) ^ 2 := by rw [fd3_div_fkap_eq]; push_cast; ring
  have md3Re := ZIv.mem_add (ZIv.mem_sub
      (ZIv.mem_neg (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 2) (by norm_num) msth2))
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 2) (by norm_num) (ZIv.mem_mul hS mkRe_s msth)))
      md3tRe
  have hre3 : ((fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2).re =
      -(2 * (Real.sin (fth σ)) ^ 2) - 2 * ((fkap σ * (Real.sin (fth σ) : ℂ)).re * Real.sin (fth σ))
        +
      (d3t * (Real.sin (fth σ) : ℂ) ^ 2).re := by
    rw [hd3_s2]; simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  rw [← hre3] at md3Re
  have md3Im := ZIv.mem_sub md3tIm
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 2) (by norm_num) (ZIv.mem_mul hS mkIm_s msth))
  have him3 : ((fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2).im =
      (d3t * (Real.sin (fth σ) : ℂ) ^ 2).im -
      2 * ((fkap σ * (Real.sin (fth σ) : ℂ)).im * Real.sin (fth σ)) := by
    rw [hd3_s2]; simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  rw [← him3] at md3Im
  have md3n := ZIv.mem_cNorm hS md3Re md3Im
  have hQ_s2_le : fQ σ * (Real.sin (fth σ)) ^ 2 ≤
      (4 / 3 : ℝ) * ‖fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2‖ +
      ‖(fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2‖ + (4 / 3 : ℝ) * (Real.sin (fth σ)) ^ 2 := by
    have h1 : fQ σ ≤ (4 / 3 : ℝ) * ‖fd2 σ‖ + ‖fd3 σ‖ / ‖fkap σ‖ + 4 / 3 := by
      unfold fQ; split_ifs
      · exact le_rfl
      · have h2 := norm_nonneg (fd2 σ)
        have h3 : 0 ≤ ‖fd3 σ‖ / ‖fkap σ‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
        have h4 : ‖fd3 σ‖ / (2 * ‖fkap σ‖) = (1 / 2 : ℝ) * (‖fd3 σ‖ / ‖fkap σ‖) := by ring
        linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin (fth σ)))
    have hn2 : ‖fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2‖ = ‖fd2 σ‖ * (Real.sin (fth σ)) ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos]
    have hn3 : ‖(fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2‖ = ‖fd3 σ‖ / ‖fkap σ‖ * (Real.sin (fth
      σ)) ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos]
    linarith
  have mQs2 : C.Qs2.Mem S ((4 / 3 : ℝ) * ‖fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2‖ +
      ‖(fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2‖ + (4 / 3 : ℝ) * (Real.sin (fth σ)) ^ 2) := by
    refine ZIv.mem_add (ZIv.mem_add ?_ md3n) ?_
    · simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤
      4) (by norm_num : (0 : ℤ) < 3) md2n
    · simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleQ hS (by norm_num : (0 : ℤ) ≤
      4) (by norm_num : (0 : ℤ) < 3) msth2
  -- Real-cut quantities KB², (KA/sin)², r1inv
  have mr2inv : C.r2inv.Mem S (1 + fsu σ * (σ - fdr σ)) := by
    have h1 : 1 + fsu σ * (σ - fdr σ) = 1 - (a + fdr a) / fsu a := by
      rw [hsu, hdra]; dsimp only [a]; field_simp [hV_pos.ne']; ring
    rw [h1]; exact ZIv.mem_sub mone (ZIv.mem_divPos hS hVlo (ZIv.mem_add ma mdr) mV)
  have mdc2 : C.dc2.Mem S ((fdc a) ^ 2) := ZIv.mem_sq hS mdc
  have mdenKB : C.denKB.Mem S (16 * (fdc a) ^ 2 * (1 + fsu σ * (σ - fdr σ))) :=
    ZIv.mem_mul hS (by
        simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 16) (by norm_num) mdc2) mr2inv
  have mKB2 : C.KB2.Mem S ((fKB σ) ^ 2) := by
    rw [fKB_sq_eq, hdca]
    have hYeq : (fsu σ + σ) ^ 2 + (fdc a) ^ 2 = ((fsu a)⁻¹ - a) ^ 2 + (fdc a) ^ 2 := by
      rw [hsu]; dsimp only [a]; ring
    rw [hYeq]; exact ZIv.mem_divPos hS hdenKB_lo (ZIv.mem_mul hS mR mYsq) mdenKB
  have hKB_nn_real : 0 ≤ fKB σ := by
    unfold fKB; have := fym_pos σ; have := fu_pos σ; have := fg_zc_norm_pos σ; positivity
  have hKB : fKB σ ≤ (KB_lim : ℝ) / 100 := by
    have hsq := ZIv.mem_le_of_mul_le hS mKB2 (num := KB_lim * KB_lim) (den := 10000) (by norm_num)
      hKB_chk
    have hsq2 : (fKB σ) ^ 2 ≤ ((KB_lim : ℝ) / 100) ^ 2 := by push_cast at hsq; linarith
    have hnn : 0 ≤ (KB_lim : ℝ) / 100 := div_nonneg (by exact_mod_cast hKB_nn) (by norm_num)
    nlinarith only [hsq2, hKB_nn_real, hnn]
  have msd2 := ZIv.mem_add (ZIv.mem_sq hS (ZIv.mem_sub mdr
      (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num) ma))) mdc2
  have hsd2_eq : (2 * σ + fdr σ) ^ 2 + (fdc a) ^ 2 = (fdr a - 2 * a) ^ 2 + (fdc a) ^ 2 := by
    rw [hdra]; dsimp only [a]; ring
  rw [← hsd2_eq] at msd2
  have mKAs2 : C.KAs2.Mem S ((fKA σ / Real.sin (fth σ)) ^ 2) := by
    rw [fKA_div_sin_eq, div_pow, mul_pow, Real.sq_sqrt (by positivity), hdca]
    exact ZIv.mem_divPos hS hdc2_lo (ZIv.mem_mul hS mKB2 msd2) mdc2
  have mdr_sub_a := ZIv.mem_divPos hS hdrpa_lo
      (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num) mdelta)
      (ZIv.mem_add mdr ma)
  rw [← neg_dr_sub_eq ha0] at mdr_sub_a
  have mr1inv : C.r1inv.Mem S (fr1 σ)⁻¹ := by
    have h1 : (fr1 σ)⁻¹ = 1 + (fdr a - a) / fsu a := by
      unfold fr1; rw [inv_inv, hsu, hdra]; dsimp only [a]; field_simp [hV_pos.ne']; ring
    rw [h1]; exact ZIv.mem_add mone (ZIv.mem_divPos hS hVlo mdr_sub_a mV)
  have hKA_nn_real : 0 ≤ fKA σ := by
    unfold fKA; have := fym_pos σ; have := fu_pos σ; have := fg_zc_norm_pos σ; have := fr1_pos σ;
      positivity
  refine ⟨hfA, hKB, ?_, ?_⟩
  · intro hm0
    simp only [hm0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokQ hokReal
    rcases hokQ with ⟨hsth2_lo, hQ_chk⟩
    rcases hokReal with ⟨⟨hKA_chk, hrl_chk⟩, hrh_chk⟩
    have hQ : fQ σ ≤ (Q_lim : ℝ) / 10 := by
      have mQ_ub := ZIv.mem_divPos hS hsth2_lo mQs2 msth2
      have hle : fQ σ ≤ ((4 / 3 : ℝ) * ‖fd2 σ * (Real.sin (fth σ) : ℂ) ^ 2‖ +
          ‖(fd3 σ / fkap σ) * (Real.sin (fth σ) : ℂ) ^ 2‖ +
          (4 / 3 : ℝ) * (Real.sin (fth σ)) ^ 2) / (Real.sin (fth σ)) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hsin_pos)).mpr hQ_s2_le
      exact le_trans hle (ZIv.mem_le_of_mul_le hS mQ_ub (by norm_num : (0 : ℤ) < 10) hQ_chk)
    have hKA : fKA σ ≤ (KA_lim : ℝ) / 100 := by
      have mKA2 := ZIv.mem_mul hS mKAs2 msth2
      have h1 : (fKA σ / Real.sin (fth σ)) ^ 2 * (Real.sin (fth σ)) ^ 2 = (fKA σ) ^ 2 := by
        field_simp [hsin_pos.ne']
      rw [h1] at mKA2
      have hsq := ZIv.mem_le_of_mul_le hS mKA2 (num := KA_lim * KA_lim) (den := 10000) (by norm_num)
        hKA_chk
      have hsq2 : (fKA σ) ^ 2 ≤ ((KA_lim : ℝ) / 100) ^ 2 := by push_cast at hsq; linarith
      have hnn : 0 ≤ (KA_lim : ℝ) / 100 := div_nonneg (by exact_mod_cast hKA_nn) (by norm_num)
      nlinarith only [hsq2, hKA_nn_real, hnn]
    have mRr1 := ZIv.mem_mul hS mR mr1inv
    rw [← div_eq_mul_inv] at mRr1
    exact ⟨hQ, hKA, ZIv.ge_of_mul_le hS mRr1 (by norm_num : (0 : ℤ) < 1000) hrl_chk,
      ZIv.mem_le_of_mul_le hS mRr1 (by norm_num : (0 : ℤ) < 1000) hrh_chk⟩
  · intro hm0
    simp only [hm0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokQ hokReal
    rcases hokReal with ⟨⟨⟨hden_g_lo, hKA_chk⟩, hgl_chk⟩, hgh_chk⟩
    have hQ : fQ σ ≤ ((Q2_lim : ℝ) / 100) / (Real.sin (fth σ)) ^ 2 + ((Q1_lim : ℝ) / 100) / Real.sin
      (fth σ) := by
      have mrhs := ZIv.mem_add (ZIv.mem_constQ hS (num := Q2_lim) (by norm_num : (0 : ℤ) < 100))
        (ZIv.mem_scaleQ hS hQ1_nn (by norm_num : (0 : ℤ) < 100) msth)
      have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      have hhi_le : (C.Qs2.hi : ℝ) / (S : ℝ) ≤
          (((ZIv.constQ S Q2_lim 100).add (C.sth.scaleQ Q1_lim 100)).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokQ) hSR.le
      have hle : fQ σ * (Real.sin (fth σ)) ^ 2 ≤ (Q2_lim : ℝ) / 100 + ((Q1_lim : ℝ) / 100) *
        Real.sin (fth σ) := by
        have h1 := le_trans hQ_s2_le (le_trans mQs2.2 (le_trans hhi_le mrhs.1))
        simpa using h1
      have hRHS : ((Q2_lim : ℝ) / 100) / (Real.sin (fth σ)) ^ 2 + ((Q1_lim : ℝ) / 100) / Real.sin
        (fth σ) =
          ((Q2_lim : ℝ) / 100 + ((Q1_lim : ℝ) / 100) * Real.sin (fth σ)) / (Real.sin (fth σ)) ^ 2 :=
            by
        field_simp [hsin_pos.ne']
      rw [hRHS, le_div_iff₀ (sq_pos_of_pos hsin_pos)]; exact hle
    have hKA : fKA σ ≤ ((KA_lim : ℝ) / 100) * Real.sin (fth σ) := by
      have hsq := ZIv.mem_le_of_mul_le hS mKAs2 (num := KA_lim * KA_lim) (den := 10000) (by
        norm_num) hKA_chk
      have hsq2 : (fKA σ / Real.sin (fth σ)) ^ 2 ≤ ((KA_lim : ℝ) / 100) ^ 2 := by
        push_cast at hsq; linarith
      have hnn : 0 ≤ (KA_lim : ℝ) / 100 := div_nonneg (by exact_mod_cast hKA_nn) (by norm_num)
      have hdiv : fKA σ / Real.sin (fth σ) ≤ (KA_lim : ℝ) / 100 :=
        by nlinarith only [hsq2, div_nonneg hKA_nn_real hsin_pos.le, hnn]
      exact (div_le_iff₀ hsin_pos).mp hdiv
    have hgap_eq : (1 - fR σ / fr1 σ) / Real.sin (fth σ) =
        (2 * (2 * a - fdr a) + (fsu a)⁻¹ * (2 * (a * fdr a) + 2 * ftau a + 4)) /
          (fdc a * ((fR σ)⁻¹ + (fr1 σ)⁻¹)) := by
      have hden1 : (fR σ)⁻¹ + (fr1 σ)⁻¹ ≠ 0 := (add_pos (inv_pos.mpr (fR_pos σ)) (inv_pos.mpr
        (fr1_pos σ))).ne'
      have hden2 : fr1 σ + fR σ ≠ 0 := (add_pos (fr1_pos σ) (fR_pos σ)).ne'
      have h1 : (1 - fR σ / fr1 σ) / Real.sin (fth σ) =
          (((fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2) * fsu a) / (fdc a * ((fR σ)⁻¹ + (fr1 σ)⁻¹)) := by
        rw [sin_fth, hsu, hdca]
        have hdiff : (fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2 = ((fR σ)⁻¹ - (fr1 σ)⁻¹) * ((fR σ)⁻¹ + (fr1 σ)⁻¹)
          := by ring
        rw [hdiff]
        field_simp [(fR_pos σ).ne', (fr1_pos σ).ne', (fdc_pos a).ne', hV_pos.ne', hden1, hden2]
      have h2 : ((fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2) * fsu a =
          2 * (2 * a - fdr a) + (fsu a)⁻¹ * (2 * (a * fdr a) + 2 * ftau a + 4) := by
        rw [fR_inv_sq, show (fr1 σ)⁻¹ = 1 + fsu σ * (σ + fdr σ) by unfold fr1; exact inv_inv _, hsu,
          hdra, hdca]
        have hdc2 := fdc_sq a; have hdr2 := fdr_sq a
        have hexp : (1 - (fsu a)⁻¹ * σ) ^ 2 + ((fsu a)⁻¹ * fdc a) ^ 2 - (1 + (fsu a)⁻¹ * (σ + fdr
          a)) ^ 2 =
            (fsu a)⁻¹ * (2 * (2 * a - fdr a)) + ((fsu a)⁻¹) ^ 2 * (2 * a * fdr a + (fdc a) ^ 2 -
              (fdr a) ^ 2) := by
          dsimp only [a]; ring
        rw [hexp, hdc2, hdr2]; field_simp [hV_pos.ne']; ring
      rw [h1, h2]
    have m2a : (C.a.scaleQ 2 1).Mem S (2 * a) := by
      simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num) ma
    have m2a_dr : ((C.a.scaleQ 2 1).sub C.dr |>.scaleQ 2 1).Mem S (2 * (2 * a - fdr a)) := by
      simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num)
        (ZIv.mem_sub m2a mdr)
    have m2adr : ((C.a.mul S C.dr).scaleQ 2 1).Mem S (2 * (a * fdr a)) := by
      simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num)
        (ZIv.mem_mul hS ma mdr)
    have m2tau : (C.tau.scaleQ 2 1).Mem S (2 * ftau a) := by
      simpa only [C, mkNegBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num)
        mtau
    have mnum_g := ZIv.mem_add m2a_dr
      (ZIv.mem_mul hS minvV (ZIv.mem_add (ZIv.mem_add m2adr m2tau) (by
          simpa using
            ZIv.mem_const hS 4)))
    have mden_g := ZIv.mem_mul hS mdc (ZIv.mem_add mRinv mr1inv)
    have mgap_s := ZIv.mem_divPos hS hden_g_lo mnum_g mden_g
    rw [← hgap_eq] at mgap_s
    have hgl := (le_div_iff₀ hsin_pos).mp (ZIv.ge_of_mul_le hS mgap_s (by norm_num : (0 : ℤ) < 1000)
      hgl_chk)
    have hgh := (div_le_iff₀ hsin_pos).mp (ZIv.mem_le_of_mul_le hS mgap_s (by norm_num : (0 : ℤ) <
      1000) hgh_chk)
    exact ⟨hQ, hKA, hgl, hgh⟩

/-! ### 3. Positive-`σ` Box Identities, `posBoxCheckZ` & Soundness (`σ ≥ 0`) -/

private theorem pos_kap_re_im (σ : ℝ) :
    let Yre := fsu σ + σ
    let Ysq := Yre ^ 2 + (fdc σ) ^ 2
    let sd := 2 * ftau σ * Real.sqrt (ftau σ)
    (fkap σ).re = sd * Yre / Ysq ∧ (fkap σ).im = -(sd * fdc σ) / Ysq := by
  intro Yre Ysq sd
  have hsd : fs σ / fsu σ = sd := fs_div_fsu σ
  have hYre : (fY σ).re = Yre := fY_re σ
  have hYim : (fY σ).im = fdc σ := fY_im σ
  have hYsq : Complex.normSq (fY σ) = Ysq := by
    rw [Complex.normSq_apply, hYre, hYim]; dsimp only [Ysq]; ring
  have hkap : fkap σ = (sd : ℂ) * (fY σ)⁻¹ := by
    rw [fkap_eq, ← hsd]; push_cast
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hY_ne : fY σ ≠ 0 := fY_ne_zero σ
    field_simp [hsu_ne, hY_ne]
  rw [hkap]
  constructor
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, hYre, hYsq]; ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im, hYim, hYsq]; ring

private theorem pos_T0_re_im (σ : ℝ) :
    let Yre := fsu σ + σ
    let Ysq := Yre ^ 2 + (fdc σ) ^ 2
    let wre := -(3 / 2 + (fc σ - ftau σ - 1 / 2))
    let wim := σ * fdc σ
    let yw_re := Yre * wre - fdc σ * wim
    let yw_im := Yre * wim + fdc σ * wre
    let den := 3 * fdc σ * Ysq
    (fT0 σ).re = -(2 * ftau σ * yw_im) / den ∧ (fT0 σ).im = -(2 * ftau σ * yw_re) / den := by
  intro Yre Ysq wre wim yw_re yw_im den
  have hYre : (fY σ).re = Yre := fY_re σ
  have hYim : (fY σ).im = fdc σ := fY_im σ
  have hwre : (fw σ).re = wre := by
    have : (fw σ).re = σ ^ 2 - fc σ := by
      unfold fw; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [this]; dsimp only [wre]; unfold ftau; ring
  have hwim : (fw σ).im = wim := by
    have : (fw σ).im = σ * fdc σ := by
      unfold fw; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    exact this
  have hYw_re : (fY σ * fw σ).re = yw_re := by rw [Complex.mul_re, hYre, hYim, hwre, hwim]
  have hYw_im : (fY σ * fw σ).im = yw_im := by rw [Complex.mul_im, hYre, hYim, hwre, hwim]
  have hYw_nsq : Complex.normSq (fY σ * fw σ) = 3 * (ftau σ) ^ 2 * Ysq := by
    rw [map_mul, Complex.normSq_apply (fY σ), hYre, hYim, ← Complex.sq_norm (fw σ), fw_norm]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; dsimp only [Ysq]; ring
  have hfs2 : ((fs σ : ℂ) / (fsu σ : ℂ)) ^ 2 = (4 * (ftau σ) ^ 3 : ℂ) := by
    have h1 : (fs σ / fsu σ) ^ 2 = 4 * (ftau σ) ^ 3 := by
      rw [fs_div_fsu, mul_pow, mul_pow, Real.sq_sqrt (ftau_pos σ).le]; ring
    exact_mod_cast h1
  set Q := (fY σ * fw σ)⁻¹
  have hQ_re : Q.re = yw_re / (3 * (ftau σ) ^ 2 * Ysq) := by
    dsimp only [Q]; rw [Complex.inv_re, hYw_re, hYw_nsq]
  have hQ_im : Q.im = -yw_im / (3 * (ftau σ) ^ 2 * Ysq) := by
    dsimp only [Q]; rw [Complex.inv_im, hYw_im, hYw_nsq]
  have hT0 : fT0 σ = (((2 * (ftau σ) ^ 3 / fdc σ : ℝ) : ℂ)) * (-Complex.I * Q) := by
    unfold fT0
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hdc_ne : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
    have hY_ne : fY σ ≠ 0 := fY_ne_zero σ
    have hw_ne : fw σ ≠ 0 := fw_ne_zero σ
    have hI : (-Complex.I : ℂ) = 1 / Complex.I := by rw [one_div, Complex.inv_I]
    have hfs_eq : (fs σ : ℂ) ^ 2 = 4 * (ftau σ : ℂ) ^ 3 * (fsu σ : ℂ) ^ 2 := by
      rw [div_pow] at hfs2; rw [div_eq_iff (pow_ne_zero 2 hsu_ne)] at hfs2; exact hfs2
    dsimp only [Q]; rw [hfs_eq, hI, inv_eq_one_div]; push_cast
    field_simp [hsu_ne, hdc_ne, hY_ne, hw_ne, Complex.I_ne_zero]; ring
  rw [hT0]
  have htau_ne : ftau σ ≠ 0 := (ftau_pos σ).ne'
  have hdc_ne : fdc σ ≠ 0 := (fdc_pos σ).ne'
  have hYsq_ne : Ysq ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (fdc_pos σ))).ne'
  constructor
  · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hQ_im]
    dsimp only [den]; field_simp [htau_ne, hdc_ne, hYsq_ne]; ring
  · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hQ_re]
    dsimp only [den]; field_simp [htau_ne, hdc_ne, hYsq_ne]; ring

private theorem pos_d3t_re_im (σ : ℝ) :
    let Yre := fsu σ + σ
    let wre := -(3 / 2 + (fc σ - ftau σ - 1 / 2))
    let wim := σ * fdc σ
    let Zcre := (fsu σ)⁻¹ - σ
    let Zcim := fdc σ
    let YZ_re := Yre * Zcre - fdc σ * Zcim
    let YZ_im := Yre * Zcim + fdc σ * Zcre
    let F_re := YZ_re * wre + YZ_im * wim
    let F_im := YZ_im * wre - YZ_re * wim
    let fac3 := (2 * ftau σ * Real.sqrt (ftau σ)) * (fR σ) ^ 2
    let den3 := 24 * fdc σ * (ftau σ) ^ 2
    let d3t := ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
      σ)
    d3t.re = fac3 * F_im / den3 ∧ d3t.im = -(fac3 * F_re) / den3 := by
  intro Yre wre wim Zcre Zcim YZ_re YZ_im F_re F_im fac3 den3 d3t
  have hYre : (fY σ).re = Yre := fY_re σ
  have hYim : (fY σ).im = fdc σ := fY_im σ
  have hwre : (fw σ).re = wre := by
    have : (fw σ).re = σ ^ 2 - fc σ := by
      unfold fw; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [this]; dsimp only [wre]; unfold ftau; ring
  have hwim : (fw σ).im = wim := by
    have : (fw σ).im = σ * fdc σ := by
      unfold fw; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    exact this
  set Zs : ℂ := (Zcre : ℂ) + (Zcim : ℂ) * Complex.I
  have hZ_conj : starRingEnd ℂ (fzcInv σ) = (fsu σ : ℂ) * Zs := by
    apply Complex.ext
    · simp only [fzcInv, Zs, Zcre, Zcim, Complex.conj_re, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [(fsu_pos σ).ne']; ring
    · simp only [fzcInv, Zs, Zcre, Zcim, Complex.conj_im, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hZ_nsq : Complex.normSq (fzcInv σ) = (fR σ)⁻¹ ^ 2 := by
    rw [← Complex.sq_norm, show ‖fzcInv σ‖ = (fR σ)⁻¹ by unfold fR fzc; rw [norm_inv, inv_inv]]
  have hw_nsq : Complex.normSq (fw σ) = 3 * (ftau σ) ^ 2 := by
    rw [← Complex.sq_norm, fw_norm, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hinvZ : (fzcInv σ)⁻¹ = ((fR σ) ^ 2 : ℂ) * (fsu σ : ℂ) * Zs := by
    rw [Complex.inv_def, hZ_nsq, hZ_conj]; push_cast; field_simp [(fR_pos σ).ne']
  have hinvw : (fw σ)⁻¹ = ((3 * (ftau σ) ^ 2 : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (fw σ) := by
    rw [Complex.inv_def, hw_nsq]; push_cast; ring
  have hfs_eq : (fs σ : ℂ) = 2 * (ftau σ : ℂ) * (Real.sqrt (ftau σ) : ℂ) * (fsu σ : ℂ) := by
    have h1 := fs_div_fsu σ
    have h2 : fs σ = 2 * ftau σ * Real.sqrt (ftau σ) * fsu σ := by
      field_simp [(fsu_pos σ).ne'] at h1 ⊢; linarith
    exact_mod_cast h2
  have hprod : d3t = -Complex.I * (((fac3 / den3 : ℝ) : ℂ) * (fY σ * Zs * starRingEnd ℂ (fw σ))) :=
    by
    dsimp only [d3t]
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hdc_ne : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
    have hZ_ne : fzcInv σ ≠ 0 := fzcInv_ne_zero σ
    have hw_ne : fw σ ≠ 0 := fw_ne_zero σ
    have ht_ne : (ftau σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ftau_pos σ).ne'
    have hI : (-Complex.I : ℂ) = 1 / Complex.I := by rw [one_div, Complex.inv_I]
    have h1 : ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
      σ) =
        (-Complex.I) * ((fs σ : ℂ) / (8 * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ))) * fY σ * (fzcInv σ)⁻¹ *
          (fw σ)⁻¹ := by
      rw [hI, inv_eq_one_div (fzcInv σ), inv_eq_one_div (fw σ)]
      field_simp [hsu_ne, hdc_ne, hZ_ne, hw_ne, Complex.I_ne_zero]
    rw [h1, hinvZ, hinvw, hfs_eq]; dsimp only [fac3, den3]; push_cast
    field_simp [hsu_ne, hdc_ne, ht_ne]; ring
  have hZs_re : Zs.re = Zcre := by
    dsimp only [Zs]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; ring
  have hZs_im : Zs.im = Zcim := by
    dsimp only [Zs]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im]; ring
  set F := fY σ * Zs * starRingEnd ℂ (fw σ)
  have hF_re : F.re = F_re := by
    dsimp only [F]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hYre, hYim, hZs_re, hZs_im, hwre, hwim]; dsimp only [F_re, YZ_re, YZ_im]; ring
  have hF_im : F.im = F_im := by
    dsimp only [F]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hYre, hYim, hZs_re, hZs_im, hwre, hwim]; dsimp only [F_im, YZ_re, YZ_im]; ring
  rw [hprod]
  change (-Complex.I * (((fac3 / den3 : ℝ) : ℂ) * F)).re = _ ∧ (-Complex.I * (((fac3 / den3 : ℝ) :
    ℂ) * F)).im = _
  constructor
  · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, hF_im]; ring
  · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, hF_re]; ring

private structure PosBoxCtx where
  sig : ZIv
  tau : ZIv
  st : ZIv
  c : ZIv
  su : ZIv
  dr : ZIv
  dc : ZIv
  inv_su : ZIv
  s_div_su : ZIv
  Rs : ZIv
  Rinv : ZIv
  R : ZIv
  Yre : ZIv
  Ysq : ZIv
  den_d : ZIv
  delta : ZIv
  dr_plus_s : ZIv
  dr_sub_s : ZIv
  r2_raw : ZIv
  sub_sd : ZIv
  sd2 : ZIv
  dc2 : ZIv
  r1s : ZIv

private def mkPosBoxCtx (S : ℕ) (B : FerrariZBox) : PosBoxCtx :=
  let sig := B.sigIv; let tau := B.tauIv S; let st := tau.sqrtPos S
  let c := B.cIv; let su := B.suIv; let dr := B.drIv; let dc := B.dcIv
  let one := ZIv.const S 1
  let inv_su := one.divPos S su
  let s_div_su := (tau.mul S st).scaleQ 2 1
  let Rs := ZIv.cNorm S (inv_su.sub sig) dc
  let Rinv := su.mul S Rs
  let R := one.divPos S Rinv
  let Yre := su.add sig
  let Ysq := (Yre.sq S).add (dc.sq S)
  let den_d := ((c.add tau).add (ZIv.constQ S 1 2)).scaleQ 4 1
  let delta := (ZIv.const S 3).divPos S den_d
  let dr_plus_s := dr.add sig
  let dr_sub_s := (delta.scaleQ 2 1).divPos S dr_plus_s
  let r2_raw := one.sub (su.mul S dr_sub_s)
  let sub_sd := (su.sub sig).sub dr
  let dc2 := dc.sq S
  let sd2 := (((sig.scaleQ 2 1).add dr).sq S).add dc2
  let r1s := (inv_su.add sig).add dr
  ⟨sig, tau, st, c, su, dr, dc, inv_su, s_div_su, Rs, Rinv, R, Yre, Ysq,
   den_d, delta, dr_plus_s, dr_sub_s, r2_raw, sub_sd, sd2, dc2, r1s⟩

/-- Certified pure-`Int` checker for positive-`σ` boxes (`σ ≥ 0`):
    - `mode = 0`: `M3, M4` (checks `A, Q, M0/2, R/r1`)
    - `mode = 1`: `R [2, 4]` (uses `r2inv ≥ 0.235`, checks `M0/2 ≤ 0.58`, `gapR ≥ 1.32`) -/
def posBoxCheckZ (S : ℕ) (mode : ℕ) (A_lim Q_lim M0_lim rl_lim rh_lim gR_lim : ℤ)
    (B : FerrariZBox) : Bool :=
  let Sz : ℤ := (S : ℤ)
  let C := mkPosBoxCtx S B
  let r2inv : ZIv :=
    if mode = 1 then ⟨max C.r2_raw.lo (zDivLo (235 * Sz) 1000), C.r2_raw.hi⟩
    else C.r2_raw
  let den1 := C.su.mul S (C.Rs.mul S (C.Rs.sq S))
  let f1 := (C.s_div_su.sq S).divPos S den1
  let den2 := C.sub_sd.sq S
  let f2 := C.Ysq.divPos S den2
  let den3M := (C.dc2.scaleQ 16 1).mul S r2inv
  let f3 := C.sd2.divPos S den3M
  let M0h2 := (f1.mul S f2).mul S f3
  let okAQ :=
    if mode = 0 then
      let wre := ((ZIv.constQ S 3 2).add C.delta).neg
      let wim := C.sig.mul S C.dc
      let kRe := (C.s_div_su.mul S C.Yre).divPos S C.Ysq
      let kIm := ((C.s_div_su.mul S C.dc).neg).divPos S C.Ysq
      let yw_re := (C.Yre.mul S wre).sub (C.dc.mul S wim)
      let yw_im := (C.Yre.mul S wim).add (C.dc.mul S wre)
      let denT := (C.dc.scaleQ 3 1).mul S C.Ysq
      let TRe := (((C.tau.scaleQ 2 1).mul S yw_im).neg).divPos S denT
      let TIm := (((C.tau.scaleQ 2 1).mul S yw_re).neg).divPos S denT
      let d1Re := ((ZIv.const S (-2)).sub (kRe.scaleQ 1 2)).add (TRe.scaleQ 3 2)
      let d1Im := (TIm.scaleQ 3 2).sub (kIm.scaleQ 1 2)
      let A_iv := ZIv.cNorm S d1Re d1Im
      let kRe_p := kRe.add (ZIv.const S 1)
      let prod_re := (kRe_p.mul S TRe).sub (kIm.mul S TIm)
      let prod_im := (kRe_p.mul S TIm).add (kIm.mul S TRe)
      let d2Re := ((ZIv.const S (-1)).sub (kRe.scaleQ 4 1)).add prod_re
      let d2Im := prod_im.sub (kIm.scaleQ 4 1)
      let d2n := ZIv.cNorm S d2Re d2Im
      let Zcre := C.inv_su.sub C.sig
      let YZ_re := (C.Yre.mul S Zcre).sub (C.dc.mul S C.dc)
      let YZ_im := (C.Yre.mul S C.dc).add (C.dc.mul S Zcre)
      let F_re := (YZ_re.mul S wre).add (YZ_im.mul S wim)
      let F_im := (YZ_im.mul S wre).sub (YZ_re.mul S wim)
      let fac3 := C.s_div_su.mul S (C.R.sq S)
      let den3 := (C.dc.scaleQ 24 1).mul S (C.tau.sq S)
      let d3tRe := (fac3.mul S F_im).divPos S den3
      let d3tIm := ((fac3.mul S F_re).neg).divPos S den3
      let d3Re := ((ZIv.const S (-2)).sub (kRe.scaleQ 2 1)).add d3tRe
      let d3Im := d3tIm.sub (kIm.scaleQ 2 1)
      let d3n := ZIv.cNorm S d3Re d3Im
      let Q_iv := (d2n.add (d3n.scaleQ 1 2)).add (ZIv.const S 1)
      decide (0 < denT.lo) && decide (0 < den3.lo) &&
      decide (A_iv.hi * 100 ≤ A_lim * Sz) && decide (Q_iv.hi * 10 ≤ Q_lim * Sz)
    else true
  let okGap :=
    if mode = 1 then
      let sqrt3_iv := (ZIv.const S 3).sqrtPos S
      let num_d := ((ZIv.const S 6).sub ((C.sig.mul S C.dr_sub_s).scaleQ 2 1)).sub
        (((C.sig.scaleQ 4 1).add (C.dr.scaleQ 2 1)).mul S C.inv_su)
      let den_d1 := C.Rs.add C.r1s
      let Rs_sub := num_d.divPos S den_d1
      let den_dc := C.dc.add (sqrt3_iv.mul S C.sig)
      let dc_sub := ((C.delta.scaleQ 2 1).add (ZIv.const S 6)).divPos S den_dc
      let den_g := (sqrt3_iv.mul S C.inv_su).add dc_sub
      let gapR := (Rs_sub.scaleQ 2 1).divPos S den_g
      decide (0 < den_d1.lo) && decide (0 < den_dc.lo) && decide (0 < den_g.lo) &&
      decide (gR_lim * Sz ≤ gapR.lo * 100)
    else
      let Rr1 := C.r1s.divPos S C.Rs
      decide (rl_lim * Sz ≤ Rr1.lo * 1000) && decide (Rr1.hi * 1000 ≤ rh_lim * Sz)
  decide (0 < C.su.lo) && decide (0 < C.Rs.lo) && decide (0 < C.Rinv.lo) &&
  decide (0 < C.Ysq.lo) && decide (0 < C.den_d.lo) && decide (0 < C.dr_plus_s.lo) &&
  decide (0 < den1.lo) && decide (0 < den2.lo) && decide (0 < den3M.lo) &&
  decide (0 < C.sub_sd.lo) &&
  decide (M0h2.hi * 10000 ≤ M0_lim * M0_lim * Sz) &&
  okAQ && okGap

theorem posBoxCheckZ_sound {S : ℕ} (hS : 0 < S) {mode : ℕ}
    {A_lim Q_lim M0_lim rl_lim rh_lim gR_lim : ℤ}
    (hM0_nn : 0 ≤ M0_lim)
    {B : FerrariZBox} {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hmode_r2 : mode = 1 → (235 / 1000 : ℝ) ≤ 1 + fsu σ * (σ - fdr σ))
    (hB : B.Mem S σ)
    (hchk : posBoxCheckZ S mode A_lim Q_lim M0_lim rl_lim rh_lim gR_lim B = true) :
    fM0 σ / 2 ≤ (M0_lim : ℝ) / 100 ∧
    (mode = 0 →
      fA σ ≤ (A_lim : ℝ) / 100 ∧
      fQ σ ≤ (Q_lim : ℝ) / 10 ∧
      (rl_lim : ℝ) / 1000 ≤ fR σ / fr1 σ ∧ fR σ / fr1 σ ≤ (rh_lim : ℝ) / 1000) ∧
    (mode = 1 →
      ((gR_lim : ℝ) / 100) * Real.sin (2 * Real.pi / 3 - fth σ) ≤ 1 - fR σ / fr1 σ) := by
  have hsu_pos : 0 < fsu σ := fsu_pos σ
  rcases hB with ⟨msig, mtau, mc, msu, mdr, mdc⟩
  set C := mkPosBoxCtx S B
  unfold posBoxCheckZ at hchk
  change (let Sz : ℤ := (S : ℤ); _) = true at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsulo, hRslo⟩, hRinvlo⟩, hYsqlo⟩, hden_d_lo⟩, hdrps_lo⟩,
    hden1_lo⟩, hden2_lo⟩, hden3M_lo⟩, hsub_lo⟩, hM0_chk⟩, hokAQ⟩, hokGap⟩
  have mst : C.st.Mem S (Real.sqrt (ftau σ)) := ZIv.mem_sqrtPos hS (ftau_pos σ).le mtau
  have mone : (ZIv.const S 1).Mem S (1 : ℝ) := by simpa using ZIv.mem_const hS 1
  have minv_su : C.inv_su.Mem S (fsu σ)⁻¹ := by
    simpa [C, mkPosBoxCtx, one_div] using ZIv.mem_divPos hS hsulo mone msu
  have ms_div_su : C.s_div_su.Mem S (fs σ / fsu σ) := by
    rw [fs_div_fsu, mul_assoc]
    simpa only [C, mkPosBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num)
      (ZIv.mem_mul hS mtau mst)
  set Rs : ℝ := (fR σ)⁻¹ / fsu σ
  have hRs_pos : 0 < Rs := div_pos (inv_pos.mpr (fR_pos σ)) hsu_pos
  have mRs : C.Rs.Mem S Rs := by
    set wR : ℂ := (((fsu σ)⁻¹ - σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I
    have hw_re : wR.re = (fsu σ)⁻¹ - σ := by
      dsimp only [wR]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    have hw_im : wR.im = fdc σ := by
      dsimp only [wR]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    have hRs_eq : Rs = ‖wR‖ := by
      have hsq : Rs ^ 2 = ‖wR‖ ^ 2 := by
        dsimp only [Rs]; rw [div_pow, fR_inv_sq, Complex.sq_norm, Complex.normSq_apply, hw_re,
          hw_im]
        field_simp [hsu_pos.ne']
      nlinarith only [hsq, hRs_pos, norm_nonneg wR]
    rw [hRs_eq]
    exact ZIv.mem_cNorm hS (by rw [hw_re]; exact ZIv.mem_sub minv_su msig) (by rw [hw_im]; exact
      mdc)
  have mRinv : C.Rinv.Mem S (fR σ)⁻¹ := by
    have h1 : fsu σ * Rs = (fR σ)⁻¹ := by dsimp only [Rs]; field_simp [hsu_pos.ne']
    rw [← h1]; exact ZIv.mem_mul hS msu mRs
  have mR : C.R.Mem S (fR σ) := by
    have h1 : (1 : ℝ) / (fR σ)⁻¹ = fR σ := by rw [one_div, inv_inv]
    rw [← h1]; exact ZIv.mem_divPos hS hRinvlo mone mRinv
  have mYre : C.Yre.Mem S (fsu σ + σ) := ZIv.mem_add msu msig
  have mYsq : C.Ysq.Mem S ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) := ZIv.mem_add (ZIv.mem_sq hS mYre)
    (ZIv.mem_sq hS mdc)
  have mden_d : C.den_d.Mem S (4 * (fc σ + ftau σ + 1 / 2)) := by
    simpa only [C, mkPosBoxCtx, Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 4) (by norm_num)
      (ZIv.mem_add (ZIv.mem_add mc mtau) (by
          simpa only [Int.cast_one, Int.cast_ofNat] using
            ZIv.mem_constQ hS (num := 1) (by norm_num : (0 : ℤ) < 2)))
  have mdelta : C.delta.Mem S (fc σ - ftau σ - 1 / 2) := by
    rw [neg_delta_eq σ]
    exact ZIv.mem_divPos hS hden_d_lo (by simpa only [Int.cast_ofNat] using ZIv.mem_const hS 3)
      mden_d
  have mdr_sub_s : C.dr_sub_s.Mem S (fdr σ - σ) := by
    rw [neg_dr_sub_eq hσ0]
    exact ZIv.mem_divPos hS hdrps_lo
      (by
          simpa only [C, mkPosBoxCtx, Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 2) (by norm_num) mdelta)
      (ZIv.mem_add mdr msig)
  have mr2_raw : C.r2_raw.Mem S (1 + fsu σ * (σ - fdr σ)) := by
    have h1 : 1 + fsu σ * (σ - fdr σ) = 1 - fsu σ * (fdr σ - σ) := by ring
    rw [h1]; exact ZIv.mem_sub mone (ZIv.mem_mul hS msu mdr_sub_s)
  have mr2inv : (if mode = 1 then ({ lo := max C.r2_raw.lo (zDivLo (235 * (S : ℤ)) 1000), hi :=
    C.r2_raw.hi } : ZIv) else C.r2_raw).Mem S
      (1 + fsu σ * (σ - fdr σ)) := by
    split_ifs with hm1
    · refine ⟨?_, mr2_raw.2⟩
      have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      rw [div_le_iff₀ hSR]
      simp only [Int.cast_max, max_le_iff]
      refine ⟨(div_le_iff₀ hSR).mp mr2_raw.1, ?_⟩
      have hz := zDivLo_le (x := 235 * (S : ℤ)) (d := 1000) (by norm_num)
      push_cast at hz
      have hlb := hmode_r2 hm1
      nlinarith only [hz, hlb, hSR]
    · exact mr2_raw
  have msub_sd : C.sub_sd.Mem S (fsu σ - σ - fdr σ) := ZIv.mem_sub (ZIv.mem_sub msu msig) mdr
  have hsub_pos : 0 < fsu σ - σ - fdr σ := by
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have h1 : (0 : ℝ) < (C.sub_sd.lo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hsub_lo) hSR
    linarith [msub_sd.1]
  have mdc2 : C.dc2.Mem S ((fdc σ) ^ 2) := ZIv.mem_sq hS mdc
  have msd2 : C.sd2.Mem S ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) :=
    ZIv.mem_add (ZIv.mem_sq hS (ZIv.mem_add (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 2) (by norm_num) msig) mdr)) mdc2
  set r1s : ℝ := (fr1 σ)⁻¹ / fsu σ
  have hr1s_eq : r1s = (fsu σ)⁻¹ + σ + fdr σ := by
    dsimp only [r1s]; unfold fr1; rw [inv_inv]; field_simp [hsu_pos.ne']; ring
  have mr1s : C.r1s.Mem S r1s := by rw [hr1s_eq]; exact ZIv.mem_add (ZIv.mem_add minv_su msig) mdr
  -- M0/2 bound
  have hM0_nn_real : 0 ≤ fM0 σ / 2 := by
    unfold fM0
    have h1 : 0 < fs σ * fr1 σ - 1 := by
      have h2 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
      rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2; linarith
    have := fu_pos σ; have := fg_zc_norm_pos σ; have := fs_pos σ; positivity
  have mf1 := ZIv.mem_divPos hS hden1_lo (ZIv.mem_sq hS ms_div_su) (ZIv.mem_mul hS msu (ZIv.mem_mul
    hS mRs (ZIv.mem_sq hS mRs)))
  have mf2 := ZIv.mem_divPos hS hden2_lo mYsq (ZIv.mem_sq hS msub_sd)
  have mf3 := ZIv.mem_divPos hS hden3M_lo msd2
    (ZIv.mem_mul hS (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 16) (by norm_num) mdc2) mr2inv)
  have mM0h2 := ZIv.mem_mul hS (ZIv.mem_mul hS mf1 mf2) mf3
  have hM0_eq : (fs σ / fsu σ) ^ 2 / (fsu σ * (Rs * Rs ^ 2)) *
      (((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) / (fsu σ - σ - fdr σ) ^ 2) *
      (((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / (16 * (fdc σ) ^ 2 * (1 + fsu σ * (σ - fdr σ)))) =
      (fM0 σ / 2) ^ 2 := by
    rw [fM0_half_sq_eq, fKB_sq_eq]
    have hR_eq : fR σ = (fsu σ * Rs)⁻¹ := by
      dsimp only [Rs]; field_simp [hsu_pos.ne', (fR_pos σ).ne']
    rw [hR_eq]
    field_simp [hsu_pos.ne', hRs_pos.ne', hsub_pos.ne', (fdc_pos σ).ne', (fr2_inv_pos σ).ne']
  rw [hM0_eq] at mM0h2
  have hM0 : fM0 σ / 2 ≤ (M0_lim : ℝ) / 100 := by
    have hsq := ZIv.mem_le_of_mul_le hS mM0h2 (num := M0_lim * M0_lim) (den := 10000) (by norm_num)
      hM0_chk
    have hsq2 : (fM0 σ / 2) ^ 2 ≤ ((M0_lim : ℝ) / 100) ^ 2 := by push_cast at hsq; linarith
    have hnn : 0 ≤ (M0_lim : ℝ) / 100 := div_nonneg (by exact_mod_cast hM0_nn) (by norm_num)
    nlinarith only [hsq2, hM0_nn_real, hnn]
  refine ⟨hM0, ?_, ?_⟩
  · intro hm0
    simp only [hm0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      show ¬ (0 = 1) by decide] at hokAQ hokGap
    rcases hokAQ with ⟨⟨⟨hdenT_lo, hden3_lo⟩, hA_chk⟩, hQ_chk⟩
    rcases hokGap with ⟨hrl_chk, hrh_chk⟩
    have mwre := ZIv.mem_neg (ZIv.mem_add (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_constQ hS (num := 3) (by norm_num : (0 : ℤ) < 2)) mdelta)
    have mwim := ZIv.mem_mul hS msig mdc
    have mkRe := ZIv.mem_divPos hS hYsqlo (ZIv.mem_mul hS ms_div_su mYre) mYsq
    rw [fs_div_fsu, ← (pos_kap_re_im σ).1] at mkRe
    have mkIm := ZIv.mem_divPos hS hYsqlo (ZIv.mem_neg (ZIv.mem_mul hS ms_div_su mdc)) mYsq
    rw [fs_div_fsu, ← (pos_kap_re_im σ).2] at mkIm
    have myw_re := ZIv.mem_sub (ZIv.mem_mul hS mYre mwre) (ZIv.mem_mul hS mdc mwim)
    have myw_im := ZIv.mem_add (ZIv.mem_mul hS mYre mwim) (ZIv.mem_mul hS mdc mwre)
    have mdenT := ZIv.mem_mul hS (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 3) (by norm_num) mdc) mYsq
    have mTRe := ZIv.mem_divPos hS hdenT_lo (ZIv.mem_neg (ZIv.mem_mul hS (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 2) (by norm_num) mtau) myw_im)) mdenT
    rw [← (pos_T0_re_im σ).1] at mTRe
    have mTIm := ZIv.mem_divPos hS hdenT_lo (ZIv.mem_neg (ZIv.mem_mul hS (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 2) (by norm_num) mtau) myw_re)) mdenT
    rw [← (pos_T0_re_im σ).2] at mTIm
    have md1Re := ZIv.mem_add (ZIv.mem_sub (by
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          ZIv.mem_const hS (-2))
      (by
          simpa only [Int.cast_one, Int.cast_ofNat] using
            ZIv.mem_scaleQ hS (num := 1) (den := 2) (by norm_num) (by norm_num) mkRe))
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleQ hS (num := 3) (den := 2) (by norm_num) (by norm_num) mTRe)
    have hre1 : (fd1 σ).re = -2 - (1 / 2 : ℝ) * (fkap σ).re + (3 / 2 : ℝ) * (fT0 σ).re := by
      rw [fd1_eq_T0]; simp only [Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.div_ofNat_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_im]; ring
    rw [← hre1] at md1Re
    have md1Im := ZIv.mem_sub
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleQ hS (num := 3) (den := 2) (by norm_num) (by norm_num) mTIm)
      (by
          simpa only [Int.cast_one, Int.cast_ofNat] using
            ZIv.mem_scaleQ hS (num := 1) (den := 2) (by norm_num) (by norm_num) mkIm)
    have him1 : (fd1 σ).im = (3 / 2 : ℝ) * (fT0 σ).im - (1 / 2 : ℝ) * (fkap σ).im := by
      rw [fd1_eq_T0]; simp only [Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.div_ofNat_im,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re]; ring
    rw [← him1] at md1Im
    have hA : fA σ ≤ (A_lim : ℝ) / 100 := by
      unfold fA; simp only [not_lt.mpr hσ0, ↓reduceIte]
      exact ZIv.mem_le_of_mul_le hS (ZIv.mem_cNorm hS md1Re md1Im) (by norm_num : (0 : ℤ) < 100)
        hA_chk
    have mkRe_p := ZIv.mem_add mkRe mone
    have mprod_re := ZIv.mem_sub (ZIv.mem_mul hS mkRe_p mTRe) (ZIv.mem_mul hS mkIm mTIm)
    have mprod_im := ZIv.mem_add (ZIv.mem_mul hS mkRe_p mTIm) (ZIv.mem_mul hS mkIm mTRe)
    have md2Re := ZIv.mem_add (ZIv.mem_sub (by
        simpa only [Int.cast_neg, Int.cast_one] using
          ZIv.mem_const hS (-1))
      (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 4) (by norm_num) mkRe)) mprod_re
    have hre2 : (fd2 σ).re = -1 - 4 * (fkap σ).re + (((fkap σ).re + 1) * (fT0 σ).re - (fkap σ).im *
      (fT0 σ).im) := by
      rw [fd2_eq_T0]; simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.add_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [← hre2] at md2Re
    have md2Im := ZIv.mem_sub mprod_im (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 4) (by norm_num) mkIm)
    have him2 : (fd2 σ).im = (((fkap σ).re + 1) * (fT0 σ).im + (fkap σ).im * (fT0 σ).re) - 4 * (fkap
      σ).im := by
      rw [fd2_eq_T0]; simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
        Complex.add_re, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [← him2] at md2Im
    have md2n := ZIv.mem_cNorm hS md2Re md2Im
    have mZcre := ZIv.mem_sub minv_su msig
    have mYZ_re := ZIv.mem_sub (ZIv.mem_mul hS mYre mZcre) (ZIv.mem_mul hS mdc mdc)
    have mYZ_im := ZIv.mem_add (ZIv.mem_mul hS mYre mdc) (ZIv.mem_mul hS mdc mZcre)
    have mF_re := ZIv.mem_add (ZIv.mem_mul hS mYZ_re mwre) (ZIv.mem_mul hS mYZ_im mwim)
    have mF_im := ZIv.mem_sub (ZIv.mem_mul hS mYZ_im mwre) (ZIv.mem_mul hS mYZ_re mwim)
    have mfac3 := ZIv.mem_mul hS ms_div_su (ZIv.mem_sq hS mR)
    rw [fs_div_fsu] at mfac3
    have mden3 := ZIv.mem_mul hS (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 24) (by norm_num) mdc) (ZIv.mem_sq hS mtau)
    set d3t := ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
      σ)
    have md3tRe := ZIv.mem_divPos hS hden3_lo (ZIv.mem_mul hS mfac3 mF_im) mden3
    rw [← (pos_d3t_re_im σ).1] at md3tRe
    have md3tIm := ZIv.mem_divPos hS hden3_lo (ZIv.mem_neg (ZIv.mem_mul hS mfac3 mF_re)) mden3
    rw [← (pos_d3t_re_im σ).2] at md3tIm
    have md3Re := ZIv.mem_add (ZIv.mem_sub (by
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          ZIv.mem_const hS (-2))
      (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num) mkRe)) md3tRe
    have hre3 : (fd3 σ / fkap σ).re = -2 - 2 * (fkap σ).re + d3t.re := by
      rw [fd3_div_fkap_eq]; simp only [Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [← hre3] at md3Re
    have md3Im := ZIv.mem_sub md3tIm (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_scaleN hS (n := 2) (by norm_num) mkIm)
    have him3 : (fd3 σ / fkap σ).im = d3t.im - 2 * (fkap σ).im := by
      rw [fd3_div_fkap_eq]; simp only [Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [← him3] at md3Im
    have md3n := ZIv.mem_cNorm hS md3Re md3Im
    have mQ := ZIv.mem_add (ZIv.mem_add md2n
      (by
          simpa only [Int.cast_one, Int.cast_ofNat] using
            ZIv.mem_scaleQ hS (num := 1) (den := 2) (by norm_num) (by norm_num) md3n)) mone
    have hQ : fQ σ ≤ (Q_lim : ℝ) / 10 := by
      unfold fQ; simp only [not_lt.mpr hσ0, ↓reduceIte]
      have hrew : ‖fd2 σ‖ + ‖fd3 σ‖ / (2 * ‖fkap σ‖) + 1 = ‖fd2 σ‖ + (1 / 2 : ℝ) * ‖fd3 σ / fkap σ‖
        + 1 := by
        rw [norm_div]; ring
      rw [hrew]
      exact ZIv.mem_le_of_mul_le hS mQ (by norm_num : (0 : ℤ) < 10) hQ_chk
    have mRr1 := ZIv.mem_divPos hS hRslo mr1s mRs
    have hRr1_eq : r1s / Rs = fR σ / fr1 σ := by
      dsimp only [r1s, Rs]; field_simp [hsu_pos.ne', (fR_pos σ).ne', (fr1_pos σ).ne']
    rw [hRr1_eq] at mRr1
    exact ⟨hA, hQ, ZIv.ge_of_mul_le hS mRr1 (by norm_num : (0 : ℤ) < 1000) hrl_chk,
      ZIv.mem_le_of_mul_le hS mRr1 (by norm_num : (0 : ℤ) < 1000) hrh_chk⟩
  · intro hm1
    simp only [hm1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokGap
    rcases hokGap with ⟨⟨⟨hden_d1_lo, hden_dc_lo⟩, hden_g_lo⟩, hgR_chk⟩
    have hsin_pos : 0 < Real.sin (2 * Real.pi / 3 - fth σ) := by
      have hm := fth_mem_Ioo σ
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have mnum_d := ZIv.mem_sub (ZIv.mem_sub (by
        simpa only [Int.cast_ofNat] using
          ZIv.mem_const hS 6)
      (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 2) (by norm_num) (ZIv.mem_mul hS msig mdr_sub_s)))
      (ZIv.mem_mul hS (ZIv.mem_add
        (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 4) (by norm_num) msig)
        (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num) mdr))
          minv_su)
    have mRs_sub := ZIv.mem_divPos hS hden_d1_lo mnum_d (ZIv.mem_add mRs mr1s)
    have hRs_sub_eq : (6 - 2 * (σ * (fdr σ - σ)) - (4 * σ + 2 * fdr σ) * (fsu σ)⁻¹) / (Rs + r1s) =
      Rs - r1s := by
      have hden_ne : Rs + r1s ≠ 0 := (add_pos hRs_pos (div_pos (inv_pos.mpr (fr1_pos σ))
        hsu_pos)).ne'
      rw [div_eq_iff hden_ne]
      have hRs2 : Rs ^ 2 = ((fsu σ)⁻¹ - σ) ^ 2 + (fdc σ) ^ 2 := by
        dsimp only [Rs]; rw [div_pow, fR_inv_sq]; field_simp [hsu_pos.ne']
      have hdiff : (Rs - r1s) * (Rs + r1s) = Rs ^ 2 - r1s ^ 2 := by ring
      rw [hdiff, hRs2, hr1s_eq]
      have hdr2 := fdr_sq σ; have hdc2 := fdc_sq σ; have htau : ftau σ = 1 + σ ^ 2 := rfl
      linear_combination -(hdc2 - hdr2 + 2 * htau)
    rw [hRs_sub_eq] at mRs_sub
    have mdc_sub := ZIv.mem_divPos hS hden_dc_lo
      (ZIv.mem_add (by
          simpa only [Int.cast_ofNat] using
            ZIv.mem_scaleN hS (n := 2) (by norm_num) mdelta)
        (by simpa only [Int.cast_ofNat] using ZIv.mem_const hS 6))
      (ZIv.mem_add mdc (ZIv.mem_mul hS (ZIv.mem_sqrt3 hS) msig))
    have hdc_sub_eq : (2 * (fc σ - ftau σ - 1 / 2) + 6) / (fdc σ + Real.sqrt 3 * σ) = fdc σ -
      Real.sqrt 3 * σ := by
      have hden_ne : fdc σ + Real.sqrt 3 * σ ≠ 0 := (add_pos_of_pos_of_nonneg (fdc_pos σ)
        (mul_nonneg (Real.sqrt_nonneg 3) hσ0)).ne'
      rw [div_eq_iff hden_ne]
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hdc2 := fdc_sq σ; have htau : ftau σ = 1 + σ ^ 2 := rfl
      linear_combination -hdc2 + σ ^ 2 * hsq3 - 3 * htau
    rw [hdc_sub_eq] at mdc_sub
    have mden_g := ZIv.mem_add (ZIv.mem_mul hS (ZIv.mem_sqrt3 hS) minv_su) mdc_sub
    have mgapR := ZIv.mem_divPos hS hden_g_lo
      (by simpa only [Int.cast_ofNat] using ZIv.mem_scaleN hS (n := 2) (by norm_num) mRs_sub) mden_g
    have hgapR_eq : 2 * (Rs - r1s) / (Real.sqrt 3 * (fsu σ)⁻¹ + (fdc σ - Real.sqrt 3 * σ)) =
        (1 - fR σ / fr1 σ) / Real.sin (2 * Real.pi / 3 - fth σ) := by
      have hsin_eq := sin_two_pi_div_three_sub_fth σ
      rw [hsin_eq]
      have hden1 : Real.sqrt 3 + fsu σ * (fdc σ - Real.sqrt 3 * σ) ≠ 0 := by
        intro h0; rw [hsin_eq, h0, zero_mul, zero_div] at hsin_pos; exact lt_irrefl 0 hsin_pos
      have hden2 : Real.sqrt 3 * (fsu σ)⁻¹ + (fdc σ - Real.sqrt 3 * σ) ≠ 0 := by
        intro h0; apply hden1
        have := congrArg (fun x => fsu σ * x) h0; field_simp [hsu_pos.ne'] at this; linarith
      dsimp only [Rs, r1s]
      field_simp [hsu_pos.ne', (fR_pos σ).ne', (fr1_pos σ).ne', hden1, hden2]
    rw [hgapR_eq] at mgapR
    exact (le_div_iff₀ hsin_pos).mp (ZIv.ge_of_mul_le hS mgapR (by norm_num : (0 : ℤ) < 100)
      hgR_chk)

/-! ### 4. Certified Single-Point Trig Endpoints & All 13 Compact Box `decide` Certificates -/

/-- Pure-`Int` single-point `cos(fth σ), sin(fth σ)` certificate at `σ = ±(a/S)`. -/
def ptTrigCheckZ (S : ℕ) (isNeg : Bool) (cLo cHi sLo sHi : ℤ) (B : FerrariZBox) : Bool :=
  let Sz : ℤ := (S : ℤ)
  if isNeg then
    let numC := B.suIv.add B.sigIv
    let den := ZIv.cNorm S numC B.dcIv
    let co := numC.divPos S den
    let si := B.dcIv.divPos S den
    decide (0 < den.lo) &&
    decide (cLo * Sz ≤ co.lo * 10000) && decide (co.hi * 10000 ≤ cHi * Sz) &&
    decide (sLo * Sz ≤ si.lo * 10000) && decide (si.hi * 10000 ≤ sHi * Sz)
  else
    let numC := (ZIv.const S 1).sub (B.suIv.mul S B.sigIv)
    let sdc := B.suIv.mul S B.dcIv
    let den := ZIv.cNorm S numC sdc
    let co := numC.divPos S den
    let si := sdc.divPos S den
    decide (0 < den.lo) &&
    decide (cLo * Sz ≤ co.lo * 10000) && decide (co.hi * 10000 ≤ cHi * Sz) &&
    decide (sLo * Sz ≤ si.lo * 10000) && decide (si.hi * 10000 ≤ sHi * Sz)

private theorem ptTrigCheckZ_sound {S : ℕ} (hS : 0 < S) {isNeg : Bool} {a cLo cHi sLo sHi : ℤ}
    (ha0 : 0 ≤ a)
    (hvalid : (mkFerrariZBox S a a).valid S = true)
    (hchk : ptTrigCheckZ S isNeg cLo cHi sLo sHi (mkFerrariZBox S a a) = true) :
    let σ : ℝ := if isNeg then -((a : ℝ) / (S : ℝ)) else (a : ℝ) / (S : ℝ)
    (cLo : ℝ) / 10000 ≤ Real.cos (fth σ) ∧ Real.cos (fth σ) ≤ (cHi : ℝ) / 10000 ∧
    (sLo : ℝ) / 10000 ≤ Real.sin (fth σ) ∧ Real.sin (fth σ) ≤ (sHi : ℝ) / 10000 := by
  set B := mkFerrariZBox S a a
  have hB : B.Mem S ((a : ℝ) / (S : ℝ)) := ferrariZBox_sound hvalid ⟨le_rfl, le_rfl⟩
  rcases hB with ⟨ma, _, _, msu, _, mdc⟩
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have _haR : 0 ≤ (a : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast ha0) hSR.le
  unfold ptTrigCheckZ at hchk
  cases isNeg with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hden_lo, hcLo⟩, hcHi⟩, hsLo⟩, hsHi⟩
    set x : ℝ := (a : ℝ) / (S : ℝ)
    set σ : ℝ := -x
    have hV : fsu σ = (fsu x)⁻¹ := fsu_neg x
    have hdc : fdc σ = fdc x := (fdc_neg σ).symm.trans (by simp [σ])
    have hV_pos : 0 < fsu x := fsu_pos x
    set w : ℂ := ((fsu x + x : ℝ) : ℂ) + (fdc x : ℂ) * Complex.I
    have hw_re : w.re = fsu x + x := by
      dsimp only [w]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    have hw_im : w.im = fdc x := by
      dsimp only [w]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    have hw_norm : ‖w‖ = Real.sqrt ((fsu x + x) ^ 2 + (fdc x) ^ 2) := by
      have hsq : ‖w‖ ^ 2 = (Real.sqrt ((fsu x + x) ^ 2 + (fdc x) ^ 2)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im, Real.sq_sqrt (by positivity)]; ring
      nlinarith only [hsq, norm_nonneg w, Real.sqrt_nonneg ((fsu x + x) ^ 2 + (fdc x) ^ 2)]
    have hRinv : (fR σ)⁻¹ = ‖w‖ / fsu x := by
      rw [hw_norm, fR_inv_eq_sqrt_neg]
      have hx_eq : -σ = x := by dsimp only [σ]; ring
      rw [hx_eq]
    have hcos_eq : Real.cos (fth σ) = (fsu x + x) / ‖w‖ := by
      rw [cos_fth, hV, show (fR σ) = fsu x / ‖w‖ by
        have h1 := congrArg Inv.inv hRinv; rw [inv_inv, inv_div] at h1; exact h1]
      have hw_ne : w ≠ 0 := by
        intro h0
        have hi := congrArg Complex.im h0
        rw [hw_im, Complex.zero_im] at hi
        exact (fdc_pos x).ne' hi
      dsimp only [σ]
      field_simp [hV_pos.ne', (norm_pos_iff.mpr hw_ne).ne']
      ring
    have hsin_eq : Real.sin (fth σ) = fdc x / ‖w‖ := by
      rw [sin_fth_eq_neg, show -σ = x by dsimp only [σ]; ring, ← hw_norm]
    have mnum := ZIv.mem_add msu ma
    have mden : (ZIv.cNorm S (B.suIv.add B.sigIv) B.dcIv).Mem S ‖w‖ :=
      ZIv.mem_cNorm hS (by rw [hw_re]; exact mnum) (by rw [hw_im]; exact mdc)
    have mco := ZIv.mem_divPos hS hden_lo mnum mden
    have msi := ZIv.mem_divPos hS hden_lo mdc mden
    rw [← hcos_eq] at mco; rw [← hsin_eq] at msi
    exact ⟨ZIv.ge_of_mul_le hS mco (by norm_num : (0 : ℤ) < 10000) hcLo,
           ZIv.mem_le_of_mul_le hS mco (by norm_num : (0 : ℤ) < 10000) hcHi,
           ZIv.ge_of_mul_le hS msi (by norm_num : (0 : ℤ) < 10000) hsLo,
           ZIv.mem_le_of_mul_le hS msi (by norm_num : (0 : ℤ) < 10000) hsHi⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hden_lo, hcLo⟩, hcHi⟩, hsLo⟩, hsHi⟩
    set σ : ℝ := (a : ℝ) / (S : ℝ)
    set w : ℂ := ((1 - fsu σ * σ : ℝ) : ℂ) + ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I
    have hw_re : w.re = 1 - fsu σ * σ := by
      dsimp only [w]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    have hw_im : w.im = fsu σ * fdc σ := by
      dsimp only [w]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im]; ring
    have hRinv : (fR σ)⁻¹ = ‖w‖ := by
      have hsq : ((fR σ)⁻¹) ^ 2 = ‖w‖ ^ 2 := by
        rw [fR_inv_sq, Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
      nlinarith only [hsq, inv_pos.mpr (fR_pos σ), norm_nonneg w]
    have hcos_eq : Real.cos (fth σ) = (1 - fsu σ * σ) / ‖w‖ := by
      rw [cos_fth, ← hRinv, div_inv_eq_mul]
    have hsin_eq : Real.sin (fth σ) = (fsu σ * fdc σ) / ‖w‖ := by
      rw [sin_fth, ← hRinv, div_inv_eq_mul]
    have mone : (ZIv.const S 1).Mem S (1 : ℝ) := by simpa using ZIv.mem_const hS 1
    have mnum := ZIv.mem_sub mone (ZIv.mem_mul hS msu ma)
    have msdc := ZIv.mem_mul hS msu mdc
    have mden : (ZIv.cNorm S _ _).Mem S ‖w‖ :=
      ZIv.mem_cNorm hS (by rw [hw_re]; exact mnum) (by rw [hw_im]; exact msdc)
    have mco := ZIv.mem_divPos hS hden_lo mnum mden
    have msi := ZIv.mem_divPos hS hden_lo msdc mden
    rw [← hcos_eq] at mco; rw [← hsin_eq] at msi
    exact ⟨ZIv.ge_of_mul_le hS mco (by norm_num : (0 : ℤ) < 10000) hcLo,
           ZIv.mem_le_of_mul_le hS mco (by norm_num : (0 : ℤ) < 10000) hcHi,
           ZIv.ge_of_mul_le hS msi (by norm_num : (0 : ℤ) < 10000) hsLo,
           ZIv.mem_le_of_mul_le hS msi (by norm_num : (0 : ℤ) < 10000) hsHi⟩

private theorem pt_neg3_trig :
    (865 / 10000 : ℝ) ≤ Real.sin (fth (-3)) := by
  have hv : (mkFerrariZBox 65536 (3 * 65536) (3 * 65536)).valid 65536 = true := by decide
  have hc : ptTrigCheckZ 65536 true 9900 10000 865 900 (mkFerrariZBox 65536 (3 * 65536) (3 * 65536))
    = true := by decide
  have h := ptTrigCheckZ_sound (by norm_num : 0 < 65536) (by norm_num : (0 : ℤ) ≤ 3 * 65536) hv hc
  simp only [↓reduceIte, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] at h
  have h3 : -((3 * 65536 : ℝ) / 65536) = (-3 : ℝ) := by norm_num
  rw [h3] at h; exact h.2.2.1

private theorem pt_neg3div2_trig :
    (9600 / 10000 : ℝ) ≤ Real.cos (fth (-(3 / 2 : ℝ))) ∧
    Real.cos (fth (-(3 / 2 : ℝ))) ≤ (9700 / 10000 : ℝ) ∧
    (2600 / 10000 : ℝ) ≤ Real.sin (fth (-(3 / 2 : ℝ))) ∧
    Real.sin (fth (-(3 / 2 : ℝ))) ≤ (2700 / 10000 : ℝ) := by
  have hv : (mkFerrariZBox 4096 6144 6144).valid 4096 = true := by decide
  have hc : ptTrigCheckZ 4096 true 9600 9700 2600 2700 (mkFerrariZBox 4096 6144 6144) = true := by
    decide
  have h := ptTrigCheckZ_sound (by norm_num : 0 < 4096) (by norm_num : (0 : ℤ) ≤ 6144) hv hc
  simp only [↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat] at h
  have h1 : -((6144 : ℝ) / 4096) = -(3 / 2 : ℝ) := by norm_num
  rw [h1] at h; exact h

private theorem pt_neg1div2_trig :
    (7300 / 10000 : ℝ) ≤ Real.cos (fth (-(1 / 2 : ℝ))) ∧
    Real.cos (fth (-(1 / 2 : ℝ))) ≤ (7400 / 10000 : ℝ) ∧
    (6800 / 10000 : ℝ) ≤ Real.sin (fth (-(1 / 2 : ℝ))) ∧
    Real.sin (fth (-(1 / 2 : ℝ))) ≤ (6900 / 10000 : ℝ) := by
  have hv : (mkFerrariZBox 4096 2048 2048).valid 4096 = true := by decide
  have hc : ptTrigCheckZ 4096 true 7300 7400 6800 6900 (mkFerrariZBox 4096 2048 2048) = true := by
    decide
  have h := ptTrigCheckZ_sound (by norm_num : 0 < 4096) (by norm_num : (0 : ℤ) ≤ 2048) hv hc
  simp only [↓reduceIte, Int.cast_ofNat, Nat.cast_ofNat] at h
  have h1 : -((2048 : ℝ) / 4096) = -(1 / 2 : ℝ) := by norm_num
  rw [h1] at h; exact h

private theorem pt_zero_trig :
    (3600 / 10000 : ℝ) ≤ Real.cos (fth 0) ∧ Real.cos (fth 0) ≤ (3700 / 10000 : ℝ) := by
  have hv : (mkFerrariZBox 4096 0 0).valid 4096 = true := by decide
  have hc : ptTrigCheckZ 4096 false 3600 3700 9200 9400 (mkFerrariZBox 4096 0 0) = true := by decide
  have h := ptTrigCheckZ_sound (by norm_num : 0 < 4096) (by norm_num : (0 : ℤ) ≤ 0) hv hc
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Nat.cast_ofNat, zero_div] at h
  exact ⟨h.1, h.2.1⟩

private theorem pt_one_trig :
    (-(2650 / 10000 : ℝ)) ≤ Real.cos (fth 1) ∧ Real.cos (fth 1) ≤ -(2500 / 10000 : ℝ) := by
  have hv : (mkFerrariZBox 4096 4096 4096).valid 4096 = true := by decide
  have hc : ptTrigCheckZ 4096 false (-2650) (-2500) 9600 9700 (mkFerrariZBox 4096 4096 4096) = true
    := by decide
  have h := ptTrigCheckZ_sound (by norm_num : 0 < 4096) (by norm_num : (0 : ℤ) ≤ 4096) hv hc
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat,
    div_self (by norm_num : (4096 : ℝ) ≠ 0)] at h
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

private theorem pt_two_trig :
    (-(4250 / 10000 : ℝ)) ≤ Real.cos (fth 2) ∧ Real.cos (fth 2) ≤ -(4100 / 10000 : ℝ) := by
  have hv : (mkFerrariZBox 4096 8192 8192).valid 4096 = true := by decide
  have hc : ptTrigCheckZ 4096 false (-4250) (-4100) 9000 9200 (mkFerrariZBox 4096 8192 8192) = true
    := by decide
  have h := ptTrigCheckZ_sound (by norm_num : 0 < 4096) (by norm_num : (0 : ℤ) ≤ 8192) hv hc
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] at h
  have h2 : (8192 : ℝ) / 4096 = 2 := by norm_num
  rw [h2] at h; exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

private theorem cos_fth_anti {a b : ℝ} (hab : a ≤ b) : Real.cos (fth b) ≤ Real.cos (fth a) := by
  have hma := fth_mem_Ioo a; have hmb := fth_mem_Ioo b
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨hma.1.le, by linarith [hma.2, Real.pi_pos]⟩
    ⟨hmb.1.le, by linarith [hmb.2, Real.pi_pos]⟩
    (fth_strictMono.monotone hab)

private theorem sin_fth_mono_neg {a b : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) :
    Real.sin (fth a) ≤ Real.sin (fth b) := by
  have hca := cos_fth_anti (le_trans hab hb0)
  have hcb := cos_fth_anti hb0
  have hc0 : 0 < Real.cos (fth 0) := by linarith [pt_zero_trig.1]
  have hma := fth_mem_Ioo a; have hmb := fth_mem_Ioo b
  have hta : fth a ≤ Real.pi / 2 := by
    by_contra hlt; push Not at hlt
    have : Real.cos (fth a) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [hma.2,
      Real.pi_pos])
    linarith
  have htb : fth b ≤ Real.pi / 2 := by
    by_contra hlt; push Not at hlt
    have : Real.cos (fth b) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [hmb.2,
      Real.pi_pos])
    linarith
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [hma.1, Real.pi_pos], hta⟩
    ⟨by linarith [hmb.1, Real.pi_pos], htb⟩
    (fth_strictMono.monotone hab)

-- The 13 kernel-verified pure-`Int` box certificates covering `[-10, 4]` at `S = 4096`
private theorem cert_M2 :
    checkZRange 4096 0 32 64 (negBoxCheckZ 4096 0 275 102 0 0 30 31 0 0 595 702) = true := by
      decide +kernel

private theorem cert_M1 :
    checkZRange 4096 2048 32 128 (negBoxCheckZ 4096 0 245 260 0 0 21 31 0 0 670 868) = true := by
      decide +kernel

private theorem cert_ML :
    checkZRange 4096 6144 48 128 (negBoxCheckZ 4096 1 220 0 68 460 35 31 500 605 0 0) = true := by
      decide +kernel

private theorem cert_L1a :
    checkZRange 4096 12288 64 64 (negBoxCheckZ 4096 2 215 0 62 360 35 31 535 605 0 0) = true := by
      decide +kernel

private theorem cert_L1b :
    checkZRange 4096 16384 64 64 (negBoxCheckZ 4096 2 215 0 62 360 35 31 535 605 0 0) = true := by
      decide +kernel

private theorem cert_L2a :
    checkZRange 4096 20480 160 64 (negBoxCheckZ 4096 2 215 0 62 360 35 31 535 605 0 0) = true := by
      decide +kernel

private theorem cert_L2b :
    checkZRange 4096 30720 160 64 (negBoxCheckZ 4096 2 215 0 62 360 35 31 535 605 0 0) = true := by
      decide +kernel

private theorem cert_M3a :
    checkZRange 4096 0 32 32 (posBoxCheckZ 4096 0 275 76 185 590 750 0) = true := by decide +kernel

private theorem cert_M3b :
    checkZRange 4096 1024 48 64 (posBoxCheckZ 4096 0 275 76 185 590 750 0) = true := by
      decide +kernel

private theorem cert_M4a :
    checkZRange 4096 4096 32 32 (posBoxCheckZ 4096 0 302 85 70 715 878 0) = true := by
      decide +kernel

private theorem cert_M4b :
    checkZRange 4096 5120 48 64 (posBoxCheckZ 4096 0 302 85 70 715 878 0) = true := by
      decide +kernel

private theorem cert_Ra :
    checkZRange 4096 8192 32 64 (posBoxCheckZ 4096 1 0 0 58 0 0 132) = true := by decide +kernel

private theorem cert_Rb :
    checkZRange 4096 10240 96 64 (posBoxCheckZ 4096 1 0 0 58 0 0 132) = true := by decide +kernel

/-! ### 5. Unified All-`ℝ` 3-Regime Envelope Theorems -/

/-- Complete Regime L envelope for ALL `σ ≤ -3`. -/
theorem regimeL_bounds {σ : ℝ} (hσ : σ ≤ -3) :
    fA σ ≤ 215 / 100 ∧
    fQ σ ≤ (62 / 100 : ℝ) / (Real.sin (fth σ)) ^ 2 + (360 / 100 : ℝ) / Real.sin (fth σ) ∧
    fKA σ ≤ (35 / 100 : ℝ) * Real.sin (fth σ) ∧
    fKB σ ≤ 31 / 100 ∧
    (535 / 1000 : ℝ) * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ ∧
    1 - fR σ / fr1 σ ≤ (605 / 1000 : ℝ) * Real.sin (fth σ) ∧
    (245 / 100 : ℝ) * fu σ ≤ (Real.sin (fth σ)) ^ 3 ∧
    Real.sin (fth σ) ≤ 92 / 1000 := by
  have hcube := sin_fth_cube_ge_of_le_neg_three hσ
  have hsle := sin_fth_le_of_le_neg_three hσ
  by_cases h10 : σ ≤ -10
  · rcases regimeL_tail_bounds h10 with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6, hcube, hsle⟩
  · by_cases h5 : σ ≤ -5
    · by_cases h75 : σ ≤ -(15 / 2 : ℝ)
      · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 :
        ℤ) < 160)
            cert_L2b (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
        have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by
          norm_num)
          (by linarith) hB hchk
        rcases hs.2.2.2 (by decide) with ⟨hQ, hKA, hgl, hgh⟩
        exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
               by simpa using hgl, by simpa using hgh, hcube, hsle⟩
      · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 :
        ℤ) < 160)
            cert_L2a (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
        have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by
          norm_num)
          (by linarith) hB hchk
        rcases hs.2.2.2 (by decide) with ⟨hQ, hKA, hgl, hgh⟩
        exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
               by simpa using hgl, by simpa using hgh, hcube, hsle⟩
    · by_cases h4 : σ ≤ -4
      · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 :
        ℤ) < 64)
            cert_L1b (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
        have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by
          norm_num)
          (by linarith) hB hchk
        rcases hs.2.2.2 (by decide) with ⟨hQ, hKA, hgl, hgh⟩
        exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
               by simpa using hgl, by simpa using hgh, hcube, hsle⟩
      · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 :
        ℤ) < 64)
            cert_L1a (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
        have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by
          norm_num)
          (by linarith) hB hchk
        rcases hs.2.2.2 (by decide) with ⟨hQ, hKA, hgl, hgh⟩
        exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
               by simpa using hgl, by simpa using hgh, hcube, hsle⟩

/-- Complete Regime ML envelope for ALL `σ ∈ [-3, -3/2]`. -/
theorem regimeML_bounds {σ : ℝ} (hσ1 : -3 ≤ σ) (hσ2 : σ ≤ -(3 / 2 : ℝ)) :
    fA σ ≤ 220 / 100 ∧
    fQ σ ≤ (68 / 100 : ℝ) / (Real.sin (fth σ)) ^ 2 + (460 / 100 : ℝ) / Real.sin (fth σ) ∧
    fKA σ ≤ (35 / 100 : ℝ) * Real.sin (fth σ) ∧
    fKB σ ≤ 31 / 100 ∧
    (500 / 1000 : ℝ) * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ ∧
    1 - fR σ / fr1 σ ≤ (605 / 1000 : ℝ) * Real.sin (fth σ) ∧
    865 / 10000 ≤ Real.sin (fth σ) ∧
    Real.sin (fth σ) ≤ 270 / 1000 := by
  rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 128) (by norm_num : (0 : ℤ) <
    48)
      cert_ML (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
  have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hB hchk
  rcases hs.2.2.2 (by decide) with ⟨hQ, hKA, hgl, hgh⟩
  have hslo : (865 / 10000 : ℝ) ≤ Real.sin (fth σ) :=
    le_trans pt_neg3_trig (sin_fth_mono_neg hσ1 (by linarith))
  have hshi : Real.sin (fth σ) ≤ 270 / 1000 :=
    le_trans (sin_fth_mono_neg hσ2 (by norm_num)) (by linarith [pt_neg3div2_trig.2.2.2])
  exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
         by simpa using hgl, by simpa using hgh, hslo, hshi⟩

/-- Complete constant-box envelope on `M1 = [-3/2, -1/2]`. -/
theorem boxM1_bounds {σ : ℝ} (hσ1 : -(3 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ -(1 / 2 : ℝ)) :
    fA σ ≤ 245 / 100 ∧ fQ σ ≤ 260 / 10 ∧ fKA σ ≤ 21 / 100 ∧ fKB σ ≤ 31 / 100 ∧
    670 / 1000 ≤ fR σ / fr1 σ ∧ fR σ / fr1 σ ≤ 868 / 1000 ∧
    248 / 1000 ≤ Real.sin (fth σ) ∧ |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 390 / 100 ∧
    71 / 100 ≤ Real.cos (fth σ) ∧ Real.cos (fth σ) ≤ 985 / 1000 := by
  rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 128) (by norm_num : (0 : ℤ) <
    32)
      cert_M1 (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
  have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hB hchk
  rcases hs.2.2.1 rfl with ⟨hQ, hKA, hrl, hrh⟩
  have hsin_lb : (2600 / 10000 : ℝ) ≤ Real.sin (fth σ) :=
    le_trans pt_neg3div2_trig.2.2.1 (sin_fth_mono_neg hσ1 (by linarith))
  have hcos_lb : (7300 / 10000 : ℝ) ≤ Real.cos (fth σ) :=
    le_trans pt_neg1div2_trig.1 (cos_fth_anti hσ2)
  have hcos_ub : Real.cos (fth σ) ≤ 9700 / 10000 :=
    le_trans (cos_fth_anti hσ1) pt_neg3div2_trig.2.1
  have hcot : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 390 / 100 := by
    rw [abs_of_pos (div_pos (by linarith) (sin_fth_pos σ)), div_le_iff₀ (sin_fth_pos σ)]
    linarith
  exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
         by simpa using hrl, by simpa using hrh, by linarith, hcot, by linarith, by linarith⟩

/-- Complete constant-box envelope on `M2 = [-1/2, 0]`. -/
theorem boxM2_bounds {σ : ℝ} (hσ1 : -(1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 0) :
    fA σ ≤ 275 / 100 ∧ fQ σ ≤ 102 / 10 ∧ fKA σ ≤ 30 / 100 ∧ fKB σ ≤ 31 / 100 ∧
    595 / 1000 ≤ fR σ / fr1 σ ∧ fR σ / fr1 σ ≤ 702 / 1000 ∧
    640 / 1000 ≤ Real.sin (fth σ) ∧ |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 114 / 100 ∧
    34 / 100 ≤ Real.cos (fth σ) ∧ Real.cos (fth σ) ≤ 755 / 1000 := by
  rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 : ℤ) <
    32)
      cert_M2 (σ := -σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
  have hs := negBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by norm_num) (by norm_num)
    hσ2 hB hchk
  rcases hs.2.2.1 rfl with ⟨hQ, hKA, hrl, hrh⟩
  have hsin_lb : (6800 / 10000 : ℝ) ≤ Real.sin (fth σ) :=
    le_trans pt_neg1div2_trig.2.2.1 (sin_fth_mono_neg hσ1 hσ2)
  have hcos_lb : (3600 / 10000 : ℝ) ≤ Real.cos (fth σ) :=
    le_trans pt_zero_trig.1 (cos_fth_anti hσ2)
  have hcos_ub : Real.cos (fth σ) ≤ 7400 / 10000 :=
    le_trans (cos_fth_anti hσ1) pt_neg1div2_trig.2.1
  have hcot : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 114 / 100 := by
    rw [abs_of_pos (div_pos (by linarith) (sin_fth_pos σ)), div_le_iff₀ (sin_fth_pos σ)]
    linarith
  exact ⟨by simpa using hs.1, by simpa using hQ, by simpa using hKA, by simpa using hs.2.1,
         by simpa using hrl, by simpa using hrh, by linarith, hcot, by linarith, by linarith⟩

/-- Complete constant-box envelope on `M3 = [0, 1]`. -/
theorem boxM3_bounds {σ : ℝ} (hσ1 : 0 ≤ σ) (hσ2 : σ ≤ 1) :
    fA σ ≤ 275 / 100 ∧ fQ σ ≤ 76 / 10 ∧ fM0 σ / 2 ≤ 185 / 100 ∧
    590 / 1000 ≤ fR σ / fr1 σ ∧ fR σ / fr1 σ ≤ 750 / 1000 ∧
    880 / 1000 ≤ Real.sin (fth σ) ∧ |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 42 / 100 ∧
    -(40 / 100 : ℝ) ≤ Real.cos (fth σ) ∧ Real.cos (fth σ) ≤ 39 / 100 := by
  have hcos_lb : -(2650 / 10000 : ℝ) ≤ Real.cos (fth σ) := le_trans pt_one_trig.1 (cos_fth_anti hσ2)
  have hcos_ub : Real.cos (fth σ) ≤ 3700 / 10000 := le_trans (cos_fth_anti hσ1) pt_zero_trig.2
  have hsin_lb : (92 / 100 : ℝ) ≤ Real.sin (fth σ) := by
    have hsq : (92 / 100 : ℝ) ^ 2 ≤ (Real.sin (fth σ)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (fth σ)
      nlinarith only [hsc, hcos_lb, hcos_ub]
    nlinarith only [hsq, sin_fth_pos σ]
  have hcot : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 42 / 100 := by
    rw [abs_div, abs_of_pos (sin_fth_pos σ), div_le_iff₀ (sin_fth_pos σ), abs_le]
    constructor <;> linarith
  by_cases hq : σ ≤ 1 / 4
  · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 32) (by norm_num : (0 : ℤ)
    < 32)
        cert_M3a (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
    have hs := posBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) hσ1 (by intro h; cases h)
      hB hchk
    rcases hs.2.1 rfl with ⟨hA, hQ, hrl, hrh⟩
    exact ⟨by simpa using hA, by simpa using hQ, by simpa using hs.1,
           by simpa using hrl, by simpa using hrh, by linarith, hcot, by linarith, by linarith⟩
  · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 : ℤ)
    < 48)
        cert_M3b (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
    have hs := posBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) hσ1 (by intro h; cases h)
      hB hchk
    rcases hs.2.1 rfl with ⟨hA, hQ, hrl, hrh⟩
    exact ⟨by simpa using hA, by simpa using hQ, by simpa using hs.1,
           by simpa using hrl, by simpa using hrh, by linarith, hcot, by linarith, by linarith⟩

/-- Complete constant-box envelope on `M4 = [1, 2]`. -/
theorem boxM4_bounds {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) :
    fA σ ≤ 302 / 100 ∧ fQ σ ≤ 85 / 10 ∧ fM0 σ / 2 ≤ 70 / 100 ∧
    715 / 1000 ≤ fR σ / fr1 σ ∧ fR σ / fr1 σ ≤ 878 / 1000 ∧
    860 / 1000 ≤ Real.sin (fth σ) ∧ |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 49 / 100 ∧
    -(44 / 100 : ℝ) ≤ Real.cos (fth σ) ∧ Real.cos (fth σ) ≤ -(23 / 100 : ℝ) := by
  have hcos_lb : -(4250 / 10000 : ℝ) ≤ Real.cos (fth σ) := le_trans pt_two_trig.1 (cos_fth_anti hσ2)
  have hcos_ub : Real.cos (fth σ) ≤ -(2500 / 10000 : ℝ) := le_trans (cos_fth_anti hσ1) pt_one_trig.2
  have hsin_lb : (90 / 100 : ℝ) ≤ Real.sin (fth σ) := by
    have hsq : (90 / 100 : ℝ) ^ 2 ≤ (Real.sin (fth σ)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (fth σ)
      nlinarith only [hsc, hcos_lb, hcos_ub]
    nlinarith only [hsq, sin_fth_pos σ]
  have hcot : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 49 / 100 := by
    rw [abs_div, abs_of_pos (sin_fth_pos σ), div_le_iff₀ (sin_fth_pos σ), abs_le]
    constructor <;> linarith
  by_cases hq : σ ≤ 5 / 4
  · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 32) (by norm_num : (0 : ℤ)
    < 32)
        cert_M4a (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
    have hs := posBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num)
      (by linarith) (by intro h; cases h) hB hchk
    rcases hs.2.1 rfl with ⟨hA, hQ, hrl, hrh⟩
    exact ⟨by simpa using hA, by simpa using hQ, by simpa using hs.1,
           by simpa using hrl, by simpa using hrh, by linarith, hcot, by linarith, by linarith⟩
  · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 : ℤ)
    < 48)
        cert_M4b (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
    have hs := posBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num)
      (by linarith) (by intro h; cases h) hB hchk
    rcases hs.2.1 rfl with ⟨hA, hQ, hrl, hrh⟩
    exact ⟨by simpa using hA, by simpa using hQ, by simpa using hs.1,
           by simpa using hrl, by simpa using hrh, by linarith, hcot, by linarith, by linarith⟩

/-- Complete Regime R envelope for ALL `σ ≥ 2`. -/
theorem regimeR_bounds {σ : ℝ} (hσ : 2 ≤ σ) :
    fA σ ≤ 315 / 100 ∧
    fQ σ ≤ 920 / 100 ∧
    fM0 σ / 2 ≤ 58 / 100 ∧
    (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) ≤ 1 - fR σ / fr1 σ ∧
    866 / 1000 ≤ Real.sin (fth σ) ∧
    |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 58 / 100 ∧
    |Real.cos (fth σ)| ≤ 1 / 2 := by
  have hAQ := regimeR_AQ_bounds (by linarith : 1 ≤ σ)
  have htrig := regimeR_trig_bounds hσ
  have hr2 : (235 / 1000 : ℝ) ≤ 1 + fsu σ * (σ - fdr σ) := by linarith [fr2_inv_gt_of_ge_two hσ]
  have hM0_gap : fM0 σ / 2 ≤ 58 / 100 ∧
      (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) ≤ 1 - fR σ / fr1 σ := by
    by_cases h4 : 4 ≤ σ
    · exact regimeR_tail_bounds h4
    · by_cases h25 : σ ≤ 5 / 2
      · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 :
        ℤ) < 32)
            cert_Ra (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
        have hs := posBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by linarith) (fun _ =>
          hr2) hB hchk
        exact ⟨by simpa using hs.1, by simpa using hs.2.2 rfl⟩
      · rcases checkZRange_sound (by norm_num : 0 < 4096) (by norm_num : 0 < 64) (by norm_num : (0 :
        ℤ) < 96)
            cert_Rb (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hB, hchk⟩
        have hs := posBoxCheckZ_sound (by norm_num : 0 < 4096) (by norm_num) (by linarith) (fun _ =>
          hr2) hB hchk
        exact ⟨by simpa using hs.1, by simpa using hs.2.2 rfl⟩
  exact ⟨hAQ.2.2.1, hAQ.2.2.2, hM0_gap.1, hM0_gap.2, htrig.1, htrig.2.2, htrig.2.1⟩

end RealRooted.BigDescents132.Lee
