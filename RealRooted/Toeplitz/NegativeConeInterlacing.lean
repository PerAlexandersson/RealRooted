module

public import RealRooted.Toeplitz.NegativeConeCorner
import RealRooted.Toeplitz.BandedNormBound
import RealRooted.Mathlib.LinearAlgebra.Matrix.DesnanotJacobi
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic

/-!
# All-size interlacing in the seven-diagonal negative cone

Let `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³`, `U = δ + 6A + 3B`, `V = δ + 3A + 6B`, with
`A, B > 0`, `δ ≥ 0`, and `L = 8(A + B) + 2δ` (RealRooted issue #2157). This file proves:

* `negativeConeCharpoly_turan`: condensation,
  `P_{n+1}(x)² - P_n(x) P_{n+2}(x) = H_{n+1}(A, B; x) H_{n+1}(B, A; x)`;
* `negativeConeCorner_neg`: the corner minors are even in `x`;
* `abs_lt_of_isRoot_negativeConeCharpoly`: every real root of `P_n` lies in `(-L, L)`;
* `strictInterlacing_of_turan`: the sign induction, for any monic sequence of exact degrees
  with real roots in `(-L, L)` and a strict Turán inequality on `(-L, L)`;
* `negativeConeCharpoly_strictInterlacing`: simple real spectra in `(-L, L)` and strict
  interlacing of consecutive sections in every size, assuming the separation premise of the
  issue for `(A, B)` and `(B, A)` on `0 < x < L`.

The separation premise itself (radial zero barrier and Bernstein certificate in the issue) is
proved in `RealRooted.Toeplitz.NegativeConeSeparation`, which gives the unconditional
`strictInterlacing_negativeConeCharpoly`.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.Toeplitz

private theorem coeff_negativeConeSexticReal (A B δ : ℝ) (m : ℕ) :
    (negativeConeSexticReal A B δ).coeff m =
      if m = 0 then -A else if m = 2 then δ + 6 * A + 3 * B else
      if m = 4 then δ + 3 * A + 6 * B else if m = 6 then -B else 0 := by
  simp only [negativeConeSexticReal, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

/-- The Laurent coefficients of the negative-cone symbol `b`. -/
private theorem bandedSymbol_negativeCone (A B δ : ℝ) (k : ℤ) :
    bandedSymbol (negativeConeSexticReal A B δ) 3 k =
      if k = -3 then -A else if k = -1 then δ + 6 * A + 3 * B else
      if k = 1 then δ + 3 * A + 6 * B else if k = 3 then -B else 0 := by
  unfold bandedSymbol
  by_cases hk : k < -((3 : ℕ) : ℤ)
  · rw [ite_eq_left hk]
    split_ifs <;> lia
  · rw [ite_eq_right hk]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ k + ((3 : ℕ) : ℤ))
    rw [hm, Int.toNat_natCast, coeff_negativeConeSexticReal]
    obtain rfl : k = m - 3 := by lia
    split_ifs <;> lia

/-- The Laurent coefficients of the corner symbol `z (b(z) - x)`. -/
private theorem bandedSymbol_negativeConeCorner (A B δ x : ℝ) (k : ℤ) :
    bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2 k =
      if k = -2 then -A else if k = 0 then δ + 6 * A + 3 * B else if k = 1 then -x else
      if k = 2 then δ + 3 * A + 6 * B else if k = 4 then -B else 0 := by
  unfold bandedSymbol
  by_cases hk : k < -((2 : ℕ) : ℤ)
  · rw [ite_eq_left hk]
    split_ifs <;> lia
  · rw [ite_eq_right hk]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ k + ((2 : ℕ) : ℤ))
    rw [hm, Int.toNat_natCast, coeff_sub, coeff_negativeConeSexticReal, coeff_C_mul,
      coeff_X_pow]
    obtain rfl : k = m - 2 := by lia
    split_ifs <;> first | lia | ring

/-- The symbol `x - b(z)` of the shifted section `x - T_n(b)`. -/
private def shiftedSymbol (A B δ x : ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then x else 0) - bandedSymbol (negativeConeSexticReal A B δ) 3 k

/-- The characteristic polynomial of the `n`th finite section `T_n(b)` of the negative-cone
symbol `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³` (RealRooted issue #2157). -/
def negativeConeCharpoly (A B δ : ℝ) (n : ℕ) : ℝ[X] :=
  (laurentSection (bandedSymbol (negativeConeSexticReal A B δ) 3) n).charpoly

private theorem eval_negativeConeCharpoly (A B δ x : ℝ) (n : ℕ) :
    (negativeConeCharpoly A B δ n).eval x =
      (laurentSection (shiftedSymbol A B δ x) n).det := by
  rw [negativeConeCharpoly, Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, laurentSection,
    shiftedSymbol, sub_eq_zero, Int.natCast_inj, Fin.val_inj]

/-- Dodgson condensation for finite Toeplitz sections. -/
private theorem det_laurentSection_condensation (c : ℤ → ℝ) (n : ℕ) :
    (laurentSection c (n + 2)).det * (laurentSection c n).det =
      (laurentSection c (n + 1)).det ^ 2 -
        (laurentSection (fun k => c (k + 1)) (n + 1)).det *
          (laurentSection (fun k => c (k - 1)) (n + 1)).det := by
  have h := Matrix.det_mul_det_interior (laurentSection c (n + 2))
  have e1 : (laurentSection c (n + 2)).submatrix (fun i : Fin n => i.castSucc.succ)
      (fun i : Fin n => i.castSucc.succ) = laurentSection c n := by
    ext i j
    simp only [Matrix.submatrix_apply, laurentSection, Fin.val_succ, Fin.val_castSucc]
    congr 1
    lia
  have e2 : (laurentSection c (n + 2)).submatrix Fin.succ Fin.succ =
      laurentSection c (n + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, laurentSection, Fin.val_succ]
    congr 1
    lia
  have e3 : (laurentSection c (n + 2)).submatrix Fin.castSucc Fin.castSucc =
      laurentSection c (n + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, laurentSection, Fin.val_castSucc]
  have e4 : (laurentSection c (n + 2)).submatrix Fin.succ Fin.castSucc =
      laurentSection (fun k => c (k + 1)) (n + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, laurentSection, Fin.val_succ, Fin.val_castSucc]
    congr 1
    lia
  have e5 : (laurentSection c (n + 2)).submatrix Fin.castSucc Fin.succ =
      laurentSection (fun k => c (k - 1)) (n + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, laurentSection, Fin.val_succ, Fin.val_castSucc]
    congr 1
    lia
  rw [e1, e2, e3, e4, e5] at h
  rw [h]
  ring

private theorem shiftedSymbol_sub_one (A B δ x : ℝ) (k : ℤ) :
    shiftedSymbol A B δ x (k - 1) =
      -bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2 k := by
  rw [shiftedSymbol, bandedSymbol_negativeCone, bandedSymbol_negativeConeCorner]
  split_ifs <;> first | lia | ring

private theorem shiftedSymbol_one_sub (A B δ x : ℝ) (k : ℤ) :
    shiftedSymbol A B δ x (-k + 1) =
      -bandedSymbol (negativeConeSexticReal B A δ - C x * X ^ 3) 2 k := by
  rw [shiftedSymbol, bandedSymbol_negativeCone, bandedSymbol_negativeConeCorner]
  split_ifs <;> first | lia | ring

/-- **Condensation for the negative cone.** The Turán expression of consecutive characteristic
polynomials is the product of the two corner minors of `z (b(z) - x)` and its transpose:
`P_{n+1}(x)² - P_n(x) P_{n+2}(x) = H_{n+1}(A, B; x) H_{n+1}(B, A; x)`. -/
theorem negativeConeCharpoly_turan (A B δ x : ℝ) (n : ℕ) :
    (negativeConeCharpoly A B δ (n + 1)).eval x ^ 2 -
        (negativeConeCharpoly A B δ n).eval x * (negativeConeCharpoly A B δ (n + 2)).eval x =
      negativeConeCorner A B δ x (n + 1) * negativeConeCorner B A δ x (n + 1) := by
  have h := det_laurentSection_condensation (shiftedSymbol A B δ x) n
  have hL : laurentSection (fun k => shiftedSymbol A B δ x (k - 1)) (n + 1) =
      -laurentSection (bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2) (n + 1) := by
    ext i j
    rw [Matrix.neg_apply]
    exact shiftedSymbol_sub_one A B δ x _
  have hR : (laurentSection (fun k => shiftedSymbol A B δ x (k + 1)) (n + 1)).transpose =
      -laurentSection (bandedSymbol (negativeConeSexticReal B A δ - C x * X ^ 3) 2) (n + 1) := by
    ext i j
    rw [Matrix.neg_apply, Matrix.transpose_apply, laurentSection, laurentSection,
      show (j : ℤ) - i = -((i : ℤ) - j) by ring]
    exact shiftedSymbol_one_sub A B δ x _
  rw [← Matrix.det_transpose (laurentSection (fun k => shiftedSymbol A B δ x (k + 1)) (n + 1)),
    hL, hR, Matrix.det_neg, Matrix.det_neg] at h
  rw [eval_negativeConeCharpoly, eval_negativeConeCharpoly, eval_negativeConeCharpoly,
    negativeConeCorner, negativeConeCorner]
  have hs : ((-1 : ℝ) ^ Fintype.card (Fin (n + 1))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination -h +
    ((laurentSection (bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2) (n + 1)).det *
      (laurentSection (bandedSymbol (negativeConeSexticReal B A δ - C x * X ^ 3) 2) (n + 1)).det)
      * hs

private theorem neg_one_pow_mul_neg_one_pow (i j : ℕ) :
    (-1 : ℝ) ^ i * (-1) ^ j = (-1 : ℝ) ^ ((i : ℤ) - j) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, inv_neg,
    inv_one]

private theorem neg_one_zpow_mul_bandedSymbol (A B δ x : ℝ) (k : ℤ) :
    (-1 : ℝ) ^ k * bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2 k =
      bandedSymbol (negativeConeSexticReal A B δ - C (-x) * X ^ 3) 2 k := by
  rw [bandedSymbol_negativeConeCorner, bandedSymbol_negativeConeCorner]
  split_ifs <;> subst_vars <;> norm_num

/-- **Checkerboard symmetry.** The corner minors are even in `x`. -/
theorem negativeConeCorner_neg (A B δ x : ℝ) (n : ℕ) :
    negativeConeCorner A B δ (-x) n = negativeConeCorner A B δ x n := by
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (-1) ^ (i : ℕ) with hD
  have hDD : D.det * D.det = 1 := by
    rw [hD, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hM : laurentSection (bandedSymbol (negativeConeSexticReal A B δ - C (-x) * X ^ 3) 2) n =
      D * laurentSection (bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2) n * D := by
    ext i j
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, laurentSection, laurentSection,
      mul_comm _ ((-1 : ℝ) ^ (j : ℕ)), ← mul_assoc, mul_comm ((-1 : ℝ) ^ (j : ℕ)),
      neg_one_pow_mul_neg_one_pow]
    exact (neg_one_zpow_mul_bandedSymbol A B δ x _).symm
  rw [negativeConeCorner, negativeConeCorner, hM, Matrix.det_mul, Matrix.det_mul]
  linear_combination
    (laurentSection (bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2) n).det * hDD

private theorem map_negativeConeSexticReal (A B δ : ℝ) :
    (negativeConeSexticReal A B δ).map Complex.ofRealHom = negativeConeSextic A B δ := by
  simp [negativeConeSexticReal, negativeConeSextic]

/-- **The disk bound, real form.** Every real root of `P_n` lies in `(-L, L)`,
`L = 8(A + B) + 2δ`. -/
theorem abs_lt_of_isRoot_negativeConeCharpoly {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (n : ℕ) {x : ℝ} (hx : (negativeConeCharpoly A B δ n).IsRoot x) :
    |x| < 8 * (A + B) + 2 * δ := by
  have hmap : (laurentSection (bandedSymbol (negativeConeSexticReal A B δ) 3) n).map
      Complex.ofRealHom = laurentSection (bandedSymbol (negativeConeSextic A B δ) 3) n := by
    ext i j
    simp only [Matrix.map_apply, laurentSection, bandedSymbol, ← map_negativeConeSexticReal,
      coeff_map]
    split_ifs <;> simp
  have hroot : (x : ℂ) ∈
      (laurentSection (bandedSymbol (negativeConeSextic A B δ) 3) n).charpoly.roots := by
    rw [← hmap, Matrix.charpoly_map, mem_roots_map (Matrix.charpoly_monic _).ne_zero,
      show (x : ℂ) = Complex.ofRealHom x from rfl, eval₂_at_apply]
    rw [IsRoot, negativeConeCharpoly] at hx
    rw [hx, map_zero]
  have h := norm_lt_of_mem_roots_charpoly_negativeCone hA hB hδ n _ hroot
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-! ### Interlacing from a Turán inequality -/

/-- A monic polynomial of positive degree with all real roots in `(-L, L)` is positive at `L`
and has sign `(-1)^deg` at `-L`. -/
private theorem eval_pos_of_roots_lt {q : ℝ[X]} {L : ℝ} (hmon : q.Monic) (hdeg : 0 < q.degree)
    (hroot : ∀ y, q.IsRoot y → |y| < L) : 0 < q.eval L := by
  by_contra h
  push Not at h
  obtain ⟨y, hyL, hy⟩ := ((Filter.eventually_ge_atTop L).and ((tendsto_atTop_of_leadingCoeff_nonneg
    hdeg (by rw [hmon.leadingCoeff]; norm_num)).eventually (Filter.eventually_gt_atTop 0))).exists
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hyL q.continuous.continuousOn ⟨h, hy.le⟩
  have := hroot c hc0
  rw [abs_lt] at this
  linarith [hc.1]

private theorem neg_one_pow_mul_eval_neg_pos {q : ℝ[X]} {L : ℝ} (hmon : q.Monic)
    (hdeg : 0 < q.degree) (hroot : ∀ y, q.IsRoot y → |y| < L) :
    0 < (-1) ^ q.natDegree * q.eval (-L) := by
  have h := eval_pos_of_roots_lt (L := L) hmon.neg_one_pow_natDegree_mul_comp_neg_X
    (by simpa [degree_mul] using hdeg) fun y hy => by
      have hy' : q.IsRoot (-y) := by simpa [IsRoot] using hy
      simpa using hroot _ hy'
  simpa using h

/-- Sign of a monic polynomial with simple real roots `s` at a point `y` that has exactly the
roots `s j, …, s (m - 1)` above it. -/
private theorem neg_one_pow_mul_eval_pos {q : ℝ[X]} {m j : ℕ} (hmon : q.Monic)
    (hspl : q.Splits) (hnd : q.roots.Nodup) {s : Fin m → ℝ} (hs : StrictMono s)
    (hroot : ∀ i, q.IsRoot (s i)) (hall : ∀ z ∈ q.roots, ∃ i, z = s i) {y : ℝ}
    (hlt : ∀ i : Fin m, (i : ℕ) < j → s i < y) (hgt : ∀ i : Fin m, j ≤ (i : ℕ) → y < s i) :
    0 < (-1) ^ (m - j) * q.eval y := by
  have hny : ¬ q.IsRoot y := by
    intro hy
    obtain ⟨i, rfl⟩ := hall _ ((mem_roots hmon.ne_zero).mpr hy)
    by_cases hij : (i : ℕ) < j
    · exact lt_irrefl _ (hlt i hij)
    · exact lt_irrefl _ (hgt i (not_lt.mp hij))
  have h := hspl.eval_mul_leadingCoeff_neg_one_pow_pos hmon.ne_zero hny
  have hroots : q.roots = Multiset.map s Finset.univ.val := by
    rw [Multiset.Nodup.ext hnd (Finset.univ.nodup.map hs.injective)]
    intro a
    constructor
    · intro ha
      obtain ⟨i, rfl⟩ := hall a ha
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    · intro ha
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
      exact (mem_roots hmon.ne_zero).mpr (hroot i)
  have hset : Finset.univ.filter (fun i : Fin m => y < s i) =
      Finset.univ.filter (fun i : Fin m => ¬ (i : ℕ) < j) := by
    refine Finset.filter_congr fun i _ => ⟨fun hi hij => ?_, fun hi => hgt i (not_lt.mp hi)⟩
    exact lt_asymm hi (hlt i hij)
  have hcard : (q.roots.filter (y < ·)).card = m - j := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m => (i : ℕ) < j)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at hsplit
    rw [hroots, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun i : Fin m => y < s i)).card = m - j
    rw [hset]
    lia
  rw [hcard, hmon.leadingCoeff, mul_one, mul_comm] at h
  exact h

/-- **One interlacing step.** A monic polynomial of degree `k + 1` with real roots in `(-L, L)`
and alternating signs at a strictly increasing grid `s` of `k` points in `(-L, L)` has `k + 1`
simple real roots, which strictly interlace `s`. -/
private theorem roots_of_grid_signs {r : ℝ[X]} {L : ℝ} {k : ℕ} (hL : 0 < L) (hmon : r.Monic)
    (hdeg : r.natDegree = k + 1) (hroot : ∀ y, r.IsRoot y → |y| < L) {s : Fin k → ℝ}
    (hs : StrictMono s) (hsL : ∀ i, |s i| < L)
    (hsign : ∀ i : Fin k, 0 < (-1) ^ (k - i) * r.eval (s i)) :
    r.Splits ∧ r.roots.Nodup ∧ ∃ t : Fin (k + 1) → ℝ, StrictMono t ∧
      (∀ j, |t j| < L ∧ r.IsRoot (t j)) ∧ (∀ i : Fin k, t i.castSucc < s i ∧ s i < t i.succ) ∧
      ∀ z ∈ r.roots, ∃ j, z = t j := by
  let x : Fin (k + 1 + 1) → ℝ := fun j =>
    if (j : ℕ) = 0 then -L else if h : (j : ℕ) - 1 < k then s ⟨j - 1, h⟩ else L
  have hxs (i : Fin k) : x i.castSucc.succ = s i := by
    simp only [x, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, i.isLt, ↓reduceDIte]
  have hxs' (i : Fin k) : x i.succ.castSucc = s i := by
    rw [← Fin.succ_castSucc]
    exact hxs i
  have hsL' (i : Fin k) : -L < s i ∧ s i < L := abs_lt.mp (hsL i)
  have hx0 (j : Fin (k + 1 + 1)) (h : (j : ℕ) = 0) : x j = -L := by
    simp only [x, h, ↓reduceIte]
  have hxm (j : Fin (k + 1 + 1)) (h0 : (j : ℕ) ≠ 0) (h : (j : ℕ) - 1 < k) :
      x j = s ⟨j - 1, h⟩ := by simp only [x, h0, h, ↓reduceIte, ↓reduceDIte]
  have hxl (j : Fin (k + 1 + 1)) (h0 : (j : ℕ) ≠ 0) (h : ¬ (j : ℕ) - 1 < k) : x j = L := by
    simp only [x, h0, h, ↓reduceIte, ↓reduceDIte]
  have hx : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have hi1 : (i.succ : ℕ) ≠ 0 := by simp
    have hi2 : (i.succ : ℕ) - 1 = i := by simp
    by_cases hi : (i : ℕ) = 0
    · rw [hx0 _ (by simpa using hi)]
      by_cases hk : (i : ℕ) < k
      · rw [hxm i.succ hi1 (by lia)]
        exact (hsL' _).1
      · rw [hxl i.succ hi1 (by lia)]
        linarith
    · have hi3 : (i.castSucc : ℕ) - 1 < k := by simp only [Fin.val_castSucc]; lia
      rw [hxm i.castSucc (by simpa using hi) hi3]
      by_cases hk : (i : ℕ) < k
      · rw [hxm i.succ hi1 (by lia)]
        exact hs (Fin.mk_lt_mk.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; lia))
      · rw [hxl i.succ hi1 (by lia)]
        exact (hsL' _).2
  have hpos : 0 < r.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast Nat.succ_pos k
  have hxsign (j : Fin (k + 1 + 1)) : 0 < (-1) ^ (k + 1 - j) * r.eval (x j) := by
    simp only [x]
    split_ifs with h1 h2
    · rw [h1, Nat.sub_zero, ← hdeg]
      exact neg_one_pow_mul_eval_neg_pos hmon hpos hroot
    · have := hsign ⟨j - 1, h2⟩
      rwa [show k + 1 - (j : ℕ) = k - (j - 1) by lia]
    · rw [show k + 1 - (j : ℕ) = 0 by lia, pow_zero, one_mul]
      exact eval_pos_of_roots_lt hmon hpos hroot
  have hgrid (i : Fin (k + 1)) : r.eval (x i.castSucc) * r.eval (x i.succ) < 0 := by
    have h1 := hxsign i.castSucc
    have h2 := hxsign i.succ
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ, show k + 1 - ((i : ℕ) + 1) = k - i by lia] at h2
    rw [show k + 1 - (i : ℕ) = k - i + 1 by lia, pow_succ] at h1
    rcases neg_one_pow_eq_or ℝ (k - i) with he | he
    · rw [he] at h1 h2
      nlinarith
    · rw [he] at h1 h2
      nlinarith
  obtain ⟨⟨-, hspl, hnd, -⟩, t, ht, htr, hall⟩ :=
    splits_nodup_ordered_roots_of_strict_sign_changes hmon.ne_zero hdeg.le x hx hgrid
  refine ⟨hspl, hnd, t, ht, fun j => ⟨hroot _ (htr j).2.2, (htr j).2.2⟩, fun i => ?_, hall⟩
  have h1 := (htr i.castSucc).2.1
  have h2 := (htr i.succ).1
  rw [hxs] at h1
  rw [hxs'] at h2
  exact ⟨h1, h2⟩

/-- The interlacing invariant: `p (n + 1)` has simple real roots `s` in `(-L, L)`, and `p n`
alternates in sign on them. -/
private theorem interlacing_invariant {p : ℕ → ℝ[X]} {L : ℝ} (hL : 0 < L)
    (hmon : ∀ n, (p n).Monic) (hdeg : ∀ n, (p n).natDegree = n)
    (hroot : ∀ n y, (p n).IsRoot y → |y| < L)
    (hturan : ∀ n y, |y| < L → (p n).eval y * (p (n + 2)).eval y < (p (n + 1)).eval y ^ 2)
    (n : ℕ) :
    (p (n + 1)).Splits ∧ (p (n + 1)).roots.Nodup ∧ ∃ s : Fin (n + 1) → ℝ, StrictMono s ∧
      (∀ i, |s i| < L ∧ (p (n + 1)).IsRoot (s i)) ∧ (∀ z ∈ (p (n + 1)).roots, ∃ i, z = s i) ∧
      ∀ i : Fin (n + 1), 0 < (-1) ^ (n - i) * (p n).eval (s i) := by
  induction n with
  | zero =>
    obtain ⟨hspl, hnd, t, ht, htr, -, hall⟩ := roots_of_grid_signs (k := 0) (s := Fin.elim0) hL
      (hmon 1) (hdeg 1) (hroot 1) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
    refine ⟨hspl, hnd, t, ht, htr, hall, fun i => ?_⟩
    rw [eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)]
    simp
  | succ n ih =>
    obtain ⟨hspl, hnd, s, hs, hsr, hsall, hsign⟩ := ih
    have hsign' (i : Fin (n + 1)) : 0 < (-1) ^ (n + 1 - i) * (p (n + 2)).eval (s i) := by
      have h1 := hsign i
      have h2 := hturan n (s i) (hsr i).1
      rw [(hsr i).2.eq_zero, sq, mul_zero] at h2
      rw [show n + 1 - (i : ℕ) = n - i + 1 by lia, pow_succ]
      rcases neg_one_pow_eq_or ℝ (n - i) with he | he
      · rw [he] at h1 ⊢
        nlinarith
      · rw [he] at h1 ⊢
        nlinarith
    obtain ⟨hspl', hnd', t, ht, htr, hts, htall⟩ := roots_of_grid_signs hL (hmon (n + 2))
      (hdeg (n + 2)) (hroot (n + 2)) hs (fun i => (hsr i).1) hsign'
    refine ⟨hspl', hnd', t, ht, htr, htall, fun j => ?_⟩
    refine neg_one_pow_mul_eval_pos (hmon (n + 1)) hspl hnd hs (fun i => (hsr i).2) hsall
      (fun i hij => ?_) fun i hij => ?_
    · exact (hts i).2.trans_le (ht.monotone (Fin.mk_le_mk.mpr (by lia)))
    · exact (ht.monotone (Fin.mk_le_mk.mpr (by lia))).trans_lt
        (hts i).1

/-- **Strict interlacing from a Turán inequality.** Let `p n` be monic of degree `n`, with all
real roots in `(-L, L)`, `L > 0`, and suppose `p n · p (n + 2) < p (n + 1)²` on `(-L, L)`. Then
every `p (n + 1)` has `n + 1` simple real roots `s` in `(-L, L)`, and the roots `t` of `p n`
strictly interlace them. -/
theorem strictInterlacing_of_turan {p : ℕ → ℝ[X]} {L : ℝ} (hL : 0 < L)
    (hmon : ∀ n, (p n).Monic) (hdeg : ∀ n, (p n).natDegree = n)
    (hroot : ∀ n y, (p n).IsRoot y → |y| < L)
    (hturan : ∀ n y, |y| < L → (p n).eval y * (p (n + 2)).eval y < (p (n + 1)).eval y ^ 2)
    (n : ℕ) :
    (p (n + 1)).Splits ∧ (p (n + 1)).roots.Nodup ∧
      ∃ s : Fin (n + 1) → ℝ, ∃ t : Fin n → ℝ, StrictMono s ∧
        (∀ i, |s i| < L ∧ (p (n + 1)).IsRoot (s i)) ∧ (∀ i, (p n).IsRoot (t i)) ∧
        ∀ i : Fin n, s i.castSucc < t i ∧ t i < s i.succ := by
  obtain ⟨hspl, hnd, s, hs, hsr, -, hsign⟩ :=
    interlacing_invariant hL hmon hdeg hroot hturan n
  have hgrid (i : Fin n) : (p n).eval (s i.castSucc) * (p n).eval (s i.succ) < 0 := by
    have h1 := hsign i.castSucc
    have h2 := hsign i.succ
    rw [Fin.val_castSucc, show n - (i : ℕ) = n - (i + 1) + 1 by lia, pow_succ] at h1
    rw [Fin.val_succ] at h2
    rcases neg_one_pow_eq_or ℝ (n - (i + 1)) with he | he
    · rw [he] at h1 h2
      nlinarith
    · rw [he] at h1 h2
      nlinarith
  obtain ⟨t, -, ht⟩ := exists_ordered_roots_of_strict_sign_changes s hs hgrid
  exact ⟨hspl, hnd, s, t, hs, hsr, fun i => (ht i).2.2, fun i => ⟨(ht i).1, (ht i).2.1⟩⟩


/-! ### The negative cone -/

/-- **The sector separation premise** of RealRooted issue #2157 (comment of 2026-11-02) at
`x`: the sextic `z³ (b(z) - x)` factors as
`-A (1 + R z)(1 - P z)(1 - 2c z + (c² + d²) z²)(1 - a₁ z)(1 + a₂ z)` with `R > 0`, `c > 0`,
`c + |d| ≤ P` and `0 ≤ a₂ ≤ a₁`. In the notation of the issue, `c + |d| ≤ P` is
`ρ / r₊ ≥ cos θ + sin θ`; for the exchanged parameters `(B, A)` it is `s₊ / ρ ≥ cos θ + sin θ`. -/
@[expose] def NegativeConeSeparated (A B δ x : ℝ) : Prop :=
  ∃ R P c d a₁ a₂ : ℝ, 0 < R ∧ 0 < c ∧ c + |d| ≤ P ∧ 0 ≤ a₂ ∧ a₂ ≤ a₁ ∧
    negativeConeSexticReal A B δ - C x * X ^ 3 = C (-A) * ((1 + C R * X) *
      ((1 - C P * X) * (1 - C (2 * c) * X + C (c ^ 2 + d ^ 2) * X ^ 2) *
        ((1 - C a₁ * X) * (1 + C a₂ * X))))

private theorem negativeConeCorner_pos_of_abs_lt {A B δ L y : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hsep : ∀ x, 0 < x → x < L → NegativeConeSeparated A B δ x) (hy : |y| < L)
    (n : ℕ) : 0 < negativeConeCorner A B δ y n := by
  rw [abs_lt] at hy
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [← neg_neg y, negativeConeCorner_neg]
    obtain ⟨R, P, c, d, a₁, a₂, hR, hc, hP, ha₂, ha, hfac⟩ := hsep (-y) (by linarith)
      (by linarith)
    exact negativeConeCorner_pos hA hB hδ (by linarith) hR hc hP ha₂ ha hfac n
  · exact negativeConeCorner_zero_pos hA hB hδ n
  · obtain ⟨R, P, c, d, a₁, a₂, hR, hc, hP, ha₂, ha, hfac⟩ := hsep y h hy.2
    exact negativeConeCorner_pos hA hB hδ h.le hR hc hP ha₂ ha hfac n

/-- **All-size strict interlacing in the negative cone, from the separation premise**
(RealRooted issue #2157, comments of 2026-11-02 and "Paper theorem completed"). Let `A, B > 0`,
`δ ≥ 0` and `L = 8(A + B) + 2δ`, and assume the separation premise for `(A, B)` and for the
transposed corner `(B, A)` at every `0 < x < L`. Then every characteristic polynomial
`P_{n+1}` of a finite section of `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³` splits over `ℝ` with simple
roots `s` in `(-L, L)`, and the roots `t` of `P_n` strictly interlace them. -/
theorem negativeConeCharpoly_strictInterlacing {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hsep : ∀ x, 0 < x → x < 8 * (A + B) + 2 * δ →
      NegativeConeSeparated A B δ x ∧ NegativeConeSeparated B A δ x) (n : ℕ) :
    (negativeConeCharpoly A B δ (n + 1)).Splits ∧
      (negativeConeCharpoly A B δ (n + 1)).roots.Nodup ∧
      ∃ s : Fin (n + 1) → ℝ, ∃ t : Fin n → ℝ, StrictMono s ∧
        (∀ i, |s i| < 8 * (A + B) + 2 * δ ∧ (negativeConeCharpoly A B δ (n + 1)).IsRoot (s i)) ∧
        (∀ i, (negativeConeCharpoly A B δ n).IsRoot (t i)) ∧
        ∀ i : Fin n, s i.castSucc < t i ∧ t i < s i.succ := by
  refine strictInterlacing_of_turan (p := negativeConeCharpoly A B δ) (by positivity)
    (fun m => Matrix.charpoly_monic _)
    (fun m => by simp [negativeConeCharpoly]) (fun m y hy =>
      abs_lt_of_isRoot_negativeConeCharpoly hA hB hδ m hy) (fun m y hy => ?_) n
  have h1 := negativeConeCorner_pos_of_abs_lt hA hB hδ (fun x hx hxL => (hsep x hx hxL).1) hy
    (m + 1)
  have h2 := negativeConeCorner_pos_of_abs_lt hB hA hδ (fun x hx hxL => (hsep x hx hxL).2)
    hy (m + 1)
  have h := negativeConeCharpoly_turan A B δ y m
  nlinarith [mul_pos h1 h2]

end RealRooted.Toeplitz
