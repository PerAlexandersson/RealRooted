/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-size norm bounds for banded Toeplitz sections, and the seven-diagonal negative cone

For the banded symbol `b(z) = Q(z) / z^r` with `deg Q ≤ 2r`, every eigenvalue of every finite
Toeplitz section `T_n(b)` lies in the disk `|x| < L` as soon as `|b| ≤ L` on the unit circle
with strict inequality off the zeros of a nonzero polynomial
(`norm_lt_of_mem_roots_charpoly_banded`). This is the compression bound
`‖T_n(b) v‖ ≤ ‖b v‖ < L ‖v‖`, proved without integrals: the products `Q V` are averaged over
rotated roots of unity of order larger than their degree (`sum_normSq_eval_rotated`, an exact
Parseval identity).

The application is the **all-size disk bound of the odd seven-diagonal negative cone** of
RealRooted issue #2157 (comment of 2026-10-30): for `A, B > 0`, `δ ≥ 0`,
`U = δ + 6A + 3B`, `V = δ + 3A + 6B` and
`b(z) = -A z⁻³ + U z⁻¹ + V z - B z³`, every finite section has its spectrum in the open disk
`|x| < L` with `L = 8 (A + B) + 2δ` (`norm_lt_of_mem_roots_charpoly_negativeCone`). No reality
of the finite spectra is assumed. The key identity, for `|z| = 1` and `t = Re z`, is
`L² - |b(z)|² = 4 (1 - t²) [δ² + 4D (2 - t²) δ + 12 D² (1 - t²) + 16 A B (1 - t²)²]` with
`D = A + B` (`normSq_negativeCone_symbol`).
-/

public section

noncomputable section

open Polynomial ComplexConjugate
open scoped Matrix

namespace RealRooted.Toeplitz

/-- Orthogonality of a rotated set of `N`-th roots of unity: for `p, q < N`,
`∑ⱼ (z₀ ωʲ)ᵖ / (z₀ ωʲ)^q` is `N` if `p = q` and `0` otherwise. -/
theorem sum_pow_div_pow {N : ℕ} {ω z₀ : ℂ} (hω : IsPrimitiveRoot ω N) (hz₀ : z₀ ≠ 0)
    {p q : ℕ} (hp : p < N) (hq : q < N) :
    ∑ j ∈ Finset.range N, (z₀ * ω ^ j) ^ p / (z₀ * ω ^ j) ^ q =
      if p = q then (N : ℂ) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by lia)
  split_ifs with hpq
  · subst hpq
    rw [Finset.sum_congr rfl fun j _ =>
      div_self (pow_ne_zero p (mul_ne_zero hz₀ (pow_ne_zero j hω0)))]
    simp
  · have hx : ω ^ p / ω ^ q ≠ 1 := fun h =>
      hpq (hω.pow_inj hp hq ((div_eq_one_iff_eq (pow_ne_zero q hω0)).1 h))
    have hterm (j : ℕ) : (z₀ * ω ^ j) ^ p / (z₀ * ω ^ j) ^ q =
        z₀ ^ p / z₀ ^ q * (ω ^ p / ω ^ q) ^ j := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, div_pow, ← pow_mul, ← pow_mul,
        mul_div_mul_comm, mul_comm j p, mul_comm j q]
    have hxN : (ω ^ p / ω ^ q) ^ N = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p, mul_comm q, pow_mul, pow_mul,
        hω.pow_eq_one, one_pow, one_pow, div_one]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, geom_sum_eq hx, hxN]
    simp

/-- **Parseval on rotated roots of unity.** If `deg R < N`, the mean of `|R|²` over a rotation
of the `N`-th roots of unity is the sum of the squared moduli of the coefficients of `R`. -/
theorem sum_normSq_eval_rotated (R : ℂ[X]) {N : ℕ} (hR : R.natDegree < N) {ω z₀ : ℂ}
    (hω : IsPrimitiveRoot ω N) (hz₀ : ‖z₀‖ = 1) :
    ∑ j ∈ Finset.range N, Complex.normSq (R.eval (z₀ * ω ^ j)) =
      N * ∑ p ∈ Finset.range N, Complex.normSq (R.coeff p) := by
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by lia)
  have hz0 : z₀ ≠ 0 := by
    rintro rfl
    simp at hz₀
  have hconj (j : ℕ) : conj (z₀ * ω ^ j) = (z₀ * ω ^ j)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow, hz₀, hω1]
    norm_num
  have hexp (j : ℕ) : (Complex.normSq (R.eval (z₀ * ω ^ j)) : ℂ) =
      ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N, R.coeff p * conj (R.coeff q) *
        ((z₀ * ω ^ j) ^ p / (z₀ * ω ^ j) ^ q) := by
    set z := z₀ * ω ^ j
    have hc : conj z = z⁻¹ := hconj j
    rw [Complex.normSq_eq_conj_mul_self, eval_eq_sum_range' hR]
    simp only [map_sum, map_mul, map_pow, hc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inv_pow]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm]
  have hsum : ∀ p ∈ Finset.range N, ∑ j ∈ Finset.range N, R.coeff p * conj (R.coeff q) *
      ((z₀ * ω ^ j) ^ p / (z₀ * ω ^ j) ^ q) =
        if p = q then (N : ℂ) * (R.coeff q * conj (R.coeff q)) else 0 := by
    intro p hp
    rw [← Finset.mul_sum, sum_pow_div_pow hω hz0 (Finset.mem_range.1 hp)
      (Finset.mem_range.1 hq)]
    split_ifs with h
    · subst h
      ring
    · ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq' (Finset.range N) q,
    Complex.normSq_eq_conj_mul_self, mul_comm (conj _)]
  simp only [hq, ↓reduceIte]

/-- The section applied to `v` reads off the coefficients of `Q(z) V(z)`, with
`V(z) = ∑ v_b z^b`. -/
private theorem mulVec_laurentSection_eq_coeff (Q : ℂ[X]) (r n : ℕ) (v : Fin n → ℂ)
    (i : Fin n) : (laurentSection (bandedSymbol Q r) n *ᵥ v) i =
      (Q * ∑ b : Fin n, C (v b) * X ^ (b : ℕ)).coeff ((i : ℕ) + r) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show Q * (C (v b) * X ^ (b : ℕ)) = C (v b) * (X ^ (b : ℕ) * Q) by ring, coeff_C_mul,
    coeff_X_pow_mul']
  simp only [laurentSection, bandedSymbol]
  split_ifs with h1 h2 h2
  · exfalso
    lia
  · simp
  · rw [mul_comm]
    congr 2
    lia
  · exfalso
    lia

/-- **All-size norm bound for banded Toeplitz sections.** Let `deg Q ≤ 2r`, and suppose that
`|Q| ≤ L` on the unit circle, with `|Q| < L` wherever a fixed nonzero polynomial `F` does not
vanish. Then every eigenvalue of every finite section of the symbol `Q(z) / z^r` has modulus
less than `L`. -/
theorem norm_lt_of_mem_roots_charpoly_banded (Q : ℂ[X]) {r : ℕ} (hQ : Q.natDegree ≤ 2 * r)
    {L : ℝ} {F : ℂ[X]} (hF : F ≠ 0) (hle : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ L)
    (hlt : ∀ z : ℂ, ‖z‖ = 1 → F.eval z ≠ 0 → ‖Q.eval z‖ < L) (n : ℕ) :
    ∀ x ∈ (laurentSection (bandedSymbol Q r) n).charpoly.roots, ‖x‖ < L := by
  classical
  intro x hx
  set T := laurentSection (bandedSymbol Q r) n
  have hdet : (Matrix.scalar (Fin n) x - T).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (mem_roots (Matrix.charpoly_monic T).ne_zero).1 hx
  obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hTv' : T *ᵥ v = x • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hTv
    rw [← hTv]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  -- the polynomial with coefficients `v`
  set Vp : ℂ[X] := ∑ b : Fin n, C (v b) * X ^ (b : ℕ) with hVp
  have hVcoeff (b : Fin n) : Vp.coeff b = v b := by
    simp only [hVp, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single b (fun c _ hc => ite_eq_right_iff.2 fun h' =>
      absurd (Fin.ext h'.symm) hc) (by simp)]
    simp
  have hVcoeff' (p : ℕ) (hp : n ≤ p) : Vp.coeff p = 0 := by
    simp only [hVp, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun h => absurd h (by lia)
  have hVdeg : Vp.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun b _ =>
    (natDegree_C_mul_X_pow_le _ _).trans b.2.le
  have hVp0 : Vp ≠ 0 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
    intro h
    apply hb
    rw [← hVcoeff, h, coeff_zero, Pi.zero_apply]
  set N := n + 2 * r + 1 with hN
  have hQV : (Q * Vp).natDegree < N := (natDegree_mul_le).trans_lt (by lia)
  -- a root of unity at which neither `F` nor `Vp` vanishes
  have hR0 : F * Vp ≠ 0 := mul_ne_zero hF hVp0
  set K := (F * Vp).natDegree + 1 with hK
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / K)) K :=
    Complex.isPrimitiveRoot_exp K (by lia)
  obtain ⟨z₀, hz₀mem, hz₀⟩ : ∃ z ∈ (Finset.range K).image
      (Complex.exp (2 * Real.pi * Complex.I / K) ^ ·), z ∉ (F * Vp).roots.toFinset := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [Finset.card_image_of_injOn fun i hi j hj h =>
      hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h, Finset.card_range]
    calc (F * Vp).roots.toFinset.card ≤ Multiset.card (F * Vp).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (F * Vp).natDegree := card_roots' _
      _ < K := Nat.lt_succ_self _
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz₀mem
  have hz₀1 : ‖Complex.exp (2 * Real.pi * Complex.I / K) ^ i‖ = 1 := by
    rw [norm_pow, hζ.norm'_eq_one (by lia), one_pow]
  set z₀ := Complex.exp (2 * Real.pi * Complex.I / K) ^ i
  have hFV : F.eval z₀ ≠ 0 ∧ Vp.eval z₀ ≠ 0 := by
    have h : (F * Vp).eval z₀ ≠ 0 := fun h =>
      hz₀ (Multiset.mem_toFinset.2 ((mem_roots hR0).2 h))
    rw [eval_mul] at h
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  -- Parseval for `Q Vp` and for `Vp`
  have hω := Complex.isPrimitiveRoot_exp N (by lia)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by lia)
  have hzj (j : ℕ) : ‖z₀ * ω ^ j‖ = 1 := by rw [norm_mul, hz₀1, norm_pow, hω1, one_pow, one_mul]
  have hP1 := sum_normSq_eval_rotated (Q * Vp) hQV hω hz₀1
  have hP2 := sum_normSq_eval_rotated Vp (by lia) hω hz₀1
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hle 1 (by simp))
  -- the squared norm of `v`
  set S := ∑ b : Fin n, Complex.normSq (v b) with hS
  have hSpos : 0 < S := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨b, Finset.mem_univ _, Complex.normSq_pos.2 hb⟩
  have hSV : ∑ p ∈ Finset.range N, Complex.normSq (Vp.coeff p) = S := by
    rw [hS, ← Finset.sum_subset (Finset.range_subset_range.2 (by lia : n ≤ N)) fun p _ hp => by
      rw [hVcoeff' p (by simpa using hp), map_zero], ← Fin.sum_univ_eq_sum_range]
    simp only [hVcoeff]
  -- `‖T v‖² ≤ ∑ |coeff (Q Vp)|²`
  have hTv2 : Complex.normSq x * S ≤
      ∑ p ∈ Finset.range N, Complex.normSq ((Q * Vp).coeff p) := by
    have h1 : Complex.normSq x * S =
        ∑ b : Fin n, Complex.normSq ((Q * Vp).coeff ((b : ℕ) + r)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := mulVec_laurentSection_eq_coeff Q r n v b
      rw [← hVp] at hb
      rw [← hb]
      change _ = Complex.normSq ((T *ᵥ v) b)
      rw [hTv', Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    rw [h1, ← Finset.sum_image (f := fun p => Complex.normSq ((Q * Vp).coeff p))
      (g := fun b : Fin n => (b : ℕ) + r) (s := Finset.univ)
      fun a _ b _ h => Fin.ext (by simpa using h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Complex.normSq_nonneg _
    intro p hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_range.2 (by lia)
  -- the strict comparison on the nodes
  have hlt' : ∑ j ∈ Finset.range N, Complex.normSq ((Q * Vp).eval (z₀ * ω ^ j)) <
      ∑ j ∈ Finset.range N, L ^ 2 * Complex.normSq (Vp.eval (z₀ * ω ^ j)) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨0, Finset.mem_range.2 (by lia), ?_⟩
    · rw [eval_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq]
      have h := hle _ (hzj j)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
        (Complex.normSq_nonneg _)
    · rw [eval_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq, pow_zero, mul_one]
      have h := hlt _ hz₀1 hFV.1
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero)
        (Complex.normSq_pos.2 hFV.2)
  rw [hP1, ← Finset.mul_sum, hP2, hSV] at hlt'
  have hNpos : (0 : ℝ) < N := by positivity
  have hx2 : ‖x‖ ^ 2 < L ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have h : (N : ℝ) * (Complex.normSq x * S) < (N : ℝ) * (L ^ 2 * S) := by
      calc (N : ℝ) * (Complex.normSq x * S) ≤
            N * ∑ p ∈ Finset.range N, Complex.normSq ((Q * Vp).coeff p) :=
          mul_le_mul_of_nonneg_left hTv2 hNpos.le
        _ < L ^ 2 * (N * S) := hlt'
        _ = (N : ℝ) * (L ^ 2 * S) := by ring
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left h hNpos.le) hSpos.le
  exact lt_of_pow_lt_pow_left₀ 2 hL0 hx2

/-! ### The odd seven-diagonal negative cone -/

/-- The seven-diagonal symbol `-A z⁻³ + U z⁻¹ + V z - B z³` of the negative cone of
RealRooted issue #2157, with `U = δ + 6A + 3B` and `V = δ + 3A + 6B`, written as the sextic
`z³ b(z)`; its sections are `laurentSection (bandedSymbol (negativeConeSextic A B δ) 3) n`. -/
@[expose] def negativeConeSextic (A B δ : ℝ) : ℂ[X] :=
  C (-(A : ℂ)) + C ((δ + 6 * A + 3 * B : ℝ) : ℂ) * X ^ 2 +
    C ((δ + 3 * A + 6 * B : ℝ) : ℂ) * X ^ 4 + C (-(B : ℂ)) * X ^ 6

/-- **The disk identity of the negative cone.** For `|z| = 1` and `t = Re z`,
`L² - |b(z)|² = 4 (1 - t²) [δ² + 4D (2 - t²) δ + 12 D² (1 - t²) + 16 A B (1 - t²)²]`, where
`D = A + B` and `L = 8D + 2δ`. -/
theorem normSq_negativeCone_symbol (A B δ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (8 * (A + B) + 2 * δ) ^ 2 - Complex.normSq ((negativeConeSextic A B δ).eval z) =
      4 * (1 - z.re ^ 2) * (δ ^ 2 + 4 * (A + B) * (2 - z.re ^ 2) * δ +
        12 * (A + B) ^ 2 * (1 - z.re ^ 2) + 16 * A * B * (1 - z.re ^ 2) ^ 2) := by
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hts : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at h
    linear_combination h
  -- `Q(z) = z³ b(z)` with `z⁻¹ = conj z`
  set bz := -(A : ℂ) * conj z ^ 3 + ((δ + 6 * A + 3 * B : ℝ) : ℂ) * conj z +
    ((δ + 3 * A + 6 * B : ℝ) : ℂ) * z - B * z ^ 3 with hbz
  have hQ : (negativeConeSextic A B δ).eval z = z ^ 3 * bz := by
    simp only [negativeConeSextic, eval_add, eval_mul, eval_C, eval_pow, eval_X, hbz]
    linear_combination ((A : ℂ) * (1 + z * conj z + (z * conj z) ^ 2) -
      ((δ + 6 * A + 3 * B : ℝ) : ℂ) * z ^ 2) * hzz
  have hn3 : Complex.normSq (z ^ 3) = 1 := by
    rw [map_pow, Complex.normSq_eq_norm_sq, hz]
    norm_num
  set t := z.re
  set s := z.im
  have hre : bz.re = -(A + B) * (4 * t ^ 3 - 3 * t) +
      ((δ + 6 * A + 3 * B) + (δ + 3 * A + 6 * B)) * t := by
    simp only [hbz, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, pow_succ,
      pow_zero, one_mul, Complex.mul_im, Complex.neg_im]
    linear_combination (3 * (A + B) * t) * hts
  have him : bz.im = s * ((A - B) * (4 * t ^ 2 - 1) +
      ((δ + 3 * A + 6 * B) - (δ + 6 * A + 3 * B))) := by
    simp only [hbz, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, pow_succ,
      pow_zero, one_mul, Complex.mul_re, Complex.neg_re]
    linear_combination (-(A - B) * s) * hts
  rw [hQ, Complex.normSq_mul, hn3, one_mul, Complex.normSq_apply, hre, him]
  have hs2 : s ^ 2 = 1 - t ^ 2 := by linear_combination hts
  linear_combination (-((A - B) * (4 * t ^ 2 - 1) +
    ((δ + 3 * A + 6 * B) - (δ + 6 * A + 3 * B))) ^ 2) * hs2

/-- **All-size disk bound for the odd seven-diagonal negative cone** (RealRooted issue #2157,
comment of 2026-10-30). For `A, B > 0` and `δ ≥ 0`, every eigenvalue of every finite section
of `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³`, `U = δ + 6A + 3B`, `V = δ + 3A + 6B`, has modulus
less than `L = 8 (A + B) + 2δ`, the endpoint of the limiting interval `[-L, L]`. Finite
reality is not assumed. -/
theorem norm_lt_of_mem_roots_charpoly_negativeCone {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ x ∈ (laurentSection (bandedSymbol (negativeConeSextic A B δ) 3) n).charpoly.roots,
      ‖x‖ < 8 * (A + B) + 2 * δ := by
  have hdeg : (negativeConeSextic A B δ).natDegree ≤ 2 * 3 := by
    unfold negativeConeSextic
    compute_degree
  have hF : (X ^ 2 - C 1 : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero two_pos 1
  have hL0 : 0 ≤ 8 * (A + B) + 2 * δ := by positivity
  have hkey (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(negativeConeSextic A B δ).eval z‖ ^ 2 ≤ (8 * (A + B) + 2 * δ) ^ 2 ∧
        (z.im ≠ 0 → ‖(negativeConeSextic A B δ).eval z‖ ^ 2 < (8 * (A + B) + 2 * δ) ^ 2) := by
    have h := normSq_negativeCone_symbol A B δ hz
    rw [Complex.normSq_eq_norm_sq] at h
    have hts : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h' := Complex.normSq_eq_norm_sq z
      rw [hz, Complex.normSq_apply] at h'
      linear_combination h'
    have hs : 0 ≤ 1 - z.re ^ 2 := by nlinarith [sq_nonneg z.im]
    have hK : 0 ≤ δ ^ 2 + 4 * (A + B) * (2 - z.re ^ 2) * δ +
        12 * (A + B) ^ 2 * (1 - z.re ^ 2) + 16 * A * B * (1 - z.re ^ 2) ^ 2 := by
      have : 0 ≤ 2 - z.re ^ 2 := by linarith
      positivity
    refine ⟨by nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs) hK],
      fun him => ?_⟩
    have hs' : 0 < 1 - z.re ^ 2 := by
      have := pow_pos (abs_pos.2 him) 2
      rw [sq_abs] at this
      linarith
    have hK' : 0 < δ ^ 2 + 4 * (A + B) * (2 - z.re ^ 2) * δ +
        12 * (A + B) ^ 2 * (1 - z.re ^ 2) + 16 * A * B * (1 - z.re ^ 2) ^ 2 := by
      have : 0 ≤ 2 - z.re ^ 2 := by linarith
      have : 0 < 12 * (A + B) ^ 2 * (1 - z.re ^ 2) := by positivity
      positivity
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs') hK']
  refine norm_lt_of_mem_roots_charpoly_banded _ hdeg hF (fun z hz => ?_) (fun z hz hFz => ?_) n
  · exact pow_le_pow_iff_left₀ (norm_nonneg _) hL0 two_ne_zero |>.1 (hkey z hz).1
  · have him : z.im ≠ 0 := by
      intro h
      apply hFz
      have hts : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h' := Complex.normSq_eq_norm_sq z
        rw [hz, Complex.normSq_apply] at h'
        linear_combination h'
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
      rw [h] at hts
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      rw [hz', ← Complex.ofReal_pow, show z.re ^ 2 = 1 by linarith, Complex.ofReal_one, sub_self]
    exact pow_lt_pow_iff_left₀ (norm_nonneg _) hL0 two_ne_zero |>.1 ((hkey z hz).2 him)

end RealRooted.Toeplitz
