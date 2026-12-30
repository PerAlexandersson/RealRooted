/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.FiveDiagonalLimit
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import RealRooted.Toeplitz.FiveDiagonalTheorem
import all RealRooted.Toeplitz.FiveDiagonalUllman
import RealRooted.Toeplitz.BandedSpectrum
import RealRooted.Toeplitz.BandedNormBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict containment for complex Hermitian five-diagonal symbols

For a complex quartic `Q` with `Q(0) ≠ 0` whose symbol `b(z) = Q(z) / z²` has real limiting
spectrum `Λ`, Theorem 1 of the five-diagonal Toeplitz manuscript (RealRooted issue #2157) gives
`Λ = [m, M]` with `m < M` and real finite spectra (`im_roots_charpoly_of_im_eq_zero`). This file
adds the remaining statement of the issue: every eigenvalue of every finite section lies in the
open interval `(m, M)`, also in the complex Hermitian case
`c z² + a z + b₀ + a z⁻¹ + conj c z⁻²`.

## Main results

* `sum_symbol_mul_normSq`: **quadrature for five-diagonal Toeplitz forms.** For
  `V(z) = ∑ v_b z^b` and a rotation `z₀` of the `(n + 4)`-th roots of unity `ω^j`,
  `∑_j b(z₀ ω^j) |V(z₀ ω^j)|² = (n + 4) v* T_n(b) v`. This is the exact discrete form of
  `v* T_n v = (2π)⁻¹ ∫ b(e^{iθ}) |V(e^{iθ})|² dθ`.
* `re_dotProduct_laurentSection_pos`: **strict positivity.** If `b` is real and nonnegative on
  the unit circle and `Q ≠ 0`, then `v* T_n v` is real and positive for `v ≠ 0`. The rotation
  `z₀` is chosen among roots of unity of high order where neither `Q` nor `V` vanishes.
* `roots_charpoly_mem_Ioo_of_symbol`: **the Rayleigh step.** If `b` is real on the unit circle
  with values in `[m, M]` and `deg Q = 4`, then every eigenvalue of every section is real and
  lies in `(m, M)`. No Hermitian or symmetry assumption is made beyond reality of `b` on the
  circle.
* `roots_charpoly_mem_Ioo_of_im_eq_zero`: **Theorem 1 for complex quartics, with strict
  containment.** A real `Λ` is `[m, M]` with `m < M`, and every eigenvalue of every finite
  section is real and lies in `(m, M)`.

## Implementation notes

The manuscript proves the Hermitian strict bound with the Rayleigh quotient against the
integral representation of `v* T_n v`. We replace the integral by the finite quadrature over
`n + 4` roots of unity, which is exact because every exponent difference is smaller than
`n + 4`; strictness comes from one node at which `(b - m) |V|²` is positive. In the Hermitian
case the symbol bounds follow from `Λ = b(unit circle)`; the real case is
`splits_charpoly_of_im_eq_zero` and the anti-Hermitian case is impossible.

The private helpers of `RealRooted.Toeplitz.FiveDiagonalUllman` (`geomSub`, the pairing
lemmas, `subsingleton_of_antiHermitian`) are used through `import all`; root-of-unity
orthogonality is `sum_pow_div_pow` from `RealRooted.Toeplitz.BandedNormBound`.
-/

public section

noncomputable section

open Polynomial ComplexConjugate
open scoped Matrix

namespace RealRooted.Toeplitz

/-! ### Quadrature and the Rayleigh step -/

/-- The Laurent coefficients of `P(z) / z²` as a finite sum over the coefficients of `P`. -/
private theorem bandedSymbol_two_sub (P : ℂ[X]) (hP : P.natDegree ≤ 4) (a b : ℕ) :
    bandedSymbol P 2 ((a : ℤ) - b) =
      ∑ k ∈ Finset.range 5, if k + b = 2 + a then P.coeff k else 0 := by
  rw [Finset.sum_eq_single (2 + a - b)]
  · unfold bandedSymbol
    split_ifs with h1 h2 h2
    · exfalso
      lia
    · rfl
    · congr 1
      lia
    · exfalso
      lia
  · intro k _ hk
    exact ite_eq_right_iff.2 fun h => absurd h (by lia)
  · intro hk
    rw [Finset.mem_range, not_lt] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by lia), ite_self]

/-- **Quadrature for five-diagonal Toeplitz forms.** Averaging the symbol `P(z) / z²` against
`|V(z)|²`, with `V(z) = ∑ v_b z^b`, over a rotated set of `(n + 4)`-th roots of unity gives
exactly the quadratic form `v* T_n v` of the section. -/
theorem sum_symbol_mul_normSq (P : ℂ[X]) (hP : P.natDegree ≤ 4) {n : ℕ} (v : Fin n → ℂ)
    {ω z₀ : ℂ} (hω : IsPrimitiveRoot ω (n + 4)) (hz₀ : ‖z₀‖ = 1) :
    ∑ j ∈ Finset.range (n + 4), P.eval (z₀ * ω ^ j) / (z₀ * ω ^ j) ^ 2 *
        (conj (∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) *
          ∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) =
      ((n + 4 : ℕ) : ℂ) * (star v ⬝ᵥ (laurentSection (bandedSymbol P 2) n *ᵥ v)) := by
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by lia)
  have hz0 : z₀ ≠ 0 := by
    rintro rfl
    simp at hz₀
  have hz (j : ℕ) : z₀ * ω ^ j ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, norm_pow, hz₀, hω1]
    norm_num
  have hconj (j : ℕ) : conj (z₀ * ω ^ j) = (z₀ * ω ^ j)⁻¹ := by
    refine (eq_inv_of_mul_eq_one_left ?_)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow, hz₀, hω1]
    norm_num
  have hexp (j : ℕ) : P.eval (z₀ * ω ^ j) / (z₀ * ω ^ j) ^ 2 *
      (conj (∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) *
        ∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) =
      ∑ k ∈ Finset.range 5, ∑ a : Fin n, ∑ b : Fin n, P.coeff k * conj (v a) * v b *
        ((z₀ * ω ^ j) ^ (k + (b : ℕ)) / (z₀ * ω ^ j) ^ (2 + (a : ℕ))) := by
    set z := z₀ * ω ^ j
    have hz' : z ≠ 0 := hz j
    have hc : conj z = z⁻¹ := hconj j
    rw [eval_eq_sum_range' (by lia : P.natDegree < 5)]
    simp only [map_sum, map_mul, map_pow, hc]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add, pow_add, inv_pow]
    field_simp
  have hR : ((n + 4 : ℕ) : ℂ) * (star v ⬝ᵥ (laurentSection (bandedSymbol P 2) n *ᵥ v)) =
      ∑ k ∈ Finset.range 5, ∑ a : Fin n, ∑ b : Fin n, P.coeff k * conj (v a) * v b *
        (if k + (b : ℕ) = 2 + (a : ℕ) then ((n + 4 : ℕ) : ℂ) else 0) := by
    simp only [dotProduct, Matrix.mulVec, laurentSection, Pi.star_apply, Complex.star_def,
      bandedSymbol_two_sub P hP]
    rw [← (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hR, Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, sum_pow_div_pow hω hz0 (by have := Finset.mem_range.1 hk; lia)
    (by lia)]

/-- **Strict positivity of five-diagonal Toeplitz forms.** If the symbol `P(z) / z²` is real
and nonnegative on the unit circle and `P ≠ 0`, then `v* T_n v` is real and strictly positive
for every nonzero `v`. The quadrature `sum_symbol_mul_normSq` is taken at a rotation `z₀` of
the roots of unity at which neither `P` nor `V` vanishes. -/
theorem re_dotProduct_laurentSection_pos (P : ℂ[X]) (hP : P.natDegree ≤ 4) (hP0 : P ≠ 0)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → (P.eval z / z ^ 2).im = 0 ∧ 0 ≤ (P.eval z / z ^ 2).re) {n : ℕ}
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    (star v ⬝ᵥ (laurentSection (bandedSymbol P 2) n *ᵥ v)).im = 0 ∧
      0 < (star v ⬝ᵥ (laurentSection (bandedSymbol P 2) n *ᵥ v)).re := by
  classical
  set S := star v ⬝ᵥ (laurentSection (bandedSymbol P 2) n *ᵥ v)
  set Vp : ℂ[X] := ∑ b : Fin n, C (v b) * X ^ (b : ℕ) with hVp
  have hVeval (z : ℂ) : Vp.eval z = ∑ b : Fin n, v b * z ^ (b : ℕ) := by
    simp [hVp, eval_finsetSum]
  have hVp0 : Vp ≠ 0 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
    intro h
    apply hb
    have := congrArg (fun p => p.coeff (b : ℕ)) h
    simp only [hVp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single b (fun c _ hc => ite_eq_right_iff.2 fun h' =>
      absurd (Fin.ext h'.symm) hc) (by simp)] at this
    simpa using this
  -- a root of unity at which neither `P` nor `Vp` vanishes
  have hR0 : P * Vp ≠ 0 := mul_ne_zero hP0 hVp0
  set L := (P * Vp).natDegree + 1 with hL
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / L)) L :=
    Complex.isPrimitiveRoot_exp L (by lia)
  obtain ⟨z₀, hz₀mem, hz₀⟩ : ∃ z ∈ (Finset.range L).image
      (Complex.exp (2 * Real.pi * Complex.I / L) ^ ·), z ∉ (P * Vp).roots.toFinset := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [Finset.card_image_of_injOn fun i hi j hj h =>
      hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h, Finset.card_range]
    calc (P * Vp).roots.toFinset.card ≤ Multiset.card (P * Vp).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (P * Vp).natDegree := card_roots' _
      _ < L := Nat.lt_succ_self _
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz₀mem
  have hz₀1 : ‖Complex.exp (2 * Real.pi * Complex.I / L) ^ i‖ = 1 := by
    rw [norm_pow, hζ.norm'_eq_one (by lia), one_pow]
  set z₀ := Complex.exp (2 * Real.pi * Complex.I / L) ^ i
  have hPV : P.eval z₀ ≠ 0 ∧ Vp.eval z₀ ≠ 0 := by
    have h : (P * Vp).eval z₀ ≠ 0 := fun h =>
      hz₀ (Multiset.mem_toFinset.2 ((mem_roots hR0).2 h))
    rw [eval_mul] at h
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  -- the quadrature at the rotation `z₀`
  have hω := Complex.isPrimitiveRoot_exp (n + 4) (by lia)
  have hq := sum_symbol_mul_normSq P hP v hω hz₀1
  set ω := Complex.exp (2 * Real.pi * Complex.I / ((n + 4 : ℕ) : ℂ))
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by lia)
  have hzj (j : ℕ) : ‖z₀ * ω ^ j‖ = 1 := by rw [norm_mul, hz₀1, norm_pow, hω1, one_pow, one_mul]
  have hterm (j : ℕ) : P.eval (z₀ * ω ^ j) / (z₀ * ω ^ j) ^ 2 *
      (conj (∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) *
        ∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) =
      P.eval (z₀ * ω ^ j) / (z₀ * ω ^ j) ^ 2 *
        (Complex.normSq (∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
  simp only [hterm] at hq
  have hN : (((n + 4 : ℕ) : ℂ) * S) = (((n + 4 : ℕ) : ℝ) : ℂ) * S := by
    rw [Complex.ofReal_natCast]
  rw [hN] at hq
  have hNpos : (0 : ℝ) < ((n + 4 : ℕ) : ℝ) := by positivity
  constructor
  · have him := congrArg Complex.im hq
    rw [Complex.im_sum, Complex.im_ofReal_mul] at him
    rw [Finset.sum_eq_zero fun j _ => by rw [Complex.im_mul_ofReal, (hf _ (hzj j)).1, zero_mul]]
      at him
    exact (mul_eq_zero.1 him.symm).resolve_left hNpos.ne'
  · have hre := congrArg Complex.re hq
    rw [Complex.re_sum, Complex.re_ofReal_mul] at hre
    have hpos : 0 < ∑ j ∈ Finset.range (n + 4), (P.eval (z₀ * ω ^ j) / (z₀ * ω ^ j) ^ 2 *
        (Complex.normSq (∑ b : Fin n, v b * (z₀ * ω ^ j) ^ (b : ℕ)) : ℂ)).re := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨0, Finset.mem_range.2 (by lia), ?_⟩
      · rw [Complex.re_mul_ofReal]
        exact mul_nonneg (hf _ (hzj j)).2 (Complex.normSq_nonneg _)
      · rw [Complex.re_mul_ofReal, pow_zero, mul_one]
        have hz0 : z₀ ≠ 0 := by
          rintro h
          rw [h, norm_zero] at hz₀1
          exact zero_ne_one hz₀1
        have hf0 : P.eval z₀ / z₀ ^ 2 ≠ 0 := div_ne_zero hPV.1 (pow_ne_zero 2 hz0)
        have hre0 : 0 < (P.eval z₀ / z₀ ^ 2).re := by
          refine lt_of_le_of_ne (hf _ hz₀1).2 fun h => hf0 (Complex.ext h.symm ?_)
          exact (hf _ hz₀1).1
        refine mul_pos hre0 (Complex.normSq_pos.2 ?_)
        rw [← hVeval]
        exact hPV.2
    rw [hre] at hpos
    exact pos_of_mul_pos_right hpos hNpos.le

/-- Shifting a quartic by `β X²` and scaling by `α` acts on its five-diagonal sections. -/
private theorem laurentSection_affine (P : ℂ[X]) (α β : ℂ) (n : ℕ) :
    laurentSection (bandedSymbol (C α * P + C β * X ^ 2) 2) n =
      α • laurentSection (bandedSymbol P 2) n + β • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [laurentSection, bandedSymbol, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h2
  · exfalso
    subst h2
    lia
  · simp
  · subst h2
    simp [coeff_X_pow]
  · have h : (↑↑i - ↑↑j + 2 : ℤ).toNat ≠ 2 := fun h => h2 (Fin.ext (by lia))
    simp [coeff_X_pow, h]

/-- **Eigenvalue bounds from the symbol on the unit circle.** Let `P` be a quartic whose
symbol `P(z) / z²` is real on the unit circle with values in `[m, M]`. Then every eigenvalue
of every finite section is real and lies strictly between `m` and `M`. -/
theorem roots_charpoly_mem_Ioo_of_symbol (P : ℂ[X]) (hN : P.natDegree = 4) {m M : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → (P.eval z / z ^ 2).im = 0 ∧ m ≤ (P.eval z / z ^ 2).re ∧
      (P.eval z / z ^ 2).re ≤ M) (n : ℕ) :
    ∀ x ∈ (laurentSection (bandedSymbol P 2) n).charpoly.roots,
      x.im = 0 ∧ m < x.re ∧ x.re < M := by
  classical
  intro x hx
  set T := laurentSection (bandedSymbol P 2) n
  have hdet : (Matrix.scalar (Fin n) x - T).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (mem_roots (Matrix.charpoly_monic T).ne_zero).1 hx
  obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hTv' : T *ᵥ v = x • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hTv
    rw [← hTv]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have h4 : P.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  -- the form of an affine change of the symbol at the eigenvector
  have hform (α β : ℂ) : star v ⬝ᵥ (laurentSection (bandedSymbol (C α * P + C β * X ^ 2) 2) n *ᵥ v)
      = (α * x + β) * (star v ⬝ᵥ v) := by
    rw [laurentSection_affine, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hTv', dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hdeg (α β : ℂ) : (C α * P + C β * X ^ 2).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le (natDegree_C_mul_le α P |>.trans hN.le)
      (natDegree_C_mul_X_pow_le β 2 |>.trans (by norm_num))
  have hne (α β : ℂ) (hα : α ≠ 0) : C α * P + C β * X ^ 2 ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 4) h
    have h42 : (X ^ 2 : ℂ[X]).coeff 4 = 0 := by
      rw [coeff_X_pow]
      norm_num
    simp only [coeff_add, coeff_C_mul, coeff_zero, h42, mul_zero, add_zero] at this
    exact mul_ne_zero hα h4 this
  have heval (α β z : ℂ) (hz : ‖z‖ = 1) :
      (C α * P + C β * X ^ 2).eval z / z ^ 2 = α * (P.eval z / z ^ 2) + β := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
  have hvv : star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self]
  have hρ : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
  -- lower bound
  obtain ⟨hlo_im, hlo⟩ := re_dotProduct_laurentSection_pos (C 1 * P + C (-(m : ℂ)) * X ^ 2)
    (hdeg _ _) (hne _ _ one_ne_zero) (fun z hz => by
      rw [heval _ _ _ hz]
      obtain ⟨h1, h2, -⟩ := hf z hz
      simp only [one_mul, Complex.add_im, Complex.add_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, h1]
      constructor <;> linarith) hv
  obtain ⟨-, hhi⟩ := re_dotProduct_laurentSection_pos (C (-1) * P + C (M : ℂ) * X ^ 2)
    (hdeg _ _) (hne _ _ (by norm_num)) (fun z hz => by
      rw [heval _ _ _ hz]
      obtain ⟨h1, -, h3⟩ := hf z hz
      simp only [neg_mul, one_mul, Complex.add_im, Complex.add_re, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, h1]
      constructor <;> linarith) hv
  rw [hform, hvv, Complex.re_mul_ofReal] at hlo hhi
  rw [hform, hvv, Complex.im_mul_ofReal] at hlo_im
  simp only [one_mul, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero] at hlo hhi hlo_im
  refine ⟨(mul_eq_zero.1 hlo_im).resolve_right hρ.ne', ?_, ?_⟩
  · have := pos_of_mul_pos_left hlo hρ.le
    linarith
  · have := pos_of_mul_pos_left hhi hρ.le
    simp only [neg_mul, one_mul, Complex.neg_re] at this
    linarith

/-! ### Theorem 1 for complex quartics, with strict containment -/

/-- **Theorem 1 for complex quartics, with strict containment.** Let `Q` be a complex quartic
with `Q(0) ≠ 0` whose symbol `Q(z) / z²` has real limiting spectrum `Λ`. Then `Λ = [m, M]`
with `m < M`, and every eigenvalue of every finite section is real and lies in the open
interval `(m, M)`. After the moment reduction the symbol is real (then
`splits_charpoly_of_im_eq_zero` applies), Hermitian (then `Λ` is the image of the unit circle
and `roots_charpoly_mem_Ioo_of_symbol` applies), or anti-Hermitian (impossible). -/
theorem roots_charpoly_mem_Ioo_of_im_eq_zero (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0) :
    ∃ m M : ℝ, m < M ∧ bandedLimitSet Q 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots,
        z.im = 0 ∧ m < z.re ∧ z.re < M := by
  obtain ⟨m, M, hmM, hΛ, -⟩ := im_roots_charpoly_of_im_eq_zero Q hN hQ0 hreal
  refine ⟨m, M, hmM, hΛ, fun n => ?_⟩
  have hq4 : Q.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨hb0, hp, hq, hR⟩ := im_coeff_eq_zero_of_bandedLimitSet Q hN hQ0 hreal
  rcases real_or_conj_of_im_eq_zero hQ0 hq4 hp hq hR with
    ⟨η, hη, h0, h1, h3, h4⟩ | ⟨η, c, a, σ, hη, ha, hσ, h4, h0, h3, h1⟩
  · -- the substituted symbol is real
    set P := geomSub Q η
    have hPN : P.natDegree = 4 := natDegree_geomSub Q hN hη
    have hcoeff (j : ℕ) : P.coeff j ∈ Set.range Complex.ofRealHom := by
      refine ⟨(P.coeff j).re, Complex.ext rfl ?_⟩
      rw [Complex.ofRealHom_eq_coe, Complex.ofReal_im, eq_comm]
      rcases (by lia : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 4 < j) with
        rfl | rfl | rfl | rfl | rfl | hj
      · rw [coeff_geomSub_zero]
        exact h0
      · rw [coeff_geomSub_one Q hη]
        exact h1
      · rw [coeff_geomSub_two Q hη]
        exact hb0
      · rw [coeff_geomSub_three Q hη]
        exact h3
      · rw [coeff_geomSub_four Q hη]
        exact h4
      · rw [coeff_eq_zero_of_natDegree_lt (by lia), Complex.zero_im]
    obtain ⟨Qr, hQr⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 hcoeff)
    have hQrN : Qr.natDegree = 4 := by
      rw [← hPN, ← hQr, natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    have hQr0 : Qr.coeff 0 ≠ 0 := by
      intro h
      have := congrArg (fun p => p.coeff 0) hQr
      simp only [coeff_map, h, map_zero] at this
      rw [coeff_geomSub_zero] at this
      exact div_ne_zero hQ0 (pow_ne_zero 2 hη) this.symm
    have hΛr : bandedLimitSet (Qr.map Complex.ofRealHom) 2 = bandedLimitSet Q 2 := by
      rw [hQr]
      exact bandedLimitSet_geomSub Q hN.le hη
    obtain ⟨mr, Mr, hmMr, hΛr', hsplit⟩ := splits_charpoly_of_im_eq_zero Qr hQrN hQr0
      (hΛr ▸ hreal)
    have hIcc : Set.Icc mr Mr = Set.Icc m M :=
      Complex.ofReal_injective.image_injective (hΛr'.symm.trans (hΛr.trans hΛ))
    obtain ⟨rfl, rfl⟩ := (Set.Icc_eq_Icc_iff hmMr.le).1 hIcc
    have hcp : (laurentSection (bandedSymbol Q 2) n).charpoly =
        (laurentSection (bandedSymbol Qr 2) n).charpoly.map Complex.ofRealHom := by
      rw [← Matrix.charpoly_map, ← laurentSection_bandedSymbol_map, hQr,
        charpoly_geomSub Q hN.le hη]
    intro z hz
    rw [hcp, (hsplit n).2.1.roots_map] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨hxm, hxM⟩ := (hsplit n).2.2.1 x hx
    exact ⟨Complex.ofReal_im x, hxm, hxM⟩
  · set P := geomSub Q η
    have hPN : P.natDegree = 4 := natDegree_geomSub Q hN hη
    have hΛP : bandedLimitSet P 2 = bandedLimitSet Q 2 := bandedLimitSet_geomSub Q hN.le hη
    have hrealP : ∀ t ∈ bandedLimitSet P 2, t.im = 0 := by rw [hΛP]; exact hreal
    have hP0 : P.coeff 0 = conj (P.coeff 4) := by
      rw [coeff_geomSub_zero, coeff_geomSub_four Q hη, h4, h0]
    have hP2 : conj (P.coeff 2) = P.coeff 2 := by
      rw [coeff_geomSub_two Q hη]
      exact Complex.conj_eq_iff_im.2 hb0
    have hP3 : P.coeff 3 = a := by rw [coeff_geomSub_three Q hη, h3]
    have hP1 : P.coeff 1 = σ * a := by rw [coeff_geomSub_one Q hη, h1]
    have hP3c : conj (P.coeff 3) = P.coeff 3 := by rw [hP3, Complex.conj_ofReal]
    rcases hσ with rfl | rfl
    · -- Hermitian form: the symbol on the unit circle takes values in `Λ = [m, M]`
      have hrange := bandedLimitSet_eq_range_of_hermitian P hPN hP0
        (by rw [hP1, hP3]; push_cast; ring) hP3c hP2 hrealP
      have hf (z : ℂ) (hz : ‖z‖ = 1) : (P.eval z / z ^ 2).im = 0 ∧ m ≤ (P.eval z / z ^ 2).re ∧
          (P.eval z / z ^ 2).re ≤ M := by
        have hz' : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
          have := Complex.norm_mul_exp_arg_mul_I z
          rwa [hz, Complex.ofReal_one, one_mul] at this
        have hmem : P.eval z / z ^ 2 ∈ bandedLimitSet Q 2 := by
          rw [← hΛP, hrange]
          exact ⟨Complex.arg z, by simp only [hz']⟩
        rw [hΛ] at hmem
        obtain ⟨x, ⟨hxm, hxM⟩, hx⟩ := hmem
        rw [← hx, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, hxm, hxM⟩
      intro z hz
      rw [← charpoly_geomSub Q hN.le hη] at hz
      exact roots_charpoly_mem_Ioo_of_symbol P hPN hf n z hz
    · -- anti-Hermitian form: `Λ` would be at most a point
      exfalso
      have hsub := subsingleton_of_antiHermitian P hPN hP0 (by rw [hP1, hP3]; push_cast; ring)
        hP3c (by rw [hP3]; exact Complex.ofReal_ne_zero.2 ha.ne') hP2 hrealP
      rw [hΛP, hΛ] at hsub
      exact hmM.ne (Complex.ofReal_injective
        (hsub ⟨m, ⟨le_rfl, hmM.le⟩, rfl⟩ ⟨M, ⟨hmM.le, le_rfl⟩, rfl⟩))

end RealRooted.Toeplitz
