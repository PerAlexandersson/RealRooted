/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchmidtSpitzer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Toeplitz.BandedCollisionTie
import RealRooted.Toeplitz.FiveDiagonalSchur
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The limiting spectrum of balanced five-diagonal Toeplitz symbols

We specialize the Schmidt–Spitzer theorem `isLimitOfZeros_bandedSymbol_iff` to the symbol
`b(z) = Q(z) / z²` with `deg Q = 4`. Writing `w₀, …, w₃` for the roots of `Q - t X²` sorted
by modulus, the parameter `t` lies in the limiting spectrum `bandedLimitSet Q 2` exactly
when `‖w₁‖ = ‖w₂‖` (`mem_bandedLimitSet_two_iff`).

If the roots are paired by `‖w (e i)‖ * ‖w i‖ = ρ²`, the central tie holds exactly when some
root has modulus `ρ` (`central_tie_iff_of_norm_pairing`). Two pairings arise from the
coefficients of `Q`:

* **Geometric reciprocity.** If `Q.coeff 0 = γ⁴ Q.coeff 4` and `Q.coeff 1 = γ² Q.coeff 3`,
  the roots are paired by `z ↦ γ² / z` at every parameter. The limiting spectrum is then the
  image of the circle of radius `‖γ‖` (`bandedLimitSet_two_eq_range`). For real coefficients
  and `γ = r > 0`, it is the nondegenerate interval swept by
  `f(θ) = d + 2a cos θ + 2s cos 2θ`. Every eigenvalue of every finite section lies in its
  interior (`bandedLimitSet_two_eq_Icc`). This matches the range of the Hermitian symbol
  with the limiting interval, as required in Section 5 of the manuscript.
* **Anti-reciprocity.** If `Q` is real with `Q.coeff 0 = -ρ⁴ Q.coeff 4` and
  `Q.coeff 1 = -ρ² Q.coeff 3`, the roots are paired by `z ↦ ρ² / conj z` on the vertical line
  `Re t = Q.coeff 2`. The limiting spectrum then contains a nonreal point
  (`exists_im_ne_zero_mem_bandedLimitSet`).

Lemma 5 of the manuscript follows. Suppose the four roots have a common modulus at a real
parameter. Then `Q` is reciprocal or anti-reciprocal after scaling
(`coeff_eq_of_four_equal_moduli`). Under a real limiting spectrum, the anti-reciprocal case
is impossible, so the symbol is symmetrizable (`symmetrizable_of_four_equal_moduli`), and the
Hermitian conclusion applies (`exists_Icc_of_four_equal_moduli`). The
manuscript excludes that case by a negative second moment. We use the explicit nonreal
point instead, so no limiting measure is needed.

This is part of RealRooted issue #2157, from the unpublished manuscript *Real limiting
spectra for balanced five-diagonal Toeplitz matrices* (2026-10-29). Lemmas 6–8 of the
manuscript (triple ties, real central ties and monotone phase) are in `FiveDiagonalCentral`
and `FiveDiagonalPhase`, the trace moments and the combined Theorem 1 in
`BandedTraceMoments` and `FiveDiagonalTheorem`; the connectedness of real `Λ` (Ullman's
theorem for this family) is in `FiveDiagonalUllman`.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz

/-- The limiting spectrum of the banded symbol `Q(z) / z^r`: the liminf limits of zeros of
the characteristic polynomials of its finite Toeplitz sections. -/
@[expose] def bandedLimitSet (Q : ℂ[X]) (r : ℕ) : Set ℂ :=
  {t | Complex.IsLimitOfZeros
    (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t}

/-- The roots of `Q - t X^r` can be listed with multiplicity, sorted by modulus. -/
theorem exists_sorted_roots_banded {r s : ℕ} (Q : ℂ[X]) (hN : Q.natDegree = r + s)
    (hs : 0 < s) (t : ℂ) :
    ∃ w : Fin (r + s) → ℂ, Q - C t * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)) ∧
      Monotone fun i => ‖w i‖ := by
  have hlt : (C t * X ^ r).natDegree < Q.natDegree :=
    (natDegree_C_mul_X_pow_le t r).trans_lt (by lia)
  have hPdeg : (Q - C t * X ^ r).natDegree = r + s := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hN]
  have hPlc : (Q - C t * X ^ r).leadingCoeff = Q.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)
  have hcard : (Q - C t * X ^ r).roots.card = r + s :=
    IsAlgClosed.card_roots_eq_natDegree.trans hPdeg
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hPdeg.symm)
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = (Q - C t * X ^ r).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = r + s := by rw [← Multiset.coe_card, hl, hcard]
  rw [← hl, Multiset.map_coe, Multiset.prod_coe] at hprod
  let w0 : Fin (r + s) → ℂ := fun i => l.get (Fin.cast hlen.symm i)
  have hw0 : ∏ i, (X - C (w0 i)) = (l.map fun a => X - C a).prod := by
    rw [← Fin.prod_univ_fun_getElem]
    exact Fintype.prod_equiv (finCongr hlen.symm) _ _ fun _ => rfl
  refine ⟨w0 ∘ Tuple.sort (fun i => ‖w0 i‖), ?_, Tuple.monotone_sort fun i => ‖w0 i‖⟩
  rw [← hPlc, Function.comp_def,
    Equiv.prod_comp (Tuple.sort fun i => ‖w0 i‖) (fun i => X - C (w0 i)), hw0, hprod]

/-- **Schmidt–Spitzer for five-diagonal symbols.** For `Q` of degree four with `Q(0) ≠ 0`,
a parameter `t` lies in the limiting spectrum of `Q(z) / z²` exactly when the two middle
roots of `Q - t X²`, sorted by modulus, have equal modulus. Root collisions are allowed. -/
theorem mem_bandedLimitSet_two_iff (Q : ℂ[X]) (hN : Q.natDegree = 4) (hQ : Q.coeff 0 ≠ 0)
    (t : ℂ) (w : Fin 4 → ℂ) (hf : Q - C t * X ^ 2 = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    t ∈ bandedLimitSet Q 2 ↔ ‖w 1‖ = ‖w 2‖ :=
  isLimitOfZeros_bandedSymbol_iff (r := 2) (s := 2) Q hN two_pos two_pos hQ t w hf hmono

/-- Four moduli sorted increasingly and paired by `‖w (e i)‖ * ‖w i‖ = ρ²` have a central tie
exactly when one of them equals `ρ`. -/
theorem central_tie_iff_of_norm_pairing (w : Fin 4 → ℂ) (hmono : Monotone fun i => ‖w i‖)
    {ρ : ℝ} (hρ : 0 < ρ) (e : Fin 4 ≃ Fin 4) (he : ∀ i, ‖w (e i)‖ * ‖w i‖ = ρ ^ 2) :
    ‖w 1‖ = ‖w 2‖ ↔ ∃ i, ‖w i‖ = ρ := by
  have h01 : ‖w 0‖ ≤ ‖w 1‖ := hmono (by decide)
  have h12 : ‖w 1‖ ≤ ‖w 2‖ := hmono (by decide)
  have h23 : ‖w 2‖ ≤ ‖w 3‖ := hmono (by decide)
  have hfin : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hpos (i : Fin 4) : 0 < ‖w i‖ := by
    rcases (norm_nonneg (w i)).lt_or_eq with h | h
    · exact h
    · have := he i
      rw [← h, mul_zero] at this
      nlinarith
  have hup (i : Fin 4) (hi : ‖w i‖ < ρ) : ρ < ‖w (e i)‖ := by
    have := he i
    nlinarith [hpos i, hpos (e i)]
  have hdown (i : Fin 4) (hi : ρ < ‖w i‖) : ‖w (e i)‖ < ρ := by
    have := he i
    nlinarith [hpos i, hpos (e i)]
  -- a modulus below `ρ` in the middle forces the other middle modulus above `ρ`
  have k1 (h1 : ‖w 1‖ < ρ) : ρ < ‖w 2‖ := by
    by_contra h2
    push Not at h2
    have h3 (j : Fin 4) (hj : ρ < ‖w j‖) : j = 3 := by
      rcases hfin j with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
    exact absurd (e.injective ((h3 _ (hup 0 (by linarith))).trans (h3 _ (hup 1 h1)).symm))
      (by decide)
  have k2 (h2 : ρ < ‖w 2‖) : ‖w 1‖ < ρ := by
    by_contra h1
    push Not at h1
    have h0 (j : Fin 4) (hj : ‖w j‖ < ρ) : j = 0 := by
      rcases hfin j with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
    exact absurd (e.injective ((h0 _ (hdown 2 h2)).trans (h0 _ (hdown 3 (by linarith))).symm))
      (by decide)
  constructor
  · intro htie
    refine ⟨1, le_antisymm ?_ ?_⟩
    · by_contra h
      push Not at h
      linarith [k2 (htie ▸ h)]
    · by_contra h
      push Not at h
      linarith [k1 h]
  · rintro ⟨j, hj⟩
    have hlo : ρ ≤ ‖w 1‖ := by
      by_contra h
      push Not at h
      have h2 := k1 h
      rcases hfin j with rfl | rfl | rfl | rfl <;> linarith
    have hhi : ‖w 2‖ ≤ ρ := by
      by_contra h
      push Not at h
      linarith [k2 h]
    linarith

/-! ### Root bookkeeping for quartics

Elementary symmetric functions of four roots, Vieta's formulas for factorizations of
`Q - t X²`, and a few facts about their roots. These are shared by the five-diagonal files. -/

namespace Quartic

/-- The first elementary symmetric function of four numbers. -/
@[expose] def E1 (v : Fin 4 → ℂ) : ℂ := v 0 + v 1 + v 2 + v 3

/-- The second elementary symmetric function of four numbers. -/
@[expose] def E2 (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3

/-- The third elementary symmetric function of four numbers. -/
@[expose] def E3 (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 2 * v 3 + v 1 * v 2 * v 3

/-- The fourth elementary symmetric function of four numbers. -/
@[expose] def E4 (v : Fin 4 → ℂ) : ℂ := v 0 * v 1 * v 2 * v 3

theorem prod_four (v : Fin 4 → ℂ) :
    ∏ i, (X - C (v i)) =
      X ^ 4 - C (E1 v) * X ^ 3 + C (E2 v) * X ^ 2 - C (E3 v) * X + C (E4 v) := by
  simp only [Fin.prod_univ_four, E1, E2, E3, E4, map_add, map_mul]
  ring

/-- The quartic coefficient of a polynomial of degree four is nonzero. -/
theorem coeff_four_ne_zero {R : Type*} [Semiring R] {Q : R[X]} (hN : Q.natDegree = 4) :
    Q.coeff 4 ≠ 0 :=
  hN ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)

/-- The leading coefficient of the complexification of a real quartic. -/
theorem leadingCoeff_map_ofReal {Q : ℝ[X]} (hN : Q.natDegree = 4) :
    (Q.map Complex.ofRealHom).leadingCoeff = (Q.coeff 4 : ℂ) := by
  simp [leadingCoeff, hN]

/-- A nonzero coefficient of a real polynomial stays nonzero in its complexification. -/
theorem coeff_map_ofReal_ne_zero {Q : ℝ[X]} {n : ℕ} (h : Q.coeff n ≠ 0) :
    (Q.map Complex.ofRealHom).coeff n ≠ 0 := by
  rw [coeff_map, Complex.ofRealHom_eq_coe]
  exact_mod_cast h

/-- Vieta's formulas for a factorization of `Q - t X²` with four roots. -/
theorem coeff_of_factor (Q : ℂ[X]) (t a : ℂ) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) :
    Q.coeff 0 = a * E4 w ∧ Q.coeff 1 = -(a * E3 w) ∧ Q.coeff 2 - t = a * E2 w ∧
      Q.coeff 3 = -(a * E1 w) ∧ Q.coeff 4 = a := by
  rw [prod_four] at hf
  have h (n : ℕ) := congrArg (fun p => p.coeff n) hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h 0
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h 1
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h 2
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h 3
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h 4

/-- Vieta's formulas (constant, linear and cubic coefficients) for an explicit factorization of
`Q - t X²`. -/
theorem coeff_of_factor4 (P : ℂ[X]) (t a w0 w1 w2 w3 : ℂ)
    (hf : P - C t * X ^ 2 = C a * ((X - C w0) * (X - C w1) * (X - C w2) * (X - C w3))) :
    P.coeff 0 = a * (w0 * w1 * w2 * w3) ∧
      P.coeff 1 = -(a * (w0 * w1 * w2 + w0 * w1 * w3 + w0 * w2 * w3 + w1 * w2 * w3)) ∧
      P.coeff 3 = -(a * (w0 + w1 + w2 + w3)) := by
  obtain ⟨c0, c1, -, c3, -⟩ := coeff_of_factor P t a ![w0, w1, w2, w3] (by
    rw [hf, Fin.prod_univ_four]
    rfl)
  exact ⟨c0, c1, c3⟩

/-- The derivative of an explicit factorization of `Q - t X²`. -/
theorem eval_derivative_of_factor4 (P : ℂ[X]) (t a w0 w1 w2 w3 z : ℂ)
    (hf : P - C t * X ^ 2 = C a * ((X - C w0) * (X - C w1) * (X - C w2) * (X - C w3))) :
    P.derivative.eval z - 2 * t * z =
      a * ((z - w1) * (z - w2) * (z - w3) + (z - w0) * (z - w2) * (z - w3) +
        (z - w0) * (z - w1) * (z - w3) + (z - w0) * (z - w1) * (z - w2)) := by
  have := congrArg (fun p => (derivative p).eval z) hf
  simp [derivative_mul] at this
  linear_combination this

/-- A root of `P - t X²` is one of the four factors of a factorization. -/
theorem eq_of_factor4 {P : ℂ[X]} {t a w₀ w₁ w₂ w₃ z : ℂ} (ha : a ≠ 0)
    (hf : P - C t * X ^ 2 = C a * ((X - C w₀) * (X - C w₁) * (X - C w₂) * (X - C w₃)))
    (hz : P.eval z = t * z ^ 2) : z = w₀ ∨ z = w₁ ∨ z = w₂ ∨ z = w₃ := by
  have h0 := congrArg (eval z) hf
  simpa [hz, ha, sub_eq_zero, or_assoc] using h0.symm

/-- The factors of a factorization of `P - t X²` are roots. -/
theorem eval_of_factor4 {P : ℂ[X]} {t a w₀ w₁ w₂ w₃ z : ℂ}
    (hf : P - C t * X ^ 2 = C a * ((X - C w₀) * (X - C w₁) * (X - C w₂) * (X - C w₃)))
    (hz : z = w₀ ∨ z = w₁ ∨ z = w₂ ∨ z = w₃) : P.eval z = t * z ^ 2 := by
  have h0 := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h0
  rcases hz with rfl | rfl | rfl | rfl <;> simp only [sub_self, mul_zero, zero_mul] at h0 <;>
    linear_combination h0

private theorem prod_div_eq (c : ℂ) (ω w : Fin 4 → ℂ) (hω : ∀ i, ω i ≠ 0)
    (h1 : c * E3 ω = E4 ω * E1 w) (h2 : c ^ 2 * E2 ω = E4 ω * E2 w)
    (h3 : c ^ 3 * E1 ω = E4 ω * E3 w) (h4 : c ^ 4 = E4 ω * E4 w) :
    ∏ i, (X - C (c / ω i)) = ∏ i, (X - C (w i)) := by
  obtain ⟨x0, x1, x2, x3⟩ : ω 0 ≠ 0 ∧ ω 1 ≠ 0 ∧ ω 2 ≠ 0 ∧ ω 3 ≠ 0 := ⟨hω 0, hω 1, hω 2, hω 3⟩
  have hE : E4 ω ≠ 0 := by simp [E4, x0, x1, x2, x3]
  have e1 : E1 (fun i => c / ω i) = E1 w := by
    refine mul_left_cancel₀ hE (Eq.trans ?_ h1)
    simp only [E1, E3, E4]
    field_simp
    ring
  have e2 : E2 (fun i => c / ω i) = E2 w := by
    refine mul_left_cancel₀ hE (Eq.trans ?_ h2)
    simp only [E2, E4]
    field_simp
    ring
  have e3 : E3 (fun i => c / ω i) = E3 w := by
    refine mul_left_cancel₀ hE (Eq.trans ?_ h3)
    simp only [E1, E3, E4]
    field_simp
    ring
  have e4 : E4 (fun i => c / ω i) = E4 w := by
    refine mul_left_cancel₀ hE (Eq.trans ?_ h4)
    simp only [E4]
    field_simp
  rw [prod_four, prod_four, e1, e2, e3, e4]

/-- **Root pairings from symmetric functions.** If the symmetric functions of `w` are those of
`c / ω i` for a vector `ω` with `‖ω i‖ = ‖w i‖`, then the roots `w` are paired by a permutation
`e` with `‖w (e i)‖ * ‖w i‖ = ‖c‖`. Typically `ω = w` or `ω = conj w`. -/
theorem exists_norm_pairing (c : ℂ) (ω w : Fin 4 → ℂ) (hω : ∀ i, ω i ≠ 0)
    (hn : ∀ i, ‖ω i‖ = ‖w i‖)
    (h1 : c * E3 ω = E4 ω * E1 w) (h2 : c ^ 2 * E2 ω = E4 ω * E2 w)
    (h3 : c ^ 3 * E1 ω = E4 ω * E3 w) (h4 : c ^ 4 = E4 ω * E4 w) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, ‖w (e i)‖ * ‖w i‖ = ‖c‖ := by
  obtain ⟨e, he⟩ := exists_equiv_of_prod_eq one_ne_zero (fun i => c / ω i) w
    (by rw [prod_div_eq c ω w hω h1 h2 h3 h4])
  refine ⟨e, fun i => ?_⟩
  rw [← he i, norm_div, hn]
  field_simp [(hn (e i)).symm.trans_ne (norm_ne_zero_iff.2 (hω (e i)))]

/-- A root of `Q - t X²` appears in any factorization. -/
theorem exists_eq_of_isRoot (Q : ℂ[X]) (t : ℂ) {a : ℂ} (ha : a ≠ 0) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) (z : ℂ) (hz : Q.eval z = t * z ^ 2) :
    ∃ j, w j = z := by
  have h := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hz, sub_self, eval_prod] at h
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h.symm).resolve_left ha)
  exact ⟨j, (sub_eq_zero.1 hj).symm⟩

/-- Roots of `P - t X²` are nonzero when `P(0) ≠ 0`. -/
theorem ne_zero_of_eval_eq {P : ℂ[X]} (hP0 : P.coeff 0 ≠ 0) {t z : ℂ}
    (h : P.eval z = t * z ^ 2) : z ≠ 0 := by
  rintro rfl
  apply hP0
  rw [coeff_zero_eq_eval_zero, h]
  ring

/-- Four pairwise distinct entries give an injective vector. -/
theorem injective_vec4 {α : Type*} {a b c d : α} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d)
    (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Real polynomials commute with complex conjugation. -/
theorem eval_conj (Q : ℝ[X]) (z : ℂ) :
    (Q.map Complex.ofRealHom).eval (conj z) = conj ((Q.map Complex.ofRealHom).eval z) := by
  change (Q.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((Q.map (algebraMap ℝ ℂ)).eval z)
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact aeval_conj Q z

/-- On the real axis, `Q.map ofReal` evaluates as `Q`. -/
theorem eval_ofReal (Q : ℝ[X]) (z : ℝ) :
    (Q.map Complex.ofRealHom).eval (z : ℂ) = ((Q.eval z : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_hom Complex.ofRealHom z

end Quartic

open Quartic

/-- A complex number whose product with a real-fixed nonzero scalar is real is real. -/
private theorem conj_eq_of_ofReal {a e : ℂ} {x : ℝ} (ha : a ≠ 0) (haR : conj a = a)
    (h : (x : ℂ) = a * e) : conj e = e := by
  have h' := congrArg conj h
  rw [Complex.conj_ofReal, map_mul, haR, h] at h'
  exact (mul_left_cancel₀ ha h').symm

/-! ### Root pairings from reciprocity -/

/-- Geometric reciprocity pairs the roots of `Q - t X²` by `z ↦ γ² / z`, at every `t`. -/
private theorem pairing_of_reciprocal (Q : ℂ[X]) (hN : Q.natDegree = 4) {γ : ℂ} (hγ : γ ≠ 0)
    (h0 : Q.coeff 0 = γ ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = γ ^ 2 * Q.coeff 3) (t : ℂ)
    (w : Fin 4 → ℂ) (hf : Q - C t * X ^ 2 = C Q.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, ‖w (e i)‖ * ‖w i‖ = ‖γ‖ ^ 2 := by
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨c0, c1, -, c3, c4⟩ := coeff_of_factor Q t _ w hf
  have hE4 : E4 w = γ ^ 4 := mul_left_cancel₀ ha (by rw [← c0, h0, c4]; ring)
  have hE3 : E3 w = γ ^ 2 * E1 w := mul_left_cancel₀ ha (by linear_combination c1 - h1 - γ ^ 2 * c3)
  have hw0 (i : Fin 4) : w i ≠ 0 := fun h => hγ (pow_eq_zero_iff four_ne_zero |>.1 <|
    hE4.symm.trans ((Fin.prod_univ_four w).symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h)))
  obtain ⟨e, he⟩ := exists_norm_pairing (γ ^ 2) w w hw0 (fun _ => rfl)
    (by rw [hE3, hE4]; ring) (by rw [hE4]; ring) (by rw [hE3, hE4]; ring) (by rw [hE4]; ring)
  exact ⟨e, fun i => by rw [he, norm_pow]⟩

/-- Anti-reciprocity of a real `Q` pairs the roots of `Q - t X²` by `z ↦ ρ² / conj z` when
`Re t = Q.coeff 2`. -/
private theorem pairing_of_antiReciprocal (Q : ℝ[X]) (hN : Q.natDegree = 4) {ρ : ℝ}
    (hρ : 0 < ρ) (h0 : Q.coeff 0 = -(ρ ^ 4 * Q.coeff 4)) (h1 : Q.coeff 1 = -(ρ ^ 2 * Q.coeff 3))
    (t : ℂ) (ht : t.re = Q.coeff 2) (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C t * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, ‖w (e i)‖ * ‖w i‖ = ρ ^ 2 := by
  set a := (Q.map Complex.ofRealHom).leadingCoeff
  have ha4 : a = (Q.coeff 4 : ℂ) := leadingCoeff_map_ofReal hN
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  have ha : a ≠ 0 := by rw [ha4]; exact_mod_cast hq4
  obtain ⟨c0, c1, c2, c3, -⟩ := coeff_of_factor _ t a w hf
  simp only [coeff_map, Complex.ofRealHom_eq_coe] at c0 c1 c2 c3
  have hE4 : E4 w = -(ρ : ℂ) ^ 4 := mul_left_cancel₀ ha (by
    rw [← c0, h0, ha4]; push_cast; ring)
  have hE3 : E3 w = -(ρ : ℂ) ^ 2 * E1 w := mul_left_cancel₀ ha (by
    rw [ha4] at c1 c3 ⊢
    rw [h1] at c1
    push_cast at c1
    linear_combination c1 + (ρ : ℂ) ^ 2 * c3)
  have haR : conj a = a := by rw [ha4]; exact Complex.conj_ofReal _
  have r1 : conj (E1 w) = E1 w :=
    conj_eq_of_ofReal ha haR (x := -Q.coeff 3) (by push_cast; rw [c3]; ring)
  have r3 : conj (E3 w) = E3 w :=
    conj_eq_of_ofReal ha haR (x := -Q.coeff 1) (by push_cast; rw [c1]; ring)
  have r4 : conj (E4 w) = E4 w := conj_eq_of_ofReal ha haR (x := Q.coeff 0) c0
  have r2 : conj (E2 w) = -E2 w := by
    have h' := congrArg conj c2
    simp only [map_sub, Complex.conj_ofReal, map_mul, haR] at h'
    have hadd := Complex.add_conj t
    rw [ht] at hadd
    push_cast at hadd
    exact mul_left_cancel₀ ha (by linear_combination -h' - c2 - hadd)
  have hω1 : E1 (fun i => conj (w i)) = E1 w := by
    rw [← r1]
    simp only [E1, map_add]
  have hω2 : E2 (fun i => conj (w i)) = -E2 w := by
    rw [← r2]
    simp only [E2, map_add, map_mul]
  have hω3 : E3 (fun i => conj (w i)) = E3 w := by
    rw [← r3]
    simp only [E3, map_add, map_mul]
  have hω4 : E4 (fun i => conj (w i)) = E4 w := by
    rw [← r4]
    simp only [E4, map_mul]
  have hw0 (i : Fin 4) : conj (w i) ≠ 0 := by
    have hprod : ∏ j, w j ≠ 0 := by
      rw [Fin.prod_univ_four, show w 0 * w 1 * w 2 * w 3 = E4 w from rfl, hE4]
      exact neg_ne_zero.2 (pow_ne_zero 4 (Complex.ofReal_ne_zero.2 hρ.ne'))
    exact (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i))
  obtain ⟨e, he⟩ := exists_norm_pairing ((ρ : ℂ) ^ 2) (fun i => conj (w i)) w hw0
    (fun i => Complex.norm_conj _) (by rw [hω3, hω4, hE3, hE4]; ring)
    (by rw [hω2, hω4, hE4]; ring) (by rw [hω1, hω4, hE3, hE4]; ring) (by rw [hω4, hE4]; ring)
  exact ⟨e, fun i => by rw [he, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]⟩

/-! ### Evaluation on circles -/

private theorem eval_four (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) (z : ℂ) :
    Q.eval z = Q.coeff 0 + Q.coeff 1 * z + Q.coeff 2 * z ^ 2 + Q.coeff 3 * z ^ 3 +
      Q.coeff 4 * z ^ 4 := by
  rw [eval_eq_sum_range' (by lia : Q.natDegree < 5)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add]

/-- On the circle `z = γ u`, `u v = 1`, a (twisted) reciprocal quartic is `z²` times a Laurent
polynomial in `u` and `v`. -/
private theorem eval_mul_of_mul_eq_one (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {γ ε : ℂ}
    (h0 : Q.coeff 0 = ε * γ ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = ε * γ ^ 2 * Q.coeff 3)
    {u v : ℂ} (huv : u * v = 1) :
    Q.eval (γ * u) = (γ * u) ^ 2 * (Q.coeff 2 + γ * Q.coeff 3 * (u + ε * v) +
      γ ^ 2 * Q.coeff 4 * (u ^ 2 + ε * v ^ 2)) := by
  rw [eval_four Q hN, h0, h1]
  linear_combination
    (-(ε * γ ^ 4 * Q.coeff 4 * (1 + u * v) + ε * γ ^ 3 * Q.coeff 3 * u)) * huv

private theorem exp_mul_exp_neg (θ : ℝ) :
    Complex.exp (θ * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]

/-- A reciprocal quartic on the circle of radius `‖γ‖`. -/
private theorem eval_mul_exp_cos (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {γ : ℂ}
    (h0 : Q.coeff 0 = γ ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = γ ^ 2 * Q.coeff 3) (θ : ℝ) :
    Q.eval (γ * Complex.exp (θ * Complex.I)) = (γ * Complex.exp (θ * Complex.I)) ^ 2 *
      (Q.coeff 2 + 2 * γ * Q.coeff 3 * Real.cos θ +
        2 * γ ^ 2 * Q.coeff 4 * Real.cos (2 * θ)) := by
  rw [eval_mul_of_mul_eq_one Q hN (ε := 1) (by rw [h0]; ring) (by rw [h1]; ring)
    (exp_mul_exp_neg θ)]
  push_cast [Real.cos_two_mul]
  linear_combination (-(γ * Complex.exp (θ * Complex.I)) ^ 2 * γ * (Q.coeff 3 + γ * Q.coeff 4 *
      (Complex.exp (θ * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) + 2 * Complex.cos θ))) *
    Complex.two_cos (θ : ℂ) - 2 * (γ * Complex.exp (θ * Complex.I)) ^ 2 * γ ^ 2 * Q.coeff 4 *
    exp_mul_exp_neg θ

/-- An anti-reciprocal quartic on the circle of radius `‖γ‖`. -/
private theorem eval_mul_exp_sin (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {γ : ℂ}
    (h0 : Q.coeff 0 = -(γ ^ 4 * Q.coeff 4)) (h1 : Q.coeff 1 = -(γ ^ 2 * Q.coeff 3)) (θ : ℝ) :
    Q.eval (γ * Complex.exp (θ * Complex.I)) = (γ * Complex.exp (θ * Complex.I)) ^ 2 *
      (Q.coeff 2 + 2 * Complex.I * (γ * Q.coeff 3 * Real.sin θ +
        γ ^ 2 * Q.coeff 4 * Real.sin (2 * θ))) := by
  rw [eval_mul_of_mul_eq_one Q hN (ε := -1) (by rw [h0]; ring) (by rw [h1]; ring)
    (exp_mul_exp_neg θ), Real.sin_two_mul]
  simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_ofNat]
  ring

/-! ### The limiting spectrum under reciprocity -/

/-- **Geometric reciprocity.** If `Q.coeff 0 = γ⁴ Q.coeff 4` and `Q.coeff 1 = γ² Q.coeff 3`,
the limiting spectrum of `Q(z) / z²` is the image of the circle of radius `‖γ‖`:
the values `Q.coeff 2 + 2γ Q.coeff 3 cos θ + 2γ² Q.coeff 4 cos 2θ`. -/
theorem bandedLimitSet_two_eq_range (Q : ℂ[X]) (hN : Q.natDegree = 4) {γ : ℂ} (hγ : γ ≠ 0)
    (h0 : Q.coeff 0 = γ ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = γ ^ 2 * Q.coeff 3) :
    bandedLimitSet Q 2 = Set.range fun θ : ℝ => Q.coeff 2 + 2 * γ * Q.coeff 3 * Real.cos θ +
      2 * γ ^ 2 * Q.coeff 4 * Real.cos (2 * θ) := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hN
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ0
  have hc4 : Q.coeff 4 = Q.leadingCoeff := by rw [leadingCoeff, hN]
  have hq0 : Q.coeff 0 ≠ 0 := by rw [h0, hc4]; exact mul_ne_zero (pow_ne_zero 4 hγ) ha
  ext t
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) Q hN two_pos t
  obtain ⟨e, he⟩ := pairing_of_reciprocal Q hN hγ h0 h1 t w hf
  rw [mem_bandedLimitSet_two_iff Q hN hq0 t w hf hmono,
    central_tie_iff_of_norm_pairing w hmono (norm_pos_iff.2 hγ) e he]
  constructor
  · rintro ⟨j, hj⟩
    have hw0 : w j ≠ 0 := norm_ne_zero_iff.1 (by rw [hj]; exact norm_ne_zero_iff.2 hγ)
    have hu1 : ‖w j / γ‖ = 1 := by rw [norm_div, hj, div_self (norm_ne_zero_iff.2 hγ)]
    have hwj : w j = γ * Complex.exp ((w j / γ).arg * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (w j / γ)
      rw [hu1, Complex.ofReal_one, one_mul] at h
      rw [h, mul_div_cancel₀ _ hγ]
    have hroot : Q.eval (w j) = t * w j ^ 2 := by
      have h := congrArg (eval (w j)) hf
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero] at h
      linear_combination h
    have h2 := eval_mul_exp_cos Q hN.le h0 h1 (w j / γ).arg
    rw [← hwj, hroot] at h2
    exact ⟨(w j / γ).arg, mul_left_cancel₀ (pow_ne_zero 2 hw0) (by linear_combination -h2)⟩
  · rintro ⟨θ, rfl⟩
    obtain ⟨j, hj⟩ := exists_eq_of_isRoot Q _ ha w hf (γ * Complex.exp (θ * Complex.I))
      (by rw [eval_mul_exp_cos Q hN.le h0 h1 θ]; ring)
    exact ⟨j, by rw [hj, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]⟩

/-- **The Hermitian limiting interval.** Let `Q` be real of degree four with
`Q.coeff 0 = r⁴ Q.coeff 4` and `Q.coeff 1 = r² Q.coeff 3`, `r > 0`, so that `Q(z) / z²` is a
geometrically balanced symmetric symbol. Its limiting spectrum is a nondegenerate compact
interval `[m, M]`, the range of `f(θ) = d + 2a cos θ + 2s cos 2θ` with `d = Q.coeff 2`,
`a = r Q.coeff 3` and `s = r² Q.coeff 4`. Every eigenvalue of every finite section lies in
the open interval `(m, M)`. -/
theorem bandedLimitSet_two_eq_Icc (Q : ℝ[X]) (hN : Q.natDegree = 4) {r : ℝ} (hr : 0 < r)
    (h0 : Q.coeff 0 = r ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = r ^ 2 * Q.coeff 3) :
    ∃ m M : ℝ, m < M ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, ∀ x ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, m < x ∧ x < M := by
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  set d := Q.coeff 2
  set a := r * Q.coeff 3
  set s := r ^ 2 * Q.coeff 4
  have hs : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr.ne') hq4
  set f : ℝ → ℝ := fun θ => d + 2 * a * Real.cos θ + 2 * s * Real.cos (2 * θ) with hf_def
  set g : ℝ → ℝ := fun u => d + 2 * a * u + 2 * s * (2 * u ^ 2 - 1) with hg_def
  have hrange : Set.range f = g '' Set.Icc (-1) 1 := by
    ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨Real.cos θ, ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, by
        simp only [hf_def, hg_def, Real.cos_two_mul]⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨Real.arccos u, by
        simp only [hf_def, hg_def, Real.cos_two_mul, Real.cos_arccos hu1 hu2]⟩
  have hcont : ContinuousOn g (Set.Icc (-1) 1) := by
    simp only [hg_def]
    fun_prop
  have himg := hcont.image_Icc (by norm_num : (-1 : ℝ) ≤ 1)
  set m := sInf (g '' Set.Icc (-1) 1)
  set M := sSup (g '' Set.Icc (-1) 1)
  have hIcc : Set.range f = Set.Icc m M := hrange.trans himg
  have hfm (θ : ℝ) : f θ ∈ Set.Icc m M := hIcc ▸ Set.mem_range_self θ
  have hgm (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : g u ∈ Set.Icc m M :=
    himg ▸ Set.mem_image_of_mem g hu
  refine ⟨m, M, ?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hp := hgm 1 (by norm_num)
    have hz := hgm 0 (by norm_num)
    have hn := hgm (-1) (by norm_num)
    simp only [hg_def, Set.mem_Icc] at hp hz hn
    exact hs (by linarith)
  · rw [bandedLimitSet_two_eq_range (Q.map Complex.ofRealHom) (by rw [natDegree_map]; exact hN)
      (γ := (r : ℂ)) (Complex.ofReal_ne_zero.2 hr.ne') (by simp [coeff_map, h0])
      (by simp [coeff_map, h1]), ← hIcc, ← Set.range_comp]
    congr 1
    funext θ
    simp only [coeff_map, Complex.ofRealHom_eq_coe, Function.comp_apply, hf_def, d, a, s]
    push_cast
    ring
  · intro n x hx
    have hb : bandedSymbol Q 2 = fun k : ℤ => r ^ (-k) * fiveDiagonalCoeff d a s k := by
      funext k
      simp only [bandedSymbol, fiveDiagonalCoeff]
      rcases (by lia : k < -2 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k) with
        hk | rfl | rfl | rfl | rfl | rfl | hk
      · have e1 : ¬ (k = 1 ∨ k = -1) := by lia
        have e2 : ¬ (k = 2 ∨ k = -2) := by lia
        simp [hk, show k ≠ 0 by lia, e1, e2]
      · simp [h0, s]
        ring
      · simp [h1, a]
        ring
      · simp [d]
      · simp [a]
        field_simp
      · simp [s]
        field_simp
      · have e1 : ¬ (k = 1 ∨ k = -1) := by lia
        have e2 : ¬ (k = 2 ∨ k = -2) := by lia
        have hc : Q.coeff (k + 2).toNat = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
        simp [show ¬ k < -2 by lia, show k ≠ 0 by lia, hc, e1, e2]
    rw [hb] at hx
    exact roots_charpoly_balancedFiveDiagonal_mem_Ioo d a s r m M hr.ne' (Or.inr hs)
      (fun θ => (hfm θ).1) (fun θ => (hfm θ).2) n x hx

/-! ### Anti-reciprocity and Lemma 5 -/

/-- **Anti-reciprocal symbols have nonreal limiting points.** If `Q` is real of degree four
with `Q.coeff 0 = -ρ⁴ Q.coeff 4` and `Q.coeff 1 = -ρ² Q.coeff 3`, `ρ > 0`, then the limiting
spectrum of `Q(z) / z²` contains a nonreal point. On the line `Re t = Q.coeff 2` the roots
are paired by `z ↦ ρ² / conj z`, so the values on the circle of radius `ρ` are central ties. -/
theorem exists_im_ne_zero_mem_bandedLimitSet (Q : ℝ[X]) (hN : Q.natDegree = 4) {ρ : ℝ}
    (hρ : 0 < ρ) (h0 : Q.coeff 0 = -(ρ ^ 4 * Q.coeff 4))
    (h1 : Q.coeff 1 = -(ρ ^ 2 * Q.coeff 3)) :
    ∃ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im ≠ 0 := by
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ,
      ρ * Q.coeff 3 * Real.sin θ + ρ ^ 2 * Q.coeff 4 * Real.sin (2 * θ) ≠ 0 := by
    by_cases h3 : Q.coeff 3 = 0
    · refine ⟨Real.pi / 4, ?_⟩
      rw [h3, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      simpa using mul_ne_zero (pow_ne_zero 2 hρ.ne') hq4
    · refine ⟨Real.pi / 2, ?_⟩
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
      simpa using mul_ne_zero hρ.ne' h3
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hPa : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro h; simp [h] at hPN)
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, h0, Complex.ofRealHom_eq_coe]
    exact_mod_cast neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 4 hρ.ne') hq4)
  set g := ρ * Q.coeff 3 * Real.sin θ + ρ ^ 2 * Q.coeff 4 * Real.sin (2 * θ) with hg
  set t : ℂ := (Q.coeff 2 : ℂ) + 2 * Complex.I * (g : ℂ) with ht
  have heval := eval_mul_exp_sin P hPN.le (γ := (ρ : ℂ)) (by simp [hP, coeff_map, h0])
    (by simp [hP, coeff_map, h1]) θ
  have hroot : P.eval (ρ * Complex.exp (θ * Complex.I)) =
      t * (ρ * Complex.exp (θ * Complex.I)) ^ 2 := by
    rw [heval, ht, hg]
    simp only [hP, coeff_map, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  refine ⟨t, ?_, by simpa [ht] using hθ⟩
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hPN two_pos t
  obtain ⟨e, he⟩ := pairing_of_antiReciprocal Q hN hρ h0 h1 t (by simp [ht]) w hf
  rw [mem_bandedLimitSet_two_iff P hPN hP0 t w hf hmono,
    central_tie_iff_of_norm_pairing w hmono hρ e he]
  obtain ⟨j, hj⟩ := exists_eq_of_isRoot P t hPa w hf _ hroot
  exact ⟨j, by rw [hj, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]⟩

/-- **Four equal moduli, algebraic part of Lemma 5.** If the four roots of `Q - x X²`, for a
real quartic `Q` and real `x`, have a common modulus `ρ > 0`, then `Q` is reciprocal or
anti-reciprocal after scaling by `ρ`. In the anti-reciprocal case also `x = Q.coeff 2`. -/
theorem coeff_eq_of_four_equal_moduli (Q : ℝ[X]) (hN : Q.natDegree = 4) (x : ℝ)
    (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, ‖w i‖ = ρ) :
    (Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3) ∨
      (Q.coeff 0 = -(ρ ^ 4 * Q.coeff 4) ∧ Q.coeff 1 = -(ρ ^ 2 * Q.coeff 3) ∧
        Q.coeff 2 = x) := by
  set a := (Q.map Complex.ofRealHom).leadingCoeff
  have ha4 : a = (Q.coeff 4 : ℂ) := leadingCoeff_map_ofReal hN
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  have ha : a ≠ 0 := by rw [ha4]; exact_mod_cast hq4
  have haR : conj a = a := by rw [ha4]; exact Complex.conj_ofReal _
  obtain ⟨c0, c1, c2, c3, -⟩ := coeff_of_factor _ _ a w hf
  simp only [coeff_map, Complex.ofRealHom_eq_coe] at c0 c1 c2 c3
  have hw0 (i : Fin 4) : w i ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact hρ.ne')
  have hc (i : Fin 4) : conj (w i) = (ρ : ℂ) ^ 2 / w i := by
    rw [eq_div_iff (hw0 i), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    push_cast
    ring
  have r1 : conj (E1 w) = E1 w :=
    conj_eq_of_ofReal ha haR (x := -Q.coeff 3) (by push_cast; rw [c3]; ring)
  have r2 : conj (E2 w) = E2 w :=
    conj_eq_of_ofReal ha haR (x := Q.coeff 2 - x) (by push_cast; exact c2)
  have r4 : conj (E4 w) = E4 w := conj_eq_of_ofReal ha haR (x := Q.coeff 0) c0
  have h00 := hw0 0
  have h01 := hw0 1
  have h02 := hw0 2
  have h03 := hw0 3
  have k1 : E4 w * conj (E1 w) = (ρ : ℂ) ^ 2 * E3 w := by
    simp only [E1, E3, E4, map_add, hc]
    field_simp
    ring
  have k2 : E4 w * conj (E2 w) = (ρ : ℂ) ^ 4 * E2 w := by
    simp only [E2, E4, map_add, map_mul, hc]
    field_simp
    ring
  have k4 : E4 w * conj (E4 w) = (ρ : ℂ) ^ 8 := by
    simp only [E4, map_mul, hc]
    field_simp
  rw [r1] at k1
  rw [r2] at k2
  rw [r4] at k4
  have hsq : Q.coeff 0 ^ 2 = (ρ ^ 4 * Q.coeff 4) ^ 2 := by
    have : (Q.coeff 0 : ℂ) ^ 2 = ((ρ : ℂ) ^ 4 * Q.coeff 4) ^ 2 := by
      rw [c0, ← ha4]
      linear_combination a ^ 2 * k4
    exact_mod_cast this
  have hk1 : Q.coeff 0 * Q.coeff 3 = ρ ^ 2 * Q.coeff 4 * Q.coeff 1 := by
    have : (Q.coeff 0 : ℂ) * Q.coeff 3 = (ρ : ℂ) ^ 2 * Q.coeff 4 * Q.coeff 1 := by
      rw [c0, c1, c3, ← ha4]
      linear_combination (-a ^ 2) * k1
    exact_mod_cast this
  have hk2 : Q.coeff 0 * (Q.coeff 2 - x) = ρ ^ 4 * Q.coeff 4 * (Q.coeff 2 - x) := by
    have : (Q.coeff 0 : ℂ) * (Q.coeff 2 - x) = (ρ : ℂ) ^ 4 * Q.coeff 4 * (Q.coeff 2 - x) := by
      rw [c0, c2, ← ha4]
      linear_combination a ^ 2 * k2
    exact_mod_cast this
  have hρ4 : ρ ^ 2 * Q.coeff 4 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hρ.ne') hq4
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exact Or.inl ⟨hpos, mul_left_cancel₀ hρ4 (by linear_combination -hk1 + Q.coeff 3 * hpos)⟩
  · refine Or.inr ⟨hneg, mul_left_cancel₀ hρ4 (by linear_combination -hk1 + Q.coeff 3 * hneg),
      ?_⟩
    have h2 : 2 * ρ ^ 4 * Q.coeff 4 ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 (by linear_combination -hk2 + (Q.coeff 2 - x) * hneg)

/-- **Lemma 5: four equal moduli force symmetrizability.** Let `Q` be a real quartic whose
symbol `Q(z) / z²` has real limiting spectrum. If the four roots of `Q - x X²` have a common
modulus `ρ > 0` at a real parameter `x`, then `Q.coeff 0 = ρ⁴ Q.coeff 4` and
`Q.coeff 1 = ρ² Q.coeff 3`: the scaled symbol `b(ρ z)` has real symmetric coefficients. -/
theorem symmetrizable_of_four_equal_moduli (Q : ℝ[X]) (hN : Q.natDegree = 4) (x : ℝ)
    (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, ‖w i‖ = ρ)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0) :
    Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3 := by
  rcases coeff_eq_of_four_equal_moduli Q hN x w hf hρ hw with h | ⟨h0, h1, -⟩
  · exact h
  · obtain ⟨t, ht, him⟩ := exists_im_ne_zero_mem_bandedLimitSet Q hN hρ h0 h1
    exact absurd (hreal t ht) him

/-- **Theorem 1 in the four-equal-moduli case.** Under the hypotheses of Lemma 5
(`symmetrizable_of_four_equal_moduli`), the limiting spectrum is a nondegenerate interval
`[m, M]` and every eigenvalue of every finite section lies in `(m, M)`. -/
theorem exists_Icc_of_four_equal_moduli (Q : ℝ[X]) (hN : Q.natDegree = 4) (x : ℝ)
    (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, ‖w i‖ = ρ)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0) :
    ∃ m M : ℝ, m < M ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, ∀ y ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, m < y ∧ y < M :=
  have h := symmetrizable_of_four_equal_moduli Q hN x w hf hρ hw hreal
  bandedLimitSet_two_eq_Icc Q hN hρ h.1 h.2

end RealRooted.Toeplitz
