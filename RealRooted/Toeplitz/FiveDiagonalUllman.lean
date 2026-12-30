/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.FiveDiagonalLimit
import RealRooted.Toeplitz.FiveDiagonalTheorem
import RealRooted.Toeplitz.FiveDiagonalPhase
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ullman connectedness for balanced five-diagonal symbols

This file removes the connectedness hypothesis from Theorem 1 of the five-diagonal
Toeplitz paper (RealRooted issue #2157). For a quartic `Q` with `Q(0) ≠ 0`, the limiting
spectrum `Λ` of the symbol `Q(z) / z²` is the set of `t` at which the two middle roots of
`Q - t X²` have equal modulus.

* `exists_ball_mem_bandedLimitSet`: a real `Q` that is not symmetrizable and has real `Λ`
  has an interior point of `Λ ∩ ℝ`. A suitable point of `Λ` is chosen away from the at most
  one parameter with opposite real roots; at it the middle roots are a nonreal pair
  (`exists_ball_mem_bandedLimitSet_of_conj`), a double root `R, R` strictly between the
  other moduli (the one-sided splitting `eventually_conj_pair_of_double`, Lemma 7), or a
  triple root (`exists_conj_pair_of_triple_root`); four equal moduli force symmetrizability.
* `exists_Icc_of_im_eq_zero`, `splits_charpoly_of_im_eq_zero`: Theorem 1 for real quartics,
  with `bandedLimitSet_eq_Icc_of_mem_interior` and `splits_charpoly_of_isPreconnected`.
* `isPreconnected_bandedLimitSet_of_im_eq_zero`, `im_roots_charpoly_of_im_eq_zero`: Theorem 1
  for complex quartics, via the moment reduction to the real, Hermitian and anti-Hermitian
  forms.

Several private lemmas of `RealRooted.Toeplitz.FiveDiagonalPhase`,
`RealRooted.Toeplitz.FiveDiagonalCrossing`, `RealRooted.Toeplitz.FiveDiagonalCentral` and
`RealRooted.Toeplitz.FiveDiagonalTheorem` are copied here as private lemmas; each copied block
is marked.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz


/-! ### Root bookkeeping

The lemmas up to `eval_ofReal` are copied from `RealRooted.Toeplitz.FiveDiagonalPhase` and
`RealRooted.Toeplitz.FiveDiagonalCrossing`, where they are private. -/

/-- Four distinct entries give an injective vector. Copied from
`RealRooted.Toeplitz.FiveDiagonalCrossing`, where it is private. -/
private theorem injective_vec4 {α : Type*} {a b c d : α} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d)
    (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- A root of `Q - t X²` appears in any factorization. Copied from
`RealRooted.Toeplitz.FiveDiagonalCrossing`, where it is private. -/
private theorem exists_eq_of_isRoot (Q : ℂ[X]) (t : ℂ) {a : ℂ} (ha : a ≠ 0) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) (z : ℂ) (hz : Q.eval z = t * z ^ 2) :
    ∃ j, w j = z := by
  have h := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hz, sub_self, eval_prod] at h
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h.symm).resolve_left ha)
  exact ⟨j, (sub_eq_zero.1 hj).symm⟩

/-- Roots of `P - t X²` are nonzero when `P(0) ≠ 0`. Copied from
`RealRooted.Toeplitz.FiveDiagonalCentral`, where it is private. -/
private theorem ne_zero_of_eval_eq {P : ℂ[X]} (hP0 : P.coeff 0 ≠ 0) {t z : ℂ}
    (h : P.eval z = t * z ^ 2) : z ≠ 0 := by
  rintro rfl
  apply hP0
  rw [coeff_zero_eq_eval_zero, h]
  ring

/-- Real polynomials commute with complex conjugation. -/
private theorem eval_conj (Q : ℝ[X]) (z : ℂ) :
    (Q.map Complex.ofRealHom).eval (conj z) = conj ((Q.map Complex.ofRealHom).eval z) := by
  change (Q.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((Q.map (algebraMap ℝ ℂ)).eval z)
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact aeval_conj Q z



/-- The configuration of Lemma 7 at a real parameter `t`: the roots of `P - t X²` are two
real roots `a`, `c` and a conjugate pair `u`, `conj u` with `Im u > 0`, and
`|a| < |u| < |c|`. -/
private def ConjFactor (P : ℂ[X]) (t a c u : ℂ) : Prop :=
  P - C t * X ^ 2 = C P.leadingCoeff * ((X - C a) * (X - C c) * (X - C u) * (X - C (conj u))) ∧
    a.im = 0 ∧ c.im = 0 ∧ 0 < u.im ∧ ‖a‖ < ‖u‖ ∧ ‖u‖ < ‖c‖


/-- The sorted root vector of a `ConjFactor` configuration. -/
private theorem sorted_of_conjFactor {P : ℂ[X]} {t a c u : ℂ} (h : ConjFactor P t a c u) :
    P - C t * X ^ 2 = C P.leadingCoeff * ∏ i, (X - C ((![a, u, conj u, c] : Fin 4 → ℂ) i)) ∧
      Monotone fun i => ‖(![a, u, conj u, c] : Fin 4 → ℂ) i‖ := by
  obtain ⟨hf, -, -, -, hau, huc⟩ := h
  refine ⟨?_, Fin.monotone_iff_le_succ.2 fun i => ?_⟩
  · rw [hf, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    ring
  · fin_cases i <;> simp [hau.le, huc.le]

/-- A `ConjFactor` configuration is a central tie, so the parameter lies in `Λ`. -/
private theorem mem_of_conjFactor {P : ℂ[X]} (hPN : P.natDegree = 4) (hP0 : P.coeff 0 ≠ 0)
    {t a c u : ℂ} (h : ConjFactor P t a c u) : t ∈ bandedLimitSet P 2 := by
  obtain ⟨hf, hmono⟩ := sorted_of_conjFactor h
  exact (mem_bandedLimitSet_two_iff P hPN hP0 t _ hf hmono).2 (by simp)



/-- **Local branches at a `ConjFactor` configuration.** Near a real parameter `x` where the
roots of `P - x X²` are `a, c, u, conj u` as in `ConjFactor`, there are continuous root branches
`G 0`, `G 1`, `G 3` through `a`, `u`, `c`, the branch through `u` has the implicit derivative,
and the configuration persists at all nearby real parameters. -/
private theorem local_branches (P : ℂ[X]) (hPN : P.natDegree = 4) (hP0 : P.coeff 0 ≠ 0)
    (hPc : ∀ z, P.eval (conj z) = conj (P.eval z)) (x : ℝ) {a c u : ℂ}
    (h : ConjFactor P x a c u) :
    ∃ G : Fin 4 → ℂ → ℂ, (∀ i, ContinuousAt (G i) x) ∧ G 0 x = a ∧ G 1 x = u ∧ G 3 x = c ∧
      HasDerivAt (G 1) (u ^ 2 / (P.derivative.eval u - 2 * x * u)) x ∧
      ∀ᶠ t : ℝ in 𝓝 x, ConjFactor P t (G 0 t) (G 3 t) (G 1 t) := by
  obtain ⟨hf', hmono⟩ := sorted_of_conjFactor h
  obtain ⟨-, ha, hc, hu, hau, huc⟩ := h
  set w : Fin 4 → ℂ := ![a, u, conj u, c] with hw
  have hne {z y : ℂ} (h : z.im ≠ y.im) : z ≠ y := fun e => h (by rw [e])
  have hcu : (conj u).im < 0 := by rw [Complex.conj_im]; linarith
  have hinj : Function.Injective w :=
    injective_vec4 (hne (by rw [ha]; exact hu.ne)) (hne (by rw [ha]; exact hcu.ne'))
      (fun e => by rw [e] at hau; linarith) (hne (by linarith)) (hne (by rw [hc]; exact hu.ne'))
      (hne (by rw [hc]; exact hcu.ne))
  have hroot (i : Fin 4) : P.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf'
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  obtain ⟨G, V, hV, hGc, hGx, hGinj, hGr, hGd⟩ :=
    exists_root_branches P hPN x w hinj (fun i => ne_zero_of_eval_eq hP0 (hroot i)) hf'
  have hGca (i : Fin 4) : ContinuousAt (G i) x := (hGc i).continuousAt hV
  have hconjV : (starRingEnd ℂ) ⁻¹' V ∈ 𝓝 (x : ℂ) := by
    have h := Complex.continuous_conj.continuousAt (x := (x : ℂ))
    rw [ContinuousAt, Complex.conj_ofReal] at h
    exact h hV
  have hσ (j : Fin 4) :
      ∀ᶠ z in 𝓝 (x : ℂ), conj (G ((![0, 2, 1, 3] : Fin 4 → Fin 4) j) (conj z)) = G j z := by
    refine eventually_eq_root_branch P hPN hinj hV hGc hGx hGinj hGr
      (h := fun z => conj (G ((![0, 2, 1, 3] : Fin 4 → Fin 4) j) (conj z))) ?_ ?_ ?_
    · refine Complex.continuous_conj.continuousAt.comp (ContinuousAt.comp (g := G _) ?_
        Complex.continuous_conj.continuousAt)
      rw [Complex.conj_ofReal]
      exact hGca _
    · simp only [Complex.conj_ofReal, hGx]
      fin_cases j
      · simp [hw, Complex.conj_eq_iff_im.2 ha]
      · simp [hw]
      · simp [hw]
      · simp [hw, Complex.conj_eq_iff_im.2 hc]
    · filter_upwards [hconjV] with z hz
      rw [hPc, hGr _ hz, map_mul, map_pow, Complex.conj_conj]
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ V ∧
      (∀ j, conj (G ((![0, 2, 1, 3] : Fin 4 → Fin 4) j) (conj z)) = G j z) ∧
      ‖G 0 z‖ < ‖G 1 z‖ ∧ ‖G 1 z‖ < ‖G 3 z‖ ∧ 0 < (G 1 z).im := by
    refine Filter.Eventually.and hV ((eventually_all.2 hσ).and (((hGca 0).norm.eventually_lt
      (hGca 1).norm (by simpa [hGx, hw] using hau)).and (((hGca 1).norm.eventually_lt (hGca 3).norm
      (by simpa [hGx, hw] using huc)).and (continuousAt_const.eventually_lt
      (Complex.continuous_im.continuousAt.comp (hGca 1)) (by simpa [hGx, hw] using hu)))))
  refine ⟨G, hGca, by simp [hGx, hw], by simp [hGx, hw], by simp [hGx, hw],
    by simpa [hw] using hGd 1, ?_⟩
  filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually hev] with t
    ⟨htV, hcj, h01, h13, him⟩
  have hcj' (j : Fin 4) := hcj j
  simp only [Complex.conj_ofReal] at hcj'
  have h2 : G 2 t = conj (G 1 t) := by simpa using (hcj' 2).symm
  have hfac := eq_prod_of_roots P hPN t _ (hGinj t htV) (hGr t htV)
  rw [Fin.prod_univ_four, h2] at hfac
  refine ⟨by rw [hfac]; ring, ?_, ?_, him, h01, h13⟩
  · exact Complex.conj_eq_iff_im.1 (by simpa using hcj' 0)
  · exact Complex.conj_eq_iff_im.1 (by simpa using hcj' 3)

/-- Vieta's formulas (constant and cubic coefficients) for an explicit factorization of
`Q - t X²`. -/
private theorem coeff_of_factor4 (P : ℂ[X]) (t a w0 w1 w2 w3 : ℂ)
    (hf : P - C t * X ^ 2 = C a * ((X - C w0) * (X - C w1) * (X - C w2) * (X - C w3))) :
    P.coeff 0 = a * (w0 * w1 * w2 * w3) ∧
      P.coeff 1 = -(a * (w0 * w1 * w2 + w0 * w1 * w3 + w0 * w2 * w3 + w1 * w2 * w3)) ∧
      P.coeff 3 = -(a * (w0 + w1 + w2 + w3)) := by
  have hexp : (X - C w0) * (X - C w1) * (X - C w2) * (X - C w3) =
      X ^ 4 - C (w0 + w1 + w2 + w3) * X ^ 3 +
        C (w0 * w1 + w0 * w2 + w0 * w3 + w1 * w2 + w1 * w3 + w2 * w3) * X ^ 2 -
        C (w0 * w1 * w2 + w0 * w1 * w3 + w0 * w2 * w3 + w1 * w2 * w3) * X +
        C (w0 * w1 * w2 * w3) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hf
  generalize w0 + w1 + w2 + w3 = e1 at hf ⊢
  generalize w0 * w1 + w0 * w2 + w0 * w3 + w1 * w2 + w1 * w3 + w2 * w3 = e2 at hf
  generalize w0 * w1 * w2 + w0 * w1 * w3 + w0 * w2 * w3 + w1 * w2 * w3 = e3 at hf ⊢
  generalize w0 * w1 * w2 * w3 = e4 at hf ⊢
  have h0 := congrArg (fun p => p.coeff 0) hf
  have h1 := congrArg (fun p => p.coeff 1) hf
  have h3 := congrArg (fun p => p.coeff 3) hf
  exact ⟨by simpa [coeff_X, coeff_C, coeff_X_pow] using h0,
    by simpa [coeff_X, coeff_C, coeff_X_pow] using h1,
    by simpa [coeff_X, coeff_C, coeff_X_pow] using h3⟩

/-- The derivative of an explicit factorization of `Q - t X²`. -/
private theorem eval_derivative_of_factor4 (P : ℂ[X]) (t a w0 w1 w2 w3 z : ℂ)
    (hf : P - C t * X ^ 2 = C a * ((X - C w0) * (X - C w1) * (X - C w2) * (X - C w3))) :
    P.derivative.eval z - 2 * t * z =
      a * ((z - w1) * (z - w2) * (z - w3) + (z - w0) * (z - w2) * (z - w3) +
        (z - w0) * (z - w1) * (z - w3) + (z - w0) * (z - w1) * (z - w2)) := by
  have := congrArg (fun p => (derivative p).eval z) hf
  simp [derivative_mul] at this
  linear_combination this

/-- On the real axis, `Q.map ofReal` evaluates as `Q`. -/
private theorem eval_ofReal (Q : ℝ[X]) (z : ℝ) :
    (Q.map Complex.ofRealHom).eval (z : ℂ) = ((Q.eval z : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_hom Complex.ofRealHom z


/-! ### Factorizations with a conjugate pair -/

/-- A root of `P - t X²` is one of the four factors of a factorization. -/
private theorem eq_of_factor4 {P : ℂ[X]} {t a w₀ w₁ w₂ w₃ z : ℂ} (ha : a ≠ 0)
    (hf : P - C t * X ^ 2 = C a * ((X - C w₀) * (X - C w₁) * (X - C w₂) * (X - C w₃)))
    (hz : P.eval z = t * z ^ 2) : z = w₀ ∨ z = w₁ ∨ z = w₂ ∨ z = w₃ := by
  have h0 := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hz, sub_self] at h0
  rcases mul_eq_zero.1 h0.symm with h1 | h1
  · exact absurd h1 ha
  rcases mul_eq_zero.1 h1 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h1 | h1
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h1))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h1)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.1 h1)))

/-- The factors of a factorization of `P - t X²` are roots. -/
private theorem eval_of_factor4 {P : ℂ[X]} {t a w₀ w₁ w₂ w₃ z : ℂ}
    (hf : P - C t * X ^ 2 = C a * ((X - C w₀) * (X - C w₁) * (X - C w₂) * (X - C w₃)))
    (hz : z = w₀ ∨ z = w₁ ∨ z = w₂ ∨ z = w₃) : P.eval z = t * z ^ 2 := by
  have h0 := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h0
  rcases hz with rfl | rfl | rfl | rfl <;> simp only [sub_self, mul_zero, zero_mul] at h0 <;>
    linear_combination h0

/-- Two distinct roots of the quartic `P - t X²` split off a factorization. -/
private theorem exists_factor_of_roots (P : ℂ[X]) (hN : P.natDegree = 4) {t z₁ z₂ : ℂ}
    (h12 : z₁ ≠ z₂) (h₁ : P.eval z₁ = t * z₁ ^ 2) (h₂ : P.eval z₂ = t * z₂ ^ 2) :
    ∃ v₀ v₁ : ℂ, P - C t * X ^ 2 =
      C P.leadingCoeff * ((X - C z₁) * (X - C z₂) * (X - C v₀) * (X - C v₁)) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨w, hf, -⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hN two_pos t
  set m : Multiset ℂ := Finset.univ.val.map w with hm
  have hprod : P - C t * X ^ 2 = C P.leadingCoeff * (m.map fun z => X - C z).prod := by
    rw [hf, hm, Multiset.map_map]
    rfl
  have hmem {z : ℂ} (hz : P.eval z = t * z ^ 2) : z ∈ m := by
    obtain ⟨j, hj⟩ := exists_eq_of_isRoot P t hlc w hf z hz
    exact Multiset.mem_map.2 ⟨j, Finset.mem_univ_val j, hj⟩
  have hm₁ := hmem h₁
  have hm₂ : z₂ ∈ m.erase z₁ := (Multiset.mem_erase_of_ne h12.symm).2 (hmem h₂)
  have hcard : ((m.erase z₁).erase z₂).card = 2 := by
    rw [Multiset.card_erase_of_mem hm₂, Multiset.card_erase_of_mem hm₁, hm, Multiset.card_map,
      Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rfl
  obtain ⟨v₀, v₁, hv⟩ := Multiset.card_eq_two.1 hcard
  refine ⟨v₀, v₁, ?_⟩
  rw [hprod, ← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hv]
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.insert_eq_cons,
    Multiset.map_singleton, Multiset.prod_singleton]
  ring

/-- **Real cofactor of a conjugate pair.** If `Q - t X² = q₄ (X - v₀)(X - v₁)(X - u)(X - conj u)`
for a real quartic `Q`, a real `t` and `u ≠ 0`, then `v₀, v₁` are both real or conjugate. -/
private theorem real_or_conj_of_factor (Q : ℝ[X]) (hN : Q.natDegree = 4) {t : ℝ}
    {v₀ v₁ u : ℂ}
    (hf : Q.map Complex.ofRealHom - C (t : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u)))) (hu : u ≠ 0) :
    (v₀.im = 0 ∧ v₁.im = 0) ∨ v₁ = conj v₀ := by
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have ha4 : (Q.map Complex.ofRealHom).leadingCoeff = (Q.coeff 4 : ℂ) := by
    rw [leadingCoeff_map, leadingCoeff, hN]
    rfl
  obtain ⟨c0, -, c3⟩ := coeff_of_factor4 _ _ _ _ _ _ _ hf
  rw [coeff_map, Complex.ofRealHom_eq_coe, ha4] at c0 c3
  have h2 : u + conj u = 2 * (u.re : ℂ) := by rw [Complex.add_conj]; norm_cast
  have hs : (Q.coeff 4 : ℂ) * (v₀ + v₁) = ((-Q.coeff 3 - 2 * Q.coeff 4 * u.re : ℝ) : ℂ) := by
    push_cast
    linear_combination c3 - (Q.coeff 4 : ℂ) * h2
  have hp : ((Q.coeff 4 * Complex.normSq u : ℝ) : ℂ) * (v₀ * v₁) = (Q.coeff 0 : ℂ) := by
    push_cast
    linear_combination -c0 - (Q.coeff 4 : ℂ) * v₀ * v₁ * Complex.mul_conj u
  have hs' := congrArg Complex.im hs
  have hp' := congrArg Complex.im hp
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.add_re, zero_mul, add_zero] at hs' hp'
  have hn : Q.coeff 4 * Complex.normSq u ≠ 0 := mul_ne_zero hq4 (Complex.normSq_pos.2 hu).ne'
  have e1 : v₀.im + v₁.im = 0 := (mul_eq_zero.1 hs').resolve_left hq4
  have e2 : v₀.re * v₁.im + v₀.im * v₁.re = 0 := (mul_eq_zero.1 hp').resolve_left hn
  have e3 : v₀.im * (v₁.re - v₀.re) = 0 := by linear_combination e2 - v₀.re * e1
  rcases mul_eq_zero.1 e3 with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr (Complex.ext (by simp; linarith) (by simp; linarith))

/-! ### A real tie with a nonreal root is interior -/

/-- **A nonreal root at a real point of `Λ` gives an interval in `Λ`.** Let `Q` be a real
non-symmetrizable quartic with `Q(0) ≠ 0` and real limiting spectrum `Λ`. If `x ∈ Λ ∩ ℝ` and
`Q - x X²` has a root `u` with `Im u > 0`, then `Λ` contains a real neighbourhood of `x`.

The cofactor of `(X - u)(X - conj u)` has two real roots or a conjugate pair. A conjugate pair
gives four equal moduli (Lemma 5) or no central tie. Two real roots must straddle `|u|`, and
Lemmas 5 and 6 make the gaps strict; that configuration persists near `x`. -/
theorem exists_ball_mem_bandedLimitSet_of_conj (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (x : ℝ) (v₀ v₁ u : ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u))))
    (hu : 0 < u.im) (hx : (x : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2) :
    ∃ ε > 0, ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2 := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_im] at hu; exact lt_irrefl _ hu
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hvec {a b c d : ℂ}
      (h : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C a) * (X - C b) * (X - C c) *
        (X - C d))) :
      P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ∏ i, (X - C ((![a, b, c, d] : Fin 4 → ℂ) i)) := by
    rw [h, Fin.prod_univ_four]
    rfl
  have hfour {a b : ℂ} (h : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C a) * (X - C b) *
      (X - C u) * (X - C (conj u)))) (h0 : ‖a‖ = ‖u‖) (h1 : ‖b‖ = ‖u‖) : False := by
    refine hsym ⟨‖u‖, hun, symmetrizable_of_four_equal_moduli Q hN x ![a, b, u, conj u]
      (hvec h) hun (fun i => ?_) hreal⟩
    fin_cases i
    · exact h0
    · exact h1
    · rfl
    · exact Complex.norm_conj _
  -- two roots on each side of a level exclude `x`
  have hlow {a b : ℂ} (h : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C a) * (X - C b) *
      (X - C u) * (X - C (conj u)))) (ha : ‖a‖ < ‖u‖) (hb : ‖b‖ < ‖u‖) : False :=
    not_mem_bandedLimitSet_of_two_lt P hPN hP0 x _ (hvec h) (m := (max ‖a‖ ‖b‖ + ‖u‖) / 2)
      (by simp; linarith [le_max_left ‖a‖ ‖b‖]) (by simp; linarith [le_max_right ‖a‖ ‖b‖])
      (by simp; linarith [max_lt ha hb]) (by simp; linarith [max_lt ha hb]) hx
  have hhigh {a b : ℂ} (h : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C u) *
      (X - C (conj u)) * (X - C a) * (X - C b))) (ha : ‖u‖ < ‖a‖) (hb : ‖u‖ < ‖b‖) : False :=
    not_mem_bandedLimitSet_of_two_lt P hPN hP0 x _ (hvec h) (m := (min ‖a‖ ‖b‖ + ‖u‖) / 2)
      (by simp; linarith [lt_min ha hb]) (by simp; linarith [lt_min ha hb])
      (by simp; linarith [min_le_left ‖a‖ ‖b‖]) (by simp; linarith [min_le_right ‖a‖ ‖b‖]) hx
  rcases real_or_conj_of_factor Q hN hf hu0 with ⟨h0, h1⟩ | hc
  · -- two real roots: they straddle `‖u‖`, with strict gaps
    have key (a b : ℂ) (ha : a.im = 0) (hb : b.im = 0) (hab : ‖a‖ ≤ ‖b‖)
        (h : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C a) * (X - C b) * (X - C u) *
          (X - C (conj u)))) :
        ∃ ε > 0, ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet P 2 := by
      have hbu : ‖u‖ ≤ ‖b‖ := le_of_not_gt fun hb => hlow h (hab.trans_lt hb) hb
      have hau : ‖a‖ ≤ ‖u‖ := le_of_not_gt fun ha' =>
        hhigh (by rw [h]; ring) ha' (ha'.trans_le hab)
      have ea : ((a.re : ℝ) : ℂ) = a := Complex.ext rfl (by simp [ha])
      have eb : ((b.re : ℝ) : ℂ) = b := Complex.ext rfl (by simp [hb])
      have hna : ‖a‖ = |a.re| := by rw [← Real.norm_eq_abs, ← Complex.norm_real, ea]
      have hnb : ‖b‖ = |b.re| := by rw [← Real.norm_eq_abs, ← Complex.norm_real, eb]
      have hnr (h' : ∃ t ∈ bandedLimitSet P 2, t.im ≠ 0) : False := by
        obtain ⟨t, ht, him⟩ := h'
        exact him (hreal t ht)
      have h3 : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C u) * (X - C (conj u)) *
          (X - C ((a.re : ℝ) : ℂ)) * (X - C ((b.re : ℝ) : ℂ))) := by
        rw [h, ea, eb]
        ring
      have h3' : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C u) * (X - C (conj u)) *
          (X - C ((b.re : ℝ) : ℂ)) * (X - C ((a.re : ℝ) : ℂ))) := by
        rw [h3]
        ring
      have hlt0 : ‖a‖ < ‖u‖ := by
        refine lt_of_le_of_ne hau fun hau' => ?_
        by_cases hub : ‖u‖ = ‖b‖
        · exact hfour h hau' hub.symm
        · exact hnr (exists_im_ne_zero_mem_bandedLimitSet_of_triple Q hN hQ0 x u a.re b.re h3
            hu.ne' (by rw [← hau', hna]) (by rw [← hna, ← hnb, hau']; exact Ne.symm hub))
      have hlt1 : ‖u‖ < ‖b‖ := by
        refine lt_of_le_of_ne hbu fun hub => ?_
        exact hnr (exists_im_ne_zero_mem_bandedLimitSet_of_triple Q hN hQ0 x u b.re a.re h3'
          hu.ne' (by rw [hub, hnb]) (by rw [← hna, ← hnb, ← hub]; exact hlt0.ne))
      obtain ⟨G, -, -, -, -, -, hev⟩ := local_branches P hPN hP0 (eval_conj Q) x
        (a := a) (c := b) (u := u) ⟨h, ha, hb, hu, hlt0, hlt1⟩
      obtain ⟨δ, hδ, hδΛ⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨δ, hδ, fun t ht => mem_of_conjFactor hPN hP0 (hδΛ (by rwa [Real.dist_eq]))⟩
    rcases le_total ‖v₀‖ ‖v₁‖ with h01 | h10
    · exact key v₀ v₁ h0 h1 h01 hf
    · exact key v₁ v₀ h1 h0 h10 (by rw [hf]; ring)
  · -- a conjugate pair: four equal moduli, or no central tie
    have hn1 : ‖v₁‖ = ‖v₀‖ := by rw [hc, Complex.norm_conj]
    exfalso
    rcases lt_trichotomy ‖v₀‖ ‖u‖ with h | h | h
    · exact hlow hf h (hn1 ▸ h)
    · exact hfour hf h (hn1.trans h)
    · exact hhigh (by rw [hf]; ring) h (hn1 ▸ h)

/-! ### Lemma 7, double root: the complex side -/

/-- A root `d` of `d² = α d - β` is small when `α` and `β` are. -/
private theorem norm_lt_of_sq_eq {d α β : ℂ} {ε : ℝ} (hε : 0 < ε) (h : d ^ 2 = α * d - β)
    (hα : ‖α‖ < ε / 2) (hβ : ‖β‖ < ε ^ 2 / 2) : ‖d‖ < ε := by
  by_contra hd
  push Not at hd
  have h1 : ‖d‖ ^ 2 ≤ ‖α‖ * ‖d‖ + ‖β‖ := by
    rw [← norm_pow, h, ← norm_mul]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg d, norm_nonneg α]

/-- A real number within `ε` of `R` lies on the same side of `c` as `R`, if `|R - c| > ε`. -/
private theorem mul_pos_of_abs_sub_lt {R c y ε : ℝ} (hy : |y - R| < ε) (hc : ε < |R - c|) :
    0 < (R - c) * (y - c) := by
  have h1 : |(R - c) * (y - R)| ≤ |R - c| * ε := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
  have h2 := neg_abs_le ((R - c) * (y - R))
  have h3 : (R - c) * (R - c) = |R - c| * |R - c| := (abs_mul_abs_self _).symm
  have h4 : 0 < |R - c| * (|R - c| - ε) :=
    mul_pos (by linarith [abs_nonneg (y - R)]) (by linarith)
  nlinarith

/-- A conjugate pair `u, conj u` between two other roots in modulus is a central tie. -/
private theorem mem_of_conj_factor {P : ℂ[X]} (hPN : P.natDegree = 4) (hP0 : P.coeff 0 ≠ 0)
    {t v₀ v₁ u : ℂ}
    (hf : P - C t * X ^ 2 =
      C P.leadingCoeff * ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u))))
    (h0 : ‖v₀‖ ≤ ‖u‖) (h1 : ‖u‖ ≤ ‖v₁‖) : t ∈ bandedLimitSet P 2 := by
  refine (mem_bandedLimitSet_two_iff P hPN hP0 t ![v₀, u, conj u, v₁] ?_ ?_).2 (by simp)
  · rw [hf, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    ring
  · refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i <;> simp [h0, h1]

/-- **Lemma 7, double root, complex side.** Let `Q` be a real quartic with `Q(0) ≠ 0`, and
suppose that at a real parameter `x` the roots of `Q - x X²` are `R, R, s₁, s₂` with real
`s₁, s₂` and `|s₁| < |R| < |s₂|`. Then on one side of `x` the double root splits into a nonreal
conjugate pair `u, conj u`: for all small `η > 0`, at `t = x + σ η` the roots are
`v₀, v₁, u, conj u` with `Im u > 0` and `|v₀| < |u| < |v₁|`.

This is the counterpart of `exists_not_mem_bandedLimitSet_of_double`. The branches `S₁`, `S₂`
through the simple roots split off a quadratic factor whose roots `u, u'` tend to `R` (Vieta).
On the side where `q₄ (R - s₁) (R - s₂) (t - x) < 0`, the real equation
`q₄ (y - R)² (y - s₁) (y - s₂) = (t - x) y²` has no solution near `R`, so `u` is nonreal and
`u' = conj u`. -/
theorem eventually_conj_pair_of_double (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x R s₁ s₂ : ℝ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ))))
    (h₁ : |s₁| < |R|) (h₂ : |R| < |s₂|) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ v₀ v₁ u : ℂ,
      Q.map Complex.ofRealHom - C ((x + σ * η : ℝ) : ℂ) * X ^ 2 =
        C (Q.map Complex.ofRealHom).leadingCoeff *
          ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u))) ∧
      0 < u.im ∧ ‖v₀‖ < ‖u‖ ∧ ‖u‖ < ‖v₁‖ := by
  set P := Q.map Complex.ofRealHom with hP
  set a := P.leadingCoeff with ha_def
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have ha4 : a = (Q.coeff 4 : ℂ) := by
    rw [ha_def, hP, leadingCoeff_map, leadingCoeff, hN]
    rfl
  have ha : a ≠ 0 := by rw [ha4]; exact_mod_cast hq4
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  obtain ⟨c0, -, c3⟩ := coeff_of_factor4 P x a _ _ _ _ hf
  have hev (z : ℂ) : P.eval z - x * z ^ 2 = a * ((z - R) * (z - R) * (z - s₁) * (z - s₂)) := by
    simpa using congrArg (eval z) hf
  have hR' : 0 < |R| := (abs_nonneg s₁).trans_lt h₁
  have hR0 : R ≠ 0 := abs_pos.1 hR'
  have hs₂0 : s₂ ≠ 0 := abs_pos.1 (hR'.trans h₂)
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    exact hP0 (by rw [c0]; push_cast; ring)
  have hR1 : |R| - |s₁| ≤ |R - s₁| := abs_sub_abs_le_abs_sub R s₁
  have hR2 : |s₂| - |R| ≤ |R - s₂| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub s₂ R
  have hs₁R : (s₁ : ℂ) ≠ R := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re] at this
    rw [this] at h₁
    exact lt_irrefl _ h₁
  have hs₂R : (s₂ : ℂ) ≠ R := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re] at this
    rw [this] at h₂
    exact lt_irrefl _ h₂
  have hs₁₂ : (s₁ : ℂ) ≠ s₂ := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re] at this
    rw [this] at h₁
    exact lt_irrefl _ (h₁.trans h₂)
  -- branches through the simple roots
  obtain ⟨S₁, U₁, hU₁, hS₁x, hS₁c, hS₁r, -⟩ := exists_root_branch P (x := (x : ℂ))
    (z := (s₁ : ℂ)) (by exact_mod_cast hs₁0) (by linear_combination hev s₁) (by
      rw [eval_derivative_of_factor4 P x a _ _ _ _ _ hf]
      simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hs₁R)
        (sub_ne_zero.2 hs₁R)) (sub_ne_zero.2 hs₁₂)))
  obtain ⟨S₂, U₂, hU₂, hS₂x, hS₂c, hS₂r, -⟩ := exists_root_branch P (x := (x : ℂ))
    (z := (s₂ : ℂ)) (by exact_mod_cast hs₂0) (by linear_combination hev s₂) (by
      rw [eval_derivative_of_factor4 P x a _ _ _ _ _ hf]
      simp only [sub_self, mul_zero, add_zero, zero_add]
      exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hs₂R)
        (sub_ne_zero.2 hs₂R)) (sub_ne_zero.2 hs₁₂.symm)))
  have hS₁t : Tendsto S₁ (𝓝 (x : ℂ)) (𝓝 (s₁ : ℂ)) := by
    have := (hS₁c.continuousAt hU₁).tendsto
    rwa [hS₁x] at this
  have hS₂t : Tendsto S₂ (𝓝 (x : ℂ)) (𝓝 (s₂ : ℂ)) := by
    have := (hS₂c.continuousAt hU₂).tendsto
    rwa [hS₂x] at this
  -- the Vieta defects of the quadratic factor
  set α : ℂ → ℂ := fun t => (s₁ : ℂ) - S₁ t + ((s₂ : ℂ) - S₂ t) with hα
  set β : ℂ → ℂ := fun t => (R : ℂ) ^ 2 * ((s₁ : ℂ) * s₂ / (S₁ t * S₂ t) - 1) +
    R * (S₁ t - s₁ + (S₂ t - s₂)) with hβ
  have hαt : Tendsto α (𝓝 (x : ℂ)) (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (s₁ : ℂ))).sub hS₁t).add
      ((tendsto_const_nhds (x := (s₂ : ℂ))).sub hS₂t)
    simpa [hα] using this
  have hβt : Tendsto β (𝓝 (x : ℂ)) (𝓝 0) := by
    have h12 : (s₁ : ℂ) * s₂ ≠ 0 := mul_ne_zero (by exact_mod_cast hs₁0) (by exact_mod_cast hs₂0)
    have h1 := ((tendsto_const_nhds (x := (s₁ : ℂ) * s₂)).div (hS₁t.mul hS₂t) h12).sub
      (tendsto_const_nhds (x := (1 : ℂ)))
    have h2 := (hS₁t.sub (tendsto_const_nhds (x := (s₁ : ℂ)))).add
      (hS₂t.sub (tendsto_const_nhds (x := (s₂ : ℂ))))
    have := (h1.const_mul ((R : ℂ) ^ 2)).add (h2.const_mul (R : ℂ))
    simpa [hβ, div_self h12] using this
  -- the size of the window
  set g := min (|R| - |s₁|) (|s₂| - |R|) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  set ε := g / 4 with hε
  have hε0 : 0 < ε := by positivity
  have hεg1 : 4 * ε ≤ |R| - |s₁| := by rw [hε]; linarith [min_le_left (|R| - |s₁|) (|s₂| - |R|)]
  have hεg2 : 4 * ε ≤ |s₂| - |R| := by
    rw [hε]; linarith [min_le_right (|R| - |s₁|) (|s₂| - |R|)]
  have hevc : ∀ᶠ t in 𝓝 (x : ℂ), t ∈ U₁ ∧ t ∈ U₂ ∧ ‖S₁ t - s₁‖ < ε ∧ ‖S₂ t - s₂‖ < ε ∧
      ‖α t‖ < ε / 2 ∧ ‖β t‖ < ε ^ 2 / 2 := by
    have hb {f : ℂ → ℂ} {c : ℂ} (hf : Tendsto f (𝓝 (x : ℂ)) (𝓝 c)) {r : ℝ} (hr : 0 < r) :
        ∀ᶠ t in 𝓝 (x : ℂ), ‖f t - c‖ < r := by
      filter_upwards [hf.eventually (Metric.ball_mem_nhds c hr)] with t ht
      rwa [dist_eq_norm] at ht
    filter_upwards [hU₁, hU₂, hb hS₁t hε0, hb hS₂t hε0, hb hαt (half_pos hε0),
      hb hβt (by positivity : (0 : ℝ) < ε ^ 2 / 2)] with t h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, by simpa using h5, by simpa using h6⟩
  -- the side without real roots near `R`
  set K := Q.coeff 4 * ((R - s₁) * (R - s₂)) with hK
  have hK0 : K ≠ 0 := mul_ne_zero hq4 (mul_ne_zero
    (sub_ne_zero.2 fun h => hs₁R (by rw [h])) (sub_ne_zero.2 fun h => hs₂R (by rw [h])))
  refine ⟨-(K / |K|), by rw [abs_neg, abs_div, abs_abs, div_self (abs_ne_zero.2 hK0)], ?_⟩
  have hT : Tendsto (fun η : ℝ => ((x + -(K / |K|) * η : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have : Continuous (fun η : ℝ => ((x + -(K / |K|) * η : ℝ) : ℂ)) := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [hT.eventually hevc, self_mem_nhdsWithin] with η
    ⟨htU₁, htU₂, hS₁ε, hS₂ε, hαε, hβε⟩ hη
  have hη0 : (0 : ℝ) < η := hη
  set t : ℝ := x + -(K / |K|) * η with ht
  -- moduli of the simple branches
  have hnS₁ : ‖S₁ t‖ < |R| - 3 * ε := by
    have := norm_sub_norm_le (S₁ t) (s₁ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hnS₂ : |R| + 3 * ε < ‖S₂ t‖ := by
    have := norm_sub_norm_le (s₂ : ℂ) (S₂ t)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at this
    linarith
  have hS12 : S₁ t ≠ S₂ t := fun h => by rw [h] at hnS₁; linarith
  obtain ⟨u, u', hft⟩ := exists_factor_of_roots P hPN hS12 (hS₁r t htU₁) (hS₂r t htU₂)
  rw [← ha_def] at hft
  obtain ⟨c0t, -, c3t⟩ := coeff_of_factor4 P t a _ _ _ _ hft
  have hS₁0 : S₁ t ≠ 0 := ne_zero_of_eval_eq hP0 (hS₁r t htU₁)
  have hS₂0 : S₂ t ≠ 0 := ne_zero_of_eval_eq hP0 (hS₂r t htU₂)
  have e0 : S₁ t * S₂ t * u * u' = R * R * s₁ * s₂ := mul_left_cancel₀ ha (c0t.symm.trans c0)
  have e3 : S₁ t + S₂ t + u + u' = R + R + s₁ + s₂ := by
    have := c3t.symm.trans c3
    rw [neg_inj] at this
    exact mul_left_cancel₀ ha this
  have hq : (R : ℂ) ^ 2 * ((s₁ : ℂ) * s₂ / (S₁ t * S₂ t)) = u * u' := by
    field_simp
    linear_combination -e0
  have hdu : (u - R) ^ 2 = α t * (u - R) - β t := by
    simp only [hα, hβ]
    linear_combination u * e3 + hq
  have hdu' : (u' - R) ^ 2 = α t * (u' - R) - β t := by
    simp only [hα, hβ]
    linear_combination u' * e3 + hq
  have huR := norm_lt_of_sq_eq hε0 hdu hαε hβε
  have hu'R := norm_lt_of_sq_eq hε0 hdu' hαε hβε
  have hnu : |(‖u‖ - |R|)| < ε := by
    have := abs_norm_sub_norm_le u (R : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  -- `u` is not real
  have huim : u.im ≠ 0 := by
    intro him
    set y := u.re
    have ey : ((y : ℝ) : ℂ) = u := Complex.ext rfl (by simp [him])
    have hyR : |y - R| < ε := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rwa [ey]
    have hroot := eval_of_factor4 hft (z := u) (Or.inr (Or.inr (Or.inl rfl)))
    rw [← ey, hP, eval_ofReal] at hroot
    have hx' := hev y
    rw [hP, eval_ofReal, ha4] at hx'
    have hreal' : Q.eval y = (x + -(K / |K|) * η) * y ^ 2 := by exact_mod_cast hroot
    have hxr : Q.eval y - x * y ^ 2 = Q.coeff 4 * ((y - R) * (y - R) * (y - s₁) * (y - s₂)) := by
      exact_mod_cast hx'
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, abs_sub_comm, sub_zero] at hyR
      linarith [abs_nonneg s₁]
    have hpos : 0 < (R - s₁) * (y - s₁) * ((R - s₂) * (y - s₂)) :=
      mul_pos (mul_pos_of_abs_sub_lt hyR (by linarith)) (mul_pos_of_abs_sub_lt hyR (by linarith))
    have hKabs : 0 < |K| := abs_pos.2 hK0
    have h1 : Q.coeff 4 * ((y - R) * (y - R) * (y - s₁) * (y - s₂)) * K =
        -(|K| * η * y ^ 2) := by
      have hKK : K * K / |K| = |K| := by
        rw [← abs_mul_abs_self K, mul_div_assoc, div_self hKabs.ne', mul_one]
      rw [← hxr, hreal']
      calc ((x + -(K / |K|) * η) * y ^ 2 - x * y ^ 2) * K = -(K * K / |K|) * η * y ^ 2 := by
            ring
        _ = -(|K| * η * y ^ 2) := by rw [hKK]; ring
    have h2 : 0 ≤ Q.coeff 4 * ((y - R) * (y - R) * (y - s₁) * (y - s₂)) * K := by
      have : Q.coeff 4 * ((y - R) * (y - R) * (y - s₁) * (y - s₂)) * K =
          Q.coeff 4 ^ 2 * (y - R) ^ 2 * ((R - s₁) * (y - s₁) * ((R - s₂) * (y - s₂))) := by
        rw [hK]
        ring
      rw [this]
      positivity
    have h3 : 0 < |K| * η * y ^ 2 := by positivity
    linarith
  -- the second root of the quadratic factor is `conj u`
  have hconj : P.eval (conj u) = (t : ℂ) * conj u ^ 2 := by
    rw [hP, eval_conj, ← hP, eval_of_factor4 hft (Or.inr (Or.inr (Or.inl rfl))), map_mul, map_pow,
      Complex.conj_ofReal]
  have hu' : conj u = u' := by
    rcases eq_of_factor4 ha hft hconj with h | h | h | h
    · rw [← h, Complex.norm_conj] at hnS₁
      linarith [(abs_lt.1 hnu).1]
    · rw [← h, Complex.norm_conj] at hnS₂
      linarith [(abs_lt.1 hnu).2]
    · exact absurd (Complex.conj_eq_iff_im.1 h) huim
    · exact h
  have hlt0 : ‖S₁ t‖ < ‖u‖ := by linarith [(abs_lt.1 hnu).1]
  have hlt1 : ‖u‖ < ‖S₂ t‖ := by linarith [(abs_lt.1 hnu).2]
  rcases lt_or_gt_of_ne huim with hneg | hpos
  · refine ⟨S₁ t, S₂ t, conj u, ?_, by rw [Complex.conj_im]; linarith, by rwa [Complex.norm_conj],
      by rwa [Complex.norm_conj]⟩
    rw [hft, ← hu', Complex.conj_conj]
    ring
  · exact ⟨S₁ t, S₂ t, u, by rw [hft, ← hu'], hpos, hlt0, hlt1⟩

/-- **Lemma 7, double root: one side lies in `Λ`.** Under the hypotheses of
`eventually_conj_pair_of_double`, all real parameters `x + σ η` with small `η > 0` lie in the
limiting spectrum, while (`exists_not_mem_bandedLimitSet_of_double`) points of `ℝ \ Λ`
accumulate at `x` from the other side. -/
theorem eventually_mem_bandedLimitSet_of_double (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x R s₁ s₂ : ℝ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ))))
    (h₁ : |s₁| < |R|) (h₂ : |R| < |s₂|) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ((x + σ * η : ℝ) : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2 := by
  obtain ⟨σ, hσ, hev⟩ := eventually_conj_pair_of_double Q hN hQ0 x R s₁ s₂ hf h₁ h₂
  have hPN : (Q.map Complex.ofRealHom).natDegree = 4 := by rw [natDegree_map]; exact hN
  have hP0 : (Q.map Complex.ofRealHom).coeff 0 ≠ 0 := by
    rw [coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  exact ⟨σ, hσ, hev.mono fun η ⟨v₀, v₁, u, hft, _, h0, h1⟩ =>
    mem_of_conj_factor hPN hP0 hft h0.le h1.le⟩

/-! ### Lemma 7, triple root: the complex side

The next three lemmas are copied from `RealRooted.Toeplitz.FiveDiagonalCentral`, where they
are private. -/

/-- Near a zero of `d - d 0` with nonzero derivative `D`, the increment has the sign of `τ D`. -/
private theorem eventually_mul_pos_of_hasDerivAt {d : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt d D 0)
    (hD : D ≠ 0) : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), 0 < (d τ - d 0) * (τ * D) := by
  have ht := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hev := (ht.mul_const D).eventually (lt_mem_nhds (mul_self_pos.2 hD))
  filter_upwards [hev, self_mem_nhdsWithin] with τ hτ hτ0
  have hτ0' : τ ≠ 0 := hτ0
  simp only [smul_eq_mul, zero_add] at hτ
  have h2 : 0 < τ ^ 2 := lt_of_le_of_ne (sq_nonneg τ) (Ne.symm (pow_ne_zero 2 hτ0'))
  have : (d τ - d 0) * (τ * D) = τ ^ 2 * (τ⁻¹ * (d τ - d 0) * D) := by
    field_simp
  rw [this]
  exact mul_pos h2 hτ

/-- The squared modulus of `g (τ ω)` along the real line. -/
private theorem hasDerivAt_norm_sq_comp {g : ℂ → ℂ} {g' : ℂ} (hg : HasDerivAt g g' 0)
    (ω : ℂ) : HasDerivAt (fun τ : ℝ => ‖g (τ * ω)‖ ^ 2) (2 * (g' * ω * conj (g 0)).re) 0 := by
  have h1 : HasDerivAt (fun ζ : ℂ => g (ζ * ω)) (g' * (1 * ω)) 0 :=
    HasDerivAt.comp_of_eq (0 : ℂ) hg ((hasDerivAt_id' (0 : ℂ)).mul_const ω) (by simp)
  have h2 : HasDerivAt (fun τ : ℝ => g (τ * ω)) (g' * (1 * ω)) 0 :=
    HasDerivAt.comp_ofReal (e := fun ζ : ℂ => g (ζ * ω)) (by simpa using h1)
  convert h2.norm_sq using 1
  rw [Complex.inner]
  simp


/-- **Puiseux branches at a triple root.** If `P - x X² = q (X - R)³ (X - s)` with `R ≠ 0` and
`σ q (R - s) > 0`, then there is a local holomorphic `g` with `g 0 = R`, `g' 0 = c⁻¹` for some
real `c > 0`, injective near `0`, such that `g ζ` is a root of `P - (x + σ ζ³) X²`. It is the
inverse of `φ z = (z - R) (σ q (z - s) / z²)^(1/3)`. -/
private theorem exists_cube_root_branch (P : ℂ[X]) {x R s q σ : ℝ}
    (hev : ∀ z : ℂ, P.eval z - x * z ^ 2 = q * ((z - R) * (z - R) * (z - R) * (z - s)))
    (hR : R ≠ 0) (hσ : σ ^ 2 = 1) (hpos : 0 < σ * (q * (R - s))) :
    ∃ g : ℂ → ℂ, ∃ c : ℝ, 0 < c ∧ g 0 = R ∧ HasDerivAt g (c : ℂ)⁻¹ 0 ∧
      ∃ V ∈ 𝓝 (0 : ℂ), (∀ ζ ∈ V, P.eval (g ζ) = (x + σ * ζ ^ 3) * g ζ ^ 2) ∧
        Set.InjOn g V := by
  set k : ℝ := σ * (q * (R - s)) / R ^ 2 with hk
  have hk0 : 0 < k := div_pos hpos (by positivity)
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  set H : ℂ → ℂ := fun z => (σ : ℂ) * q * (z - s) / z ^ 2 with hH
  have hHR : H R = (k : ℂ) := by
    simp only [hH, hk]
    push_cast
    field_simp
  obtain ⟨H', hH'⟩ : ∃ H', HasStrictDerivAt H H' R :=
    ⟨_, (((hasStrictDerivAt_id (x := (R : ℂ))).sub
      (hasStrictDerivAt_const (R : ℂ) (s : ℂ))).const_mul ((σ : ℂ) * q)).div
      (hasStrictDerivAt_pow 2 (R : ℂ)) (pow_ne_zero 2 hR')⟩
  set c : ℝ := k ^ (3⁻¹ : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hk0 _
  have hcR : H R ^ (3⁻¹ : ℂ) = (c : ℂ) := by
    rw [hHR, hc, Complex.ofReal_cpow hk0.le]
    push_cast
    rfl
  set φ : ℂ → ℂ := fun z => (z - R) * H z ^ (3⁻¹ : ℂ) with hφ
  have hφd : HasStrictDerivAt φ (c : ℂ) R :=
    (((hasStrictDerivAt_id (x := (R : ℂ))).sub (hasStrictDerivAt_const (R : ℂ) (R : ℂ))).mul
      (hH'.cpow_const (c := (3⁻¹ : ℂ))
        (by rw [hHR]; exact Complex.ofReal_mem_slitPlane.2 hk0))).congr_deriv
      (by rw [hcR]; simp)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hφR : φ R = 0 := by simp [hφ]
  set g := hφd.localInverse φ (c : ℂ) R hc' with hg
  have hgd : HasStrictDerivAt g (c : ℂ)⁻¹ 0 := by
    have h := hφd.to_localInverse hc'
    rwa [hφR] at h
  have hg0 : g 0 = R := by
    have h := (hφd.eventually_left_inverse hc').self_of_nhds
    rwa [hφR] at h
  have hright : ∀ᶠ ζ in 𝓝 (0 : ℂ), φ (g ζ) = ζ := by
    have h := hφd.eventually_right_inverse hc'
    rwa [hφR] at h
  have hne : ∀ᶠ ζ in 𝓝 (0 : ℂ), g ζ ≠ 0 :=
    hgd.hasDerivAt.continuousAt.eventually_ne (by rw [hg0]; exact hR')
  refine ⟨g, c, hc0, hg0, hgd.hasDerivAt, {ζ | φ (g ζ) = ζ ∧ g ζ ≠ 0}, hright.and hne, ?_, ?_⟩
  · rintro ζ ⟨hζ, hζ0⟩
    have hcube : (H (g ζ) ^ (3⁻¹ : ℂ)) ^ 3 = H (g ζ) := by
      have := Complex.cpow_nat_inv_pow (H (g ζ)) (n := 3) (by norm_num)
      exact_mod_cast this
    have h3 : (g ζ - R) ^ 3 * H (g ζ) = ζ ^ 3 := by
      rw [← hcube, ← mul_pow]
      exact congrArg (· ^ 3) hζ
    have h3' : (σ : ℂ) * (q * ((g ζ - R) * (g ζ - R) * (g ζ - R) * (g ζ - s))) =
        ζ ^ 3 * g ζ ^ 2 := by
      rw [← h3]
      simp only [hH]
      field_simp
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    linear_combination hev (g ζ) + (σ : ℂ) * h3' -
      (q * ((g ζ - R) * (g ζ - R) * (g ζ - R) * (g ζ - s))) * hσ'
  · rintro ζ₁ ⟨h₁, -⟩ ζ₂ ⟨h₂, -⟩ h
    rw [← h₁, ← h₂]
    exact congrArg φ h


/-- A filter statement on `𝓝[≠] 0` holds at some `τ` on a prescribed side of `0`. -/
private theorem exists_mul_neg_of_eventually {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), p τ)
    {k : ℝ} (hk : k ≠ 0) : ∃ τ, p τ ∧ τ * k < 0 := by
  have hlt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun y hy => ne_of_lt (show y < 0 from hy)
  have hgt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun y hy => ne_of_gt (show 0 < y from hy)
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · obtain ⟨τ, h1, h2⟩ := ((h.filter_mono hgt).and self_mem_nhdsWithin).exists
    exact ⟨τ, h1, mul_neg_of_pos_of_neg h2 hneg⟩
  · obtain ⟨τ, h1, h2⟩ := ((h.filter_mono hlt).and self_mem_nhdsWithin).exists
    exact ⟨τ, h1, mul_neg_of_neg_of_pos h2 hpos⟩

/-- **Lemma 7, triple root, complex side.** Let `Q` be a real quartic with `Q(0) ≠ 0`, and
suppose that at a real parameter `x` the roots of `Q - x X²` are `R, R, R, s` with `R, s` real
and `|s| ≠ |R|`. Then there are real parameters `t` arbitrarily close to `x` at which the roots
of `Q - t X²` are `v₀, v₁, u, conj u` with `Im u > 0` and `|v₀| < |u| < |v₁|`.

This is the counterpart of `exists_not_mem_bandedLimitSet_of_triple_root`. With the same
cube-root parametrization `g (τ ω)` of the three roots near `R` at `t = x + σ τ³`, we take the
side on which the real root `g τ` moves away from `s` in modulus. Then the pair
`g (τ ω), g (τ conj ω)` lies between `g τ` and the simple root near `s`, it is nonreal because
`Im (g (τ ω))` has derivative `c⁻¹ Im ω ≠ 0`, and it is conjugate. -/
theorem exists_conj_pair_of_triple_root (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x R s : ℝ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C (s : ℂ))))
    (hs : |s| ≠ |R|) :
    ∀ ε > 0, ∃ t : ℝ, |t - x| < ε ∧ ∃ v₀ v₁ u : ℂ,
      Q.map Complex.ofRealHom - C (t : ℂ) * X ^ 2 =
        C (Q.map Complex.ofRealHom).leadingCoeff *
          ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u))) ∧
      0 < u.im ∧ ‖v₀‖ < ‖u‖ ∧ ‖u‖ < ‖v₁‖ := by
  intro ε hε
  set P := Q.map Complex.ofRealHom with hP
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have ha4 : P.leadingCoeff = (Q.coeff 4 : ℂ) := by
    rw [hP, leadingCoeff_map, leadingCoeff, hN]
    rfl
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  obtain ⟨c0, -, -⟩ := coeff_of_factor4 P x _ _ _ _ _ hf
  have hev (z : ℂ) : P.eval z - x * z ^ 2 =
      (Q.coeff 4 : ℂ) * ((z - R) * (z - R) * (z - R) * (z - s)) := by
    have := congrArg (eval z) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, ha4] at this
    exact this
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact hP0 (by rw [c0]; push_cast; ring)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hP0 (by rw [c0]; push_cast; ring)
  have hsR : s ≠ R := fun h => hs (by rw [h])
  obtain ⟨σ, hσ1, hσpos⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (Q.coeff 4 * (R - s)) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hq4 (sub_ne_zero.2 hsR.symm)) with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨g, c, hc, hg0, hgd, V, hV, hgV, hinj⟩ :=
    exists_cube_root_branch P hev hR0 hσ1 hσpos
  -- the branch through the simple root `s`
  have hDs : P.derivative.eval (s : ℂ) - 2 * x * s = (Q.coeff 4 : ℂ) * (s - R) ^ 3 := by
    rw [eval_derivative_of_factor4 P x _ _ _ _ _ _ hf, ha4]
    ring
  obtain ⟨S, U, hU, hSx, hSc, hSr, -⟩ := exists_root_branch P (x := (x : ℂ)) (z := (s : ℂ))
    (by exact_mod_cast hs0) (by linear_combination hev s) (by
      rw [hDs]
      exact mul_ne_zero (by exact_mod_cast hq4)
        (pow_ne_zero 3 (sub_ne_zero.2 (by exact_mod_cast hsR))))
  -- the cube roots of unity
  set r : ℝ := Real.sqrt 3 with hr
  have hr2 : (r : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, hr, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr0 : r ≠ 0 := by rw [hr]; positivity
  set ω : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I with hω
  have hω3 : ω ^ 3 = 1 := by
    rw [hω]
    push_cast
    linear_combination ((3 - r * Complex.I) / 8) * hr2 +
      ((r ^ 3 * Complex.I - 3 * r ^ 2) / 8) * Complex.I_sq
  have hω'3 : conj ω ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
  have hωre : ω.re = -1 / 2 := by simp [hω]
  have hωim : ω.im = r / 2 := by simp [hω]
  have hω're : (conj ω).re = -1 / 2 := by rw [Complex.conj_re, hωre]
  have hω1 : ω ≠ 1 := fun h => by
    have := congrArg Complex.re h
    rw [hωre, Complex.one_re] at this
    norm_num at this
  have hω'1 : conj ω ≠ 1 := fun h => hω1 (by rw [← Complex.conj_conj ω, h, map_one])
  have hωω' : ω ≠ conj ω := fun h => by
    have := congrArg Complex.im h
    rw [Complex.conj_im, hωim] at this
    exact hr0 (by linarith)
  -- signs of the modulus increments
  have hsign (ν : ℂ) (hν : ν.re ≠ 0) : ∀ᶠ τ : ℝ in 𝓝[≠] (0 : ℝ),
      (0 : ℝ) < (‖g ((τ : ℂ) * ν)‖ ^ 2 - R ^ 2) * (τ * (2 * (R / c * ν.re))) := by
    have hd := hasDerivAt_norm_sq_comp hgd ν
    have hD : 2 * ((c : ℂ)⁻¹ * ν * conj (g 0)).re = 2 * (R / c * ν.re) := by
      rw [hg0, Complex.conj_ofReal,
        show (c : ℂ)⁻¹ * ν * R = ((R / c : ℝ) : ℂ) * ν by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [hD] at hd
    have h0 : ‖g (((0 : ℝ) : ℂ) * ν)‖ ^ 2 = R ^ 2 := by
      rw [Complex.ofReal_zero, zero_mul, hg0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    filter_upwards [eventually_mul_pos_of_hasDerivAt hd
      (mul_ne_zero two_ne_zero (mul_ne_zero (div_ne_zero hR0 hc.ne') hν))] with τ hτ
    rw [← h0]
    exact hτ
  -- eventual conditions on the parameter `τ`
  set gap := |(|s| - |R|)| with hgap
  have hgap0 : 0 < gap := abs_pos.2 (sub_ne_zero.2 hs)
  have hT : Tendsto (fun τ : ℝ => ((x + σ * τ ^ 3 : ℝ) : ℂ)) (𝓝 0) (𝓝 (x : ℂ)) := by
    have : Continuous (fun τ : ℝ => ((x + σ * τ ^ 3 : ℝ) : ℂ)) := by fun_prop
    simpa using this.tendsto 0
  have hlin (ν : ℂ) : Tendsto (fun τ : ℝ => (τ : ℂ) * ν) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun τ : ℝ => (τ : ℂ) * ν) := by fun_prop
    simpa using this.tendsto 0
  have e1 (ν : ℂ) : ∀ᶠ τ : ℝ in 𝓝 0, (τ : ℂ) * ν ∈ V := (hlin ν).eventually hV
  have e2 : ∀ᶠ τ : ℝ in 𝓝 0, ((x + σ * τ ^ 3 : ℝ) : ℂ) ∈ U := hT.eventually hU
  have e3 : ∀ᶠ τ : ℝ in 𝓝 0, |σ * τ ^ 3| < ε := by
    have : Continuous (fun τ : ℝ => |σ * τ ^ 3|) := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by simpa using hε))
  have e4 : ∀ᶠ τ : ℝ in 𝓝 0, |‖S ((x + σ * τ ^ 3 : ℝ) : ℂ)‖ - (|s|)| < gap / 2 := by
    have h := ((hSc.continuousAt hU).tendsto.comp hT).norm
    rw [Function.comp_def, hSx, Complex.norm_real, Real.norm_eq_abs] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ (half_pos hgap0))] with τ hτ
    rwa [Real.dist_eq] at hτ
  have e5 : ∀ᶠ τ : ℝ in 𝓝 0, |‖g ((τ : ℂ) * 1)‖ - (|R|)| < gap / 2 := by
    have h := (hgd.continuousAt.tendsto.comp (hlin 1)).norm
    rw [Function.comp_def, hg0, Complex.norm_real, Real.norm_eq_abs] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ (half_pos hgap0))] with τ hτ
    rwa [Real.dist_eq] at hτ
  have e6 : ∀ᶠ τ : ℝ in 𝓝 0, |‖g ((τ : ℂ) * ω)‖ - (|R|)| < gap / 2 := by
    have h := (hgd.continuousAt.tendsto.comp (hlin ω)).norm
    rw [Function.comp_def, hg0, Complex.norm_real, Real.norm_eq_abs] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ (half_pos hgap0))] with τ hτ
    rwa [Real.dist_eq] at hτ
  have e6' : ∀ᶠ τ : ℝ in 𝓝 0, |‖g ((τ : ℂ) * conj ω)‖ - (|R|)| < gap / 2 := by
    have h := (hgd.continuousAt.tendsto.comp (hlin (conj ω))).norm
    rw [Function.comp_def, hg0, Complex.norm_real, Real.norm_eq_abs] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ (half_pos hgap0))] with τ hτ
    rwa [Real.dist_eq] at hτ
  -- the pair leaves the real axis
  have hD : ((c : ℂ)⁻¹ * ω).im = c⁻¹ * (r / 2) := by
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, hωim]
  have hD0 : c⁻¹ * (r / 2) ≠ 0 := mul_ne_zero (inv_ne_zero hc.ne') (div_ne_zero hr0 two_ne_zero)
  have hdIm : HasDerivAt (fun τ : ℝ => (g ((τ : ℂ) * ω)).im) (c⁻¹ * (r / 2)) 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ => g (ζ * ω)) ((c : ℂ)⁻¹ * (1 * ω)) 0 :=
      HasDerivAt.comp_of_eq (0 : ℂ) hgd ((hasDerivAt_id' (0 : ℂ)).mul_const ω) (by simp)
    have h2 : HasDerivAt (fun τ : ℝ => g (τ * ω)) ((c : ℂ)⁻¹ * (1 * ω)) 0 :=
      HasDerivAt.comp_ofReal (e := fun ζ : ℂ => g (ζ * ω)) (by simpa using h1)
    have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have h4 : HasDerivAt (fun τ : ℝ => (g ((τ : ℂ) * ω)).im) ((c : ℂ)⁻¹ * (1 * ω)).im 0 := h3
    rwa [one_mul, hD] at h4
  have e7 := eventually_mul_pos_of_hasDerivAt hdIm hD0
  have hall := ((((e1 1).and ((e1 ω).and (e1 (conj ω)))).and (e2.and (e3.and (e4.and
    (e5.and (e6.and e6')))))).filter_mono nhdsWithin_le_nhds).and ((hsign 1 (by norm_num)).and
      ((hsign ω (by rw [hωre]; norm_num)).and ((hsign (conj ω) (by rw [hω're]; norm_num)).and
        e7)))
  -- the side on which the real root moves away from `s` in modulus
  obtain ⟨τ, ⟨⟨⟨hV1, hVω, hVω'⟩, hTU, hTε, hSgap, hggap, hgωgap, hgω'gap⟩, hs1, hsω, hsω', him⟩,
    hτ⟩ := exists_mul_neg_of_eventually hall (mul_ne_zero hR0 (sub_ne_zero.2 hs))
  rw [Complex.one_re, show R / c * (1 : ℝ) = R / c from mul_one _] at hs1
  rw [hωre] at hsω
  rw [hω're] at hsω'
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hIm : (g ((τ : ℂ) * ω)).im ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, zero_mul, hg0, Complex.ofReal_im, sub_zero, zero_mul] at him
    exact lt_irrefl _ him
  set t : ℝ := x + σ * τ ^ 3 with ht
  refine ⟨t, by rwa [ht, add_sub_cancel_left], ?_⟩
  -- the four roots at the parameter `t`
  have hroot (ν : ℂ) (hν : ν ^ 3 = 1) (hνV : (τ : ℂ) * ν ∈ V) :
      P.eval (g (τ * ν)) = (t : ℂ) * g (τ * ν) ^ 2 := by
    rw [hgV _ hνV, mul_pow, hν, ht]
    push_cast
    ring
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ0
  have hz01 : g (τ * 1) ≠ g (τ * ω) := fun h =>
    hω1 (mul_left_cancel₀ hτ' (hinj hV1 hVω h)).symm
  have hz02 : g (τ * 1) ≠ g (τ * conj ω) := fun h =>
    hω'1 (mul_left_cancel₀ hτ' (hinj hV1 hVω' h)).symm
  have hz12 : g (τ * ω) ≠ g (τ * conj ω) := fun h =>
    hωω' (mul_left_cancel₀ hτ' (hinj hVω hVω' h))
  have hsq {z : ℂ} : ‖z‖ < |R| ↔ ‖z‖ ^ 2 < R ^ 2 := by
    rw [← sq_abs R, sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)]
  have hsq' {z : ℂ} : |R| < ‖z‖ ↔ R ^ 2 < ‖z‖ ^ 2 := by
    rw [← sq_abs R, sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)]
  have hc2 : 0 < 2 / c := by positivity
  -- the moduli on the chosen side
  obtain ⟨hgS, hside⟩ : |(‖g (τ * ω)‖ - ‖S t‖)| > 0 ∧
      ((‖S t‖ < ‖g (τ * ω)‖ ∧ ‖g (τ * ω)‖ < |R| ∧ ‖g (τ * conj ω)‖ < |R| ∧ |R| < ‖g (τ * 1)‖) ∨
       (|R| < ‖g (τ * ω)‖ ∧ ‖g (τ * ω)‖ < ‖S t‖ ∧ |R| < ‖g (τ * conj ω)‖ ∧
        ‖g (τ * 1)‖ < |R|)) := by
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hν : 0 < τ * R := by
        by_contra h
        push Not at h
        have : 0 ≤ τ * (R * (|s| - |R|)) := by
          rw [← mul_assoc]
          exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
        linarith
      have h0 : |R| < ‖g (τ * 1)‖ := hsq'.2 (by
        have : 0 < τ * (2 * (R / c)) := by
          rw [show τ * (2 * (R / c)) = τ * R * (2 / c) by ring]
          exact mul_pos hν hc2
        linarith [(pos_iff_pos_of_mul_pos hs1).2 this])
      have h1 : ‖g (τ * ω)‖ < |R| := hsq.2 (by
        have : τ * (2 * (R / c * (-1 / 2))) < 0 := by
          rw [show τ * (2 * (R / c * (-1 / 2))) = -(τ * R) * (1 / c) by ring]
          exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith [(neg_iff_neg_of_mul_pos hsω).2 this])
      have h2 : ‖g (τ * conj ω)‖ < |R| := hsq.2 (by
        have : τ * (2 * (R / c * (-1 / 2))) < 0 := by
          rw [show τ * (2 * (R / c * (-1 / 2))) = -(τ * R) * (1 / c) by ring]
          exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith [(neg_iff_neg_of_mul_pos hsω').2 this])
      have hgapv : gap = |R| - |s| := by rw [hgap, abs_of_neg (by linarith)]; ring
      have hS : ‖S t‖ < ‖g (τ * ω)‖ := by
        have := (abs_lt.1 hSgap).2
        have := (abs_lt.1 hgωgap).1
        linarith
      exact ⟨abs_pos.2 (by linarith), Or.inl ⟨hS, h1, h2, h0⟩⟩
    · have hν : τ * R < 0 := by
        by_contra h
        push Not at h
        have : 0 ≤ τ * (R * (|s| - |R|)) := by
          rw [← mul_assoc]
          exact mul_nonneg h (by linarith)
        linarith
      have h0 : ‖g (τ * 1)‖ < |R| := hsq.2 (by
        have : τ * (2 * (R / c)) < 0 := by
          rw [show τ * (2 * (R / c)) = τ * R * (2 / c) by ring]
          exact mul_neg_of_neg_of_pos hν hc2
        linarith [(neg_iff_neg_of_mul_pos hs1).2 this])
      have h1 : |R| < ‖g (τ * ω)‖ := hsq'.2 (by
        have : 0 < τ * (2 * (R / c * (-1 / 2))) := by
          rw [show τ * (2 * (R / c * (-1 / 2))) = -(τ * R) * (1 / c) by ring]
          exact mul_pos (by linarith) (by positivity)
        linarith [(pos_iff_pos_of_mul_pos hsω).2 this])
      have h2 : |R| < ‖g (τ * conj ω)‖ := hsq'.2 (by
        have : 0 < τ * (2 * (R / c * (-1 / 2))) := by
          rw [show τ * (2 * (R / c * (-1 / 2))) = -(τ * R) * (1 / c) by ring]
          exact mul_pos (by linarith) (by positivity)
        linarith [(pos_iff_pos_of_mul_pos hsω').2 this])
      have hgapv : gap = |s| - |R| := by rw [hgap, abs_of_pos (by linarith)]
      have hS : ‖g (τ * ω)‖ < ‖S t‖ := by
        have := (abs_lt.1 hSgap).1
        have := (abs_lt.1 hgωgap).2
        linarith
      exact ⟨abs_pos.2 (by linarith), Or.inr ⟨h1, hS, h2, h0⟩⟩
  -- the factorization at `t`
  have hne {z : ℂ} (hz : |(‖z‖ - |R|)| < gap / 2) : z ≠ S t := fun h => by
    rw [h] at hz
    have h1 := abs_sub_le (|s|) (‖S t‖) (|R|)
    rw [← hgap, abs_sub_comm (|s|)] at h1
    linarith
  have hlc : P.leadingCoeff ≠ 0 := by rw [ha4]; exact_mod_cast hq4
  have hfac := eq_prod_of_roots P hPN t ![g (τ * ω), g (τ * conj ω), g (τ * 1), S t]
    (injective_vec4 hz12 hz01.symm (hne hgωgap) hz02.symm (hne hgω'gap) (hne hggap)) (by
      intro i
      fin_cases i
      · exact hroot ω hω3 hVω
      · exact hroot (conj ω) hω'3 hVω'
      · exact hroot 1 (one_pow 3) hV1
      · exact hSr t hTU)
  rw [Fin.prod_univ_four] at hfac
  simp only [Matrix.cons_val] at hfac
  have hconj : P.eval (conj (g (τ * ω))) = (t : ℂ) * conj (g (τ * ω)) ^ 2 := by
    rw [hP, eval_conj, ← hP, hroot ω hω3 hVω, map_mul, map_pow, Complex.conj_ofReal]
  have hcj : conj (g (τ * ω)) = g (τ * conj ω) := by
    rcases eq_of_factor4 hlc hfac hconj with h | h | h | h
    · exact absurd (Complex.conj_eq_iff_im.1 h) hIm
    · exact h
    · have := congrArg norm h
      rw [Complex.norm_conj] at this
      rcases hside with ⟨-, h1, -, h0⟩ | ⟨h1, -, -, h0⟩ <;> linarith
    · have := congrArg norm h
      rw [Complex.norm_conj, ← sub_eq_zero] at this
      rw [this, abs_zero] at hgS
      exact absurd hgS (lt_irrefl 0)
  have hfac2 : P - C (t : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C (S t)) * (X - C (g (τ * 1))) *
      (X - C (g (τ * ω))) * (X - C (conj (g (τ * ω))))) := by
    rw [hfac, hcj]
    ring
  have hfin (v₀ v₁ : ℂ)
      (hv : P - C (t : ℂ) * X ^ 2 = C P.leadingCoeff * ((X - C v₀) * (X - C v₁) *
        (X - C (g (τ * ω))) * (X - C (conj (g (τ * ω))))))
      (h0 : ‖v₀‖ < ‖g (τ * ω)‖) (h1 : ‖g (τ * ω)‖ < ‖v₁‖) :
      ∃ v₀ v₁ u : ℂ, P - C (t : ℂ) * X ^ 2 = C P.leadingCoeff *
        ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u))) ∧
        0 < u.im ∧ ‖v₀‖ < ‖u‖ ∧ ‖u‖ < ‖v₁‖ := by
    rcases lt_or_gt_of_ne hIm with hneg | hpos
    · refine ⟨v₀, v₁, conj (g (τ * ω)), ?_, by rw [Complex.conj_im]; linarith,
        by rwa [Complex.norm_conj], by rwa [Complex.norm_conj]⟩
      rw [hv, Complex.conj_conj]
      ring
    · exact ⟨v₀, v₁, g (τ * ω), hv, hpos, h0, h1⟩
  rcases hside with ⟨hS, h1, -, h0⟩ | ⟨h1, hS, -, h0⟩
  · exact hfin (S t) (g (τ * 1)) hfac2 hS (h1.trans h0)
  · exact hfin (g (τ * 1)) (S t) (by rw [hfac2]; ring) (h0.trans h1) hS

/-! ### Ullman connectedness -/

/-- An even real quartic with real `Λ` is symmetrizable: otherwise it is anti-reciprocal. -/
private theorem false_of_even (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (h1 : Q.coeff 1 = 0) (h3 : Q.coeff 3 = 0) : False := by
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have hq : Q.coeff 0 / Q.coeff 4 ≠ 0 := div_ne_zero hQ0 hq4
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · set ρ := Real.sqrt (Real.sqrt (-(Q.coeff 0 / Q.coeff 4))) with hρ
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
    have hρ4 : ρ ^ 4 = -(Q.coeff 0 / Q.coeff 4) := by
      rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
    obtain ⟨t, ht, him⟩ := exists_im_ne_zero_mem_bandedLimitSet Q hN hρ0
      (by rw [hρ4]; field_simp) (by rw [h1, h3]; ring)
    exact him (hreal t ht)
  · set ρ := Real.sqrt (Real.sqrt (Q.coeff 0 / Q.coeff 4)) with hρ
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
    have hρ4 : ρ ^ 4 = Q.coeff 0 / Q.coeff 4 := by
      rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hpos.le]
    exact hsym ⟨ρ, hρ0, by rw [hρ4]; field_simp, by rw [h1, h3]; ring⟩

/-- A real quartic evaluated at `r` and `-r`. -/
private theorem eval_add_eval_neg (Q : ℝ[X]) (hN : Q.natDegree = 4) (r : ℝ) :
    Q.eval r = Q.coeff 0 + Q.coeff 2 * r ^ 2 + Q.coeff 4 * (r ^ 2) ^ 2 +
      r * (Q.coeff 1 + Q.coeff 3 * r ^ 2) ∧
    Q.eval (-r) = Q.coeff 0 + Q.coeff 2 * r ^ 2 + Q.coeff 4 * (r ^ 2) ^ 2 -
      r * (Q.coeff 1 + Q.coeff 3 * r ^ 2) := by
  simp only [eval_eq_sum_range, hN, Finset.sum_range_succ, Finset.sum_range_zero]
  constructor <;> ring

/-- **At most one real parameter has a pair of opposite real roots**, unless `Q` is even: the
odd part forces `r² = -q₁ / q₃`, and then `t = q₀ / r² + q₂ + q₄ r²`. -/
private theorem eq_of_opposite (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hodd : ¬(Q.coeff 1 = 0 ∧ Q.coeff 3 = 0)) {t t' r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0)
    (h₁ : Q.eval r = t * r ^ 2) (h₂ : Q.eval (-r) = t * r ^ 2)
    (h₁' : Q.eval r' = t' * r' ^ 2) (h₂' : Q.eval (-r') = t' * r' ^ 2) : t = t' := by
  obtain ⟨e₁, e₂⟩ := eval_add_eval_neg Q hN r
  obtain ⟨e₁', e₂'⟩ := eval_add_eval_neg Q hN r'
  have k : r * (Q.coeff 1 + Q.coeff 3 * r ^ 2) = 0 := by linarith
  have k' : r' * (Q.coeff 1 + Q.coeff 3 * r' ^ 2) = 0 := by linarith
  have o := (mul_eq_zero.1 k).resolve_left hr
  have o' := (mul_eq_zero.1 k').resolve_left hr'
  have h3 : Q.coeff 3 ≠ 0 := fun h3 => hodd ⟨by rw [h3] at o; linarith, h3⟩
  have hsq : r' ^ 2 = r ^ 2 := mul_left_cancel₀ h3 (by linarith)
  have ht : t * r ^ 2 = Q.coeff 0 + Q.coeff 2 * r ^ 2 + Q.coeff 4 * (r ^ 2) ^ 2 := by
    rw [← h₁, e₁, o, mul_zero, add_zero]
  have ht' : t' * r ^ 2 = Q.coeff 0 + Q.coeff 2 * r ^ 2 + Q.coeff 4 * (r ^ 2) ^ 2 := by
    rw [← hsq, ← h₁', e₁', o', mul_zero, add_zero]
  exact mul_right_cancel₀ (pow_ne_zero 2 hr) (ht.trans ht'.symm)

/-- **Ullman's connectedness for real five-diagonal symbols: an interior point.** Let `Q` be a
real non-symmetrizable quartic with `Q(0) ≠ 0` and real limiting spectrum `Λ`. Then `Λ ∩ ℝ`
contains an open interval.

Since `Λ` is not a point and at most one real parameter has opposite real roots (an even `Q`
being symmetrizable or anti-reciprocal), some `x ∈ Λ` has no opposite real roots. At `x`
either a root is nonreal (`exists_ball_mem_bandedLimitSet_of_conj`), or the central roots form
a real double root `R`. A strict double root splits into a nonreal pair on one side
(`eventually_conj_pair_of_double`); a triple root does the same
(`exists_conj_pair_of_triple_root`); four equal moduli contradict Lemma 5. -/
theorem exists_ball_mem_bandedLimitSet (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3) :
    ∃ x ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2 := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hodd : ¬(Q.coeff 1 = 0 ∧ Q.coeff 3 = 0) := fun h =>
    false_of_even Q hN hQ0 hreal hsym h.1 h.2
  have hreal' {z : ℝ} {t : ℝ} (h : P.eval (z : ℂ) = (t : ℂ) * (z : ℂ) ^ 2) :
      Q.eval z = t * z ^ 2 := by
    rw [hP, eval_ofReal] at h
    exact_mod_cast h
  -- a point of `Λ` without opposite real roots
  set Opp : ℝ → Prop := fun t => ∃ r : ℝ, r ≠ 0 ∧ Q.eval r = t * r ^ 2 ∧
    Q.eval (-r) = t * r ^ 2 with hOpp
  have hOppEq {t t' : ℝ} (h : Opp t) (h' : Opp t') : t = t' := by
    obtain ⟨r, hr, h₁, h₂⟩ := h
    obtain ⟨r', hr', h₁', h₂'⟩ := h'
    exact eq_of_opposite Q hN hodd hr hr' h₁ h₂ h₁' h₂'
  obtain ⟨x, hx, hxO⟩ : ∃ x : ℝ, (x : ℂ) ∈ bandedLimitSet P 2 ∧ ¬Opp x := by
    obtain ⟨t₁, ht₁⟩ := bandedLimitSet_nonempty (r := 2) (s := 2) P hPN two_pos two_pos hP0
    have e₁ : ((t₁.re : ℝ) : ℂ) = t₁ := Complex.ext rfl (by simp [hreal t₁ ht₁])
    by_cases h : Opp t₁.re
    · obtain ⟨t₂, ht₂, hne⟩ : ∃ t₂ ∈ bandedLimitSet P 2, t₂ ≠ t₁ := by
        by_contra hc
        push Not at hc
        exact not_forall_eq_bandedLimitSet P hPN hP0 t₁ hc
      have e₂ : ((t₂.re : ℝ) : ℂ) = t₂ := Complex.ext rfl (by simp [hreal t₂ ht₂])
      refine ⟨t₂.re, by rwa [e₂], fun h₂ => hne ?_⟩
      rw [← e₂, ← e₁, hOppEq h₂ h]
    · exact ⟨t₁.re, by rwa [e₁], h⟩
  -- the roots at `x`
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hPN two_pos (x : ℂ)
  have htie := (mem_bandedLimitSet_two_iff P hPN hP0 x w hf hmono).1 hx
  have hroot (i : Fin 4) : P.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  have hw0 (i : Fin 4) : w i ≠ 0 := ne_zero_of_eval_eq hP0 (hroot i)
  -- a nonreal conjugate pair at a real point of `Λ`
  have hB (t : ℝ) (v₀ v₁ u : ℂ)
      (hft : P - C (t : ℂ) * X ^ 2 = C P.leadingCoeff *
        ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u))))
      (hu : 0 < u.im) (h0 : ‖v₀‖ ≤ ‖u‖) (h1 : ‖u‖ ≤ ‖v₁‖) :
      ∃ x ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet P 2 := by
    obtain ⟨ε, hε, hball⟩ := exists_ball_mem_bandedLimitSet_of_conj Q hN hQ0 hreal hsym t v₀ v₁ u
      hft hu (mem_of_conj_factor hPN hP0 hft h0 h1)
    exact ⟨t, ε, hε, hball⟩
  by_cases hnr : ∃ i, (w i).im ≠ 0
  · -- some root is nonreal
    obtain ⟨i, hi⟩ := hnr
    have hA (u : ℂ) (hu : 0 < u.im) (hr : P.eval u = x * u ^ 2) :
        ∃ x ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet P 2 := by
      have hc : P.eval (conj u) = x * conj u ^ 2 := by
        rw [hP, eval_conj, ← hP, hr, map_mul, map_pow, Complex.conj_ofReal]
      have hne : u ≠ conj u := fun h => by
        have := congrArg Complex.im h
        rw [Complex.conj_im] at this
        linarith
      obtain ⟨v₀, v₁, hfv⟩ := exists_factor_of_roots P hPN hne hr hc
      obtain ⟨ε, hε, hball⟩ := exists_ball_mem_bandedLimitSet_of_conj Q hN hQ0 hreal hsym x v₀
        v₁ u (by rw [hfv]; ring) hu hx
      exact ⟨x, ε, hε, hball⟩
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · refine hA (conj (w i)) (by rw [Complex.conj_im]; linarith) ?_
      rw [hP, eval_conj, ← hP, hroot, map_mul, map_pow, Complex.conj_ofReal]
    · exact hA (w i) hpos (hroot i)
  -- all roots are real
  push Not at hnr
  have e (i : Fin 4) : (((w i).re : ℝ) : ℂ) = w i := Complex.ext rfl (by simp [hnr i])
  have hn (i : Fin 4) : ‖w i‖ = |(w i).re| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  have hrt (i : Fin 4) : Q.eval (w i).re = x * (w i).re ^ 2 := hreal' (by rw [e]; exact hroot i)
  have hf' : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff *
      ((X - C (((w 0).re : ℝ) : ℂ)) * (X - C (((w 1).re : ℝ) : ℂ)) *
        (X - C (((w 2).re : ℝ) : ℂ)) * (X - C (((w 3).re : ℝ) : ℂ))) := by
    rw [hf, Fin.prod_univ_four, e, e, e, e]
  set r₀ := (w 0).re
  set R := (w 1).re
  set r₂ := (w 2).re
  set r₃ := (w 3).re
  have hR0 : R ≠ 0 := fun h => hw0 1 (by rw [← e 1]; exact_mod_cast h)
  have h01 : |r₀| ≤ |R| := by rw [← hn, ← hn]; exact hmono (by decide)
  have h23 : |r₂| ≤ |r₃| := by rw [← hn, ← hn]; exact hmono (by decide)
  have h12 : |R| = |r₂| := by rw [← hn, ← hn]; exact htie
  -- opposite real roots are excluded at `x`
  have hnopp {a b : ℝ} (ha : Q.eval a = x * a ^ 2) (hb : Q.eval b = x * b ^ 2) (hab : b = -a)
      (ha0 : a ≠ 0) : False := hxO ⟨a, ha0, ha, by rw [← hab, hb, hab, neg_sq]⟩
  have hfour (h0 : |r₀| = |R|) (h3 : |r₃| = |R|) : False := by
    refine hsym ⟨|R|, abs_pos.2 hR0, symmetrizable_of_four_equal_moduli Q hN x w hf
      (abs_pos.2 hR0) (fun i => ?_) hreal⟩
    rw [hn]
    fin_cases i
    · exact h0
    · rfl
    · exact h12.symm
    · exact h3
  -- the central roots coincide
  have hR2 : r₂ = R := by
    rcases abs_eq_abs.1 h12 with h | h
    · exact h.symm
    · exact absurd (hnopp (hrt 1) (hrt 2) (by linarith) hR0) id
  rw [hR2] at hf' h23
  rcases lt_or_eq_of_le h01 with h0 | h0
  · rcases lt_or_eq_of_le h23 with h3 | h3
    · -- a strict double root
      obtain ⟨σ, -, hev⟩ := eventually_conj_pair_of_double Q hN hQ0 x R r₀ r₃
        (by rw [hf']; ring) h0 h3
      obtain ⟨η, ⟨v₀, v₁, u, hft, hu, hv0, hv1⟩, -⟩ := (hev.and self_mem_nhdsWithin).exists
      exact hB _ v₀ v₁ u hft hu hv0.le hv1.le
    · -- a triple root `R, R, R, r₀`
      have h3' : r₃ = R := by
        rcases abs_eq_abs.1 h3 with h | h
        · exact h.symm
        · exact absurd (hnopp (hrt 1) (hrt 3) (by linarith) hR0) id
      obtain ⟨t, -, v₀, v₁, u, hft, hu, hv0, hv1⟩ := exists_conj_pair_of_triple_root Q hN hQ0 x
        R r₀ (by rw [hf', h3']; ring) h0.ne 1 one_pos
      exact hB t v₀ v₁ u hft hu hv0.le hv1.le
  · have h0' : r₀ = R := by
      rcases abs_eq_abs.1 h0 with h | h
      · exact h
      · exact absurd (hnopp (hrt 1) (hrt 0) h hR0) id
    rcases lt_or_eq_of_le h23 with h3 | h3
    · -- a triple root `R, R, R, r₃`
      obtain ⟨t, -, v₀, v₁, u, hft, hu, hv0, hv1⟩ := exists_conj_pair_of_triple_root Q hN hQ0 x
        R r₃ (by rw [hf', h0']) h3.ne' 1 one_pos
      exact hB t v₀ v₁ u hft hu hv0.le hv1.le
    · exact (hfour h0 h3.symm).elim

/-- **Ullman's theorem for real five-diagonal symbols.** If the real quartic `Q` with
`Q(0) ≠ 0` has real limiting spectrum `Λ`, then `Λ = [m, M]` with `m < M`. The symmetrizable
case is `bandedLimitSet_two_eq_Icc`; otherwise `exists_ball_mem_bandedLimitSet` provides an
interior point and `bandedLimitSet_eq_Icc_of_mem_interior` the interval. -/
theorem exists_Icc_of_im_eq_zero (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0) :
    ∃ m M : ℝ, m < M ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M := by
  by_cases hsym : ∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3
  · obtain ⟨ρ, hρ, h0, h1⟩ := hsym
    obtain ⟨m, M, hmM, hΛ, -⟩ := bandedLimitSet_two_eq_Icc Q hN hρ h0 h1
    exact ⟨m, M, hmM, hΛ⟩
  · obtain ⟨x, ε, hε, hx⟩ := exists_ball_mem_bandedLimitSet Q hN hQ0 hreal hsym
    exact bandedLimitSet_eq_Icc_of_mem_interior Q hN hQ0 hreal hsym hε hx

/-- A real limiting spectrum of a real five-diagonal symbol is connected. -/
theorem isPreconnected_of_im_eq_zero (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0) :
    IsPreconnected (bandedLimitSet (Q.map Complex.ofRealHom) 2) := by
  obtain ⟨m, M, -, hΛ⟩ := exists_Icc_of_im_eq_zero Q hN hQ0 hreal
  rw [hΛ]
  exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn

/-- **Theorem 1 for real quartics, unconditional.** Let `Q` be a real quartic with
`Q(0) ≠ 0` whose symbol `Q(z) / z²` has real limiting spectrum `Λ`. Then `Λ = [m, M]` with
`m < M`, every finite section has `n` real eigenvalues, all in `(m, M)`, and they are simple
unless `Q` is symmetrizable. This is `splits_charpoly_of_isPreconnected` with the
connectedness hypothesis discharged by `isPreconnected_of_im_eq_zero`. -/
theorem splits_charpoly_of_im_eq_zero (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0) :
    ∃ m M : ℝ, m < M ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
        (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
        (∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, m < z ∧ z < M) ∧
        ((¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3) →
          (laurentSection (bandedSymbol Q 2) n).charpoly.roots.Nodup) :=
  splits_charpoly_of_isPreconnected Q hN hQ0 hreal (isPreconnected_of_im_eq_zero Q hN hQ0 hreal)

/-! ### Complex coefficients: geometric substitution

The declarations up to `exists_equiv_of_prod_eq` are copied from
`RealRooted.Toeplitz.FiveDiagonalTheorem`, where they are private. -/

/-- The geometric substitution `b_k ↦ η^k b_k` of the quartic symbol `Q(z) / z²`, as a
quartic: the coefficient of `z^j` is `η^(j-2) Q.coeff j`. -/
private def geomSub (Q : ℂ[X]) (η : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range 5, C (η ^ j * Q.coeff j / η ^ 2) * X ^ j

private theorem coeff_geomSub (Q : ℂ[X]) (η : ℂ) (j : ℕ) :
    (geomSub Q η).coeff j = if j < 5 then η ^ j * Q.coeff j / η ^ 2 else 0 := by
  simp only [geomSub, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

private theorem bandedSymbol_geomSub (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {η : ℂ} (hη : η ≠ 0)
    (k : ℤ) : bandedSymbol (geomSub Q η) 2 k = η ^ k * bandedSymbol Q 2 k := by
  unfold bandedSymbol
  split_ifs with hk
  · rw [mul_zero]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 2 := ⟨(k + 2).toNat, by lia⟩
    have hkj : k = (j : ℤ) - 2 := by lia
    rw [show (k + ((2 : ℕ) : ℤ)).toNat = j by lia, coeff_geomSub, hkj, zpow_sub₀ hη,
      zpow_natCast]
    split_ifs with h5
    · field_simp
    · rw [coeff_eq_zero_of_natDegree_lt (by lia), mul_zero]

/-- Geometric substitution preserves every section charpoly. -/
private theorem charpoly_geomSub (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {η : ℂ} (hη : η ≠ 0)
    (n : ℕ) : (laurentSection (bandedSymbol (geomSub Q η) 2) n).charpoly =
      (laurentSection (bandedSymbol Q 2) n).charpoly := by
  rw [show bandedSymbol (geomSub Q η) 2 = fun k => η ^ k * bandedSymbol Q 2 k from
    funext (bandedSymbol_geomSub Q hN hη)]
  exact charpoly_laurentSection_geometric _ n η hη

/-- Geometric substitution preserves the limiting spectrum. -/
private theorem bandedLimitSet_geomSub (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {η : ℂ}
    (hη : η ≠ 0) : bandedLimitSet (geomSub Q η) 2 = bandedLimitSet Q 2 := by
  simp only [bandedLimitSet, charpoly_geomSub Q hN hη]

private theorem coeff_geomSub_zero (Q : ℂ[X]) (η : ℂ) :
    (geomSub Q η).coeff 0 = Q.coeff 0 / η ^ 2 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num), pow_zero, one_mul]

private theorem coeff_geomSub_one (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 1 = Q.coeff 1 / η := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem coeff_geomSub_two (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 2 = Q.coeff 2 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem coeff_geomSub_three (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 3 = η * Q.coeff 3 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem coeff_geomSub_four (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 4 = η ^ 2 * Q.coeff 4 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem natDegree_geomSub (Q : ℂ[X]) (hN : Q.natDegree = 4) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).natDegree = 4 := by
  have hq4 : Q.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_geomSub, ite_eq_right (by lia)]
  · rw [coeff_geomSub_four Q hη]
    exact mul_ne_zero (pow_ne_zero 2 hη) hq4

/-! ### Complex coefficients: conjugate-reciprocal pairing -/

private def E1 (v : Fin 4 → ℂ) : ℂ := v 0 + v 1 + v 2 + v 3

private def E2 (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3

private def E3 (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 2 * v 3 + v 1 * v 2 * v 3

private def E4 (v : Fin 4 → ℂ) : ℂ := v 0 * v 1 * v 2 * v 3

private theorem prod_four (v : Fin 4 → ℂ) :
    ∏ i, (X - C (v i)) =
      X ^ 4 - C (E1 v) * X ^ 3 + C (E2 v) * X ^ 2 - C (E3 v) * X + C (E4 v) := by
  simp only [Fin.prod_univ_four, E1, E2, E3, E4, map_add, map_mul]
  ring

/-- Vieta's formulas for a factorization of `Q - t X²` with four roots. -/
private theorem coeff_of_factor (Q : ℂ[X]) (t a : ℂ) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) :
    Q.coeff 0 = a * E4 w ∧ Q.coeff 1 = -(a * E3 w) ∧ Q.coeff 2 - t = a * E2 w ∧
      Q.coeff 3 = -(a * E1 w) ∧ Q.coeff 4 = a := by
  rw [prod_four] at hf
  have h0 := congrArg (fun p => p.coeff 0) hf
  have h1 := congrArg (fun p => p.coeff 1) hf
  have h2 := congrArg (fun p => p.coeff 2) hf
  have h3 := congrArg (fun p => p.coeff 3) hf
  have h4 := congrArg (fun p => p.coeff 4) hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h0
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h1
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h2
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h3
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h4

private theorem prod_div_eq (c : ℂ) (ω w : Fin 4 → ℂ) (hω : ∀ i, ω i ≠ 0)
    (h1 : c * E3 ω = E4 ω * E1 w) (h2 : c ^ 2 * E2 ω = E4 ω * E2 w)
    (h3 : c ^ 3 * E1 ω = E4 ω * E3 w) (h4 : c ^ 4 = E4 ω * E4 w) :
    ∏ i, (X - C (c / ω i)) = ∏ i, (X - C (w i)) := by
  have h0 := hω 0
  have h1' := hω 1
  have h2' := hω 2
  have h3' := hω 3
  have hE : E4 ω ≠ 0 := by simp [E4, h0, h1', h2', h3']
  have e1 : E1 (fun i => c / ω i) = E1 w := by
    apply mul_left_cancel₀ hE
    rw [← h1]
    simp only [E1, E3, E4]
    field_simp
    ring
  have e2 : E2 (fun i => c / ω i) = E2 w := by
    apply mul_left_cancel₀ hE
    rw [← h2]
    simp only [E2, E4]
    field_simp
    ring
  have e3 : E3 (fun i => c / ω i) = E3 w := by
    apply mul_left_cancel₀ hE
    rw [← h3]
    simp only [E1, E3, E4]
    field_simp
    ring
  have e4 : E4 (fun i => c / ω i) = E4 w := by
    apply mul_left_cancel₀ hE
    rw [← h4]
    simp only [E4]
    field_simp
  rw [prod_four, prod_four, e1, e2, e3, e4]

/-- Two root labellings of the same polynomial differ by a permutation. -/
private theorem exists_equiv_of_prod_eq {N : ℕ} {a : ℂ} (ha : a ≠ 0) (v w : Fin N → ℂ)
    (h : C a * ∏ i, (X - C (v i)) = C a * ∏ i, (X - C (w i))) :
    ∃ e : Fin N ≃ Fin N, ∀ i, v (e i) = w i := by
  classical
  have hroots (u : Fin N → ℂ) : (C a * ∏ i, (X - C (u i))).roots = Finset.univ.val.map u := by
    have hm := roots_multiset_prod_X_sub_C (Finset.univ.val.map u)
    simp only [Multiset.map_map, Function.comp_def] at hm
    rw [roots_C_mul _ ha, Finset.prod_eq_multiset_prod]
    exact hm
  have hm := congrArg roots h
  rw [hroots, hroots] at hm
  have hc (c : ℂ) : Fintype.card {i // w i = c} = Fintype.card {i // v i = c} := by
    have hcount := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at hcount
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using hcount.symm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

/-- In the form `c z² + a z + b₀ + σ a z⁻¹ + conj c z⁻²` with real `a`, `b₀` and `σ = ±1`, the
roots of `P - t X²` are paired by `z ↦ σ / conj z` at every real `t`. This generalizes the
private `pairing_of_antiHermitian` of `RealRooted.Toeplitz.FiveDiagonalTheorem` (`σ = -1`). -/
private theorem pairing_of_conj (P : ℂ[X]) (hN : P.natDegree = 4) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (h04 : P.coeff 0 = conj (P.coeff 4)) (h13 : P.coeff 1 = σ * P.coeff 3)
    (h3 : conj (P.coeff 3) = P.coeff 3) (h2 : conj (P.coeff 2) = P.coeff 2) {t : ℂ}
    (ht : conj t = t) (w : Fin 4 → ℂ)
    (hf : P - C t * X ^ 2 = C P.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, ‖w (e i)‖ * ‖w i‖ = 1 ^ 2 := by
  set c := P.leadingCoeff with hc
  have hc4 : c = P.coeff 4 := by rw [hc, leadingCoeff, hN]
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hcc : conj c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  obtain ⟨c0, c1, c2, c3, -⟩ := coeff_of_factor P t c w hf
  rw [h04, ← hc4] at c0
  rw [h13] at c1
  set α := P.coeff 3
  set β := P.coeff 2
  have hE1 : E1 (fun i => conj (w i)) = conj (E1 w) := by simp only [E1, map_add]
  have hE2 : E2 (fun i => conj (w i)) = conj (E2 w) := by simp only [E2, map_add, map_mul]
  have hE3 : E3 (fun i => conj (w i)) = conj (E3 w) := by simp only [E3, map_add, map_mul]
  have hE4 : E4 (fun i => conj (w i)) = conj (E4 w) := by simp only [E4, map_mul]
  have r4 : conj c * E4 (fun i => conj (w i)) = c := by
    have := congrArg conj c0
    simp only [map_mul, Complex.conj_conj] at this
    rw [hE4]
    exact this.symm
  have r3 : conj c * E3 (fun i => conj (w i)) = -(σ * α) := by
    have := congrArg conj c1
    simp only [map_neg, map_mul, h3, Complex.conj_ofReal] at this
    rw [hE3]
    linear_combination this
  have r1 : conj c * E1 (fun i => conj (w i)) = -α := by
    have := congrArg conj c3
    simp only [map_neg, map_mul, h3] at this
    rw [hE1]
    linear_combination this
  have r2 : conj c * E2 (fun i => conj (w i)) = β - t := by
    have := congrArg conj c2
    simp only [map_sub, map_mul, h2, ht] at this
    rw [hE2]
    linear_combination -this
  have hw0 (i : Fin 4) : conj (w i) ≠ 0 := by
    have hprod : ∏ j, w j ≠ 0 := by
      rw [Fin.prod_univ_four, show w 0 * w 1 * w 2 * w 3 = E4 w from rfl]
      intro h0
      rw [h0, mul_zero] at c0
      exact hcc c0
    exact (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i))
  have hcc' : c * conj c ≠ 0 := mul_ne_zero hc0 hcc
  have hp := prod_div_eq (σ : ℂ) (fun i => conj (w i)) w hw0
    (mul_left_cancel₀ hcc' (by
      linear_combination (c * σ) * r3 - c * E1 w * r4 - c * c3 - c * α * hσ'))
    (mul_left_cancel₀ hcc' (by
      linear_combination c * σ ^ 2 * r2 - c * E2 w * r4 + c * c2 + c * (β - t) * hσ'))
    (mul_left_cancel₀ hcc' (by
      linear_combination c * σ ^ 3 * r1 - c * E3 w * r4 - c * c1 - c * σ * α * hσ'))
    (mul_left_cancel₀ hcc' (by
      linear_combination -c * E4 w * r4 + c * c0 + c * conj c * (σ ^ 2 + 1) * hσ'))
  obtain ⟨e, he⟩ := exists_equiv_of_prod_eq hc0 (fun i => (σ : ℂ) / conj (w i)) w (by rw [hp])
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← abs_one, ← sq_eq_sq_iff_abs_eq_abs, hσ, one_pow]
  refine ⟨e, fun i => ?_⟩
  rw [← he i, norm_div, hσn, Complex.norm_conj, one_pow]
  field_simp [norm_ne_zero_iff.2 ((_root_.map_ne_zero _).1 (hw0 (e i)))]

/-- **The Hermitian form: `Λ` is the image of the unit circle.** In the form
`c z² + a z + b₀ + a z⁻¹ + conj c z⁻²` with real `a`, `b₀`, a real limiting spectrum is the
range of `θ ↦ b(e^{iθ})`: at a real parameter the roots are paired by `z ↦ 1 / conj z`, so a
central tie is a root on the unit circle (`central_tie_iff_of_norm_pairing`), and conversely
`b(e^{iθ})` is real. -/
private theorem bandedLimitSet_eq_range_of_hermitian (P : ℂ[X]) (hN : P.natDegree = 4)
    (h04 : P.coeff 0 = conj (P.coeff 4)) (h13 : P.coeff 1 = P.coeff 3)
    (h3 : conj (P.coeff 3) = P.coeff 3) (h2 : conj (P.coeff 2) = P.coeff 2)
    (hreal : ∀ t ∈ bandedLimitSet P 2, t.im = 0) :
    bandedLimitSet P 2 = Set.range fun θ : ℝ =>
      P.eval (Complex.exp (θ * Complex.I)) / Complex.exp (θ * Complex.I) ^ 2 := by
  have hc0 : P.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hP0 : P.coeff 0 ≠ 0 := by rw [h04]; exact (_root_.map_ne_zero _).2 hc0
  have h13' : P.coeff 1 = ((1 : ℝ) : ℂ) * P.coeff 3 := by rw [h13]; push_cast; ring
  ext t
  constructor
  · intro ht
    have htc : conj t = t := Complex.conj_eq_iff_im.2 (hreal t ht)
    obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hN two_pos t
    have htie := (mem_bandedLimitSet_two_iff P hN hP0 t w hf hmono).1 ht
    obtain ⟨e, he⟩ := pairing_of_conj P hN (by norm_num) h04 h13' h3 h2 htc w hf
    obtain ⟨i, hi⟩ := (central_tie_iff_of_norm_pairing w hmono one_pos e he).1 htie
    have hroot : P.eval (w i) = t * w i ^ 2 := by
      have h := congrArg (eval (w i)) hf
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
      linear_combination h
    have hz0 : w i ≠ 0 := ne_zero_of_eval_eq hP0 hroot
    have hz : Complex.exp ((Complex.arg (w i) : ℂ) * Complex.I) = w i := by
      have := Complex.norm_mul_exp_arg_mul_I (w i)
      rwa [hi, Complex.ofReal_one, one_mul] at this
    refine ⟨Complex.arg (w i), ?_⟩
    simp only
    rw [hz, hroot]
    field_simp
  · rintro ⟨θ, rfl⟩
    set z := Complex.exp (θ * Complex.I) with hzdef
    set t := P.eval z / z ^ 2 with htdef
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hroot : P.eval z = t * z ^ 2 := by rw [htdef]; field_simp
    have hzz : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]
      norm_num
    have hzinv : conj z = z⁻¹ := eq_inv_of_mul_eq_one_right hzz
    have hev : P.eval z = conj (P.coeff 4) + P.coeff 3 * z + P.coeff 2 * z ^ 2 +
        P.coeff 3 * z ^ 3 + P.coeff 4 * z ^ 4 := by
      rw [eval_eq_sum_range, hN]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one, h04, h13]
    have htc : conj t = t := by
      rw [htdef, map_div₀, map_pow, hev]
      simp only [map_add, map_mul, map_pow, Complex.conj_conj, h3, h2, hzinv]
      field_simp
      ring
    obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hN two_pos t
    obtain ⟨j, hj⟩ := exists_eq_of_isRoot P t
      (leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)) w hf z hroot
    obtain ⟨e, he⟩ := pairing_of_conj P hN (by norm_num) h04 h13' h3 h2 htc w hf
    exact (mem_bandedLimitSet_two_iff P hN hP0 t w hf hmono).2
      ((central_tie_iff_of_norm_pairing w hmono one_pos e he).2 ⟨j, by rw [hj, hz1]⟩)

/-- **The anti-Hermitian form: a real `Λ` is a single point.** In the form
`c z² + a z + b₀ - a z⁻¹ + conj c z⁻²` with real `a ≠ 0` and real `b₀`, every real point of
`Λ` equals `b₀ + c + conj c`: a real tie puts a root on the unit circle, and such a root is
`±1`. This is the argument of the private `false_of_antiHermitian` of
`RealRooted.Toeplitz.FiveDiagonalTheorem`. -/
private theorem subsingleton_of_antiHermitian (P : ℂ[X]) (hN : P.natDegree = 4)
    (h04 : P.coeff 0 = conj (P.coeff 4)) (h13 : P.coeff 1 = -P.coeff 3)
    (h3 : conj (P.coeff 3) = P.coeff 3) (h3ne : P.coeff 3 ≠ 0)
    (h2 : conj (P.coeff 2) = P.coeff 2) (hreal : ∀ t ∈ bandedLimitSet P 2, t.im = 0) :
    (bandedLimitSet P 2).Subsingleton := by
  have hc0 : P.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hP0 : P.coeff 0 ≠ 0 := by rw [h04]; exact (_root_.map_ne_zero _).2 hc0
  have h13' : P.coeff 1 = ((-1 : ℝ) : ℂ) * P.coeff 3 := by rw [h13]; push_cast; ring
  have key (t : ℂ) (ht : t ∈ bandedLimitSet P 2) :
      t = P.coeff 2 + P.coeff 4 + conj (P.coeff 4) := by
    have htc : conj t = t := Complex.conj_eq_iff_im.2 (hreal t ht)
    obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hN two_pos t
    have htie := (mem_bandedLimitSet_two_iff P hN hP0 t w hf hmono).1 ht
    obtain ⟨e, he⟩ := pairing_of_conj P hN (by norm_num) h04 h13' h3 h2 htc w hf
    obtain ⟨i, hi⟩ := (central_tie_iff_of_norm_pairing w hmono one_pos e he).1 htie
    set z := w i
    have hroot : P.eval z = t * z ^ 2 := by
      have h := congrArg (eval z) hf
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z]), mul_zero, sub_eq_zero] at h
      exact h
    rw [eval_eq_sum_range, hN] at hroot
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, h04, h13] at hroot
    have hz1 : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hi]
      norm_num
    set c := P.coeff 4
    set α := P.coeff 3
    set β := P.coeff 2
    have F : conj c * conj z ^ 2 - α * conj z + β + α * z + c * z ^ 2 = t := by
      linear_combination conj z ^ 2 * hroot +
        (α * conj z - (β + α * z + c * z ^ 2 - t) * (1 + z * conj z)) * hz1
    have F' := congrArg conj F
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_conj, h3, h2, htc] at F'
    have hzr : conj z = z := by
      have h' : 2 * α * (z - conj z) = 0 := by linear_combination F - F'
      have := (mul_eq_zero.1 h').resolve_left (mul_ne_zero two_ne_zero h3ne)
      linear_combination -this
    rw [hzr] at F hz1
    linear_combination -F + (conj c + c) * hz1
  intro t ht t' ht'
  rw [key t ht, key t' ht']

/-! ### Theorem 1 for complex quartics -/

/-- **Ullman's connectedness for complex five-diagonal symbols.** If the complex quartic `Q`
with `Q(0) ≠ 0` has real limiting spectrum `Λ`, then `Λ` is connected. By the moment reduction
(`real_or_conj_of_im_eq_zero`) a geometric substitution makes the symbol real (then
`exists_Icc_of_im_eq_zero` applies), Hermitian (then `Λ` is the image of the unit circle), or
anti-Hermitian (then `Λ` is at most a point). -/
theorem isPreconnected_bandedLimitSet_of_im_eq_zero (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0) :
    IsPreconnected (bandedLimitSet Q 2) := by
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
    rw [← hΛr]
    exact isPreconnected_of_im_eq_zero Qr hQrN hQr0 (hΛr ▸ hreal)
  · set P := geomSub Q η
    have hPN : P.natDegree = 4 := natDegree_geomSub Q hN hη
    have hΛ : bandedLimitSet P 2 = bandedLimitSet Q 2 := bandedLimitSet_geomSub Q hN.le hη
    have hrealP : ∀ t ∈ bandedLimitSet P 2, t.im = 0 := by rw [hΛ]; exact hreal
    have hP0 : P.coeff 0 = conj (P.coeff 4) := by
      rw [coeff_geomSub_zero, coeff_geomSub_four Q hη, h4, h0]
    have hP2 : conj (P.coeff 2) = P.coeff 2 := by
      rw [coeff_geomSub_two Q hη]
      exact Complex.conj_eq_iff_im.2 hb0
    have hP3 : P.coeff 3 = a := by rw [coeff_geomSub_three Q hη, h3]
    have hP1 : P.coeff 1 = σ * a := by rw [coeff_geomSub_one Q hη, h1]
    have hP3c : conj (P.coeff 3) = P.coeff 3 := by rw [hP3, Complex.conj_ofReal]
    rw [← hΛ]
    rcases hσ with rfl | rfl
    · -- Hermitian form: the image of the unit circle
      rw [bandedLimitSet_eq_range_of_hermitian P hPN hP0 (by rw [hP1, hP3]; push_cast; ring) hP3c
        hP2 hrealP]
      refine isPreconnected_range (Continuous.div ((Polynomial.continuous P).comp
        (by fun_prop)) (by fun_prop) fun θ => pow_ne_zero 2 (Complex.exp_ne_zero _))
    · -- anti-Hermitian form: at most one point
      refine (subsingleton_of_antiHermitian P hPN hP0 (by rw [hP1, hP3]; push_cast; ring) hP3c
        ?_ hP2 hrealP).isPreconnected
      rw [hP3]
      exact Complex.ofReal_ne_zero.2 ha.ne'

/-- **Theorem 1 for complex quartics, unconditional.** Let `Q` be a complex quartic with
`Q(0) ≠ 0` whose symbol `Q(z) / z²` has real limiting spectrum `Λ`. Then `Λ = [m, M]` with
`m < M`, and every finite section has real spectrum. This is
`im_roots_charpoly_of_isPreconnected` with the connectedness hypothesis discharged by
`isPreconnected_bandedLimitSet_of_im_eq_zero`. -/
theorem im_roots_charpoly_of_im_eq_zero (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0) :
    ∃ m M : ℝ, m < M ∧ bandedLimitSet Q 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, z.im = 0 :=
  im_roots_charpoly_of_isPreconnected Q hN hQ0 hreal
    (isPreconnected_bandedLimitSet_of_im_eq_zero Q hN hQ0 hreal)
end RealRooted.Toeplitz
