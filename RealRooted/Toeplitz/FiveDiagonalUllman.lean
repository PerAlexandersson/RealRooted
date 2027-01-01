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
  for complex quartics, via the moment reduction to the real and Hermitian forms.

The root bookkeeping (`Quartic.ConjFactor`, `Quartic.local_branches`, `Quartic.geomSub`,
`Quartic.pairing_of_conj`) comes from the earlier five-diagonal files; the triple-root case
uses `exists_factor_of_triple_root` of `RealRooted.Toeplitz.FiveDiagonalCentral`, and the
reduction to the real and Hermitian forms is `exists_real_or_hermitian_of_im_eq_zero` of
`RealRooted.Toeplitz.FiveDiagonalTheorem`.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz

open Quartic

/-! ### Factorizations with a conjugate pair -/

/-- Two distinct roots of the quartic `P - t X²` split off a factorization. -/
private theorem exists_factor_of_roots (P : ℂ[X]) (hN : P.natDegree = 4) {t z₁ z₂ : ℂ}
    (h12 : z₁ ≠ z₂) (h₁ : P.eval z₁ = t * z₁ ^ 2) (h₂ : P.eval z₂ = t * z₂ ^ 2) :
    ∃ v₀ v₁ : ℂ, P - C t * X ^ 2 =
      C P.leadingCoeff * ((X - C z₁) * (X - C z₂) * (X - C v₀) * (X - C v₁)) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨w, hf, -⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hN two_pos t
  set m : Multiset ℂ := Finset.univ.val.map w with hm
  have hprod : P - C t * X ^ 2 = C P.leadingCoeff * (m.map fun z => X - C z).prod := hf
  have hmem {z : ℂ} (hz : P.eval z = t * z ^ 2) : z ∈ m :=
    (exists_eq_of_isRoot P t hlc w hf z hz).elim fun j hj =>
      Multiset.mem_map.2 ⟨j, Finset.mem_univ_val j, hj⟩
  have hm₁ := hmem h₁
  have hm₂ : z₂ ∈ m.erase z₁ := (Multiset.mem_erase_of_ne h12.symm).2 (hmem h₂)
  have hcard : ((m.erase z₁).erase z₂).card = 2 := by
    rw [Multiset.card_erase_of_mem hm₂, Multiset.card_erase_of_mem hm₁]
    simp [hm]
  obtain ⟨v₀, v₁, hv⟩ := Multiset.card_eq_two.1 hcard
  refine ⟨v₀, v₁, ?_⟩
  rw [hprod, ← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hv]
  simp [mul_assoc]

/-- **Real cofactor of a conjugate pair.** If `Q - t X² = q₄ (X - v₀)(X - v₁)(X - u)(X - conj u)`
for a real quartic `Q`, a real `t` and `u ≠ 0`, then `v₀, v₁` are both real or conjugate. -/
private theorem real_or_conj_of_factor (Q : ℝ[X]) (hN : Q.natDegree = 4) {t : ℝ}
    {v₀ v₁ u : ℂ}
    (hf : Q.map Complex.ofRealHom - C (t : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C v₀) * (X - C v₁) * (X - C u) * (X - C (conj u)))) (hu : u ≠ 0) :
    (v₀.im = 0 ∧ v₁.im = 0) ∨ v₁ = conj v₀ := by
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  have ha4 : (Q.map Complex.ofRealHom).leadingCoeff = (Q.coeff 4 : ℂ) := leadingCoeff_map_ofReal hN
  obtain ⟨c0, -, c3⟩ := coeff_of_factor4 _ _ _ _ _ _ _ hf
  rw [coeff_map, Complex.ofRealHom_eq_coe, ha4] at c0 c3
  rw [mul_assoc (v₀ * v₁), Complex.mul_conj] at c0
  have e1 : v₀.im + v₁.im = 0 := by simpa [hq4] using congrArg Complex.im c3
  have e2 : v₀.re * v₁.im + v₀.im * v₁.re = 0 := by simpa [hq4, hu] using congrArg Complex.im c0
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
  have hP0 : P.coeff 0 ≠ 0 := coeff_map_ofReal_ne_zero hQ0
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
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  have ha4 : a = (Q.coeff 4 : ℂ) := leadingCoeff_map_ofReal hN
  have ha : a ≠ 0 := by rw [ha4]; exact_mod_cast hq4
  have hP0 : P.coeff 0 ≠ 0 := coeff_map_ofReal_ne_zero hQ0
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
  exact ⟨σ, hσ, hev.mono fun η ⟨v₀, v₁, u, hft, _, h0, h1⟩ =>
    mem_of_conj_factor ((natDegree_map _).trans hN) (by simpa using hQ0) hft h0.le h1.le⟩

/-! ### Lemma 7, triple root: the complex side -/

/-- **Lemma 7, triple root, complex side.** Let `Q` be a real quartic with `Q(0) ≠ 0`, and
suppose that at a real parameter `x` the roots of `Q - x X²` are `R, R, R, s` with `R, s` real
and `|s| ≠ |R|`. Then there are real parameters `t` arbitrarily close to `x` at which the roots
of `Q - t X²` are `v₀, v₁, u, conj u` with `Im u > 0` and `|v₀| < |u| < |v₁|`.

This is the counterpart of `exists_not_mem_bandedLimitSet_of_triple_root`: we apply
`exists_factor_of_triple_root` on the side on which the real root near `R` moves away from `s`
in modulus. Then the pair `u, conj u` lies between that real root and the simple root near
`s`. -/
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
  obtain ⟨t, ht, v, S, u, hfac, hu0, hv, hu, -, huR, hSs⟩ :=
    exists_factor_of_triple_root Q hN hQ0 x R s hf hs hε (sub_ne_zero.2 hs.symm)
  refine ⟨t, ht, ?_⟩
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · -- `‖S‖ < ‖u‖ < |R| < ‖v‖`
    rw [abs_of_neg (sub_neg.2 hlt)] at huR hSs
    refine ⟨S, v, u, by rw [hfac]; ring, hu0, ?_, by nlinarith⟩
    linarith [le_abs_self (‖S‖ - |s|), neg_abs_le (‖u‖ - |R|)]
  · -- `‖v‖ < |R| < ‖u‖ < ‖S‖`
    rw [abs_of_pos (sub_pos.2 hgt)] at huR hSs
    refine ⟨v, S, u, hfac, hu0, by nlinarith, ?_⟩
    linarith [neg_abs_le (‖S‖ - |s|), le_abs_self (‖u‖ - |R|)]

/-! ### Ullman connectedness -/

/-- An even real quartic with real `Λ` is symmetrizable: otherwise it is anti-reciprocal. -/
private theorem false_of_even (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (h1 : Q.coeff 1 = 0) (h3 : Q.coeff 3 = 0) : False := by
  have hq4 : Q.coeff 4 ≠ 0 := coeff_four_ne_zero hN
  set ρ := Real.sqrt (Real.sqrt |Q.coeff 0 / Q.coeff 4|) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (abs_pos.2 (div_ne_zero hQ0 hq4)))
  have hρ4 : ρ ^ 4 = |Q.coeff 0 / Q.coeff 4| := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (abs_nonneg _)]
  rcases lt_or_gt_of_ne (div_ne_zero hQ0 hq4) with hneg | hpos
  · rw [abs_of_neg hneg] at hρ4
    obtain ⟨t, ht, him⟩ := exists_im_ne_zero_mem_bandedLimitSet Q hN hρ0
      (by rw [hρ4]; field_simp) (by rw [h1, h3]; ring)
    exact him (hreal t ht)
  · rw [abs_of_pos hpos] at hρ4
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
  have o : Q.coeff 1 + Q.coeff 3 * r ^ 2 = 0 := mul_left_cancel₀ hr (by linarith)
  have o' : Q.coeff 1 + Q.coeff 3 * r' ^ 2 = 0 := mul_left_cancel₀ hr' (by linarith)
  have h3 : Q.coeff 3 ≠ 0 := fun h3 => hodd ⟨by rw [h3] at o; linarith, h3⟩
  have hsq : r' ^ 2 = r ^ 2 := mul_left_cancel₀ h3 (by linarith)
  refine mul_right_cancel₀ (pow_ne_zero 2 hr) ?_
  linear_combination e₁ - e₁' + h₁' - h₁ + r * o - r' * o' +
    (t' - Q.coeff 2 - Q.coeff 4 * (r ^ 2 + r' ^ 2)) * hsq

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
  have hP0 : P.coeff 0 ≠ 0 := coeff_map_ofReal_ne_zero hQ0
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

/-! ### Complex coefficients: the Hermitian form -/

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
  have hc0 : P.coeff 4 ≠ 0 := coeff_four_ne_zero hN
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

/-! ### Theorem 1 for complex quartics -/

/-- **Ullman's connectedness for complex five-diagonal symbols.** If the complex quartic `Q`
with `Q(0) ≠ 0` has real limiting spectrum `Λ`, then `Λ` is connected. By the moment reduction
(`real_or_conj_of_im_eq_zero`) a geometric substitution makes the symbol real (then
`exists_Icc_of_im_eq_zero` applies), Hermitian (then `Λ` is the image of the unit circle), or
anti-Hermitian (then `Λ` is at most a point). -/
theorem isPreconnected_bandedLimitSet_of_im_eq_zero (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0) :
    IsPreconnected (bandedLimitSet Q 2) := by
  obtain ⟨P, hPN, hΛP, -, ⟨Qr, rfl, hQrN, hQr0⟩ | ⟨h04, h13, h3, h2⟩⟩ :=
    exists_real_or_hermitian_of_im_eq_zero Q hN hQ0 hreal
  · rw [← hΛP]
    exact isPreconnected_of_im_eq_zero Qr hQrN hQr0 (hΛP ▸ hreal)
  · -- Hermitian form: the image of the unit circle
    rw [← hΛP, bandedLimitSet_eq_range_of_hermitian P hPN h04 h13 h3 h2 (hΛP ▸ hreal)]
    exact isPreconnected_range (Continuous.div ((Polynomial.continuous P).comp
      (by fun_prop)) (by fun_prop) fun θ => pow_ne_zero 2 (Complex.exp_ne_zero _))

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
