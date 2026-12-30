module

public import RealRooted.Toeplitz.FiveDiagonalCrossing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central roots of balanced five-diagonal symbols

Let `Q` be a real quartic with `Q(0) ≠ 0` and let `Λ = bandedLimitSet (Q.map ofRealHom) 2` be the
limiting spectrum of the balanced five-diagonal Toeplitz symbol `Q(z) / z²`. This file continues
issue #2157 (the real-limit direction of the five-diagonal Schur parametrization) after
`RealRooted.Toeplitz.FiveDiagonalCrossing`.

## Main results

* `exists_not_mem_bandedLimitSet_of_triple_root`: **Lemma 7, triple root.** If
  `Q - x X² = c (X - R)³ (X - s)` with `|s| ≠ |R|`, then points of `ℝ \ Λ` accumulate at `x`.
  (The case `s = -R` has four equal moduli and is Lemma 5.)
* `not_mem_bandedLimitSet_of_double_of_norm_eq`: **Lemma 7, double root with equal outer
  moduli.** If `Q - x X² = c (X - R)² (X - s₁) (X - s₂)` with `|s₁| = |s₂| ≠ |R|`, then
  `x ∉ Λ`.
* `central_pair_of_mem_interior`: **Lemma 7.** If `Λ ⊆ ℝ`, `Q` is not symmetrizable and `x` is
  an interior point of `Λ ∩ ℝ`, then the two central roots of `Q - x X²` are a simple nonreal
  conjugate pair, strictly separated in modulus from the outer roots.
* `im_logDeriv_ne_zero_of_mem_interior`: **Lemma 8, local form (no stationary phase).** In the
  same situation the logarithmic derivative `w₁ / (Q'(w₁) - 2 x w₁)` of the upper central root
  has nonzero imaginary part, i.e. the phase `θ(x) = arg w₁(x)` has `θ'(x) ≠ 0`.

The auxiliary `not_mem_bandedLimitSet_of_two_lt` excludes `t` from `Λ` as soon as two roots lie
strictly inside and two strictly outside a circle (repeated roots allowed).

## Implementation notes

The manuscript treats the triple root by a Puiseux expansion. Here we use the local inverse of
`z ↦ (z - R) H(z)^(1/3)`, which parametrizes the three nearby roots of `Q - t X²` by
`τ ↦ g (τ ω)` for the cube roots of unity `ω`; the derivative of `‖g (τ ω)‖²` at `0` decides
which roots leave the circle of radius `|R|`.

For Lemma 8 the ratio `F = w₁ / w₂` of the analytic central branches has modulus one on the
real axis. If `θ'(x) = 0` then `F'(x) = 0`, and the isolated zeros theorem writes
`F t = F x + (t - x)^k g t` with `k ≥ 2`, `g x ≠ 0` (or `F` is constant); on a small half circle
around `x` the function `‖F‖² - 1` then changes sign, which produces nonreal points of `Λ`.

The global part of Lemma 8 (strict monotonicity of `θ` on the interior and its limits `0`, `π`
at the endpoints) and the real-limit implication on a real interval of `Λ` are in
`FiveDiagonalPhase`; the connectedness of real `Λ` is proved in `FiveDiagonalUllman`.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz

/-- Two root labellings of the same polynomial differ by a permutation. Copied from
`RealRooted.Toeplitz.BandedCollisionTie`, where it is private. -/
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

/-- Four pairwise distinct entries give an injective vector. Copied from
`RealRooted.Toeplitz.FiveDiagonalCrossing`, where it is private. -/
private theorem injective_vec4 {α : Type*} {a b c d : α} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d)
    (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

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

/-- **Two roots below a level, two above.** If `Q - t X²` factors with two roots of modulus
below `m` and two above, then `t` is not in the limiting spectrum. Repeated roots are
allowed. -/
theorem not_mem_bandedLimitSet_of_two_lt (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ : Q.coeff 0 ≠ 0) (t : ℂ) (g : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C Q.leadingCoeff * ∏ i, (X - C (g i))) {m : ℝ}
    (h0 : ‖g 0‖ < m) (h1 : ‖g 1‖ < m) (h2 : m < ‖g 2‖) (h3 : m < ‖g 3‖) :
    t ∉ bandedLimitSet Q 2 := by
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨w, hw, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) Q hN two_pos t
  obtain ⟨e, he⟩ := exists_equiv_of_prod_eq ha w g (hw.symm.trans hf)
  have hn (k : Fin 4) : ‖w k‖ = ‖g (e.symm k)‖ := by rw [← he, e.apply_symm_apply]
  have hge (k : Fin 4) (hk : m ≤ ‖w k‖) : e.symm k ≠ 0 ∧ e.symm k ≠ 1 := by
    rw [hn] at hk
    constructor <;> intro h <;> rw [h] at hk <;> linarith
  have hle (k : Fin 4) (hk : ‖w k‖ ≤ m) : e.symm k ≠ 2 ∧ e.symm k ≠ 3 := by
    rw [hn] at hk
    constructor <;> intro h <;> rw [h] at hk <;> linarith
  have hne {k l : Fin 4} (hkl : k ≠ l) : e.symm k ≠ e.symm l := e.symm.injective.ne hkl
  have h01 : ‖w 0‖ ≤ ‖w 1‖ := hmono (by decide)
  have h12 : ‖w 1‖ ≤ ‖w 2‖ := hmono (by decide)
  have h23 : ‖w 2‖ ≤ ‖w 3‖ := hmono (by decide)
  have hw1 : ‖w 1‖ < m := by
    by_contra h
    push Not at h
    obtain ⟨a1, b1⟩ := hge 1 h
    obtain ⟨a2, b2⟩ := hge 2 (h.trans h12)
    obtain ⟨a3, b3⟩ := hge 3 ((h.trans h12).trans h23)
    have := hne (k := 1) (l := 2) (by decide)
    have := hne (k := 1) (l := 3) (by decide)
    have := hne (k := 2) (l := 3) (by decide)
    lia
  have hw2 : m < ‖w 2‖ := by
    by_contra h
    push Not at h
    obtain ⟨a0, b0⟩ := hle 0 ((h01.trans h12).trans h)
    obtain ⟨a1, b1⟩ := hle 1 (h12.trans h)
    obtain ⟨a2, b2⟩ := hle 2 h
    have := hne (k := 0) (l := 1) (by decide)
    have := hne (k := 0) (l := 2) (by decide)
    have := hne (k := 1) (l := 2) (by decide)
    lia
  rw [mem_bandedLimitSet_two_iff Q hN hQ t w hw hmono]
  exact (hw1.trans hw2).ne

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

/-- **Lemma 7, triple real root.** Let `Q` be a real quartic with `Q(0) ≠ 0`, and suppose that
at a real parameter `x` the roots of `Q - x X²` are `R, R, R, s` with `R, s` real and
`|s| ≠ |R|`. Then real parameters arbitrarily close to `x` lie outside the limiting spectrum,
so `x` is not an interior point of it.

The three roots near `R` are `g(τ ω)` for the cube roots of unity `ω`, at the parameter
`x + σ τ³`, where `g` is the local inverse of a cube root of `σ (Q(z) - x z²) / z²`
(`exists_cube_root_branch`). The real root moves away from `R` at the rate `τ`, with the
opposite sign to the conjugate pair. On the side where the real root moves towards `s`
(in modulus), two roots lie strictly below `|R|` and two strictly above. -/
theorem exists_not_mem_bandedLimitSet_of_triple_root (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x R s : ℝ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C (s : ℂ))))
    (hs : |s| ≠ |R|) :
    ∀ ε > 0, ∃ t : ℝ, |t - x| < ε ∧
      (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2 := by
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
  have hall := ((((e1 1).and ((e1 ω).and (e1 (conj ω)))).and (e2.and (e3.and (e4.and e5)))
    ).filter_mono nhdsWithin_le_nhds).and ((hsign 1 (by norm_num)).and ((hsign ω
      (by rw [hωre]; norm_num)).and (hsign (conj ω) (by rw [hω're]; norm_num))))
  -- choose the side on which the real root moves towards `s` in modulus
  obtain ⟨τ, hτG, hτ⟩ : ∃ τ : ℝ, ((((τ : ℂ) * 1 ∈ V ∧ (τ : ℂ) * ω ∈ V ∧ (τ : ℂ) * conj ω ∈ V) ∧
      ((x + σ * τ ^ 3 : ℝ) : ℂ) ∈ U ∧ |σ * τ ^ 3| < ε ∧
      |‖S ((x + σ * τ ^ 3 : ℝ) : ℂ)‖ - (|s|)| < gap / 2 ∧ |‖g ((τ : ℂ) * 1)‖ - (|R|)| < gap / 2) ∧
      (0 < (‖g ((τ : ℂ) * 1)‖ ^ 2 - R ^ 2) * (τ * (2 * (R / c * (1 : ℂ).re))) ∧
      0 < (‖g ((τ : ℂ) * ω)‖ ^ 2 - R ^ 2) * (τ * (2 * (R / c * ω.re))) ∧
      0 < (‖g ((τ : ℂ) * conj ω)‖ ^ 2 - R ^ 2) * (τ * (2 * (R / c * (conj ω).re))))) ∧
      0 < τ * (R * (|s| - |R|)) := by
    have hlt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono _ fun y hy => ne_of_lt (show y < 0 from hy)
    have hgt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono _ fun y hy => ne_of_gt (show 0 < y from hy)
    rcases lt_or_gt_of_ne (mul_ne_zero hR0 (sub_ne_zero.2 hs)) with hneg | hpos
    · obtain ⟨τ, h1, h2⟩ := ((hall.filter_mono hlt).and self_mem_nhdsWithin).exists
      exact ⟨τ, h1, mul_pos_of_neg_of_neg h2 hneg⟩
    · obtain ⟨τ, h1, h2⟩ := ((hall.filter_mono hgt).and self_mem_nhdsWithin).exists
      exact ⟨τ, h1, mul_pos h2 hpos⟩
  obtain ⟨⟨⟨hV1, hVω, hVω'⟩, hTU, hTε, hSgap, hggap⟩, hs1, hsω, hsω'⟩ := hτG
  rw [Complex.one_re, show R / c * (1 : ℝ) = R / c from mul_one _] at hs1
  rw [hωre] at hsω
  rw [hω're] at hsω'
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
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
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · -- `|s| < |R|`: the real root and `S` lie below `|R|`, the pair above
    have hν : τ * R < 0 := by
      by_contra h
      push Not at h
      have : τ * (R * (|s| - |R|)) ≤ 0 := by
        rw [← mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)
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
    have hgapv : gap = |R| - |s| := by rw [hgap, abs_of_neg (by linarith)]; ring
    have hS : ‖S t‖ < |R| := by
      have := (abs_lt.1 hSgap).2
      linarith
    have h0S : g (τ * 1) ≠ S t := fun h => by
      have a := (abs_lt.1 hSgap).2
      have b := (abs_lt.1 hggap).1
      rw [h] at b
      linarith
    have hfac := eq_prod_of_roots P hPN t ![g (τ * 1), S t, g (τ * ω), g (τ * conj ω)]
      (injective_vec4 h0S hz01 hz02 (fun h => by rw [h] at hS; linarith)
        (fun h => by rw [h] at hS; linarith) hz12) (by
          intro i
          fin_cases i
          · exact hroot 1 (one_pow 3) hV1
          · exact hSr t hTU
          · exact hroot ω hω3 hVω
          · exact hroot (conj ω) hω'3 hVω')
    exact not_mem_bandedLimitSet_of_two_lt P hPN hP0 t _ hfac (m := |R|) h0 hS h1 h2
  · -- `|R| < |s|`: the pair lies below `|R|`, the real root and `S` above
    have hν : 0 < τ * R := by
      by_contra h
      push Not at h
      have : τ * (R * (|s| - |R|)) ≤ 0 := by
        rw [← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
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
    have hgapv : gap = |s| - |R| := by rw [hgap, abs_of_pos (by linarith)]
    have hS : |R| < ‖S t‖ := by
      have := (abs_lt.1 hSgap).1
      linarith
    have h0S : g (τ * 1) ≠ S t := fun h => by
      have a := (abs_lt.1 hSgap).1
      have b := (abs_lt.1 hggap).2
      rw [h] at b
      linarith
    have hfac := eq_prod_of_roots P hPN t ![g (τ * ω), g (τ * conj ω), g (τ * 1), S t]
      (injective_vec4 hz12 hz01.symm (fun h => by rw [h] at h1; linarith) hz02.symm
        (fun h => by rw [h] at h2; linarith) h0S) (by
          intro i
          fin_cases i
          · exact hroot ω hω3 hVω
          · exact hroot (conj ω) hω'3 hVω'
          · exact hroot 1 (one_pow 3) hV1
          · exact hSr t hTU)
    exact not_mem_bandedLimitSet_of_two_lt P hPN hP0 t _ hfac (m := |R|) h1 h2 h0 hS

/-- **Lemma 7, double root with equal outer moduli.** If `Q - x X²` has the roots
`R, R, s₁, s₂` with `‖s₁‖ = ‖s₂‖ ≠ ‖R‖`, then `x` is not in the limiting spectrum: the sorted
moduli are `‖R‖, ‖R‖, ‖s₁‖, ‖s₁‖` or the reverse. When `‖s₁‖ = ‖R‖` all four roots have the
same modulus, which is the case of `symmetrizable_of_four_equal_moduli` (Lemma 5). -/
theorem not_mem_bandedLimitSet_of_double_of_norm_eq (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ : Q.coeff 0 ≠ 0) (x R s₁ s₂ : ℂ)
    (hf : Q - C x * X ^ 2 =
      C Q.leadingCoeff * ((X - C R) * (X - C R) * (X - C s₁) * (X - C s₂)))
    (h₁₂ : ‖s₁‖ = ‖s₂‖) (hR : ‖s₁‖ ≠ ‖R‖) : x ∉ bandedLimitSet Q 2 := by
  rcases lt_or_gt_of_ne hR with h | h
  · refine not_mem_bandedLimitSet_of_two_lt Q hN hQ x ![s₁, s₂, R, R] ?_
      (m := (‖s₁‖ + ‖R‖) / 2) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith)
    rw [hf, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    ring
  · refine not_mem_bandedLimitSet_of_two_lt Q hN hQ x ![R, R, s₁, s₂] ?_
      (m := (‖s₁‖ + ‖R‖) / 2) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith)
    rw [hf, Fin.prod_univ_four]
    simp only [Matrix.cons_val]

/-- Complex conjugation permutes the roots of `Q - x X²` for real `Q` and `x`. -/
private theorem exists_conj_equiv (Q : ℝ[X]) (hN : Q.natDegree = 4) (x : ℝ) (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, w (e i) = conj (w i) := by
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have ha4 : (Q.map Complex.ofRealHom).leadingCoeff = (Q.coeff 4 : ℂ) := by
    rw [leadingCoeff_map, leadingCoeff, hN]
    rfl
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have hc : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    simp
  have h := congrArg (Polynomial.map (starRingEnd ℂ)) hf
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_prod, Polynomial.map_map, hc, ha4,
    Complex.conj_ofReal] at h
  rw [ha4] at hf
  exact exists_equiv_of_prod_eq (by exact_mod_cast hq4) w (fun i => conj (w i)) (hf.symm.trans h)

/-- Lemma 6 with the roots given individually. -/
private theorem exists_im_ne_zero_of_three_roots (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x : ℝ) (u v B : ℂ)
    (hu : (Q.map Complex.ofRealHom).eval u = x * u ^ 2)
    (hv : (Q.map Complex.ofRealHom).eval v = x * v ^ 2)
    (hB : (Q.map Complex.ofRealHom).eval B = x * B ^ 2)
    (huim : u.im ≠ 0) (hvim : v.im = 0) (hBim : B.im = 0) (huv : ‖u‖ = ‖v‖) (hBv : ‖B‖ ≠ ‖v‖) :
    ∃ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im ≠ 0 := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  obtain ⟨v, rfl⟩ : ∃ v' : ℝ, v = v' := ⟨v.re, Complex.ext (by simp) (by simp [hvim])⟩
  obtain ⟨B, rfl⟩ : ∃ B' : ℝ, B = B' := ⟨B.re, Complex.ext (by simp) (by simp [hBim])⟩
  simp only [Complex.norm_real, Real.norm_eq_abs] at huv hBv
  have hPconj (z : ℂ) : P.eval (conj z) = conj (P.eval z) := by
    change (Q.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((Q.map (algebraMap ℝ ℂ)).eval z)
    rw [eval_map_algebraMap, eval_map_algebraMap]
    exact aeval_conj Q z
  have hcu : P.eval (conj u) = x * conj u ^ 2 := by
    rw [hPconj, hu, map_mul, map_pow, Complex.conj_ofReal]
  have hcu' : u ≠ conj u := fun h => huim (Complex.conj_eq_iff_im.1 h.symm)
  have hne {z : ℂ} {y : ℝ} (hz : z.im ≠ 0) : z ≠ y := fun h => hz (by rw [h, Complex.ofReal_im])
  have hcim : (conj u).im ≠ 0 := by rw [Complex.conj_im]; exact neg_ne_zero.2 huim
  have hvB : (v : ℂ) ≠ B := fun h => hBv (by rw [Complex.ofReal_injective h])
  have hfac := eq_prod_of_roots P hPN x ![u, conj u, v, B]
    (injective_vec4 hcu' (hne huim) (hne huim) (hne hcim) (hne hcim) hvB) (by
      intro i
      fin_cases i
      exacts [hu, hcu, hv, hB])
  rw [Fin.prod_univ_four] at hfac
  exact exists_im_ne_zero_mem_bandedLimitSet_of_triple Q hN hQ0 x u v B hfac huim huv hBv

/-- **Three equal moduli.** If three roots of `Q - x X²` (real `Q`, real `x`, `Q(0) ≠ 0`) have
a common modulus and the fourth a different one, then either `Λ` has a nonreal point
(Lemma 6) or `x` is not an interior point of `Λ` (Lemma 7, multiple real roots). A
conjugate pair cannot occur twice. -/
private theorem three_equal_moduli (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (x : ℝ) (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    (h01 : ‖w 0‖ = ‖w 1‖) (h12 : ‖w 1‖ = ‖w 2‖) (h3 : ‖w 3‖ ≠ ‖w 1‖) :
    (∃ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im ≠ 0) ∨
      ∀ ε > 0, ∃ t : ℝ, |t - x| < ε ∧
        (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2 := by
  set P := Q.map Complex.ofRealHom with hP
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hf4 : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff *
      ((X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3))) := by
    rw [hf, Fin.prod_univ_four]
  obtain ⟨c0, -, -⟩ := coeff_of_factor4 P x _ _ _ _ _ hf4
  have hw0 (i : Fin 4) : w i ≠ 0 := by
    intro h
    apply hP0
    rw [c0]
    fin_cases i <;> simp_all
  have hroot (i : Fin 4) : P.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  obtain ⟨e, he⟩ := exists_conj_equiv Q hN x w hf
  have hen (i : Fin 4) : ‖w (e i)‖ = ‖w i‖ := by rw [he, Complex.norm_conj]
  have he3 : e 3 = 3 := by
    obtain ⟨k, hk⟩ : ∃ k, e 3 = k := ⟨_, rfl⟩
    have h := hen 3
    rw [hk] at h ⊢
    fin_cases k
    · exact absurd (h.symm.trans h01) h3
    · exact absurd h.symm h3
    · exact absurd (h.symm.trans h12.symm) h3
    · rfl
  have hreal3 : (w 3).im = 0 := by
    have h := he 3
    rw [he3] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  have hofReal {z : ℂ} (hz : z.im = 0) : z = ((z.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz])
  by_cases hall : (w 0).im = 0 ∧ (w 1).im = 0 ∧ (w 2).im = 0
  · -- three real roots of one modulus: a triple root, or a double root and its negative
    right
    obtain ⟨r0, r1, r2⟩ := hall
    set R := (w 1).re with hRdef
    set B := (w 3).re with hBdef
    have e0 := hofReal r0
    have e1 : w 1 = R := hofReal r1
    have e2 := hofReal r2
    have e3 : w 3 = B := hofReal hreal3
    have hR0 : R ≠ 0 := fun h => hw0 1 (by rw [e1, h, Complex.ofReal_zero])
    have hnR : ‖w 1‖ = |R| := by rw [e1, Complex.norm_real, Real.norm_eq_abs]
    have hBR : |B| ≠ |R| := by
      have := h3
      rwa [e3, hnR, Complex.norm_real, Real.norm_eq_abs] at this
    have hBR' : B ≠ R := fun h => hBR (by rw [h])
    have hBR'' : B ≠ -R := fun h => hBR (by rw [h, abs_neg])
    have hRR : -R ≠ R := fun h => hR0 (by linarith)
    have habs (i : Fin 4) (hi : ‖w i‖ = ‖w 1‖) (h : w i = ((w i).re : ℂ)) :
        (w i).re = R ∨ (w i).re = -R := by
      rw [h, hnR, Complex.norm_real, Real.norm_eq_abs] at hi
      exact abs_eq_abs.1 hi
    rw [e3] at hf4
    rcases habs 0 h01 e0 with a0 | a0 <;> rcases habs 2 h12.symm e2 with a2 | a2 <;>
      rw [a0] at e0 <;> rw [a2] at e2 <;> rw [e0, e1, e2] at hf4
    · exact exists_not_mem_bandedLimitSet_of_triple_root Q hN hQ0 x R B hf4 hBR
    · refine exists_not_mem_bandedLimitSet_of_double Q hN hQ0 x R ((-R : ℝ) : ℂ) B ?_
        (by exact_mod_cast hRR) (by exact_mod_cast hBR') (by simpa [abs_neg] using hBR.symm)
      exact hf4
    · refine exists_not_mem_bandedLimitSet_of_double Q hN hQ0 x R ((-R : ℝ) : ℂ) B ?_
        (by exact_mod_cast hRR) (by exact_mod_cast hBR') (by simpa [abs_neg] using hBR.symm)
      rw [hf4]
      ring
    · refine exists_not_mem_bandedLimitSet_of_double Q hN hQ0 x (-R) (R : ℂ) B ?_
        (by exact_mod_cast hRR.symm) (by exact_mod_cast hBR'') (by simpa [abs_neg] using hBR.symm)
      rw [hf4]
      ring
  by_cases hnone : (w 0).im ≠ 0 ∧ (w 1).im ≠ 0 ∧ (w 2).im ≠ 0
  · -- three nonreal roots: conjugation would be a three-cycle
    exfalso
    obtain ⟨n0, n1, n2⟩ := hnone
    have hfix (i : Fin 4) (hi : (w i).im ≠ 0) : e i ≠ i := fun h => hi (by
      have := he i
      rw [h] at this
      exact Complex.conj_eq_iff_im.1 this.symm)
    have h3' (i : Fin 4) (hi : i ≠ 3) : e i ≠ 3 := fun h => hi (e.injective (h.trans he3.symm))
    have hinj {i j : Fin 4} (hij : i ≠ j) : e i ≠ e j := e.injective.ne hij
    have a0 := hfix 0 n0
    have a1 := hfix 1 n1
    have a2 := hfix 2 n2
    have b0 := h3' 0 (by decide)
    have b1 := h3' 1 (by decide)
    have b2 := h3' 2 (by decide)
    have c01 := hinj (i := 0) (j := 1) (by decide)
    have c02 := hinj (i := 0) (j := 2) (by decide)
    have c12 := hinj (i := 1) (j := 2) (by decide)
    have he0 := he 0
    have he1 := he 1
    have he2 := he 2
    rcases (by lia : (e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0) ∨ (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1)) with
      ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩
    · rw [d0] at he0
      rw [d1, he0, Complex.conj_conj] at he1
      rw [d2, he1] at he2
      exact n0 (Complex.conj_eq_iff_im.1 he2.symm)
    · rw [d0] at he0
      rw [d1] at he1
      rw [d2, he0, Complex.conj_conj] at he2
      rw [he2] at he1
      exact n0 (Complex.conj_eq_iff_im.1 he1.symm)
  · -- a nonreal pair and a real root of one modulus: Lemma 6
    left
    obtain ⟨i, hi3, hiim⟩ : ∃ i : Fin 4, i ≠ 3 ∧ (w i).im ≠ 0 := by
      by_contra h
      push Not at h
      exact hall ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩
    obtain ⟨j, hj3, hjim⟩ : ∃ j : Fin 4, j ≠ 3 ∧ (w j).im = 0 := by
      by_contra h
      push Not at h
      exact hnone ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩
    have hmod (k : Fin 4) (hk : k ≠ 3) : ‖w k‖ = ‖w 1‖ := by
      fin_cases k
      · exact h01
      · rfl
      · exact h12.symm
      · exact absurd rfl hk
    exact exists_im_ne_zero_of_three_roots Q hN hQ0 x (w i) (w j) (w 3) (hroot i) (hroot j)
      (hroot 3) hiim hjim hreal3 (by rw [hmod i hi3, hmod j hj3]) (by rw [hmod j hj3]; exact h3)

/-- **Lemma 7: the central pair at an interior point.** Let `Q` be a real quartic with
`Q(0) ≠ 0` whose symbol `Q(z) / z²` has real limiting spectrum `Λ`, and which is not
symmetrizable (no `ρ > 0` with `Q.coeff 0 = ρ⁴ Q.coeff 4` and `Q.coeff 1 = ρ² Q.coeff 3`).
If the real parameter `x` is interior to `Λ ∩ ℝ`, then the roots `w₀, …, w₃` of `Q - x X²`,
sorted by modulus, satisfy: `w₁` is nonreal, `w₂ = conj w₁`, and both modulus gaps
`‖w₀‖ < ‖w₁‖` and `‖w₂‖ < ‖w₃‖` are strict. In particular the central pair is simple.

The proof runs through all configurations of a central tie: four equal moduli (Lemma 5,
`symmetrizable_of_four_equal_moduli`), three equal moduli (`three_equal_moduli`: Lemma 6 or a
triple or double real root), a real double root with strict gaps
(`exists_not_mem_bandedLimitSet_of_double`) and a pair `±r`
(`symmetrizable_of_opposite`). -/
theorem central_pair_of_mem_interior (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    (w 1).im ≠ 0 ∧ w 2 = conj (w 1) ∧ ‖w 0‖ < ‖w 1‖ ∧ ‖w 2‖ < ‖w 3‖ := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hnot (h : ∀ ε > 0, ∃ t : ℝ, |t - x| < ε ∧ (t : ℂ) ∉ bandedLimitSet P 2) : False := by
    obtain ⟨t, ht, hnt⟩ := h ε hε
    exact hnt (hx t ht)
  have hnr (h : ∃ t ∈ bandedLimitSet P 2, t.im ≠ 0) : False := by
    obtain ⟨t, ht, him⟩ := h
    exact him (hreal t ht)
  have htie : ‖w 1‖ = ‖w 2‖ :=
    (mem_bandedLimitSet_two_iff P hPN hP0 x w hf hmono).1 (hx x (by simpa using hε))
  have h01 : ‖w 0‖ ≤ ‖w 1‖ := hmono (by decide)
  have h23 : ‖w 2‖ ≤ ‖w 3‖ := hmono (by decide)
  have hf4 : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff *
      ((X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3))) := by
    rw [hf, Fin.prod_univ_four]
  obtain ⟨c0, -, -⟩ := coeff_of_factor4 P x _ _ _ _ _ hf4
  have hw0 (i : Fin 4) : w i ≠ 0 := by
    intro h
    apply hP0
    rw [c0]
    fin_cases i <;> simp_all
  have hμ : 0 < ‖w 1‖ := norm_pos_iff.2 (hw0 1)
  have hfour (h0 : ‖w 0‖ = ‖w 1‖) (h3 : ‖w 3‖ = ‖w 1‖) : False := by
    refine hsym ⟨‖w 1‖, hμ, symmetrizable_of_four_equal_moduli Q hN x w hf hμ ?_ hreal⟩
    intro i
    fin_cases i
    exacts [h0, rfl, htie.symm, h3]
  -- the two gaps are strict
  have hlow : ‖w 0‖ < ‖w 1‖ := by
    refine lt_of_le_of_ne h01 fun h0 => ?_
    by_cases h3 : ‖w 3‖ = ‖w 1‖
    · exact hfour h0 h3
    · rcases three_equal_moduli Q hN hQ0 x w hf h0 htie h3 with h | h
      exacts [hnr h, hnot h]
  have hhigh : ‖w 2‖ < ‖w 3‖ := by
    refine lt_of_le_of_ne h23 fun h3 => ?_
    have hf' : P - C (x : ℂ) * X ^ 2 =
        C P.leadingCoeff * ∏ i, (X - C (![w 1, w 2, w 3, w 0] i)) := by
      rw [hf, Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [Matrix.cons_val]
      ring
    rcases three_equal_moduli Q hN hQ0 x _ hf' (by simpa using htie) (by simpa using h3)
      (by simp only [Matrix.cons_val]; rw [← htie]; exact hlow.ne) with h | h
    exacts [hnr h, hnot h]
  -- the central pair
  obtain ⟨e, he⟩ := exists_conj_equiv Q hN x w hf
  have hen (i : Fin 4) : ‖w (e i)‖ = ‖w i‖ := by rw [he, Complex.norm_conj]
  have hmid (i : Fin 4) (hi : ‖w i‖ = ‖w 1‖) : i = 1 ∨ i = 2 := by
    fin_cases i
    · exact absurd hi hlow.ne
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hi (by rw [htie]; exact hhigh.ne')
  by_cases h1 : (w 1).im = 0
  · exfalso
    have h2 : (w 2).im = 0 := by
      by_contra h2
      rcases hmid (e 2) (by rw [hen, ← htie]) with h | h
      · have h' := congrArg Complex.im (he 2)
        rw [h, Complex.conj_im, h1] at h'
        exact h2 (by linarith)
      · have h' := he 2
        rw [h] at h'
        exact h2 (Complex.conj_eq_iff_im.1 h'.symm)
    set R := (w 1).re with hRdef
    have e1 : w 1 = R := Complex.ext (by simp [hRdef]) (by simp [h1])
    set r2 := (w 2).re with hr2
    have e2 : w 2 = r2 := Complex.ext (by simp [hr2]) (by simp [h2])
    have hnR : ‖w 1‖ = |R| := by rw [e1, Complex.norm_real, Real.norm_eq_abs]
    have habs : |r2| = |R| := by
      rw [← hnR, htie, e2, Complex.norm_real, Real.norm_eq_abs]
    rcases abs_eq_abs.1 habs with h | h
    · -- a double real central root
      refine hnot (exists_not_mem_bandedLimitSet_of_double Q hN hQ0 x R (w 0) (w 3) ?_ ?_ ?_ ?_)
      · rw [← hP, hf4, e1, e2, h]
        ring
      · intro h'
        rw [h', ← e1] at hlow
        exact lt_irrefl _ hlow
      · intro h'
        rw [h', ← e1, htie] at hhigh
        exact lt_irrefl _ hhigh
      · intro h'
        linarith
    · -- an opposite real central pair `±r`
      obtain ⟨ρ, hρ, h0, h1'⟩ := symmetrizable_of_opposite Q hN hQ0 x R (w 0) (w 3)
        (by rw [← hP, hf4, e1, e2, h]; push_cast; ring) (by rw [← hnR]; exact hlow)
        (by rw [← hnR, htie]; exact hhigh) hreal
      exact hsym ⟨ρ, hρ, h0, h1'⟩
  · -- `w₁` is nonreal, and its conjugate is `w₂`
    refine ⟨h1, ?_, hlow, hhigh⟩
    rcases hmid (e 1) (by rw [hen]) with h | h
    · exfalso
      have h' := he 1
      rw [h] at h'
      exact h1 (Complex.conj_eq_iff_im.1 h'.symm)
    · have h' := he 1
      rwa [h] at h'

/-! ### Lemma 8: no stationary phase -/

/-- Expansion of `‖a + b‖²`. -/
private theorem norm_add_sq_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (conj a * b).re + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Unit-modulus curves at a critical point.** Let `F` be continuous near the real point `x`,
with `‖F‖ = 1` on the real axis and `F t = F x + (t - x)^k g t`, where `k ≥ 2` and `g` is
continuous at `x` with `g x ≠ 0`. Then `‖F‖ = 1` at nonreal points arbitrarily close to `x`.

On the real axis `conj (F x) · g x` is purely imaginary, say `i β`. Along the circle
`x + δ e^{iφ}` the function `‖F‖² - 1` is `δ^k (-2 β sin (k φ) + o(1))`, which changes sign
between `φ = π / (2k)` and `φ = 3π / (2k)`, both in `(0, π)`. -/
private theorem exists_im_ne_zero_norm_eq_one {F g : ℂ → ℂ} {x : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hF0 : ‖F x‖ = 1) (hg : ContinuousAt g x) (hgx : g x ≠ 0) {V : Set ℂ}
    (hV : V ∈ 𝓝 (x : ℂ)) (hFc : ContinuousOn F V)
    (hFeq : ∀ t ∈ V, F t = F x + (t - x) ^ k * g t)
    (hreal : ∀ y : ℝ, (y : ℂ) ∈ V → ‖F y‖ = 1) {U : Set ℂ} (hU : U ∈ 𝓝 (x : ℂ)) :
    ∃ t ∈ U, t.im ≠ 0 ∧ ‖F t‖ = 1 := by
  set F0 := F x with hF0def
  have hF00 : F0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hF0]; exact one_ne_zero)
  have hk0 : k ≠ 0 := by lia
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV hU)
  have hball {z : ℂ} (hz : ‖z‖ < r) : (x : ℂ) + z ∈ V ∩ U :=
    hrV (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz)
  -- the key identity on a circle
  have hexp {z c : ℂ} (hc : ‖c‖ = 1) (hz : (x : ℂ) + z ∈ V) {δ : ℝ} (hzk : z ^ k = δ ^ k * c) :
      ‖F (x + z)‖ ^ 2 - 1 =
        δ ^ k * (2 * (c * conj F0 * g (x + z)).re + δ ^ k * ‖g (x + z)‖ ^ 2) := by
    rw [hFeq _ hz, add_sub_cancel_left, hzk, norm_add_sq_eq, hF0]
    have : ‖(δ : ℂ) ^ k * c * g (x + z)‖ ^ 2 = (δ ^ k) ^ 2 * ‖g (x + z)‖ ^ 2 := by
      rw [norm_mul, norm_mul, hc, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, ← abs_pow, sq_abs]
    rw [this, show conj F0 * ((δ : ℂ) ^ k * c * g (x + z)) =
      ((δ ^ k : ℝ) : ℂ) * (c * conj F0 * g (x + z)) by push_cast; ring, Complex.re_ofReal_mul]
    ring
  -- `conj F0 · g x` is purely imaginary
  set γ := conj F0 * g x with hγ
  have hγre : γ.re = 0 := by
    set h : ℝ → ℝ := fun s => 2 * (1 * conj F0 * g (x + s)).re + s ^ k * ‖g (x + s)‖ ^ 2
      with hh
    have hcont : ContinuousAt h 0 := by
      have hg' : ContinuousAt (fun s : ℝ => g ((x : ℂ) + s)) 0 := by
        refine ContinuousAt.comp (g := g) ?_ (by fun_prop)
        simpa using hg
      have hre : ContinuousAt (fun s : ℝ => (1 * conj F0 * g ((x : ℂ) + s)).re) 0 :=
        Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hg')
      exact (hre.const_mul 2).add ((continuous_pow k).continuousAt.mul (hg'.norm.pow 2))
    have hzero : h =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      have hV' : ∀ᶠ s : ℝ in 𝓝 0, ‖(s : ℂ)‖ < r := by
        have : Continuous fun s : ℝ => ‖(s : ℂ)‖ := by fun_prop
        exact (this.tendsto 0).eventually (gt_mem_nhds (by simpa using hr))
      filter_upwards [nhdsWithin_le_nhds hV', self_mem_nhdsWithin] with s hs hs0
      have hs0' : s ≠ 0 := hs0
      have hmem := (hball hs).1
      have h1 := hexp (c := 1) (by simp) hmem (δ := s) (by rw [mul_one])
      have hr' : ‖F ((x : ℂ) + s)‖ = 1 := by
        have := hreal (x + s) (by push_cast; exact hmem)
        push_cast at this
        exact this
      rw [hr', one_pow, sub_self] at h1
      exact ((mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero k hs0'))
    have := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hzero.symm)
    simp only [hh, Complex.ofReal_zero, add_zero, one_mul, zero_pow hk0, zero_mul] at this
    rw [hγ]
    linarith
  have hγ0 : γ ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 hF00) hgx
  set β := γ.im with hβ
  have hβ0 : β ≠ 0 := fun h => hγ0 (Complex.ext hγre h)
  -- the two directions `ζ₁ = e^{iπ/(2k)}` and `ζ₂ = e^{3iπ/(2k)}`
  set φ₁ : ℝ := Real.pi / (2 * k) with hφ₁
  set φ₂ : ℝ := 3 * Real.pi / (2 * k) with hφ₂
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hφ₁0 : 0 < φ₁ := by positivity
  have hφ₁₂ : φ₁ ≤ φ₂ := by
    rw [hφ₁, hφ₂]
    gcongr
    linarith [Real.pi_pos]
  have hφ₂π : φ₂ < Real.pi := by
    rw [hφ₂, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hpow (φ : ℝ) (δ : ℝ) : ((δ : ℂ) * Complex.exp (φ * Complex.I)) ^ k =
      δ ^ k * Complex.exp (((k * φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hζ₁ : Complex.exp (((k * φ₁ : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show k * φ₁ = Real.pi / 2 by rw [hφ₁]; field_simp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hζ₂ : Complex.exp (((k * φ₂ : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show k * φ₂ = Real.pi / 2 + Real.pi by rw [hφ₂]; field_simp; ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
    ring
  -- the sign change for small radii
  set ζ₁ := Complex.exp (φ₁ * Complex.I) with hζ₁def
  set ζ₂ := Complex.exp (φ₂ * Complex.I) with hζ₂def
  have hΨc (c ζ : ℂ) : ContinuousAt (fun δ : ℝ => 2 * (c * conj F0 * g (x + δ * ζ)).re +
      δ ^ k * ‖g (x + δ * ζ)‖ ^ 2) 0 := by
    have hg' : ContinuousAt (fun δ : ℝ => g ((x : ℂ) + δ * ζ)) 0 := by
      refine ContinuousAt.comp (g := g) ?_ (by fun_prop)
      simpa using hg
    have hre : ContinuousAt (fun δ : ℝ => (c * conj F0 * g ((x : ℂ) + δ * ζ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hg')
    exact (hre.const_mul 2).add ((continuous_pow k).continuousAt.mul (hg'.norm.pow 2))
  have hΨ0 (c ζ : ℂ) : 2 * (c * conj F0 * g (x + ((0 : ℝ) : ℂ) * ζ)).re +
      (0 : ℝ) ^ k * ‖g (x + ((0 : ℝ) : ℂ) * ζ)‖ ^ 2 = 2 * (c * γ).re := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_pow hk0, hγ, mul_assoc]
  have hprod := ((hΨc Complex.I ζ₁).mul (hΨc (-Complex.I) ζ₂)).eventually
    (gt_mem_nhds (show _ < (0 : ℝ) by
      rw [Pi.mul_apply, hΨ0, hΨ0]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      nlinarith [mul_self_pos.2 hβ0]))
  obtain ⟨δ, ⟨hδΨ, hδr⟩, hδ0⟩ := (((hprod.and (gt_mem_nhds hr)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hδ0 : (0 : ℝ) < δ := hδ0
  rw [Pi.mul_apply] at hδΨ
  -- the intermediate value theorem on the arc
  set χ : ℝ → ℝ := fun φ => ‖F (x + δ * Complex.exp (φ * Complex.I))‖ ^ 2 - 1 with hχ
  have hnorm (φ : ℝ) : ‖(δ : ℂ) * Complex.exp (φ * Complex.I)‖ < r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ0]
    exact hδr
  have hχj {φ : ℝ} {c : ℂ} (hc : ‖c‖ = 1)
      (hζ : Complex.exp (((k * φ : ℝ) : ℂ) * Complex.I) = c) :
      χ φ = δ ^ k * (2 * (c * conj F0 * g (x + δ * Complex.exp (φ * Complex.I))).re +
        δ ^ k * ‖g (x + δ * Complex.exp (φ * Complex.I))‖ ^ 2) :=
    hexp hc (hball (hnorm φ)).1 (by rw [hpow, hζ])
  have hχ₁ := hχj (by simp) hζ₁
  have hχ₂ := hχj (by simp) hζ₂
  have hχc : ContinuousOn χ (Set.uIcc φ₁ φ₂) := by
    have hpath : Continuous fun φ : ℝ => (x : ℂ) + δ * Complex.exp (φ * Complex.I) := by
      fun_prop
    exact ((hFc.comp_continuous hpath fun φ => (hball (hnorm φ)).1).norm.pow 2).sub
      continuous_const |>.continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc (χ φ₁) (χ φ₂) := by
    have hneg : χ φ₁ * χ φ₂ < 0 := by
      rw [hχ₁, hχ₂]
      have hδk : 0 < (δ ^ k) ^ 2 := by positivity
      have := mul_pos hδk (neg_pos.2 hδΨ)
      nlinarith
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.1 hneg with h | h
    · exact Or.inr ⟨h.2.le, h.1.le⟩
    · exact Or.inl ⟨h.1.le, h.2.le⟩
  obtain ⟨φ, hφ, hφ0⟩ := intermediate_value_uIcc hχc h0
  rw [Set.uIcc_of_le hφ₁₂] at hφ
  refine ⟨x + δ * Complex.exp (φ * Complex.I), (hball (hnorm φ)).2, ?_, ?_⟩
  · rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
    exact (mul_pos hδ0 (Real.sin_pos_of_pos_of_lt_pi (hφ₁0.trans_le hφ.1)
      (hφ.2.trans_lt hφ₂π))).ne'
  · have h1 : ‖F (x + δ * Complex.exp (φ * Complex.I))‖ ^ 2 = 1 ^ 2 := by
      rw [one_pow]
      linarith [hφ0]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1

/-- Roots of `P - t X²` are nonzero when `P(0) ≠ 0`. -/
private theorem ne_zero_of_eval_eq {P : ℂ[X]} (hP0 : P.coeff 0 ≠ 0) {t z : ℂ}
    (h : P.eval z = t * z ^ 2) : z ≠ 0 := by
  rintro rfl
  apply hP0
  rw [coeff_zero_eq_eval_zero, h]
  ring

/-- The root branches of `exists_root_branches` are analytic: near every point of their domain
the roots stay simple, so the branches are complex differentiable on a neighbourhood. -/
private theorem exists_analytic_root_branches (P : ℂ[X]) (hN : P.natDegree = 4)
    (hP0 : P.coeff 0 ≠ 0) (x : ℂ) (w : Fin 4 → ℂ) (hw : Function.Injective w)
    (hf : P - C x * X ^ 2 = C P.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ G : Fin 4 → ℂ → ℂ, ∃ V ∈ 𝓝 x, (∀ i, ContinuousOn (G i) V) ∧ (∀ i, G i x = w i) ∧
      (∀ t ∈ V, Function.Injective fun i => G i t) ∧
      (∀ t ∈ V, ∀ i, P.eval (G i t) = t * G i t ^ 2) ∧
      (∀ i, HasDerivAt (G i) (w i ^ 2 / (P.derivative.eval (w i) - 2 * x * w i)) x) ∧
      ∀ i, AnalyticAt ℂ (G i) x := by
  have hroot (i : Fin 4) : P.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  obtain ⟨G, V, hV, hc, hGx, hinj, hroots, hd⟩ :=
    exists_root_branches P hN x w hw (fun i => ne_zero_of_eval_eq hP0 (hroot i)) hf
  refine ⟨G, V, hV, hc, hGx, hinj, hroots, hd, fun i => ?_⟩
  have hdiff : DifferentiableOn ℂ (G i) (interior V) := by
    intro t ht
    have hVt : V ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 ht
    have htV : t ∈ V := interior_subset ht
    obtain ⟨G', V', hV', hc', hGx', hinj', hroots', hd'⟩ :=
      exists_root_branches P hN t (fun j => G j t) (hinj t htV)
        (fun j => ne_zero_of_eval_eq hP0 (hroots t htV j))
        (eq_prod_of_roots P hN t _ (hinj t htV) (hroots t htV))
    have heq := eventually_eq_root_branch P hN (hinj t htV) hV' hc' hGx' hinj' hroots' (j := i)
      ((hc i).continuousAt hVt) rfl (by filter_upwards [hVt] with s hs using hroots s hs i)
    exact ((hd' i).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (interior_mem_nhds.2 hV)

/-- A tie of the two middle moduli between strict gaps. -/
private theorem tie_of_gaps (g : Fin 4 → ℂ) (h01 : ‖g 0‖ < ‖g 1‖) (h12 : ‖g 1‖ = ‖g 2‖)
    (h23 : ‖g 2‖ < ‖g 3‖) :
    (∀ i j, ‖g i‖ < ‖g 1‖ → ‖g j‖ < ‖g 1‖ → i = j) ∧
      (∀ i j, ‖g 1‖ < ‖g i‖ → ‖g 1‖ < ‖g j‖ → i = j) := by
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all <;> linarith

/-- **Lemma 8: no stationary phase.** In the situation of `central_pair_of_mem_interior` (real
quartic, real limiting spectrum, not symmetrizable, `x` interior), the upper central root
`w₁` has logarithmic derivative `w₁ / (Q'(w₁) - 2 x w₁)` with nonzero imaginary part. Since
this is `(d/dx) log w₁(x)`, the argument `θ(x)` of the central pair has `θ'(x) ≠ 0`.

Otherwise the ratio `F = w₁(t) / w₂(t)` of the analytic central branches, which has modulus
one on the real axis, would have `F'(x) = 0`. Either `F` is constant, or
`F t = F x + (t - x)^k g t` with `k ≥ 2` and `g x ≠ 0`
(`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff`). In both cases `‖F‖ = 1` at nonreal
points near `x` (`exists_im_ne_zero_norm_eq_one`). The gaps persist there, so these points are
central ties, contradicting the reality of `Λ`. -/
theorem im_logDeriv_ne_zero_of_mem_interior (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (w : Fin 4 → ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    (w 1 / ((Q.map Complex.ofRealHom).derivative.eval (w 1) - 2 * x * w 1)).im ≠ 0 := by
  obtain ⟨h1im, hw2, hlow, hhigh⟩ :=
    central_pair_of_mem_interior Q hN hQ0 hreal hsym x hε hx w hf hmono
  intro hlam
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hconjP (p : ℝ[X]) (z : ℂ) : (p.map Complex.ofRealHom).eval (conj z) =
      conj ((p.map Complex.ofRealHom).eval z) := by
    change (p.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((p.map (algebraMap ℝ ℂ)).eval z)
    rw [eval_map_algebraMap, eval_map_algebraMap]
    exact aeval_conj p z
  have hPd : P.derivative = Q.derivative.map Complex.ofRealHom := by
    rw [hP, derivative_map]
  have htie : ‖w 1‖ = ‖w 2‖ := by rw [hw2, Complex.norm_conj]
  have h12 : w 1 ≠ w 2 := fun h => h1im (by
    rw [hw2] at h
    exact Complex.conj_eq_iff_im.1 h.symm)
  have hne {i j : Fin 4} (h : ‖w i‖ < ‖w j‖) : w i ≠ w j := fun e => by rw [e] at h; linarith
  have hinj : Function.Injective w := by
    have h := injective_vec4 (hne hlow) (hne (htie ▸ hlow))
      (hne ((hlow.trans_eq htie).trans hhigh)) h12 (hne (htie ▸ hhigh)) (hne hhigh)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  -- analytic branches through the four roots
  obtain ⟨z, B, hB, hzc, hz0, hzinj, hzr, hzd, hzan⟩ :=
    exists_analytic_root_branches P hPN hP0 (x : ℂ) w hinj hf
  have hxB : (x : ℂ) ∈ B := mem_of_mem_nhds hB
  have hw0 (i : Fin 4) : w i ≠ 0 := by
    have h := hzr x hxB i
    rw [hz0] at h
    exact ne_zero_of_eval_eq hP0 h
  have hzca (i : Fin 4) : ContinuousAt (z i) x := (hzc i).continuousAt hB
  -- the branch through `w₂` is the conjugate of the branch through `w₁`
  have hconjB : (starRingEnd ℂ) ⁻¹' B ∈ 𝓝 (x : ℂ) := by
    have h := Complex.continuous_conj.continuousAt (x := (x : ℂ))
    rw [ContinuousAt, Complex.conj_ofReal] at h
    exact h hB
  have hsymz : ∀ᶠ t in 𝓝 (x : ℂ), conj (z 1 (conj t)) = z 2 t := by
    refine eventually_eq_root_branch P hPN hinj hB hzc hz0 hzinj hzr (j := 2)
      (h := fun t => conj (z 1 (conj t))) ?_ (by simp [hz0, hw2]) ?_
    · refine Complex.continuous_conj.continuousAt.comp (ContinuousAt.comp (g := z 1) ?_
        Complex.continuous_conj.continuousAt)
      rw [Complex.conj_ofReal]
      exact hzca 1
    · filter_upwards [hconjB] with t ht
      rw [hP, hconjP, ← hP, hzr _ ht 1, map_mul, map_pow, Complex.conj_conj]
  -- persistent gaps
  have hgap : ∀ᶠ t in 𝓝 (x : ℂ), ‖z 0 t‖ < ‖z 1 t‖ ∧ ‖z 2 t‖ < ‖z 3 t‖ ∧ z 2 t ≠ 0 := by
    refine ((hzca 0).norm.eventually_lt (hzca 1).norm (by rw [hz0, hz0]; exact hlow)).and
      (((hzca 2).norm.eventually_lt (hzca 3).norm (by rw [hz0, hz0]; exact hhigh)).and
        ((hzca 2).eventually_ne (by rw [hz0]; exact hw0 2)))
  -- the ratio of the central branches
  set F : ℂ → ℂ := fun t => z 1 t / z 2 t with hF
  have hFan : AnalyticAt ℂ F x := (hzan 1).div (hzan 2) (by rw [hz0]; exact hw0 2)
  have hFx : F x = w 1 / w 2 := by simp only [hF, hz0]
  have hFx1 : ‖F x‖ = 1 := by
    rw [hFx, norm_div, ← htie, div_self (norm_ne_zero_iff.2 (hw0 1))]
  -- `F'(x) = 0`
  set μ₁ := P.derivative.eval (w 1) - 2 * x * w 1 with hμ₁
  set μ₂ := P.derivative.eval (w 2) - 2 * x * w 2 with hμ₂
  have hμconj : μ₂ = conj μ₁ := by
    rw [hμ₂, hμ₁, hw2, hPd, hconjP, map_sub, map_mul, map_mul, Complex.conj_ofReal,
      map_ofNat]
  have hμ₁0 : μ₁ ≠ 0 := by
    have hf4 : P - C (x : ℂ) * X ^ 2 = C P.leadingCoeff *
        ((X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3))) := by
      rw [hf, Fin.prod_univ_four]
    have hlc : P.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by rw [hPN]; norm_num))
    rw [hμ₁, eval_derivative_of_factor4 P _ _ _ _ _ _ _ hf4]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    exact mul_ne_zero hlc (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hinj.ne (by decide)))
      (sub_ne_zero.2 (hinj.ne (by decide)))) (sub_ne_zero.2 (hinj.ne (by decide))))
  have hμ₂0 : μ₂ ≠ 0 := by
    rw [hμconj]
    exact (_root_.map_ne_zero _).2 hμ₁0
  have hlamreal : conj (w 1 / μ₁) = w 1 / μ₁ := Complex.conj_eq_iff_im.2 hlam
  have hlam₂ : w 2 / μ₂ = w 1 / μ₁ := by
    rw [hμconj, hw2, ← map_div₀, hlamreal]
  have hF' : HasDerivAt F 0 x := by
    have h := (hzd 1).div (hzd 2) (by rw [hz0]; exact hw0 2)
    convert h using 1
    rw [hz0, hz0, ← hμ₁, ← hμ₂]
    field_simp
    rw [show w 2 = w 2 / μ₂ * μ₂ by field_simp, hlam₂]
    field_simp
    ring
  -- a nonreal tie near `x` contradicts the reality of `Λ`
  have hcontra {U : Set ℂ} (hU : U ∈ 𝓝 (x : ℂ))
      (hex : ∀ U' ∈ 𝓝 (x : ℂ), ∃ t ∈ U', t.im ≠ 0 ∧ ‖F t‖ = 1) : False := by
    obtain ⟨t, ⟨⟨htB, h01, h23, h20⟩, -⟩, him, hFt⟩ := hex _ (inter_mem (inter_mem hB hgap) hU)
    have h12t : ‖z 1 t‖ = ‖z 2 t‖ := by
      have := hFt
      rw [hF, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h20)] at this
      exact this
    have ht := tie_of_gaps (fun i => z i t) h01 h12t h23
    exact him (hreal t (mem_bandedLimitSet_of_roots P hPN hP0 t _ (hzinj t htB) (hzr t htB) _
      ht.1 ht.2))
  rcases em (∀ᶠ t in 𝓝 (x : ℂ), F t - F x = 0) with hconst | hnconst
  · -- `F` is constant: every point near `x` is a central tie
    refine hcontra univ_mem fun U' hU' => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU' hconst)
    have hnI : ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ < r := by
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith
    have hmem : (x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hnI
    refine ⟨_, (hrU hmem).1, by simp only [Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity, ?_⟩
    rw [sub_eq_zero.1 (hrU hmem).2, hFx1]
  · obtain ⟨n, g, hgan, hgx, hfeq⟩ :=
      (hFan.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnconst
    have hn : 2 ≤ n := by
      by_contra hn
      push Not at hn
      interval_cases n
      · have := hfeq.self_of_nhds
        rw [pow_zero, one_smul] at this
        exact hgx (this.symm.trans (sub_self (F x)))
      · have h1 : HasDerivAt (fun t => F t - F x) (g x) x := by
          have h := ((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).mul
            hgan.differentiableAt.hasDerivAt
          simp only [id, sub_self, zero_mul, add_zero, one_mul] at h
          exact h.congr_of_eventuallyEq (by
            filter_upwards [hfeq] with t ht
            rw [pow_one, smul_eq_mul] at ht
            exact ht)
        exact hgx (h1.unique (hF'.sub_const (F x)))
    refine hcontra univ_mem fun U' hU' => exists_im_ne_zero_norm_eq_one hn hFx1
      hgan.continuousAt hgx (V := B ∩ {t | F t - F x = (t - x) ^ n • g t ∧
        z 2 t ≠ 0 ∧ conj (z 1 (conj t)) = z 2 t}) ?_ ?_ ?_ ?_ hU'
    · exact inter_mem hB (hfeq.and ((hzca 2).eventually_ne (by rw [hz0]; exact hw0 2) |>.and
        hsymz))
    · exact ((hzc 1).mono Set.inter_subset_left).div ((hzc 2).mono Set.inter_subset_left)
        fun t ht => ht.2.2.1
    · intro t ht
      rw [← smul_eq_mul, ← ht.2.1]
      ring
    · intro y hy
      have h2 := hy.2.2.2
      rw [Complex.conj_ofReal] at h2
      have h10 : z 1 y ≠ 0 := fun h => hy.2.2.1 (by rw [← h2, h, map_zero])
      rw [hF, norm_div, ← h2, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h10)]

end RealRooted.Toeplitz
