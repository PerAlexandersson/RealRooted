module

public import RealRooted.Toeplitz.FiveDiagonalLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ties at real points of a balanced five-diagonal limit set

Let `Q` be a real quartic with `Q(0) ≠ 0`, so that `b(z) = Q(z) / z²` is the symbol of a real
balanced five-diagonal Toeplitz sequence, and let `Λ = bandedLimitSet Q 2` be its limiting
spectrum. This file formalizes the local part of the real-limit implication of issue #2157
(manuscript `toeplitz-balanced-five-diagonal-20261028.md`, Lemmas 6 and 7): at a real point `x`
of `Λ` the two central roots of `Q - x X²` cannot be in a non-generic configuration without
`Λ` leaving the real axis (or `x` failing to be interior).

## Main results

* `exists_im_ne_zero_mem_bandedLimitSet_of_triple` (Lemma 6): if a nonreal conjugate pair has
  the same modulus as a simple real root, then `Λ` contains a nonreal point.
* `exists_im_ne_zero_mem_bandedLimitSet_of_opposite` (Lemma 7, simple real central roots
  `±r`, `q₃ ≠ 0`): `Λ` contains a nonreal point; `symmetrizable_of_opposite` is the resulting
  dichotomy when `Λ ⊆ ℝ`: `Q` is reciprocal up to scaling.
* `exists_not_mem_bandedLimitSet_of_double` (Lemma 7, double real central root): real points
  arbitrarily close to `x` lie outside `Λ`.
* Infrastructure: root branches from the inverse function theorem (`exists_root_branch`,
  `exists_root_branches`, `eventually_eq_root_branch`), a crossing lemma producing nonreal
  zeros from a real sign change (`exists_im_ne_zero_of_hasDerivAt`), and tie criteria from
  four distinct roots (`mem_bandedLimitSet_of_roots`, `not_mem_bandedLimitSet_of_roots`).

## Implementation notes

The manuscript follows implicit-function arcs of `Λ` through `x`. We instead apply the
intermediate value theorem on short horizontal segments to a continuous function `Φ` whose
zeros are ties of the two middle moduli: a nonzero derivative of `Φ` along the real axis gives
a sign change across `x`, hence a nonreal zero of `Φ` nearby. For Lemma 6, `Φ` compares the
real branch with the median of the other three moduli, so no persistence of gaps is needed.

The triple-root case of Lemma 7 (Puiseux expansions), Lemma 8 (monotone phase) and the global
implication are not formalized here.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz

/-- Sign change on the real axis gives a nonreal zero nearby. -/
theorem exists_im_ne_zero_of_sign_change {Φ : ℂ → ℝ} {x : ℝ} {U : Set ℂ}
    (hU : U ∈ 𝓝 (x : ℂ)) (hΦ : ContinuousOn Φ U)
    (hs : ∀ ε > 0, ∃ s, 0 < s ∧ s < ε ∧ Φ ↑(x + s) * Φ ↑(x - s) < 0) :
    ∃ t ∈ U, t.im ≠ 0 ∧ Φ t = 0 := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨s, hs0, hsR, hsign⟩ := hs (R / 2) (by positivity)
  have hball {y η : ℝ} (hy : |y - x| ≤ s) (hη : |η| < R / 2) :
      (y : ℂ) + η * Complex.I ∈ ball (x : ℂ) R := by
    rw [mem_ball, Complex.dist_eq]
    have h : (y : ℂ) + η * Complex.I - x = ((y - x : ℝ) : ℂ) + (η : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h]
    calc ‖((y - x : ℝ) : ℂ) + (η : ℂ) * Complex.I‖ ≤ |y - x| + |η| := by
          refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
          · rw [Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ < R := by linarith
  have hcont : ContinuousOn Φ (ball (x : ℂ) R) := hΦ.mono hRU
  have hat {y : ℝ} (hy : |y - x| ≤ s) :
      ContinuousAt (fun η : ℝ => Φ ((y : ℂ) + η * Complex.I)) 0 := by
    have h0 : (y : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ∈ ball (x : ℂ) R :=
      hball hy (by simpa using half_pos hR)
    exact (hcont.continuousAt (isOpen_ball.mem_nhds h0)).comp
      (f := fun η : ℝ => (y : ℂ) + η * Complex.I) (by fun_prop)
  have hp : |x + s - x| ≤ s := by rw [add_sub_cancel_left, abs_of_pos hs0]
  have hm : |x - s - x| ≤ s := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs0]
  have hev : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ),
      Φ (((x + s : ℝ) : ℂ) + (η : ℂ) * Complex.I) *
        Φ (((x - s : ℝ) : ℂ) + (η : ℂ) * Complex.I) < 0 ∧
        |η| < R / 2 := by
    refine Filter.Eventually.and ?_ ?_
    · refine ((hat hp).mul (hat hm)).eventually (gt_mem_nhds ?_)
      simpa using hsign
    · have := Metric.ball_mem_nhds (0 : ℝ) (half_pos hR)
      filter_upwards [this] with η hη
      simpa [Real.dist_eq] using hη
  obtain ⟨η, ⟨hηs, hηR⟩, hη0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin :
      {η : ℝ | η ≠ 0} ∈ 𝓝[≠] 0)).exists
  set φ : ℝ → ℝ := fun y => Φ ((y : ℂ) + η * Complex.I) with hφ
  have hφc : ContinuousOn φ (Set.uIcc (x - s) (x + s)) := by
    refine hcont.comp (by fun_prop : Continuous fun y : ℝ => (y : ℂ) + η * Complex.I).continuousOn
      ?_
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact hball (y := y) (abs_sub_le_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩) hηR
  have h0 : (0 : ℝ) ∈ Set.uIcc (φ (x - s)) (φ (x + s)) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.1 hηs with h | h
    · exact Or.inl ⟨h.2.le, h.1.le⟩
    · exact Or.inr ⟨h.1.le, h.2.le⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hφc h0
  rw [Set.uIcc_of_le (by linarith)] at hy
  refine ⟨(y : ℂ) + η * Complex.I,
    hRU (hball (y := y) (abs_sub_le_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩) hηR), ?_, hy0⟩
  simpa using hη0

/-- A real function vanishing at `x` with nonzero derivative changes sign across `x`. -/
theorem exists_sign_change_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x = 0) (hf' : f' ≠ 0) :
    ∀ ε > 0, ∃ s, 0 < s ∧ s < ε ∧ f (x + s) * f (x - s) < 0 := by
  intro ε hε
  have ht := hasDerivAt_iff_tendsto_slope_zero.1 hf
  have hpos : 0 < f' * f' := mul_self_pos.2 hf'
  have hev := (ht.mul_const f').eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδP⟩ := hev
  set s := min ε δ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsε : s < ε := by have := min_le_left ε δ; linarith
  have hsδ : s < δ := by have := min_le_right ε δ; linarith
  have h1 := hδP (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ) hs0.ne'
  have h2 := hδP (y := -s) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs0]; exact hsδ)
    (neg_ne_zero.2 hs0.ne')
  simp only [smul_eq_mul, hx, sub_zero, ← sub_eq_add_neg] at h1 h2
  refine ⟨s, hs0, hsε, ?_⟩
  have a1 : 0 < f (x + s) * f' := by
    have := mul_pos hs0 h1
    rwa [show s * (s⁻¹ * f (x + s) * f') = f (x + s) * f' by field_simp] at this
  have a2 : f (x - s) * f' < 0 := by
    have := mul_pos hs0 h2
    rw [show s * ((-s)⁻¹ * f (x - s) * f') = -(f (x - s) * f') by field_simp] at this
    linarith
  nlinarith [mul_neg_of_pos_of_neg a1 a2]


/-- **Crossing lemma.** Let `Φ` be continuous on a neighbourhood `V` of the real point `x`, and
suppose that on the real axis `f = Φ · c` with `c ≥ 0`, where `f(x) = 0` and `f'(x) ≠ 0`.
Then `Φ` vanishes at a nonreal point of `V`. -/
theorem exists_im_ne_zero_of_hasDerivAt {V : Set ℂ} {x : ℝ} (hV : V ∈ 𝓝 (x : ℂ)) {Φ : ℂ → ℝ}
    (hΦ : ContinuousOn Φ V) {f c : ℝ → ℝ} (hfΦ : ∀ y : ℝ, (y : ℂ) ∈ V → f y = Φ y * c y)
    (hc : ∀ y, 0 ≤ c y) {f' : ℝ} (hf : HasDerivAt f f' x) (hfx : f x = 0) (hf' : f' ≠ 0) :
    ∃ t ∈ V, t.im ≠ 0 ∧ Φ t = 0 := by
  have hsf := exists_sign_change_of_hasDerivAt hf hfx hf'
  obtain ⟨r0, hr0, hr0V⟩ := Metric.mem_nhds_iff.1 hV
  refine exists_im_ne_zero_of_sign_change hV hΦ fun ε hε => ?_
  obtain ⟨s, hs0, hsε, hs⟩ := hsf (min ε r0) (lt_min hε hr0)
  refine ⟨s, hs0, hsε.trans_le (min_le_left _ _), ?_⟩
  have hsr : s < r0 := hsε.trans_le (min_le_right _ _)
  have hpV : ((x + s : ℝ) : ℂ) ∈ V := hr0V (by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_pos hs0]
    exact hsr)
  have hmV : ((x - s : ℝ) : ℂ) ∈ V := hr0V (by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sub_sub_cancel_left, abs_neg, abs_of_pos hs0]
    exact hsr)
  rw [hfΦ _ hpV, hfΦ _ hmV] at hs
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon (mul_nonneg (hc (x + s)) (hc (x - s)))
  linarith

/-- Branch of roots near a simple root. -/
theorem exists_root_branch (Q : ℂ[X]) {x z : ℂ} (hz : z ≠ 0) (hroot : Q.eval z = x * z ^ 2)
    (hd : Q.derivative.eval z - 2 * x * z ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ U ∈ 𝓝 x, g x = z ∧ ContinuousOn g U ∧
      (∀ t ∈ U, Q.eval (g t) = t * g t ^ 2) ∧
      HasDerivAt g (z ^ 2 / (Q.derivative.eval z - 2 * x * z)) x := by
  set F : ℂ → ℂ := fun w => Q.eval w / w ^ 2 with hFdef
  have hFz : F z = x := by simp only [hFdef, hroot]; field_simp
  have hF : HasStrictDerivAt F
      ((Q.derivative.eval z * z ^ 2 - Q.eval z * (2 * z)) / (z ^ 2) ^ 2) z := by
    have h2 : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
      simpa using hasStrictDerivAt_pow 2 z
    exact HasStrictDerivAt.div (Q.hasStrictDerivAt z) h2 (pow_ne_zero 2 hz)
  have hF' : (Q.derivative.eval z * z ^ 2 - Q.eval z * (2 * z)) / (z ^ 2) ^ 2 =
      (Q.derivative.eval z - 2 * x * z) / z ^ 2 := by
    rw [hroot]; field_simp
  rw [hF'] at hF
  have h0 : (Q.derivative.eval z - 2 * x * z) / z ^ 2 ≠ 0 := div_ne_zero hd (pow_ne_zero 2 hz)
  set e := (hF.hasStrictFDerivAt_equiv h0).toOpenPartialHomeomorph F with he
  have hinv := hF.to_localInverse h0
  have hcont : ContinuousAt e.symm x := by
    have := hinv.hasDerivAt.continuousAt
    rwa [hFz] at this
  have hex : e.symm x = z := by
    have := (hF.hasStrictFDerivAt_equiv h0).localInverse_apply_image
    rwa [hFz] at this
  have htx : x ∈ e.target := by
    have := (hF.hasStrictFDerivAt_equiv h0).image_mem_toOpenPartialHomeomorph_target
    rwa [hFz] at this
  refine ⟨e.symm, e.target ∩ e.symm ⁻¹' {w | w ≠ 0}, ?_, hex,
    e.continuousOn_symm.mono Set.inter_subset_left, ?_, ?_⟩
  · exact inter_mem (e.open_target.mem_nhds htx)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hex]; exact hz)))
  · rintro t ⟨ht, hne⟩
    have h := e.right_inv ht
    have hc : e (e.symm t) = F (e.symm t) := rfl
    rw [hc, hFdef] at h
    simp only at h
    rw [div_eq_iff (pow_ne_zero 2 (show e.symm t ≠ 0 from hne))] at h
    exact h
  · have := hinv.hasDerivAt
    rw [hFz, inv_div] at this
    exact this


/-- A root of `Q - t X²` appears in any factorization. -/
private theorem exists_eq_of_isRoot (Q : ℂ[X]) (t : ℂ) {a : ℂ} (ha : a ≠ 0) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) (z : ℂ) (hz : Q.eval z = t * z ^ 2) :
    ∃ j, w j = z := by
  have h := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hz, sub_self, eval_prod] at h
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h.symm).resolve_left ha)
  exact ⟨j, (sub_eq_zero.1 hj).symm⟩

/-- Four distinct roots of `Q - t X²` are a relabelling of any root list. -/
theorem exists_equiv_of_roots (Q : ℂ[X]) (hN : Q.natDegree = 4) (t : ℂ) (g : Fin 4 → ℂ)
    (hg : Function.Injective g) (hroot : ∀ i, Q.eval (g i) = t * g i ^ 2) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C Q.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, w (e i) = g i := by
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  choose σ hσ using fun i => exists_eq_of_isRoot Q t ha w hf (g i) (hroot i)
  have hinj : Function.Injective σ := fun i j h => hg (by rw [← hσ i, ← hσ j, h])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), hσ⟩

/-- Four distinct roots of `Q - t X²` factor it. -/
theorem eq_prod_of_roots (Q : ℂ[X]) (hN : Q.natDegree = 4) (t : ℂ) (g : Fin 4 → ℂ)
    (hg : Function.Injective g) (hroot : ∀ i, Q.eval (g i) = t * g i ^ 2) :
    Q - C t * X ^ 2 = C Q.leadingCoeff * ∏ i, (X - C (g i)) := by
  obtain ⟨w, hf, -⟩ := exists_sorted_roots_banded (r := 2) (s := 2) Q hN two_pos t
  obtain ⟨e, he⟩ := exists_equiv_of_roots Q hN t g hg hroot w hf
  rw [hf, ← Equiv.prod_comp e (fun i => X - C (w i))]
  simp only [he]

/-- **Central ties from four distinct roots.** If `Q - t X²` has four distinct roots `g i` and
at most one of them has modulus below `m` and at most one above `m`, then `t` lies in the
limiting spectrum. -/
theorem mem_bandedLimitSet_of_roots (Q : ℂ[X]) (hN : Q.natDegree = 4) (hQ : Q.coeff 0 ≠ 0)
    (t : ℂ) (g : Fin 4 → ℂ) (hg : Function.Injective g)
    (hroot : ∀ i, Q.eval (g i) = t * g i ^ 2) (m : ℝ)
    (hlt : ∀ i j, ‖g i‖ < m → ‖g j‖ < m → i = j)
    (hgt : ∀ i j, m < ‖g i‖ → m < ‖g j‖ → i = j) :
    t ∈ bandedLimitSet Q 2 := by
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) Q hN two_pos t
  obtain ⟨e, he⟩ := exists_equiv_of_roots Q hN t g hg hroot w hf
  have hw (k : Fin 4) : ‖w k‖ = ‖g (e.symm k)‖ := by rw [← he, e.apply_symm_apply]
  have hne {k l : Fin 4} (hkl : k ≠ l) : e.symm k ≠ e.symm l := e.symm.injective.ne hkl
  have h01 : ‖w 0‖ ≤ ‖w 1‖ := hmono (by decide)
  have h12 : ‖w 1‖ ≤ ‖w 2‖ := hmono (by decide)
  have h23 : ‖w 2‖ ≤ ‖w 3‖ := hmono (by decide)
  have hm (k : Fin 4) (hk0 : 0 < k.val) (hk3 : k.val < 3) : ‖w k‖ = m := by
    have hkk : k.val - 1 < 4 := by lia
    rcases lt_trichotomy ‖w k‖ m with h | h | h
    · refine absurd (hlt _ _ (hw k ▸ h) ?_) (hne (k := k) (l := ⟨k.val - 1, hkk⟩)
        (by intro he; have := congrArg Fin.val he; simp at this; lia))
      rw [← hw]
      exact (hmono (show (⟨k.val - 1, hkk⟩ : Fin 4) ≤ k from by
        rw [Fin.le_def]; simp)).trans_lt h
    · exact h
    · have hk1 : k.val + 1 < 4 := by lia
      refine absurd (hgt _ _ (hw k ▸ h) ?_) (hne (k := k) (l := ⟨k.val + 1, hk1⟩)
        (by intro he; have := congrArg Fin.val he; simp at this))
      rw [← hw]
      exact h.trans_le (hmono (show k ≤ (⟨k.val + 1, hk1⟩ : Fin 4) from by
        rw [Fin.le_def]; simp))
  rw [mem_bandedLimitSet_two_iff Q hN hQ t w hf hmono, hm 1 (by decide) (by decide),
    hm 2 (by decide) (by decide)]

/-! ### Branches through four simple roots -/

/-- **Root branches through four simple roots.** If `Q - x X²` has four distinct nonzero roots
`w i`, there are continuous branches `G i` through them on a neighbourhood `V` of `x`. For
`t ∈ V` the values `G i t` are the four distinct roots of `Q - t X²`, and each branch has
derivative `w i ^ 2 / (Q'(w i) - 2 x w i)` at `x`. -/
theorem exists_root_branches (Q : ℂ[X]) (hN : Q.natDegree = 4) (x : ℂ) (w : Fin 4 → ℂ)
    (hw : Function.Injective w) (hw0 : ∀ i, w i ≠ 0)
    (hf : Q - C x * X ^ 2 = C Q.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ G : Fin 4 → ℂ → ℂ, ∃ V ∈ 𝓝 x, (∀ i, ContinuousOn (G i) V) ∧ (∀ i, G i x = w i) ∧
      (∀ t ∈ V, Function.Injective fun i => G i t) ∧
      (∀ t ∈ V, ∀ i, Q.eval (G i t) = t * G i t ^ 2) ∧
      ∀ i, HasDerivAt (G i) (w i ^ 2 / (Q.derivative.eval (w i) - 2 * x * w i)) x := by
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hroot (i : Fin 4) : Q.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  have h01 : w 0 ≠ w 1 := hw.ne (by decide)
  have h02 : w 0 ≠ w 2 := hw.ne (by decide)
  have h03 : w 0 ≠ w 3 := hw.ne (by decide)
  have h12 : w 1 ≠ w 2 := hw.ne (by decide)
  have h13 : w 1 ≠ w 3 := hw.ne (by decide)
  have h23 : w 2 ≠ w 3 := hw.ne (by decide)
  have hD (i : Fin 4) : Q.derivative.eval (w i) - 2 * x * w i ≠ 0 := by
    have h := congrArg (fun p => (derivative p).eval (w i)) hf
    simp only [Fin.prod_univ_four, derivative_mul, derivative_sub, derivative_C, derivative_X,
      derivative_X_pow, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_one,
      zero_mul, zero_add, sub_zero, mul_one] at h
    rw [show Q.derivative.eval (w i) - 2 * x * w i =
      eval (w i) (derivative Q) - x * (↑(2 : ℕ) * w i ^ (2 - 1)) by push_cast; ring, h]
    fin_cases i <;> simp [sub_eq_zero, ha, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm,
      h03.symm, h12.symm, h13.symm, h23.symm]
  choose g U hU hg hc hr hd using fun i => exists_root_branch Q (hw0 i) (hroot i) (hD i)
  have hcx (i : Fin 4) : ContinuousAt (g i) x := (hc i).continuousAt (hU i)
  have hne : ∀ᶠ t in 𝓝 x, ∀ i j, i ≠ j → g i t ≠ g j t := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [((hcx i).sub (hcx j)).eventually_ne (y := 0) (by
        rw [Pi.sub_apply, hg, hg]
        exact sub_ne_zero.2 (hw.ne hij))] with t ht _
      exact sub_ne_zero.1 ht
  refine ⟨g, (⋂ i, U i) ∩ {t | ∀ i j, i ≠ j → g i t ≠ g j t},
    inter_mem (Filter.iInter_mem.2 hU) hne, fun i => (hc i).mono fun _ ht =>
      Set.mem_iInter.1 ht.1 i, hg, fun t ht i j hij => ?_,
    fun t ht i => hr i t (Set.mem_iInter.1 ht.1 i), hd⟩
  by_contra h
  exact ht.2 i j h hij

/-- A continuous root branch through `w j` agrees with the branch `G j` near `x`. -/
theorem eventually_eq_root_branch (Q : ℂ[X]) (hN : Q.natDegree = 4) {x : ℂ} {w : Fin 4 → ℂ}
    (hw : Function.Injective w) {G : Fin 4 → ℂ → ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 x)
    (hc : ∀ i, ContinuousOn (G i) V) (hGx : ∀ i, G i x = w i)
    (hinj : ∀ t ∈ V, Function.Injective fun i => G i t)
    (hroot : ∀ t ∈ V, ∀ i, Q.eval (G i t) = t * G i t ^ 2) {h : ℂ → ℂ} {j : Fin 4}
    (hh : ContinuousAt h x) (hhx : h x = w j)
    (hhr : ∀ᶠ t in 𝓝 x, Q.eval (h t) = t * h t ^ 2) :
    ∀ᶠ t in 𝓝 x, h t = G j t := by
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hne : ∀ᶠ t in 𝓝 x, ∀ i, i ≠ j → h t ≠ G i t := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [(hh.sub ((hc i).continuousAt hV)).eventually_ne (y := 0) (by
        rw [Pi.sub_apply, hhx, hGx]
        exact sub_ne_zero.2 (hw.ne (Ne.symm hij)))] with t ht _
      exact sub_ne_zero.1 ht
  filter_upwards [hV, hne, hhr] with t ht htne htr
  obtain ⟨i, hi⟩ := exists_eq_of_isRoot Q t ha _
    (eq_prod_of_roots Q hN t _ (hinj t ht) (hroot t ht)) (h t) htr
  by_cases hij : i = j
  · rw [← hij, hi]
  · exact absurd hi.symm (htne i hij)

/-! ### Lemma 6 -/

/-- The median of three real numbers. -/
private def med3 (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

private theorem med3_self (a c : ℝ) : med3 a a c = a := by
  simp [med3]

/-- If `‖g 2‖` is the median of the other three moduli, at most one modulus lies below it and
at most one above it. -/
private theorem med3_tie (g : Fin 4 → ℂ) (h : ‖g 2‖ = med3 ‖g 0‖ ‖g 1‖ ‖g 3‖) :
    (∀ i j, ‖g i‖ < ‖g 2‖ → ‖g j‖ < ‖g 2‖ → i = j) ∧
      (∀ i j, ‖g 2‖ < ‖g i‖ → ‖g 2‖ < ‖g j‖ → i = j) := by
  simp only [med3, max_def, min_def] at h
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj ⊢ <;>
    (exfalso; split_ifs at h <;> linarith)

private theorem injective_vec4 {α : Type*} {a b c d : α} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d)
    (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Lemma 6: a nonreal conjugate pair cannot share its modulus with a real root.** Let `Q` be a
real quartic with `Q(0) ≠ 0`, and suppose that at a real parameter `x` the roots of `Q - x X²`
are `u, conj u, v, B` with `u` nonreal, `v, B` real, `‖u‖ = |v|` and `|B| ≠ |v|`. Then the
limiting spectrum of `Q(z) / z²` contains a nonreal point.

The proof follows the root branches through `u, conj u, v, B`. On the real axis the
squared-modulus difference of the branches through `v` and `u` has the nonzero derivative
`v² N / (2 q₄ (v - p) (v - B) (B² - 2pB + v²))`, `p = Re u`, with
`N = 3 (B² - 2pB + v²) - 2B (v - p) > 0`. The sign change persists on a nearby horizontal
segment, where the intermediate value theorem produces a parameter at which the modulus of the
branch through `v` is the median of the other three. That is a central tie. -/
theorem exists_im_ne_zero_mem_bandedLimitSet_of_triple (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x : ℝ) (u : ℂ) (v B : ℝ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C u) * (X - C (conj u)) * (X - C (v : ℂ)) * (X - C (B : ℂ))))
    (hu : u.im ≠ 0) (huv : ‖u‖ = |v|) (hB : |B| ≠ |v|) :
    ∃ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im ≠ 0 := by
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
  have hPconj (z : ℂ) : P.eval (conj z) = conj (P.eval z) := by
    change (Q.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((Q.map (algebraMap ℝ ℂ)).eval z)
    rw [eval_map_algebraMap, eval_map_algebraMap]
    exact aeval_conj Q z
  -- the factorization, evaluated and differentiated
  have hev (z : ℂ) :
      P.eval z - x * z ^ 2 = a * ((z - u) * (z - conj u) * (z - v) * (z - B)) := by
    simpa using congrArg (eval z) hf
  have hdev (z : ℂ) : P.derivative.eval z - 2 * x * z =
      a * ((z - conj u) * (z - v) * (z - B) + (z - u) * (z - v) * (z - B) +
        (z - u) * (z - conj u) * (z - B) + (z - u) * (z - conj u) * (z - v)) := by
    have := congrArg (fun p => (derivative p).eval z) hf
    simp [derivative_mul] at this
    linear_combination this
  -- real parameters
  set p := u.re with hp
  have hnorm : p ^ 2 + u.im ^ 2 = v ^ 2 := by
    have h := congrArg (· ^ 2) huv
    simp only [Complex.sq_norm, Complex.normSq_apply, sq_abs] at h
    linear_combination h
  have hq2 : 0 < u.im ^ 2 := by positivity
  have hpv : p ^ 2 < v ^ 2 := by linarith
  have hv0 : v ≠ 0 := by rintro rfl; linarith [sq_nonneg p]
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h := hev 0
    rw [← coeff_zero_eq_eval_zero] at h
    exact hP0 (by simpa using h)
  have hsumc : u + conj u = 2 * (p : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    rfl
  have hprodc : u * conj u = (v : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    push_cast
    rw [← hp]
    exact_mod_cast (by linear_combination hnorm : p * p + u.im * u.im = v ^ 2)
  -- distinct roots
  have hu0 : u ≠ 0 := fun h => hu (by rw [h, Complex.zero_im])
  have hcu0 : conj u ≠ 0 := (_root_.map_ne_zero _).2 hu0
  have hcu : u ≠ conj u := fun h => hu (Complex.conj_eq_iff_im.1 h.symm)
  have huv' : u ≠ (v : ℂ) := fun h => hu (by rw [h, Complex.ofReal_im])
  have huB : u ≠ (B : ℂ) := fun h => hu (by rw [h, Complex.ofReal_im])
  have hcv : conj u ≠ (v : ℂ) := fun h => hu (by simpa using congrArg Complex.im h)
  have hcB : conj u ≠ (B : ℂ) := fun h => hu (by simpa using congrArg Complex.im h)
  have hvB : (v : ℂ) ≠ (B : ℂ) := fun h => hB (by rw [Complex.ofReal_injective h])
  have hv0' : (v : ℂ) ≠ 0 := by exact_mod_cast hv0
  have hB0' : (B : ℂ) ≠ 0 := by exact_mod_cast hB0
  have hDv : P.derivative.eval (v : ℂ) - 2 * x * v = a * ((v - u) * (v - conj u) * (v - B)) := by
    rw [hdev]
    ring
  have hDB : P.derivative.eval (B : ℂ) - 2 * x * B = a * ((B - u) * (B - conj u) * (B - v)) := by
    rw [hdev]
    ring
  -- root branches
  set w : Fin 4 → ℂ := ![u, conj u, v, B] with hwdef
  have hfw : P - C (x : ℂ) * X ^ 2 = C a * ∏ i, (X - C (w i)) := by
    rw [hf, Fin.prod_univ_four]
    rfl
  have hwinj : Function.Injective w := injective_vec4 hcu huv' huB hcv hcB hvB
  have hw0 (i : Fin 4) : w i ≠ 0 := by
    fin_cases i
    exacts [hu0, hcu0, hv0', hB0']
  obtain ⟨G, V0, hV0, hc, hGx, hinj, hroots, hd⟩ :=
    exists_root_branches P hPN x w hwinj hw0 hfw
  have hg0 : G 0 x = u := hGx 0
  have hg2 : G 2 x = v := hGx 2
  have hg3 : G 3 x = B := hGx 3
  have hd2 : HasDerivAt (G 2) ((v : ℂ) ^ 2 / (P.derivative.eval (v : ℂ) - 2 * x * v)) x := hd 2
  have hd3 : HasDerivAt (G 3) ((B : ℂ) ^ 2 / (P.derivative.eval (B : ℂ) - 2 * x * B)) x := hd 3
  -- the branch through `conj u` is the conjugate of the branch through `u`
  have hconjV : (starRingEnd ℂ) ⁻¹' V0 ∈ 𝓝 (x : ℂ) := by
    have h := Complex.continuous_conj.continuousAt (x := (x : ℂ))
    rw [ContinuousAt, Complex.conj_ofReal] at h
    exact h hV0
  have hsym : ∀ᶠ t in 𝓝 (x : ℂ), conj (G 0 (conj t)) = G 1 t := by
    refine eventually_eq_root_branch P hPN hwinj hV0 hc hGx hinj hroots (j := 1)
      (h := fun t => conj (G 0 (conj t))) ?_ (by simp [hg0, hwdef]) ?_
    · refine Complex.continuous_conj.continuousAt.comp (ContinuousAt.comp (g := G 0) ?_
        Complex.continuous_conj.continuousAt)
      rw [Complex.conj_ofReal]
      exact (hc 0).continuousAt hV0
    · filter_upwards [hconjV] with t ht
      simp only [hPconj, hroots _ ht 0, map_mul, map_pow, Complex.conj_conj]
  set V := V0 ∩ {t | conj (G 0 (conj t)) = G 1 t} with hVdef
  have hV : V ∈ 𝓝 (x : ℂ) := inter_mem hV0 hsym
  -- the product of the four branches is constant
  have hprod {t : ℂ} (ht : t ∈ V0) : G 0 t * G 1 t * G 2 t * G 3 t = u * conj u * v * B := by
    have h := congrArg (eval 0) (eq_prod_of_roots P hPN t _ (hinj t ht) (hroots t ht))
    have h' := hev 0
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, Fin.prod_univ_four] at h h'
    apply mul_left_cancel₀ ha
    linear_combination h' - h
  -- the comparison function and central ties
  set Φ : ℂ → ℝ := fun t => ‖G 2 t‖ - med3 ‖G 0 t‖ ‖G 1 t‖ ‖G 3 t‖ with hΦdef
  have hΦc : ContinuousOn Φ V := by
    have h0 : ContinuousOn (G 0) V := (hc 0).mono Set.inter_subset_left
    have h1 : ContinuousOn (G 1) V := (hc 1).mono Set.inter_subset_left
    have h2 : ContinuousOn (G 2) V := (hc 2).mono Set.inter_subset_left
    have h3 : ContinuousOn (G 3) V := (hc 3).mono Set.inter_subset_left
    exact ContinuousOn.sub (ContinuousOn.norm h2) (ContinuousOn.sup
      (ContinuousOn.inf (ContinuousOn.norm h0) (ContinuousOn.norm h1))
      (ContinuousOn.inf (ContinuousOn.sup (ContinuousOn.norm h0) (ContinuousOn.norm h1))
        (ContinuousOn.norm h3)))
  have htie {t : ℂ} (ht : t ∈ V) (h0 : Φ t = 0) : t ∈ bandedLimitSet P 2 := by
    have h := med3_tie (fun i => G i t) (sub_eq_zero.1 h0)
    exact mem_bandedLimitSet_of_roots P hPN hP0 t _ (hinj t ht.1) (hroots t ht.1) _ h.1 h.2
  -- on the real axis
  have hconjx {y : ℝ} (hy : (y : ℂ) ∈ V) : G 1 y = conj (G 0 y) := by
    rw [← hy.2, Complex.conj_ofReal]
  have hΦx {y : ℝ} (hy : (y : ℂ) ∈ V) : Φ y = ‖G 2 y‖ - ‖G 0 y‖ := by
    simp only [hΦdef, hconjx hy, Complex.norm_conj, med3_self]
  set f : ℝ → ℝ := fun y => ‖G 2 y‖ ^ 2 - ‖G 0 y‖ ^ 2 with hfdef
  have hfΦ {y : ℝ} (hy : (y : ℂ) ∈ V) : f y = Φ y * (‖G 2 y‖ + ‖G 0 y‖) := by
    rw [hΦx hy, hfdef]
    ring
  -- the derivative of `f`
  set c := u * conj u * v * B with hcdef
  set k : ℂ → ℂ := fun t => c / (G 2 t * G 3 t) with hkdef
  have hc0' : c ≠ 0 := by
    simp only [hcdef]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hcu0) hv0') hB0'
  have hk_eq {y : ℝ} (hy : (y : ℂ) ∈ V) : ‖G 0 y‖ ^ 2 = (k y).re := by
    have hp := hprod hy.1
    have h23 : G 2 y * G 3 y ≠ 0 := by
      intro h
      apply hc0'
      rw [← hp]
      linear_combination G 0 y * G 1 y * h
    have hk : k y = G 0 y * conj (G 0 y) := by
      rw [hkdef, div_eq_iff h23, ← hconjx hy]
      linear_combination -hp
    rw [hk, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hfe : f =ᶠ[𝓝 x] fun y => ‖G 2 y‖ ^ 2 - (k y).re := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hV] with y hy
    change ‖G 2 y‖ ^ 2 - ‖G 0 y‖ ^ 2 = _
    rw [hk_eq hy]
  have hk' := HasDerivAt.div (hasDerivAt_const (x : ℂ) c) (HasDerivAt.mul hd2 hd3) (by
    rw [Pi.mul_apply, hg2, hg3]
    exact mul_ne_zero hv0' hB0')
  have hfd := HasDerivAt.congr_of_eventuallyEq (HasDerivAt.sub
    (HasDerivAt.norm_sq (HasDerivAt.comp_ofReal hd2)) (HasDerivAt.real_of_complex hk')) hfe
  -- rewrite the derivative as a real number
  set Dv := Q.coeff 4 * ((2 * v ^ 2 - 2 * p * v) * (v - B)) with hDvdef
  set DB := Q.coeff 4 * ((B ^ 2 - 2 * p * B + v ^ 2) * (B - v)) with hDBdef
  have eDv : P.derivative.eval (v : ℂ) - 2 * x * v = (Dv : ℂ) := by
    rw [hDv, ha4, hDvdef]
    push_cast
    linear_combination ((Q.coeff 4 : ℂ) * ((v : ℂ) - B)) * (hprodc - (v : ℂ) * hsumc)
  have eDB : P.derivative.eval (B : ℂ) - 2 * x * B = (DB : ℂ) := by
    rw [hDB, ha4, hDBdef]
    push_cast
    linear_combination ((Q.coeff 4 : ℂ) * ((B : ℂ) - v)) * (hprodc - (B : ℂ) * hsumc)
  have ec : c = ((v ^ 2 * v * B : ℝ) : ℂ) := by
    rw [hcdef, hprodc]
    push_cast
    ring
  set f' : ℝ := 2 * (v * (v ^ 2 / Dv)) + v ^ 2 * v * B * (v ^ 2 / Dv * B + v * (B ^ 2 / DB)) /
    (v * B) ^ 2 with hf'def
  have hfd' : HasDerivAt f f' x := by
    convert hfd using 1
    rw [Complex.inner, Pi.mul_apply, hg2, hg3, eDv, eDB, ec, Complex.conj_ofReal]
    have e1 : (v : ℂ) ^ 2 / (Dv : ℂ) * (v : ℂ) = ((v ^ 2 / Dv * v : ℝ) : ℂ) := by push_cast; ring
    have e2 : (0 * ((v : ℂ) * B) - ((v ^ 2 * v * B : ℝ) : ℂ) * ((v : ℂ) ^ 2 / Dv * B +
        v * ((B : ℂ) ^ 2 / DB))) / ((v : ℂ) * B) ^ 2 =
        ((-(v ^ 2 * v * B * (v ^ 2 / Dv * B + v * (B ^ 2 / DB))) / (v * B) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re, hf'def]
    ring
  -- the derivative does not vanish
  have hvp : v - p ≠ 0 := by
    intro h
    have : p = v := by linarith
    rw [this] at hpv
    exact lt_irrefl _ hpv
  have hvB' : v - B ≠ 0 := fun h => hB (by rw [show B = v by linarith])
  have hBq : 0 < B ^ 2 - 2 * p * B + v ^ 2 := by nlinarith [sq_nonneg (B - p)]
  have hNpos : 0 < 3 * (B ^ 2 - 2 * p * B + v ^ 2) - 2 * B * (v - p) := by
    nlinarith [sq_nonneg (3 * B - v - 2 * p), sq_nonneg (v - p)]
  have hf'0 : f' ≠ 0 := by
    have h2v : 2 * v ^ 2 - 2 * p * v ≠ 0 := by
      have : 2 * v ^ 2 - 2 * p * v = 2 * v * (v - p) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hv0) hvp
    have hform : f' = v ^ 2 * (3 * (B ^ 2 - 2 * p * B + v ^ 2) - 2 * B * (v - p)) /
        (2 * Q.coeff 4 * (v - p) * (v - B) * (B ^ 2 - 2 * p * B + v ^ 2)) := by
      rw [hf'def, hDvdef, hDBdef]
      have hBv : B - v ≠ 0 := fun h => hvB' (by linarith)
      have hBq' : B ^ 2 - 2 * p * B + v ^ 2 ≠ 0 := hBq.ne'
      generalize B ^ 2 - 2 * p * B + v ^ 2 = E at hBq' ⊢
      field_simp
      ring
    rw [hform]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hv0) hNpos.ne') (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hq4) hvp) hvB') hBq.ne')
  have hfx : f x = 0 := by
    rw [hfdef]
    simp only [hg0, hg2, Complex.norm_real, Real.norm_eq_abs, huv, sub_self]
  obtain ⟨t, htV, him, hΦt⟩ := exists_im_ne_zero_of_hasDerivAt hV hΦc (fun y hy => hfΦ hy)
    (fun y => add_nonneg (norm_nonneg (G 2 y)) (norm_nonneg (G 0 y))) hfd' hfx hf'0
  exact ⟨t, htie htV hΦt, him⟩

/-! ### Lemma 7: simple real central roots -/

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

/-- **Lemma 7, simple real central roots.** Let `Q` be a real quartic with `Q(0) ≠ 0` and
`Q.coeff 3 ≠ 0`. If at a real parameter `x` the roots of `Q - x X²` are `r, -r, z, y` with
`‖z‖ < |r| < ‖y‖`, then the limiting spectrum of `Q(z) / z²` contains a nonreal point.

On the real axis the squared-modulus difference of the branches through `r` and `-r` has
derivative `8 q₃ r⁵ / (D₊ D₋)`, where `D_± = Q'(±r) ∓ 2xr`, because `D₊ + D₋ = 4 q₃ r²`. -/
theorem exists_im_ne_zero_mem_bandedLimitSet_of_opposite (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x r : ℝ) (z y : ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (r : ℂ)) * (X - C (-(r : ℂ))) * (X - C z) * (X - C y)))
    (hz : ‖z‖ < |r|) (hy : |r| < ‖y‖) (h3 : Q.coeff 3 ≠ 0) :
    ∃ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im ≠ 0 := by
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
  rw [hP, coeff_map, Complex.ofRealHom_eq_coe] at c0 c3
  -- distinct nonzero roots
  have hrn : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hrn' : ‖-(r : ℂ)‖ = |r| := by rw [norm_neg, hrn]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hz
    linarith [norm_nonneg z]
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hrm : (r : ℂ) ≠ -(r : ℂ) := fun h => hr0' (by linear_combination h / 2)
  have hrz : (r : ℂ) ≠ z := fun h => by rw [← h, hrn] at hz; exact lt_irrefl _ hz
  have hry : (r : ℂ) ≠ y := fun h => by rw [← h, hrn] at hy; exact lt_irrefl _ hy
  have hmz : -(r : ℂ) ≠ z := fun h => by rw [← h, hrn'] at hz; exact lt_irrefl _ hz
  have hmy : -(r : ℂ) ≠ y := fun h => by rw [← h, hrn'] at hy; exact lt_irrefl _ hy
  have hzy : z ≠ y := fun h => by rw [h] at hz; linarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hQ0
    exact_mod_cast (by rw [c0]; ring : (Q.coeff 0 : ℂ) = 0)
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; linarith [abs_nonneg r]
  -- root branches with persistent gaps
  set w : Fin 4 → ℂ := ![(r : ℂ), -(r : ℂ), z, y] with hwdef
  have hfw : P - C (x : ℂ) * X ^ 2 = C a * ∏ i, (X - C (w i)) := by
    rw [hf, Fin.prod_univ_four]
    rfl
  have hwinj : Function.Injective w := injective_vec4 hrm hrz hry hmz hmy hzy
  have hw0 (i : Fin 4) : w i ≠ 0 := by
    fin_cases i
    exacts [hr0', neg_ne_zero.2 hr0', hz0, hy0]
  obtain ⟨G, V0, hV0, hc, hGx, hinj, hroots, hd⟩ :=
    exists_root_branches P hPN x w hwinj hw0 hfw
  have k (i : Fin 4) : ContinuousAt (fun t => ‖G i t‖) x :=
    ContinuousAt.norm ((hc i).continuousAt hV0)
  have hgap : ∀ᶠ t in 𝓝 (x : ℂ), ‖G 2 t‖ < ‖G 0 t‖ ∧ ‖G 2 t‖ < ‖G 1 t‖ ∧
      ‖G 0 t‖ < ‖G 3 t‖ ∧ ‖G 1 t‖ < ‖G 3 t‖ := by
    refine (ContinuousAt.eventually_lt (k 2) (k 0) ?_).and
      ((ContinuousAt.eventually_lt (k 2) (k 1) ?_).and
      ((ContinuousAt.eventually_lt (k 0) (k 3) ?_).and
      (ContinuousAt.eventually_lt (k 1) (k 3) ?_))) <;>
      simpa [hGx, hwdef, hrn, hrn'] using by assumption
  set V := V0 ∩ {t | ‖G 2 t‖ < ‖G 0 t‖ ∧ ‖G 2 t‖ < ‖G 1 t‖ ∧
      ‖G 0 t‖ < ‖G 3 t‖ ∧ ‖G 1 t‖ < ‖G 3 t‖} with hVdef
  have hV : V ∈ 𝓝 (x : ℂ) := inter_mem hV0 hgap
  -- the comparison function and central ties
  set Φ : ℂ → ℝ := fun t => ‖G 0 t‖ - ‖G 1 t‖ with hΦdef
  have hΦc : ContinuousOn Φ V := ContinuousOn.sub
    (ContinuousOn.norm ((hc 0).mono Set.inter_subset_left))
    (ContinuousOn.norm ((hc 1).mono Set.inter_subset_left))
  have htie {t : ℂ} (ht : t ∈ V) (h0 : Φ t = 0) : t ∈ bandedLimitSet P 2 := by
    obtain ⟨ht0, h20, h21, h03, h13⟩ := ht
    have he : ‖G 0 t‖ = ‖G 1 t‖ := sub_eq_zero.1 h0
    refine mem_bandedLimitSet_of_roots P hPN hP0 t (fun i => G i t) (hinj t ht0)
      (hroots t ht0) ‖G 0 t‖ ?_ ?_ <;>
      intro i j hi hj <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj ⊢ <;>
      (exfalso; linarith)
  -- the derivative on the real axis
  set f : ℝ → ℝ := fun s => ‖G 0 s‖ ^ 2 - ‖G 1 s‖ ^ 2 with hfdef
  have hfd := HasDerivAt.sub (HasDerivAt.norm_sq (HasDerivAt.comp_ofReal (hd 0)))
    (HasDerivAt.norm_sq (HasDerivAt.comp_ofReal (hd 1)))
  set m : ℝ := -Q.coeff 0 / r ^ 2 with hmdef
  have hzy' : a * (z * y) = (m : ℂ) := by
    rw [hmdef]
    push_cast
    field_simp
    linear_combination c0
  have hs' : a * (z + y) = -(Q.coeff 3 : ℂ) := by linear_combination c3
  set Dp : ℝ := 2 * r * (Q.coeff 4 * r ^ 2 + Q.coeff 3 * r + m) with hDp
  set Dm : ℝ := -(2 * r * (Q.coeff 4 * r ^ 2 - Q.coeff 3 * r + m)) with hDm
  have eDp : P.derivative.eval (r : ℂ) - 2 * x * r = (Dp : ℂ) := by
    rw [eval_derivative_of_factor4 P x a _ _ _ _ _ hf, hDp]
    push_cast
    rw [← ha4]
    linear_combination (2 * (r : ℂ)) * hzy' - (2 * (r : ℂ) ^ 2) * hs'
  have eDm : P.derivative.eval (-(r : ℂ)) - 2 * x * -(r : ℂ) = (Dm : ℂ) := by
    rw [eval_derivative_of_factor4 P x a _ _ _ _ _ hf, hDm]
    push_cast
    rw [← ha4]
    linear_combination (-2 * (r : ℂ)) * hzy' - (2 * (r : ℂ) ^ 2) * hs'
  have hDp0 : Dp ≠ 0 := by
    have h := eval_derivative_of_factor4 P x a _ _ _ _ (r : ℂ) hf
    rw [eDp] at h
    intro h0
    rw [h0, Complex.ofReal_zero] at h
    have : a * ((r - -r) * (r - z) * (r - y)) = 0 := by linear_combination -h
    exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hrm) (sub_ne_zero.2 hrz))
      (sub_ne_zero.2 hry)) this
  have hDm0 : Dm ≠ 0 := by
    have h := eval_derivative_of_factor4 P x a _ _ _ _ (-(r : ℂ)) hf
    rw [eDm] at h
    intro h0
    rw [h0, Complex.ofReal_zero] at h
    have : a * ((-r - r) * (-r - z) * (-r - y)) = 0 := by linear_combination -h
    exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hrm.symm)
      (sub_ne_zero.2 hmz)) (sub_ne_zero.2 hmy)) this
  set f' : ℝ := 2 * (r ^ 2 / Dp * r) - 2 * (r ^ 2 / Dm * -r) with hf'def
  have hfd' : HasDerivAt f f' x := by
    convert hfd using 1
    have e0 : G 0 x = r := hGx 0
    have e1 : G 1 x = -r := hGx 1
    have d0 : w 0 = r := rfl
    have d1 : w 1 = -r := rfl
    rw [Complex.inner, Complex.inner, e0, e1, d0, d1, eDp, eDm]
    have e2 : (r : ℂ) ^ 2 / (Dp : ℂ) * conj (r : ℂ) = ((r ^ 2 / Dp * r : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]
      push_cast
      ring
    have e3 : (-(r : ℂ)) ^ 2 / (Dm : ℂ) * conj (-(r : ℂ)) = ((r ^ 2 / Dm * -r : ℝ) : ℂ) := by
      rw [map_neg, Complex.conj_ofReal]
      push_cast
      ring
    rw [e2, e3, Complex.ofReal_re, Complex.ofReal_re]
  have hf'0 : f' ≠ 0 := by
    have hsum : Dp + Dm = 4 * Q.coeff 3 * r ^ 2 := by
      rw [hDp, hDm]
      ring
    have hform : f' = 2 * r ^ 3 * (Dp + Dm) / (Dp * Dm) := by
      rw [hf'def]
      field_simp
      ring
    rw [hform, hsum]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr0))
      (mul_ne_zero (mul_ne_zero four_ne_zero h3) (pow_ne_zero 2 hr0))) (mul_ne_zero hDp0 hDm0)
  have hfx : f x = 0 := by
    rw [hfdef]
    simp only [hGx, hwdef, Matrix.cons_val, hrn, hrn', sub_self]
  obtain ⟨t, htV, him, hΦt⟩ := exists_im_ne_zero_of_hasDerivAt hV hΦc
    (c := fun s : ℝ => ‖G 0 s‖ + ‖G 1 s‖) (fun s _ => by rw [hfdef, hΦdef]; ring)
    (fun s => add_nonneg (norm_nonneg _) (norm_nonneg _)) hfd' hfx hf'0
  exact ⟨t, htie htV hΦt, him⟩

/-- **Lemma 7, simple real central roots, under a real limit.** In the situation of
`exists_im_ne_zero_mem_bandedLimitSet_of_opposite`, a real limiting spectrum forces the symbol
to be symmetrizable: `Q.coeff 0 = ρ⁴ Q.coeff 4` and `Q.coeff 1 = ρ² Q.coeff 3` for some
`ρ > 0`. The anti-reciprocal alternative is excluded by
`exists_im_ne_zero_mem_bandedLimitSet`. -/
theorem symmetrizable_of_opposite (Q : ℝ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (x r : ℝ) (z y : ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (r : ℂ)) * (X - C (-(r : ℂ))) * (X - C z) * (X - C y)))
    (hz : ‖z‖ < |r|) (hy : |r| < ‖y‖)
    (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3 := by
  have h3 : Q.coeff 3 = 0 := by
    by_contra h
    obtain ⟨t, ht, him⟩ := exists_im_ne_zero_mem_bandedLimitSet_of_opposite Q hN hQ0 x r z y hf
      hz hy h
    exact him (hreal t ht)
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have ha4 : (Q.map Complex.ofRealHom).leadingCoeff = (Q.coeff 4 : ℂ) := by
    rw [leadingCoeff_map, leadingCoeff, hN]
    rfl
  obtain ⟨-, c1, c3⟩ := coeff_of_factor4 _ x _ _ _ _ _ hf
  rw [coeff_map, Complex.ofRealHom_eq_coe, ha4] at c1 c3
  have h1 : Q.coeff 1 = 0 := by
    have : (Q.coeff 1 : ℂ) = 0 := by
      rw [h3, Complex.ofReal_zero] at c3
      linear_combination c1 + (r : ℂ) ^ 2 * c3
    exact_mod_cast this
  have hq : Q.coeff 0 / Q.coeff 4 ≠ 0 := div_ne_zero hQ0 hq4
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · exfalso
    set ρ := Real.sqrt (Real.sqrt (-(Q.coeff 0 / Q.coeff 4))) with hρ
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
    exact ⟨ρ, hρ0, by rw [hρ4]; field_simp, by rw [h1, h3]; ring⟩

/-- **No central tie from distinct moduli.** If `Q - t X²` has four roots `g i` of pairwise
distinct moduli, then `t` is not in the limiting spectrum. -/
theorem not_mem_bandedLimitSet_of_roots (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ : Q.coeff 0 ≠ 0) (t : ℂ) (g : Fin 4 → ℂ) (hroot : ∀ i, Q.eval (g i) = t * g i ^ 2)
    (hmod : Function.Injective fun i => ‖g i‖) : t ∉ bandedLimitSet Q 2 := by
  have hg : Function.Injective g := fun i j h => hmod (by simp only [h])
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) Q hN two_pos t
  obtain ⟨e, he⟩ := exists_equiv_of_roots Q hN t g hg hroot w hf
  rw [mem_bandedLimitSet_two_iff Q hN hQ t w hf hmono]
  intro h12
  have h : ‖g (e.symm 1)‖ = ‖g (e.symm 2)‖ := by
    rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
    exact h12
  exact absurd (e.symm.injective (hmod h)) (by decide)

/-- On the real axis, `Q.map ofReal` evaluates as `Q`. -/
private theorem eval_ofReal (Q : ℝ[X]) (z : ℝ) :
    (Q.map Complex.ofRealHom).eval (z : ℂ) = ((Q.eval z : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_hom Complex.ofRealHom z

/-- Bounds on a continuous function near a point where it does not vanish. -/
private theorem exists_near_bounds {W : ℝ → ℝ} (hW : Continuous W) {R : ℝ} (hWR : W R ≠ 0) :
    ∃ δ₁ > 0, ∀ z, |z - R| ≤ δ₁ → W R ^ 2 / 2 ≤ W R * W z ∧ W R * W z ≤ 3 * W R ^ 2 / 2 := by
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ := Metric.continuous_iff.1 hW R (|W R| / 2) (by positivity)
  refine ⟨δ₁ / 2, half_pos hδ₁, fun z hz => ?_⟩
  have h := hδ₁W z (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h
  have h2 : |W R * (W z - W R)| ≤ W R ^ 2 / 2 := by
    rw [abs_mul, ← sq_abs (W R)]
    nlinarith [abs_nonneg (W R)]
  have h4 := abs_le.1 h2
  constructor <;> linarith [h4.1, h4.2]

/-- **Splitting of a double real root.** If `F z - x z² = q (z - R)² W z` on the real line,
with `q, R, W R ≠ 0`, then on one side of `x` the double root `R` of `F - x z²` splits into two
real roots `z₁ < R < z₂` of `F - t z²` within `δ₀` of `R`. Their distance to `R` dominates
`C |t - x|`. -/
private theorem exists_split_roots {F W : ℝ → ℝ} (hF : Continuous F) (hW : Continuous W)
    {x R q : ℝ} (hq : q ≠ 0) (hR : R ≠ 0) (hWR : W R ≠ 0)
    (hFW : ∀ z, F z - x * z ^ 2 = q * (z - R) ^ 2 * W z) {δ₀ C : ℝ} (hδ₀ : 0 < δ₀)
    (hδR : δ₀ ≤ |R| / 2) (hC : 0 < C) :
    ∃ η₀ > 0, ∃ σ : ℝ, |σ| = 1 ∧ ∀ η, 0 < η → η < η₀ → ∃ z₁ z₂ : ℝ, z₁ < R ∧ R < z₂ ∧
      |z₁ - R| ≤ δ₀ ∧ |z₂ - R| ≤ δ₀ ∧ F z₁ = (x + σ * η) * z₁ ^ 2 ∧
      F z₂ = (x + σ * η) * z₂ ^ 2 ∧ (C * η) ^ 2 < (z₁ - R) ^ 2 ∧ (C * η) ^ 2 < (z₂ - R) ^ 2 := by
  obtain ⟨δ₁, hδ₁, hnear⟩ := exists_near_bounds hW hWR
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₀ δ₁ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hδ₀ hδ₁
  have hδδ₀ : δ ≤ δ₀ := by rw [hδ]; exact min_le_left _ _
  have hδδ₁ : δ ≤ δ₁ := by rw [hδ]; exact min_le_right _ _
  obtain ⟨M, hM⟩ : ∃ M, M = |q| * |W R| := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact mul_pos (abs_pos.2 hq) (abs_pos.2 hWR)
  have hM2 : M ^ 2 = q ^ 2 * W R ^ 2 := by rw [hM, mul_pow, sq_abs, sq_abs]
  have hR' : 0 < |R| := abs_pos.2 hR
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = q * W R := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact mul_ne_zero hq hWR
  have hκabs : |κ| = M := by rw [hκ, abs_mul, hM]
  refine ⟨min (M * δ ^ 2 / (2 * (|R| + δ) ^ 2)) (R ^ 2 / (6 * M * C ^ 2)), by positivity,
    κ / |κ|, by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hκ0)], fun η hη hηη₀ => ?_⟩
  have hη3 : η * (2 * (|R| + δ) ^ 2) < M * δ ^ 2 :=
    (lt_div_iff₀ (by positivity)).1 (hηη₀.trans_le (min_le_left _ _))
  have hη4 : η * (6 * M * C ^ 2) < R ^ 2 :=
    (lt_div_iff₀ (by positivity)).1 (hηη₀.trans_le (min_le_right _ _))
  have hκh : κ * (κ / |κ| * η) = M * η := by
    rw [← hκabs]
    field_simp
    rw [← sq_abs, sq]
  -- the scaled equation
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun z => κ * (F z - (x + κ / |κ| * η) * z ^ 2) :=
    ⟨_, rfl⟩
  have hψeq (z : ℝ) : ψ z = q ^ 2 * (W R * W z) * (z - R) ^ 2 - M * η * z ^ 2 := by
    rw [hψ]
    change κ * (F z - (x + κ / |κ| * η) * z ^ 2) = _
    rw [show F z - (x + κ / |κ| * η) * z ^ 2 = (F z - x * z ^ 2) - κ / |κ| * η * z ^ 2 by ring,
      hFW, mul_sub, ← mul_assoc κ (κ / |κ| * η), hκh, hκ]
    ring
  have hψc : Continuous ψ := by
    rw [hψ]
    exact continuous_const.mul (hF.sub (continuous_const.mul (continuous_pow 2)))
  have hψR : ψ R < 0 := by
    rw [hψeq, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub]
    have : 0 < M * η * R ^ 2 := by positivity
    linarith
  have hψpos {z : ℝ} (hz : |z - R| = δ) : 0 < ψ z := by
    rw [hψeq]
    have hW := (hnear z (hz.le.trans hδδ₁)).1
    have hz2 : z ^ 2 ≤ (|R| + δ) ^ 2 := by
      have : |z| ≤ |R| + δ := by
        have := abs_sub_abs_le_abs_sub z R
        linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg z) this 2
    have hzR : (z - R) ^ 2 = δ ^ 2 := by rw [← sq_abs, hz]
    rw [hzR]
    have h1 : M * η * z ^ 2 ≤ M * η * (|R| + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hz2 (by positivity)
    have h4 : M * (η * (2 * (|R| + δ) ^ 2)) < M * (M * δ ^ 2) := mul_lt_mul_of_pos_left hη3 hM0
    have h5 : q ^ 2 * (W R ^ 2 / 2) * δ ^ 2 ≤ q ^ 2 * (W R * W z) * δ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (sq_nonneg _)) (sq_nonneg δ)
    have h6 : q ^ 2 * (W R ^ 2 / 2) * δ ^ 2 = M * (M * δ ^ 2) / 2 := by
      rw [show M * (M * δ ^ 2) / 2 = M ^ 2 * δ ^ 2 / 2 by ring, hM2]
      ring
    linarith
  have hlow {z : ℝ} (hzδ : |z - R| ≤ δ) (hz : ψ z = 0) : (C * η) ^ 2 < (z - R) ^ 2 := by
    rw [hψeq] at hz
    have hW := (hnear z (hzδ.trans hδδ₁)).2
    have hzz : R ^ 2 / 4 ≤ z ^ 2 := by
      have : |R| / 2 ≤ |z| := by
        have := abs_sub_abs_le_abs_sub R z
        rw [abs_sub_comm] at this
        linarith
      rw [← sq_abs z, ← sq_abs R]
      nlinarith [abs_nonneg R]
    have h1 : q ^ 2 * (W R * W z) ≤ 3 * M ^ 2 / 2 := by
      rw [hM2]
      nlinarith [sq_nonneg q]
    have e1 : M * η * (R ^ 2 / 4) ≤ M * η * z ^ 2 :=
      mul_le_mul_of_nonneg_left hzz (by positivity)
    have e2 : q ^ 2 * (W R * W z) * (z - R) ^ 2 ≤ 3 * M ^ 2 / 2 * (z - R) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have e3 : η * R ^ 2 ≤ 6 * M * (z - R) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < M / 4)
      calc M / 4 * (η * R ^ 2) = M * η * (R ^ 2 / 4) := by ring
        _ ≤ 3 * M ^ 2 / 2 * (z - R) ^ 2 := by linarith
        _ = M / 4 * (6 * M * (z - R) ^ 2) := by ring
    have e4 : 6 * M * (C * η) ^ 2 < η * R ^ 2 :=
      calc 6 * M * (C * η) ^ 2 = η * (η * (6 * M * C ^ 2)) := by ring
        _ < η * R ^ 2 := mul_lt_mul_of_pos_left hη4 hη
    exact lt_of_mul_lt_mul_left (by linarith : 6 * M * (C * η) ^ 2 < 6 * M * (z - R) ^ 2)
      (by positivity : 0 ≤ 6 * M)
  have hroot {z : ℝ} (hz : ψ z = 0) : F z = (x + κ / |κ| * η) * z ^ 2 := by
    rw [hψ] at hz
    linarith [(mul_eq_zero.1 hz).resolve_left hκ0]
  obtain ⟨z₂, hz₂, hψz₂⟩ : ∃ z ∈ Set.Icc R (R + δ), ψ z = 0 :=
    intermediate_value_Icc (by linarith) hψc.continuousOn
      ⟨hψR.le, (hψpos (by rw [add_sub_cancel_left, abs_of_pos hδ0])).le⟩
  obtain ⟨z₁, hz₁, hψz₁⟩ : ∃ z ∈ Set.Icc (R - δ) R, ψ z = 0 :=
    intermediate_value_Icc' (by linarith) hψc.continuousOn
      ⟨hψR.le, (hψpos (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0])).le⟩
  have hz₂R : R < z₂ := lt_of_le_of_ne hz₂.1 fun h => by rw [← h] at hψz₂; linarith
  have hz₁R : z₁ < R := lt_of_le_of_ne hz₁.2 fun h => by rw [h] at hψz₁; linarith
  have hz₁δ : |z₁ - R| ≤ δ := abs_le.2 ⟨by linarith [hz₁.1], by linarith⟩
  have hz₂δ : |z₂ - R| ≤ δ := abs_le.2 ⟨by linarith, by linarith [hz₂.2]⟩
  exact ⟨z₁, z₂, hz₁R, hz₂R, hz₁δ.trans hδδ₀, hz₂δ.trans hδδ₀, hroot hψz₁, hroot hψz₂,
    hlow hz₁δ hψz₁, hlow hz₂δ hψz₂⟩

/-- Moduli bookkeeping for `exists_not_mem_bandedLimitSet_of_double`. -/
private theorem injective_moduli_of_split {R z₁ z₂ δ ε' : ℝ} {s₁ s₂ S₁ S₂ : ℂ} (hR : R ≠ 0)
    (hz₁ : z₁ < R) (hz₂ : R < z₂) (hδR : δ ≤ |R| / 2) (hz₁δ : |z₁ - R| ≤ δ)
    (hz₂δ : |z₂ - R| ≤ δ) (hlow₁ : ε' ^ 2 < (z₁ - R) ^ 2) (hlow₂ : ε' ^ 2 < (z₂ - R) ^ 2)
    (hS₁ : |‖S₁‖ - ‖s₁‖| ≤ ε') (hS₂ : |‖S₂‖ - ‖s₂‖| ≤ ε')
    (hg₁ : ‖s₁‖ ≠ |R| → δ + ε' < |(‖s₁‖ - |R|)|) (hg₂ : ‖s₂‖ ≠ |R| → δ + ε' < |(‖s₂‖ - |R|)|)
    (h₁₂ : 2 * ε' < |‖s₁‖ - ‖s₂‖|) :
    Function.Injective ![|z₁|, |z₂|, ‖S₁‖, ‖S₂‖] := by
  have hε' : 0 ≤ ε' := (abs_nonneg _).trans hS₁
  have hsame {z : ℝ} (hzδ : |z - R| ≤ δ) : |(|z| - |R|)| = |z - R| := by
    have h := abs_le.1 hzδ
    rcases lt_or_gt_of_ne hR with hR | hR
    · rw [abs_of_neg hR, abs_of_neg (by linarith [abs_of_neg hR] : z < 0)]
      rw [show -z - -R = -(z - R) by ring, abs_neg]
    · rw [abs_of_pos hR, abs_of_pos (by linarith [abs_of_pos hR] : 0 < z)]
  have hSz {s S : ℂ} (hSs : |‖S‖ - ‖s‖| ≤ ε') (hg : ‖s‖ ≠ |R| → δ + ε' < |(‖s‖ - |R|)|)
      {z : ℝ} (hzδ : |z - R| ≤ δ) (hlow : ε' ^ 2 < (z - R) ^ 2) : |z| ≠ ‖S‖ := by
    intro hSz
    have hzR := hsame hzδ
    have htri : |(‖s‖ - |R|)| ≤ |‖S‖ - ‖s‖| + |(|z| - |R|)| := by
      rw [← hSz]
      calc |(‖s‖ - |R|)| = |-(|z| - ‖s‖) + (|z| - |R|)| := by ring_nf
        _ ≤ |-(|z| - ‖s‖)| + |(|z| - |R|)| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    by_cases hs : ‖s‖ = |R|
    · rw [hs, ← hSz, hzR] at hSs
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hSs 2
      rw [sq_abs] at h3
      linarith
    · have := hg hs
      rw [hzR] at htri
      linarith
  have hd₁₂ : |z₁| ≠ |z₂| := by
    rcases lt_or_gt_of_ne hR with hR' | hR'
    · rw [abs_of_neg (by linarith [abs_of_neg hR', abs_le.1 hz₁δ] : z₁ < 0),
        abs_of_neg (by linarith [abs_of_neg hR', abs_le.1 hz₂δ] : z₂ < 0)]
      intro h
      linarith
    · rw [abs_of_pos (by linarith [abs_of_pos hR', abs_le.1 hz₁δ] : 0 < z₁),
        abs_of_pos (by linarith [abs_of_pos hR', abs_le.1 hz₂δ] : 0 < z₂)]
      intro h
      linarith
  have hS₁₂ : ‖S₁‖ ≠ ‖S₂‖ := by
    intro h
    have h2 : |‖s₁‖ - ‖s₂‖| ≤ |‖S₁‖ - ‖s₁‖| + |‖S₂‖ - ‖s₂‖| := by
      calc |‖s₁‖ - ‖s₂‖| = |-(‖S₁‖ - ‖s₁‖) + (‖S₂‖ - ‖s₂‖)| := by rw [h]; ring_nf
        _ ≤ |-(‖S₁‖ - ‖s₁‖)| + |‖S₂‖ - ‖s₂‖| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    linarith
  exact injective_vec4 hd₁₂ (hSz hS₁ hg₁ hz₁δ hlow₁) (hSz hS₂ hg₂ hz₁δ hlow₁)
    (hSz hS₁ hg₁ hz₂δ hlow₂) (hSz hS₂ hg₂ hz₂δ hlow₂) hS₁₂

/-- The real cofactor of a real double root. -/
private theorem exists_real_cofactor (Q : ℝ[X]) (hN : Q.natDegree = 4) (x R : ℝ) (s₁ s₂ : ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C s₁) * (X - C s₂)))
    (hR : R ≠ 0) (h₁ : s₁ ≠ R) (h₂ : s₂ ≠ R) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W R ≠ 0 ∧
      ∀ z : ℝ, Q.eval z - x * z ^ 2 = Q.coeff 4 * (z - R) ^ 2 * W z := by
  have hQne : Q ≠ 0 := by rintro rfl; simp at hN
  have hq4 : Q.coeff 4 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hQne
    rwa [leadingCoeff, hN] at this
  have ha4 : (Q.map Complex.ofRealHom).leadingCoeff = (Q.coeff 4 : ℂ) := by
    rw [leadingCoeff_map, leadingCoeff, hN]
    rfl
  obtain ⟨c0, -, c3⟩ := coeff_of_factor4 _ x _ _ _ _ _ hf
  rw [coeff_map, Complex.ofRealHom_eq_coe, ha4] at c0 c3
  have hq4' : (Q.coeff 4 : ℂ) ≠ 0 := by exact_mod_cast hq4
  have hR0' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -(Q.coeff 3 / Q.coeff 4) - 2 * R := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : ℝ, π = Q.coeff 0 / (Q.coeff 4 * R ^ 2) := ⟨_, rfl⟩
  have hσc : s₁ + s₂ = (σ : ℂ) := by
    rw [hσ]
    push_cast
    field_simp
    linear_combination c3
  have hπc : s₁ * s₂ = (π : ℂ) := by
    rw [hπ]
    push_cast
    field_simp
    linear_combination -c0
  have hWc (z : ℂ) : (z - s₁) * (z - s₂) = z ^ 2 - σ * z + π := by
    linear_combination (-z) * hσc + hπc
  refine ⟨fun z => z ^ 2 - σ * z + π, by fun_prop, fun h => ?_, fun z => ?_⟩
  · have : ((R : ℂ) - s₁) * (R - s₂) = 0 := by rw [hWc]; exact_mod_cast h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h₁ (sub_eq_zero.1 h').symm
    · exact h₂ (sub_eq_zero.1 h').symm
  · have h := congrArg (eval (z : ℂ)) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, ha4] at h
    rw [eval_ofReal, show ((z : ℂ) - R) * (z - R) * (z - s₁) * (z - s₂) =
      (z - R) ^ 2 * ((z - s₁) * (z - s₂)) by ring, hWc] at h
    exact_mod_cast (by push_cast; linear_combination h :
      ((Q.eval z - x * z ^ 2 : ℝ) : ℂ) = ((Q.coeff 4 * (z - R) ^ 2 * (z ^ 2 - σ * z + π) : ℝ) : ℂ))

/-- **Lemma 7, double real roots.** Let `Q` be a real quartic with `Q(0) ≠ 0`, and suppose that
at a real parameter `x` the roots of `Q - x X²` are `R, R, s₁, s₂` with `R` real,
`s₁, s₂ ≠ R` and `‖s₁‖ ≠ ‖s₂‖`. Then real parameters arbitrarily close to `x` lie outside the
limiting spectrum, so `x` is not an interior point of it.

On the side of `x` where the double root splits into two real roots `z₁ < R < z₂`, all four
moduli are distinct: the distance of `zⱼ` to `R` is of order `|t - x|^(1/2)`, while the simple
roots move by `O(|t - x|)`. This covers a third root `-R` of the same modulus. -/
theorem exists_not_mem_bandedLimitSet_of_double (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (x R : ℝ) (s₁ s₂ : ℂ)
    (hf : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (Q.map Complex.ofRealHom).leadingCoeff *
        ((X - C (R : ℂ)) * (X - C (R : ℂ)) * (X - C s₁) * (X - C s₂)))
    (h₁ : s₁ ≠ R) (h₂ : s₂ ≠ R) (h₁₂ : ‖s₁‖ ≠ ‖s₂‖) :
    ∀ ε > 0, ∃ t : ℝ, |t - x| < ε ∧
      (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2 := by
  intro ε hε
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
  obtain ⟨c0, -, -⟩ := coeff_of_factor4 P x a _ _ _ _ hf
  rw [hP, coeff_map, Complex.ofRealHom_eq_coe] at c0
  have hev (z : ℂ) :
      P.eval z - x * z ^ 2 = a * ((z - R) * (z - R) * (z - s₁) * (z - s₂)) := by
    simpa using congrArg (eval z) hf
  have hR0 : R ≠ 0 := by
    rintro rfl
    apply hQ0
    exact_mod_cast (by rw [c0]; push_cast; ring : (Q.coeff 0 : ℂ) = 0)
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    apply hQ0
    exact_mod_cast (by rw [c0]; ring : (Q.coeff 0 : ℂ) = 0)
  have hs₂0 : s₂ ≠ 0 := by
    rintro rfl
    apply hQ0
    exact_mod_cast (by rw [c0]; ring : (Q.coeff 0 : ℂ) = 0)
  have hs₁₂ : s₁ ≠ s₂ := fun h => h₁₂ (by rw [h])
  -- branches through the simple roots and their Lipschitz bounds
  have hD₁ : P.derivative.eval s₁ - 2 * x * s₁ = a * ((s₁ - R) * (s₁ - R) * (s₁ - s₂)) := by
    rw [eval_derivative_of_factor4 P x a _ _ _ _ _ hf]
    ring
  have hD₂ : P.derivative.eval s₂ - 2 * x * s₂ = a * ((s₂ - R) * (s₂ - R) * (s₂ - s₁)) := by
    rw [eval_derivative_of_factor4 P x a _ _ _ _ _ hf]
    ring
  obtain ⟨S₁, U₁, hU₁, hS₁, -, hr₁, hd₁⟩ := exists_root_branch P (x := (x : ℂ)) hs₁0
    (by linear_combination hev s₁) (by
      rw [hD₁]
      exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₁))
        (sub_ne_zero.2 hs₁₂)))
  obtain ⟨S₂, U₂, hU₂, hS₂, -, hr₂, hd₂⟩ := exists_root_branch P (x := (x : ℂ)) hs₂0
    (by linear_combination hev s₂) (by
      rw [hD₂]
      exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h₂) (sub_ne_zero.2 h₂))
        (sub_ne_zero.2 hs₁₂.symm)))
  obtain ⟨C₁, hC₁⟩ := (HasDerivAt.isBigO_sub hd₁).bound
  obtain ⟨C₂, hC₂⟩ := (HasDerivAt.isBigO_sub hd₂).bound
  obtain ⟨C, hC⟩ : ∃ C, C = max (max C₁ C₂) 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCC₁ : C₁ ≤ C := by rw [hC]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCC₂ : C₂ ≤ C := by rw [hC]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨ρ₀, hρ₀, hρ₀N⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hU₁ hU₂) (hC₁.and hC₂))
  -- the split real roots
  obtain ⟨W, hWc, hWR, hreal⟩ := exists_real_cofactor Q hN x R s₁ s₂ hf hR0 h₁ h₂
  obtain ⟨D₁, hD₁def⟩ : ∃ D, D = if ‖s₁‖ = |R| then 1 else |(‖s₁‖ - |R|)| := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂def⟩ : ∃ D, D = if ‖s₂‖ = |R| then 1 else |(‖s₂‖ - |R|)| := ⟨_, rfl⟩
  have hDpos {s : ℂ} {D : ℝ} (hD : D = if ‖s‖ = |R| then 1 else |(‖s‖ - |R|)|) : 0 < D := by
    rw [hD]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 h)
  have hD₁0 := hDpos hD₁def
  have hD₂0 := hDpos hD₂def
  have hR' : 0 < |R| := abs_pos.2 hR0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (|R| / 2) (min (D₁ / 2) (D₂ / 2)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδR : δ ≤ |R| / 2 := by rw [hδ]; exact min_le_left _ _
  have hδD₁ : δ ≤ D₁ / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδD₂ : δ ≤ D₂ / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η₀, hη₀, sg, hsg, hsplit⟩ := exists_split_roots (F := fun z => Q.eval z)
    (Polynomial.continuous Q) hWc hq4 hR0 hWR hreal hδ0 hδR hC0
  -- choice of the offset
  have ev (b : ℝ) (hb : 0 < b) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < b :=
    nhdsWithin_le_nhds (eventually_lt_nhds hb)
  have hgap : 0 < |‖s₁‖ - ‖s₂‖| := abs_pos.2 (sub_ne_zero.2 h₁₂)
  have hev' := ((eventually_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioi (0 : ℝ)).and
    (ev ε hε)).and ((ev ρ₀ hρ₀).and ((ev η₀ hη₀).and ((ev (D₁ / (2 * C)) (by positivity)).and
    ((ev (D₂ / (2 * C)) (by positivity)).and (ev (|‖s₁‖ - ‖s₂‖| / (2 * C))
    (by positivity))))))
  obtain ⟨η, ⟨hη0, hηε⟩, hηρ, hηη₀, hη₁, hη₂, hη₁₂⟩ := hev'.exists
  have hη0 : (0 : ℝ) < η := hη0
  obtain ⟨z₁, z₂, hz₁, hz₂, hz₁δ, hz₂δ, hr₁z, hr₂z, hlow₁, hlow₂⟩ := hsplit η hη0 hηη₀
  have hCη {D : ℝ} (hD : η < D / (2 * C)) : C * η < D / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hD
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = x + sg * η := ⟨_, rfl⟩
  have htx : |t - x| = η := by rw [ht, add_sub_cancel_left, abs_mul, hsg, one_mul, abs_of_pos hη0]
  have hnt : ‖(t : ℂ) - x‖ = η := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, htx]
  have htN : (t : ℂ) ∈ ball (x : ℂ) ρ₀ := by
    rw [mem_ball, Complex.dist_eq, hnt]
    exact hηρ
  obtain ⟨⟨htU₁, htU₂⟩, hb₁, hb₂⟩ := hρ₀N htN
  have hS₁t : |‖S₁ t‖ - ‖s₁‖| ≤ C * η := by
    have h : ‖S₁ t - s₁‖ ≤ C₁ * η := by
      have h := hb₁
      rwa [hS₁, hnt] at h
    exact (abs_norm_sub_norm_le _ _).trans (h.trans (mul_le_mul_of_nonneg_right hCC₁ hη0.le))
  have hS₂t : |‖S₂ t‖ - ‖s₂‖| ≤ C * η := by
    have h : ‖S₂ t - s₂‖ ≤ C₂ * η := by
      have h := hb₂
      rwa [hS₂, hnt] at h
    exact (abs_norm_sub_norm_le _ _).trans (h.trans (mul_le_mul_of_nonneg_right hCC₂ hη0.le))
  have hg {s : ℂ} {D : ℝ} (hD : D = if ‖s‖ = |R| then 1 else |(‖s‖ - |R|)|) (hδD : δ ≤ D / 2)
      (hηD : η < D / (2 * C)) : ‖s‖ ≠ |R| → δ + C * η < |(‖s‖ - |R|)| := by
    intro hs
    simp only [hs, ↓reduceIte] at hD
    have := hCη hηD
    rw [← hD]
    linarith
  refine ⟨t, htx ▸ hηε, ?_⟩
  refine not_mem_bandedLimitSet_of_roots P hPN hP0 t ![(z₁ : ℂ), (z₂ : ℂ), S₁ t, S₂ t] ?_ ?_
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hP, eval_ofReal, show Q.eval z₁ = (x + sg * η) * z₁ ^ 2 from hr₁z, ← ht]
      push_cast
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hP, eval_ofReal, show Q.eval z₂ = (x + sg * η) * z₂ ^ 2 from hr₂z, ← ht]
      push_cast
      ring
    · exact hr₁ t htU₁
    · exact hr₂ t htU₂
  · have hfun : (fun i => ‖![(z₁ : ℂ), (z₂ : ℂ), S₁ t, S₂ t] i‖) =
        ![|z₁|, |z₂|, ‖S₁ t‖, ‖S₂ t‖] := by
      ext i
      fin_cases i <;> simp [Complex.norm_real]
    rw [hfun]
    exact injective_moduli_of_split hR0 hz₁ hz₂ hδR hz₁δ hz₂δ hlow₁ hlow₂ hS₁t hS₂t
      (hg hD₁def hδD₁ hη₁) (hg hD₂def hδD₂ hη₂) (by linarith [hCη hη₁₂])

end RealRooted.Toeplitz
