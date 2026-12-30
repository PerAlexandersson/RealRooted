/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.EndpointWeight
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.IntervalDifferential.DiagonalSteps
import RealRooted.IntervalDifferential.LinearInsertion
import RealRooted.IntervalDifferential.RootSums
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.Wronskian.WeakForward
import Mathlib.Tactic

/-!
# Necessity for diagonal interval steps

For `T = (X² - 1) ∂ + c X - a` and `R = (X² - 1) ∂ + d X - b` we prove the converse halves of
the diagonal classification in RealRooted issue #2669.

* `intervalLinearFactor_bound_of_forall_strictInterl`: if `(T, R)` maps every coprime
  successor-degree interval pair to a pair in (possibly weak) proper position, then
  `|c s - a - (d s - b) - s| ≤ 1` on `(-1, 1)`. With the sufficient direction
  `intervalLinearFactor_interlaces` this gives `intervalLinearFactor_interlaces_iff`, its
  endpoint form `successorBound_iff_endpoints`, the Eulerian corollary
  `intervalLinearFactor_four_interlaces_two_iff` (`(L - a, M)` is universal only for `a = 0`)
  and the matched-real-factor iteration `intervalLinearFactor_foldr_four_two_interlaces`.
* `intervalLinearFactor_shift_of_forall_interl`: necessity in the weak closed-interval cone,
  `T - R = k (X + 1)` with `0 ≤ k ≤ 1`.

Every witness evaluates the oriented Wronskian `W(P, Q) = P Q' - P' Q ≥ 0` of a pair in proper
position (`wronskian_eval_nonneg_of_strictInterl`) at a root `t` of `T F`, where `F` is a
quadratic with one root on each side of `t`. The issue uses test inputs of degrees `(1, 2)`
with asymptotic expansions; ours have degrees `(2, 3)`, namely `F` and `(X - β) F - μ F'`.
That tests of degrees `(1, 2)` already suffice is proved in `LowDegreeNecessity`.
-/

public noncomputable section

open Polynomial Filter Topology

namespace RealRooted.IntervalDifferential

/-- Once `|w - t| > 1`, the residue kernel `1 - t² + w (t - β)` is negative for some
interior `β`. -/
private theorem exists_kernel_neg {t w : ℝ} (ht : -1 < t ∧ t < 1) (hw : 1 < |w - t|) :
    ∃ β, (-1 < β ∧ β < 1) ∧ 1 - t ^ 2 + w * (t - β) < 0 := by
  obtain ⟨ht1, ht2⟩ := ht
  rcases lt_abs.mp hw with h | h
  · have hw0 : 0 < w := by linarith
    obtain ⟨ε, hε⟩ : ∃ ε, 2 * w * ε = (1 - t) * (w - 1 - t) :=
      ⟨_, mul_div_cancel₀ _ (by positivity)⟩
    have hp := mul_pos (sub_pos.2 ht2) (show 0 < w - 1 - t by linarith)
    have hε0 : 0 < ε := by nlinarith
    have hε2 : ε < 2 := by nlinarith
    exact ⟨1 - ε, ⟨by linarith, by linarith⟩, by nlinarith⟩
  · have hw0 : w < 0 := by linarith
    obtain ⟨ε, hε⟩ : ∃ ε, -2 * w * ε = (1 + t) * (t - 1 - w) :=
      ⟨_, mul_div_cancel₀ _ (by nlinarith)⟩
    have hp := mul_pos (show 0 < 1 + t by linarith) (show 0 < t - 1 - w by linarith)
    have hε0 : 0 < ε := by nlinarith
    have hε2 : ε < 2 := by nlinarith
    exact ⟨-1 + ε, ⟨by linarith, by linarith⟩, by nlinarith⟩

/-- Two interior roots around `t` that make `t` a root of the left output. -/
private theorem exists_quadratic_root_pair (c a t : ℝ) (ht : -1 < t ∧ t < 1) :
    ∃ u v : ℝ, (-1 < u ∧ u < t) ∧ (t < v ∧ v < 1) ∧
      (intervalLinearFactor c a ((X - C u) * (X - C v))).eval t = 0 := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 + t := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M * (1 - t ^ 2) = c * t - a :=
    ⟨_, div_mul_cancel₀ _ (by nlinarith)⟩
  have hH : 1 / (1 + t) < |M| + 1 / (1 - t) + 1 / (1 + t) := by
    have := abs_nonneg M
    have := one_div_pos.2 h1
    linarith
  have hHM : 1 / (1 - t) < |M| + 1 / (1 - t) + 1 / (1 + t) - M := by
    have := le_abs_self M
    have := one_div_pos.2 h2
    linarith
  set H := |M| + 1 / (1 - t) + 1 / (1 + t)
  have hH0 : 0 < H := (one_div_pos.2 h2).trans hH
  have hHM0 : 0 < H - M := (one_div_pos.2 h1).trans hHM
  refine ⟨t - 1 / H, t + 1 / (H - M), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have := (one_div_lt hH0 h2).mpr hH
    linarith
  · have := one_div_pos.2 hH0
    linarith
  · have := one_div_pos.2 hHM0
    linarith
  · have := (one_div_lt hHM0 h1).mpr hHM
    linarith
  · simp only [intervalLinearFactor_eval, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    field_simp
    linear_combination hM

/-- Finitely many strict inequalities at `μ = 0` persist for a small positive `μ`. -/
private theorem exists_pos_add_mul_pos {A₁ A₂ A₃ : ℝ} (B₁ B₂ B₃ : ℝ)
    (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h₃ : 0 < A₃) :
    ∃ μ, 0 < μ ∧ 0 < A₁ + μ * B₁ ∧ 0 < A₂ + μ * B₂ ∧ 0 < A₃ + μ * B₃ := by
  have key {A B : ℝ} (hA : 0 < A) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < A + μ * B := by
    have hc : ContinuousAt (fun μ : ℝ => A + μ * B) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds (by simpa using hA)))
  obtain ⟨μ, ⟨h1, h2, h3⟩, hμ⟩ :=
    (((key (B := B₁) h₁).and ((key (B := B₂) h₂).and (key (B := B₃) h₃))).and
      self_mem_nhdsWithin).exists
  exact ⟨μ, hμ, h1, h2, h3⟩

/-- The roots, degree and simplicity of an interior quadratic with distinct roots. -/
private theorem quadratic_facts {u v : ℝ} (huv : u < v) (hu : -1 < u) (hv : v < 1) :
    ((X - C u) * (X - C v)).Monic ∧ ((X - C u) * (X - C v)).natDegree = 2 ∧
      ((X - C u) * (X - C v)).Splits ∧ ((X - C u) * (X - C v)).roots.Nodup ∧
      (∀ r ∈ ((X - C u) * (X - C v)).roots, -1 < r ∧ r < 1) ∧
      ∀ r ∈ ((X - C u) * (X - C v)).roots,
        ((X - C u) * (X - C v)).derivative.eval r ≠ 0 := by
  have hmon : ((X - C u) * (X - C v)).Monic := (monic_X_sub_C u).mul (monic_X_sub_C v)
  have hroots : ((X - C u) * (X - C v)).roots = {u, v} := by
    rw [roots_mul hmon.ne_zero, roots_X_sub_C, roots_X_sub_C]
    rfl
  refine ⟨hmon, ?_, (Splits.X_sub_C u).mul (Splits.X_sub_C v), ?_, ?_, ?_⟩
  · rw [natDegree_mul (X_sub_C_ne_zero u) (X_sub_C_ne_zero v), natDegree_X_sub_C,
      natDegree_X_sub_C]
  · rw [hroots]
    simp [huv.ne]
  · intro r hr
    rw [hroots] at hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> constructor <;> linarith
  · intro r hr
    rw [hroots] at hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      mul_one, eval_add, eval_sub, eval_X, eval_C]
    rcases hr with rfl | rfl <;> intro h <;> linarith

/-- **Necessity of the successor-degree criterion.** If the diagonal pair
`T = (X² - 1) ∂ + c X - a`, `R = (X² - 1) ∂ + d X - b` maps every coprime
successor-degree interlacing pair with positive leading coefficients and roots in
`(-1, 1)` to a pair in (possibly weak) proper position, then
`|c s - a - (d s - b) - s| ≤ 1` on `(-1, 1)`.

The test inputs have degrees `(2, 3)`: a quadratic `F` with `T F (s) = 0` and
`E = (X - β) F - μ F'`; this is a variant of the degree-two witnesses in RealRooted
issue #2669 (comment of 2026-12-01). -/
theorem intervalLinearFactor_bound_of_forall_strictInterl (c a d b : ℝ)
    (hc : 0 < c) (hd : 0 < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → HasPosLeadingCoeff F →
      HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (s : ℝ) (hs₁ : -1 < s) (hs₂ : s < 1) :
    |c * s - a - (d * s - b) - s| ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨β, ⟨hβ₁, hβ₂⟩, hK⟩ := exists_kernel_neg ⟨hs₁, hs₂⟩ hlt
  obtain ⟨u, v, ⟨hu, hus⟩, ⟨hsv, hv⟩, hT⟩ := exists_quadratic_root_pair c a s ⟨hs₁, hs₂⟩
  obtain ⟨hmon, hdeg, hsplit, hnd, hFi, hFd⟩ := quadratic_facts (hus.trans hsv) hu hv
  set F := (X - C u) * (X - C v) with hFdef
  have hFm : F.eval (-1) ≠ 0 := by
    simp only [hFdef, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (by linarith) (by linarith)
  have hFp : F.eval 1 ≠ 0 := by
    simp only [hFdef, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (by linarith) (by linarith)
  have hFs : F.eval s ≠ 0 := by
    simp only [hFdef, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (by linarith) (by linarith)
  obtain ⟨μ, hμ, h₁, h₂, h₃⟩ := exists_pos_add_mul_pos
    (F.derivative.eval (-1) * F.eval (-1)) (-(F.derivative.eval 1 * F.eval 1))
    (-((s ^ 2 - 1) * F.derivative.derivative.eval s + (d * s - b) * F.derivative.eval s) *
      F.eval s)
    (mul_pos (show 0 < 1 + β by linarith) (sq_pos_of_ne_zero hFm))
    (mul_pos (show 0 < 1 - β by linarith) (sq_pos_of_ne_zero hFp))
    (mul_pos (neg_pos.2 hK) (sq_pos_of_ne_zero hFs))
  set E := (X - C β) * F - C μ * F.derivative with hEdef
  have hFpos : HasPosLeadingCoeff F := by
    change 0 < F.leadingCoeff
    rw [hmon.leadingCoeff]
    exact one_pos
  have hprod : ((X - C β) * F).natDegree = F.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero β) hmon.ne_zero, natDegree_X_sub_C]
    lia
  have hlowN : (C μ * F.derivative).natDegree < ((X - C β) * F).natDegree := by
    rw [hprod]
    exact (natDegree_C_mul_le _ _).trans_lt
      ((natDegree_derivative_le F).trans_lt (by lia))
  have hEmon : E.Monic :=
    ((monic_X_sub_C β).mul hmon).sub_of_left (degree_lt_degree hlowN)
  have hEdeg : E.natDegree = F.natDegree + 1 := by
    rw [hEdef, natDegree_sub_eq_left_of_natDegree_lt hlowN, hprod]
  have hEpos : HasPosLeadingCoeff E := by
    change 0 < E.leadingCoeff
    rw [hEmon.leadingCoeff]
    exact one_pos
  have hEroot (r : ℝ) (hr : F.IsRoot r) : E.eval r = -(μ * F.derivative.eval r) := by
    simp [hEdef, hr.eq_zero]
  obtain ⟨-, -, hEi⟩ := splits_nodup_interval_of_root_derivative_signs hsplit
    hmon.ne_zero hnd hFi hEdeg (fun z hz => by
      rw [hEroot z (isRoot_of_mem_roots hz)]
      nlinarith [sq_pos_of_ne_zero (hFd z hz)])
    (by simp only [hEdef, eval_sub, eval_mul, eval_X, eval_C]; linarith)
    (by simp only [hEdef, eval_sub, eval_mul, eval_X, eval_C]; linarith)
  have hFE : StrictInterl F E := strictInterl_of_eval_mul_derivative_nonpos hFpos hsplit hnd
    hEpos (by lia) hEdeg.le fun r hr => by
      rw [hEroot r hr]
      nlinarith [sq_nonneg (F.derivative.eval r)]
  have hcop : IsCoprime F E :=
    isCoprime_of_no_common_real_root_of_isRealRooted hmon.ne_zero hsplit fun r hr hEr => by
      have h := hEr.eq_zero
      rw [hEroot r hr, neg_eq_zero] at h
      exact hFd r ((mem_roots hmon.ne_zero).2 hr) ((mul_eq_zero.1 h).resolve_left hμ.ne')
  have hout := hall F E (hFE.toInterlaces hEdeg.symm) hcop hFpos hEpos hFi hEi
  have hW := wronskian_eval_nonneg_of_strictInterl
    (intervalLinearFactor_hasPosLeadingCoeff d b hd hEpos)
    (intervalLinearFactor_hasPosLeadingCoeff c a hc hFpos) hout s
  rw [wronskian_eval_left_root hT] at hW
  have hder := intervalLinearFactor_eval_derivative_mul_pos c a s F hc hsplit hFi hFs hT
  have hT' : (s ^ 2 - 1) * F.derivative.eval s + (c * s - a) * F.eval s = 0 := by
    simpa using hT
  have hR : 0 < (intervalLinearFactor d b E).eval s * F.eval s := by
    refine h₃.trans_eq ?_
    simp only [hEdef, intervalLinearFactor_eval, derivative_sub, derivative_mul,
      derivative_X, derivative_C, sub_zero, one_mul, zero_mul, eval_sub, eval_mul, eval_add,
      eval_zero, eval_X, eval_C]
    linear_combination (-(s - β) * F.eval s) * hT'
  nlinarith [mul_pos hder hR, sq_nonneg (F.eval s)]

/-- The successor-degree criterion classifies the universal diagonal steps: `(T, R)`
preserves coprime successor-degree interlacing of interval-rooted polynomials if and only if
`|c s - a - (d s - b) - s| ≤ 1` on `(-1, 1)` (RealRooted issue #2669). -/
theorem intervalLinearFactor_interlaces_iff (c a d b : ℝ) (ha : |a| < c) (hb : |b| < d) :
    (∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → HasPosLeadingCoeff F →
      HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      Interlaces (intervalLinearFactor c a F) (intervalLinearFactor d b E)) ↔
      ∀ s : ℝ, -1 < s → s < 1 → |c * s - a - (d * s - b) - s| ≤ 1 :=
  ⟨fun h => intervalLinearFactor_bound_of_forall_strictInterl c a d b
      ((abs_nonneg a).trans_lt ha) ((abs_nonneg b).trans_lt hb)
      fun F E h₁ h₂ h₃ h₄ h₅ h₆ => (h F E h₁ h₂ h₃ h₄ h₅ h₆).toStrictInterl,
    fun hbound _ _ h₁ h₂ h₃ h₄ h₅ h₆ =>
      (intervalLinearFactor_interlaces c a d b ha hb hbound h₁ h₂ h₃ h₄ h₅ h₆).1⟩

/-- A closed inequality between continuous functions on `(-1, 1)` extends to both
endpoints. -/
private theorem le_at_endpoints_of_forall_Ioo {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : Continuous h) (hle : ∀ s : ℝ, -1 < s → s < 1 → g s ≤ h s) :
    g (-1) ≤ h (-1) ∧ g 1 ≤ h 1 := by
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) ⊆ {s | g s ≤ h s} :=
    (isClosed_le hg hh).closure_subset_iff.2 fun s hs => hle s hs.1 hs.2
  rw [closure_Ioo (by norm_num)] at hcl
  exact ⟨hcl ⟨le_rfl, by norm_num⟩, hcl ⟨by norm_num, le_rfl⟩⟩

/-- The successor-degree criterion is the pair of endpoint conditions
`w(-1) ∈ [-2, 0]` and `w(1) ∈ [0, 2]` for `w = (c - d) X + b - a`. -/
theorem successorBound_iff_endpoints (c a d b : ℝ) :
    (∀ s : ℝ, -1 < s → s < 1 → |c * s - a - (d * s - b) - s| ≤ 1) ↔
      (-2 ≤ d - c + b - a ∧ d - c + b - a ≤ 0) ∧
        (0 ≤ c - d + b - a ∧ c - d + b - a ≤ 2) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := le_at_endpoints_of_forall_Ioo (g := fun _ => -1)
      (h := fun s => c * s - a - (d * s - b) - s) (by fun_prop) (by fun_prop)
      fun s hs₁ hs₂ => (abs_le.1 (h s hs₁ hs₂)).1
    obtain ⟨h₃, h₄⟩ := le_at_endpoints_of_forall_Ioo (h := fun _ => 1)
      (g := fun s => c * s - a - (d * s - b) - s) (by fun_prop) (by fun_prop)
      fun s hs₁ hs₂ => (abs_le.1 (h s hs₁ hs₂)).2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ s hs₁ hs₂
    have hl : 0 ≤ 1 - s := by linarith
    have hr : 0 ≤ 1 + s := by linarith
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hl (show 0 ≤ d - c + b - a + 2 by linarith),
        mul_nonneg hr (show 0 ≤ c - d + b - a by linarith)]
    · nlinarith [mul_nonneg hl (show 0 ≤ -(d - c + b - a) by linarith),
        mul_nonneg hr (show 0 ≤ 2 - (c - d + b - a) by linarith)]

/-- The long-cycle step `L - a` with `L = (X² - 1) ∂ + 4 X` is universally compatible with
the Eulerian step `M = (X² - 1) ∂ + 2 X` on coprime successor-degree interval pairs if and
only if `a = 0` (RealRooted issue #2669). -/
theorem intervalLinearFactor_four_interlaces_two_iff (a : ℝ) (ha : |a| < 4) :
    (∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → HasPosLeadingCoeff F →
      HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      Interlaces (intervalLinearFactor 4 a F) (intervalOperator 2 E)) ↔ a = 0 := by
  have h₂ (E : ℝ[X]) : intervalLinearFactor 2 0 E = intervalOperator 2 E := by
    simp [intervalLinearFactor]
  have key := intervalLinearFactor_interlaces_iff 4 a 2 0 ha (by norm_num)
  simp only [h₂] at key
  rw [key, successorBound_iff_endpoints]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    linarith
  · rintro rfl
    norm_num

/-- **Matched real factors.** If `|aⱼ| < 2` for all `j`, then the products
`∏ⱼ (L - aⱼ)` and `∏ⱼ (M - aⱼ)`, with `L = (X² - 1) ∂ + 4 X` and `M = (X² - 1) ∂ + 2 X`,
transport coprime successor-degree interlacing of interval-rooted polynomials
(RealRooted issue #2669, comment of 2026-12-01, Section 5). -/
theorem intervalLinearFactor_foldr_four_two_interlaces (as : List ℝ)
    (has : ∀ a ∈ as, |a| < 2) {F E : ℝ[X]}
    (hFE : Interlaces F E) (hcop : IsCoprime F E)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hEi : ∀ r ∈ E.roots, -1 < r ∧ r < 1) :
    Interlaces (as.foldr (intervalLinearFactor 4) F) (as.foldr (intervalLinearFactor 2) E) ∧
      IsCoprime (as.foldr (intervalLinearFactor 4) F) (as.foldr (intervalLinearFactor 2) E) ∧
      HasPosLeadingCoeff (as.foldr (intervalLinearFactor 4) F) ∧
      HasPosLeadingCoeff (as.foldr (intervalLinearFactor 2) E) ∧
      (∀ r ∈ (as.foldr (intervalLinearFactor 4) F).roots, -1 < r ∧ r < 1) ∧
      ∀ r ∈ (as.foldr (intervalLinearFactor 2) E).roots, -1 < r ∧ r < 1 := by
  induction as with
  | nil => exact ⟨hFE, hcop, hFpos, hEpos, hFi, hEi⟩
  | cons a as ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih fun b hb => has b (List.mem_cons_of_mem _ hb)
    have ha := has a List.mem_cons_self
    obtain ⟨k₁, k₂, k₃, k₄⟩ := intervalLinearFactor_interlaces 4 a 2 a
      (ha.trans (by norm_num)) ha (fun s hs₁ hs₂ => abs_le.2 ⟨by linarith, by linarith⟩)
      h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨k₁, k₂, intervalLinearFactor_hasPosLeadingCoeff 4 a (by norm_num) h₃,
      intervalLinearFactor_hasPosLeadingCoeff 2 a (by norm_num) h₄, k₃, k₄⟩

/-- With a positive top factor `deg F + c`, a linear insertion raises the degree by one and
multiplies the leading coefficient by `deg F + c`. -/
theorem intervalLinearFactor_natDegree_leadingCoeff_of_pos (c a : ℝ) {F : ℝ[X]}
    (hF : F ≠ 0) (htop : 0 < (F.natDegree : ℝ) + c) :
    (intervalLinearFactor c a F).natDegree = F.natDegree + 1 ∧
      (intervalLinearFactor c a F).leadingCoeff =
        ((F.natDegree : ℝ) + c) * F.leadingCoeff := by
  have hd := natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
    F (-F.derivative) 0 1 (-a) c
    (by rw [natDegree_neg]; exact (natDegree_derivative_le F).trans (Nat.sub_le _ _))
    (by rw [one_mul]; exact mul_ne_zero htop.ne' (leadingCoeff_ne_zero.mpr hF))
  have heq : intervalLinearFactor c a F = (C 0 * X + C 1 * X ^ 2) * F.derivative +
      (C (-a) + C c * X) * F + -F.derivative := by
    simp only [intervalLinearFactor, intervalOperator_apply, map_zero, map_one, map_neg]
    ring
  rw [heq]
  simpa only [one_mul] using hd

/-- Positive leading coefficient survives a linear insertion with positive top factor. -/
theorem intervalLinearFactor_hasPosLeadingCoeff_of_pos (c a : ℝ) {F : ℝ[X]}
    (hF : HasPosLeadingCoeff F) (htop : 0 < (F.natDegree : ℝ) + c) :
    HasPosLeadingCoeff (intervalLinearFactor c a F) := by
  change 0 < (intervalLinearFactor c a F).leadingCoeff
  rw [(intervalLinearFactor_natDegree_leadingCoeff_of_pos c a hF.ne_zero htop).2]
  exact mul_pos htop hF

/-- The derivative sign at an inserted root, for a nonnegative endpoint weight and a
nonconstant input. -/
private theorem eval_derivative_mul_pos_of_nonneg (c a s : ℝ) {F : ℝ[X]} (hc : 0 ≤ c)
    (hF : F.Splits) (hdeg : F.natDegree ≠ 0) (hi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hFs : F.eval s ≠ 0) (hG : (intervalLinearFactor c a F).eval s = 0) :
    0 < F.eval s * (intervalLinearFactor c a F).derivative.eval s := by
  have hG' : (s ^ 2 - 1) * F.derivative.eval s + (c * s - a) * F.eval s = 0 := by
    simpa using hG
  have he : F.eval s * (intervalLinearFactor c a F).derivative.eval s =
      (zigzagJ F.natDegree F).eval s + (F.natDegree + c) * F.eval s ^ 2 := by
    simp [intervalLinearFactor, zigzagJ]
    linear_combination F.derivative.eval s * hG'
  rw [he]
  have hJ := zigzagJ_eval_pos_of_splits F hF (by lia) hi s hFs
  have hn : (0 : ℝ) ≤ F.natDegree + c := by positivity
  nlinarith [mul_nonneg hn (sq_nonneg (F.eval s))]

/-- Lower bound in the weak cone: the pair `(X - t, X - t)` forces `w(t) ≥ 0`. -/
private theorem weak_lower_bound (c a d b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], HasPosLeadingCoeff F → HasPosLeadingCoeff E → StrictInterl F E →
      (∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) → (∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) →
      Interl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (t : ℝ) (ht₁ : -1 < t) (ht₂ : t < 1) :
    0 ≤ c * t - a - (d * t - b) := by
  have hpos : HasPosLeadingCoeff (X - C t) := by
    change 0 < (X - C t).leadingCoeff
    rw [leadingCoeff_X_sub_C]
    exact one_pos
  have hi : ∀ r ∈ (X - C t).roots, -1 ≤ r ∧ r ≤ 1 := by
    intro r hr
    rw [roots_X_sub_C, Multiset.mem_singleton] at hr
    exact ⟨by linarith, by linarith⟩
  have hdeg : ((X - C t).natDegree : ℝ) = 1 := by simp
  have hT := intervalLinearFactor_hasPosLeadingCoeff_of_pos c a hpos (by rw [hdeg]; linarith)
  have hR := intervalLinearFactor_hasPosLeadingCoeff_of_pos d b hpos (by rw [hdeg]; linarith)
  have hout := ((hall _ _ hpos hpos (StrictInterl.refl (X_sub_C_ne_zero t)
    (Splits.X_sub_C t)) hi hi).resolve_left hT.ne_zero).resolve_left hR.ne_zero
  have hW := wronskian_eval_nonneg_of_strictInterl hR hT hout t
  have he : (wronskian (intervalLinearFactor c a (X - C t))
      (intervalLinearFactor d b (X - C t))).eval t =
      (1 - t ^ 2) * (c * t - a - (d * t - b)) := by
    simp [wronskian, intervalLinearFactor]
    ring
  rw [he] at hW
  by_contra hneg
  nlinarith [mul_pos (show 0 < 1 - t ^ 2 by nlinarith) (neg_pos.2 (not_le.1 hneg))]

/-- Upper bound in the weak cone: the pair `(F, (X - 1) F)` with `T F (t) = 0` forces
`w(t) ≤ t + 1`. -/
private theorem weak_upper_bound (c a d b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], HasPosLeadingCoeff F → HasPosLeadingCoeff E → StrictInterl F E →
      (∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) → (∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) →
      Interl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (t : ℝ) (ht₁ : -1 < t) (ht₂ : t < 1) :
    c * t - a - (d * t - b) ≤ t + 1 := by
  obtain ⟨u, v, ⟨hu, hut⟩, ⟨htv, hv⟩, hT⟩ := exists_quadratic_root_pair c a t ⟨ht₁, ht₂⟩
  obtain ⟨hmon, hdeg, hsplit, hnd, hFi, -⟩ := quadratic_facts (hut.trans htv) hu hv
  set F := (X - C u) * (X - C v) with hFdef
  have hFt : F.eval t ≠ 0 := by
    simp only [hFdef, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (by linarith) (by linarith)
  have hFpos : HasPosLeadingCoeff F := by
    change 0 < F.leadingCoeff
    rw [hmon.leadingCoeff]
    exact one_pos
  set E := (X - C 1) * F with hEdef
  have hEmon : E.Monic := (monic_X_sub_C 1).mul hmon
  have hEpos : HasPosLeadingCoeff E := by
    change 0 < E.leadingCoeff
    rw [hEmon.leadingCoeff]
    exact one_pos
  have hEdeg : E.natDegree = F.natDegree + 1 := by
    rw [hEdef, natDegree_mul (X_sub_C_ne_zero 1) hmon.ne_zero, natDegree_X_sub_C]
    lia
  have hFE : StrictInterl F E := strictInterl_of_eval_mul_derivative_nonpos hFpos hsplit hnd
    hEpos (by lia) hEdeg.le fun r hr => by simp [hEdef, hr.eq_zero]
  have hEi : ∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1 := by
    intro r hr
    rw [hEdef, roots_mul hEmon.ne_zero, roots_X_sub_C, Multiset.mem_add,
      Multiset.mem_singleton] at hr
    rcases hr with rfl | hr
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨(hFi r hr).1.le, (hFi r hr).2.le⟩
  have hTpos := intervalLinearFactor_hasPosLeadingCoeff_of_pos c a hFpos
    (by rw [hdeg]; push_cast; linarith)
  have hRpos := intervalLinearFactor_hasPosLeadingCoeff_of_pos d b hEpos
    (by rw [hEdeg, hdeg]; push_cast; linarith)
  have hout := ((hall F E hFpos hEpos hFE (fun r hr => ⟨(hFi r hr).1.le, (hFi r hr).2.le⟩)
    hEi).resolve_left hTpos.ne_zero).resolve_left hRpos.ne_zero
  have hW := wronskian_eval_nonneg_of_strictInterl hRpos hTpos hout t
  rw [wronskian_eval_left_root hT] at hW
  have hder := eval_derivative_mul_pos_of_nonneg c a t hc hsplit (by lia) hFi hFt hT
  have hT' : (t ^ 2 - 1) * F.derivative.eval t + (c * t - a) * F.eval t = 0 := by
    simpa using hT
  have hR : (intervalLinearFactor d b E).eval t * F.eval t =
      (t - 1) * (t + 1 - (c * t - a - (d * t - b))) * F.eval t ^ 2 := by
    simp only [hEdef, intervalLinearFactor_eval, derivative_mul, derivative_sub,
      derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
      eval_C]
    linear_combination ((t - 1) * F.eval t) * hT'
  by_contra hgt
  have hpos : 0 < (intervalLinearFactor d b E).eval t * F.eval t := by
    rw [hR]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (sq_pos_of_ne_zero hFt)
  nlinarith [mul_pos hder hpos, sq_nonneg (F.eval t)]

/-- **Necessity in the weak interval cone.** If `T = (X² - 1) ∂ + c X - a` and
`R = (X² - 1) ∂ + d X - b`, with `c, d ≥ 0`, map every positive-leading pair `F ≪ E`
(equal or successor degree, repeated and endpoint roots allowed) with roots in `[-1, 1]` to a
zero-aware interlacing pair, then `T - R = k (X + 1)` with `0 ≤ k ≤ 1`, i.e.
`c - d = b - a ∈ [0, 1]` (RealRooted issue #2669, closed-interval extension). -/
theorem intervalLinearFactor_shift_of_forall_interl (c a d b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], HasPosLeadingCoeff F → HasPosLeadingCoeff E → StrictInterl F E →
      (∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) → (∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) →
      Interl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    c - d = b - a ∧ 0 ≤ c - d ∧ c - d ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := le_at_endpoints_of_forall_Ioo (g := fun _ => 0)
    (h := fun s => c * s - a - (d * s - b)) (by fun_prop) (by fun_prop)
    (weak_lower_bound c a d b hc hd hall)
  obtain ⟨h₃, h₄⟩ := le_at_endpoints_of_forall_Ioo (g := fun s => c * s - a - (d * s - b))
    (h := fun s => s + 1) (by fun_prop) (by fun_prop) (weak_upper_bound c a d b hc hd hall)
  exact ⟨by linarith, by linarith, by linarith⟩

end RealRooted.IntervalDifferential
