/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.EndpointWeight
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import all RealRooted.IntervalDifferential.DiagonalNecessity
import RealRooted.IntervalDifferential.EqualDegree
import RealRooted.IntervalDifferential.RootSums
import RealRooted.Linear
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.Wronskian.WeakForward
import Mathlib.Tactic

/-!
# Low-degree necessity for diagonal interval steps

For `T = (X² - 1) ∂ + c X - a` and `R = (X² - 1) ∂ + d X - b` put `w = (c - d) X + b - a`.
We prove the necessity halves left open by `EqualDegree` and the finite-test consequences of
RealRooted issue #2669 (comment of 2026-12-01, Sections 1 and 4).

* Equal degree. If `(T, R)` with `c, d ≥ 0` maps every coprime ordered pair of equal positive
  degree with roots in `(-1, 1)` to a pair in (possibly weak) proper position, then
  `0 ≤ w ≤ 2` on `(-1, 1)` (`intervalLinearFactor_sameDegree_bound_of_forall_strictInterl`).
  With the sufficiency theorem `intervalLinearFactor_strictInterl_of_sameDegree` this gives
  the classification `intervalLinearFactor_strictInterl_sameDegree_iff`, its endpoint form
  `sameDegreeBound_iff_endpoints` (`w(-1), w(1) ∈ [0, 2]`) and, with the successor-degree
  classification, the strict common-shift criterion
  `intervalLinearFactor_strictInterl_both_degrees_iff`: `c - d = b - a ∈ [0, 1]`.
* Finite tests. For `|a| < c` and `|b| < d`, successor-degree preservation follows from its
  restriction to input degrees `(1, 2)` (`intervalLinearFactor_interlaces_iff_deg_one_two`),
  and equal-degree preservation from its restriction to degrees `(2, 2)`
  (`intervalLinearFactor_strictInterl_sameDegree_iff_deg_two`).

Every witness evaluates the oriented Wronskian `W(T F, R E) ≥ 0` of a pair in proper position
at a root of `T F` or of `R E`.

* Equal degree, `w(s) < 0`: `F = (X - u)(X - v)` with `T F (s) = 0` and `E = F(X - μ)`.
* Equal degree, `w(s) > 2`: `F = (X - α) G` with `α` near `-1` and `T F (s) = 0`, against a
  small perturbation of `(X - 1) G`; here `G = X - q` (degrees `(2, 2)`, assuming `|a| < c`)
  or `G = (X - u)(X - v)` (degrees `(3, 3)`, for all `c ≥ 0`).
* Successor degree: `E = (X - r)(X - q)` with `R E (s) = 0`, `r` near an endpoint so that the
  kernel `1 - s² + w(s)(s - r)` is negative, and `F` linear with root moved from `q` toward `r`.
  The issue's four asymptotic rows become four cases in which `s` and `r` are chosen near the
  endpoints by continuity.
-/

public noncomputable section

open Polynomial Filter Topology

namespace RealRooted.IntervalDifferential

/-! ### Polynomials with prescribed roots -/

/-- The monic polynomial whose roots are the entries of `l`. -/
private def rootPoly (l : List ℝ) : ℝ[X] := ((l : Multiset ℝ).map fun x => X - C x).prod

private theorem rootPoly_nil : rootPoly [] = 1 := by
  simp [rootPoly]

private theorem rootPoly_cons (x : ℝ) (l : List ℝ) :
    rootPoly (x :: l) = (X - C x) * rootPoly l := by
  simp only [rootPoly, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]

private theorem rootPoly_roots (l : List ℝ) : (rootPoly l).roots = (l : Multiset ℝ) :=
  roots_multiset_prod_X_sub_C _

private theorem rootPoly_splits (l : List ℝ) : (rootPoly l).Splits := by
  refine Splits.multisetProd fun f hf => ?_
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hf
  exact Splits.X_sub_C x

private theorem rootPoly_natDegree (l : List ℝ) : (rootPoly l).natDegree = l.length := by
  rw [rootPoly, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card]

private theorem rootPoly_hasPosLeadingCoeff (l : List ℝ) : HasPosLeadingCoeff (rootPoly l) := by
  change 0 < (rootPoly l).leadingCoeff
  rw [rootPoly, (monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x).leadingCoeff]
  exact one_pos

/-! ### Auxiliary facts -/

/-- A continuous function positive at `0` is positive at some small positive argument. -/
private theorem exists_small_pos {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0) {B : ℝ}
    (hB : 0 < B) : ∃ μ, 0 < μ ∧ μ < B ∧ 0 < g μ := by
  have h₁ : ∀ᶠ μ in 𝓝 (0 : ℝ), 0 < g μ := (hg.tendsto 0).eventually (lt_mem_nhds h0)
  have h₂ : ∀ᶠ μ in 𝓝 (0 : ℝ), μ < B := gt_mem_nhds hB
  obtain ⟨μ, ⟨h₃, h₄⟩, h₅⟩ :=
    (((h₁.and h₂).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
  exact ⟨μ, h₅, h₄, h₃⟩

/-- Two roots `u ∈ (ℓ, t)` and `v ∈ (t, 1)` that make `t` a root of the left output. -/
private theorem exists_quadratic_root_pair_of_le (c a ℓ t : ℝ) (hℓ : -1 ≤ ℓ) (hℓt : ℓ < t)
    (ht : t < 1) :
    ∃ u v : ℝ, (ℓ < u ∧ u < t) ∧ (t < v ∧ v < 1) ∧
      (intervalLinearFactor c a ((X - C u) * (X - C v))).eval t = 0 := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < t - ℓ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M * (1 - t ^ 2) = c * t - a :=
    ⟨_, div_mul_cancel₀ _ (by nlinarith)⟩
  have hH : 1 / (t - ℓ) < |M| + 1 / (1 - t) + 1 / (t - ℓ) := by
    have := abs_nonneg M
    have := one_div_pos.2 h1
    linarith
  have hHM : 1 / (1 - t) < |M| + 1 / (1 - t) + 1 / (t - ℓ) - M := by
    have := le_abs_self M
    have := one_div_pos.2 h2
    linarith
  set H := |M| + 1 / (1 - t) + 1 / (t - ℓ)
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

/-! ### The witnesses -/

/-- The common contradiction: an equal-degree interval pair given by root lists, with
`T F (s) = 0` and `R E (s) F (s) > 0`, violates the Wronskian sign of proper position. -/
private theorem sameDegree_witness_false (c a d b s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {ss rs : List ℝ}
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = ss.length → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (hlen : ss.length = rs.length) (hn : ss ≠ [])
    (hss : ss.Pairwise (· ≤ ·)) (hrs : rs.Pairwise (· ≤ ·)) (halt : ListAlternates ss rs)
    (hdisj : ∀ x ∈ ss, x ∉ rs) (hssi : ∀ x ∈ ss, -1 < x ∧ x < 1)
    (hrsi : ∀ x ∈ rs, -1 < x ∧ x < 1)
    (hT : (intervalLinearFactor c a (rootPoly ss)).eval s = 0)
    (hFs : (rootPoly ss).eval s ≠ 0)
    (hR : 0 < (intervalLinearFactor d b (rootPoly rs)).eval s * (rootPoly ss).eval s) :
    False := by
  have hFpos := rootPoly_hasPosLeadingCoeff ss
  have hEpos := rootPoly_hasPosLeadingCoeff rs
  have hFi : ∀ r ∈ (rootPoly ss).roots, -1 < r ∧ r < 1 := fun r hr =>
    hssi r (by rwa [rootPoly_roots, Multiset.mem_coe] at hr)
  have hEi : ∀ r ∈ (rootPoly rs).roots, -1 < r ∧ r < 1 := fun r hr =>
    hrsi r (by rwa [rootPoly_roots, Multiset.mem_coe] at hr)
  have hdeg : (rootPoly ss).natDegree = (rootPoly rs).natDegree := by
    rw [rootPoly_natDegree, rootPoly_natDegree, hlen]
  have hn' : (rootPoly ss).natDegree ≠ 0 := by
    rw [rootPoly_natDegree]
    exact fun h => hn (List.length_eq_zero_iff.1 h)
  have hFE : StrictInterl (rootPoly ss) (rootPoly rs) :=
    ⟨⟨hFpos.ne_zero, rootPoly_splits ss⟩, ⟨hEpos.ne_zero, rootPoly_splits rs⟩, ss, rs, hss, hrs,
      (rootPoly_roots ss).symm, (rootPoly_roots rs).symm, Or.inr ⟨hlen, halt⟩⟩
  have hcop : IsCoprime (rootPoly ss) (rootPoly rs) :=
    isCoprime_of_no_common_real_root_of_isRealRooted hFpos.ne_zero (rootPoly_splits ss)
      fun r hr hr' => by
        have h₁ := (mem_roots hFpos.ne_zero).2 hr
        have h₂ := (mem_roots hEpos.ne_zero).2 hr'
        rw [rootPoly_roots, Multiset.mem_coe] at h₁ h₂
        exact hdisj r h₁ h₂
  have hout := hall _ _ hFE hcop hdeg (rootPoly_natDegree ss) hFpos hEpos hFi hEi
  have htop {G : ℝ[X]} (hG : G.natDegree ≠ 0) {e : ℝ} (he : 0 ≤ e) :
      0 < (G.natDegree : ℝ) + e := by
    have : (1 : ℝ) ≤ G.natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hG
    linarith
  have hW := wronskian_eval_nonneg_of_strictInterl
    (intervalLinearFactor_hasPosLeadingCoeff_of_pos d b hEpos (htop (hdeg ▸ hn') hd))
    (intervalLinearFactor_hasPosLeadingCoeff_of_pos c a hFpos (htop hn' hc)) hout s
  rw [wronskian_eval_left_root hT] at hW
  have hder := eval_derivative_mul_pos_of_nonneg c a s hc (rootPoly_splits ss) hn' hFi hFs hT
  nlinarith [mul_pos hder hR, sq_nonneg ((rootPoly ss).eval s)]

/-- Lower bound: a negative difference `w(s) < 0` is refuted by `F = (X - u)(X - v)` with
`T F (s) = 0` and its small right shift `E = (X - u - μ)(X - v - μ)`. -/
private theorem sameDegree_lower (c a d b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 2 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (s : ℝ) (hs₁ : -1 < s) (hs₂ : s < 1) :
    0 ≤ c * s - a - (d * s - b) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨u, v, ⟨hu, hus⟩, ⟨hsv, hv⟩, hT⟩ :=
    exists_quadratic_root_pair_of_le c a (-1) s le_rfl hs₁ hs₂
  have hF : rootPoly [u, v] = (X - C u) * (X - C v) := by
    simp [rootPoly_cons, rootPoly_nil]
  rw [← hF] at hT
  have hFs : (rootPoly [u, v]).eval s ≠ 0 := by
    rw [hF]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (by linarith) (by linarith)
  have hg : Continuous fun μ : ℝ =>
      (intervalLinearFactor d b (rootPoly [u + μ, v + μ])).eval s * (rootPoly [u, v]).eval s := by
    simp only [rootPoly_cons, rootPoly_nil, mul_one, intervalLinearFactor_eval, derivative_mul,
      derivative_sub, derivative_X, derivative_C, eval_mul, eval_sub, eval_add, eval_X, eval_C,
      eval_one]
    fun_prop
  have hg0 : 0 < (intervalLinearFactor d b (rootPoly [u + 0, v + 0])).eval s *
      (rootPoly [u, v]).eval s := by
    simp only [add_zero]
    have h : (intervalLinearFactor d b (rootPoly [u, v])).eval s =
        (intervalLinearFactor c a (rootPoly [u, v])).eval s -
          (c * s - a - (d * s - b)) * (rootPoly [u, v]).eval s := by
      simp only [intervalLinearFactor_eval]
      ring
    rw [h, hT, zero_sub]
    nlinarith [sq_pos_of_ne_zero hFs]
  obtain ⟨μ, hμ, hμB, hgμ⟩ := exists_small_pos hg hg0
    (lt_min (sub_pos.2 (hus.trans hsv)) (sub_pos.2 hv))
  have hμ₁ := hμB.trans_le (min_le_left _ _)
  have hμ₂ := hμB.trans_le (min_le_right _ _)
  refine sameDegree_witness_false c a d b s hc hd (ss := [u, v]) (rs := [u + μ, v + μ]) hall
    rfl (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ ?_ hT hFs hgμ
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    linarith
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    linarith
  · simp only [ListAlternates, ListInterlaces, and_true]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> linarith
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith

/-- Upper bound: `w(s) > 2` is refuted by `F = (X - α)(X - u)(X - v)` with `α` near `-1` and
`T F (s) = 0`, against a small perturbation `E` of `(X - u)(X - v)(X - 1)`. -/
private theorem sameDegree_upper (c a d b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 3 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (s : ℝ) (hs₁ : -1 < s) (hs₂ : s < 1) :
    c * s - a - (d * s - b) ≤ 2 := by
  by_contra hgt
  push Not at hgt
  set w := c * s - a - (d * s - b) with hw
  obtain ⟨ε, hε, hεs, hK⟩ := exists_small_pos
    (g := fun ε => -((1 + s) * (1 - (-1 + ε)) - w * (s - (-1 + ε)))) (by fun_prop)
    (by nlinarith) (show 0 < 1 + s by linarith)
  set α := -1 + ε with hα
  have hα₁ : -1 < α := by linarith
  have hαs : α < s := by linarith
  have hsα : s - α ≠ 0 := by linarith
  have hKneg : (1 + s) * (1 - α) - w * (s - α) < 0 := by linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' * (s - α) = (a - c * s) * (s - α) - (s ^ 2 - 1) :=
    ⟨_, div_mul_cancel₀ _ hsα⟩
  obtain ⟨u, v, ⟨hu, hus⟩, ⟨hsv, hv⟩, hG⟩ :=
    exists_quadratic_root_pair_of_le 0 a' α s hα₁.le hαs hs₂
  set G := (X - C u) * (X - C v) with hGdef
  have hF : rootPoly [α, u, v] = (X - C α) * G := by
    simp [rootPoly_cons, rootPoly_nil, hGdef]
  have hGs : G.eval s ≠ 0 := by
    simp only [hGdef, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (by linarith) (by linarith)
  have hFs : (rootPoly [α, u, v]).eval s ≠ 0 := by
    rw [hF, eval_mul]
    simp only [eval_sub, eval_X, eval_C]
    exact mul_ne_zero hsα hGs
  have hT : (intervalLinearFactor c a (rootPoly [α, u, v])).eval s = 0 := by
    rw [hF]
    simp only [intervalLinearFactor_eval] at hG ⊢
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C]
    linear_combination (s - α) * hG + G.eval s * ha'
  have hE0 : rootPoly [u - 0, v - 0, 1 - 0] = (X - C 1) * G := by
    simp only [sub_zero, rootPoly_cons, rootPoly_nil, mul_one, hGdef]
    ring
  have hg : Continuous fun μ : ℝ => (intervalLinearFactor d b
      (rootPoly [u - μ, v - μ, 1 - μ])).eval s * (rootPoly [α, u, v]).eval s := by
    simp only [rootPoly_cons, rootPoly_nil, mul_one, intervalLinearFactor_eval, derivative_mul,
      derivative_sub, derivative_X, derivative_C, eval_mul, eval_sub, eval_add, eval_X, eval_C,
      eval_one]
    fun_prop
  have hg0 : 0 < (intervalLinearFactor d b (rootPoly [u - 0, v - 0, 1 - 0])).eval s *
      (rootPoly [α, u, v]).eval s := by
    have hid : (s - α) ^ 2 * (intervalLinearFactor d b ((X - C 1) * G)).eval s =
        (s - 1) * (s - α) * (intervalLinearFactor c a ((X - C α) * G)).eval s +
          (s - α) * G.eval s * (s - 1) * ((1 + s) * (1 - α) - w * (s - α)) := by
      simp only [hw, intervalLinearFactor_eval, derivative_mul, derivative_sub, derivative_X,
        derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      ring
    rw [← hF, hT, mul_zero, zero_add] at hid
    have hFeval : (rootPoly [α, u, v]).eval s = (s - α) * G.eval s := by
      rw [hF, eval_mul]
      simp
    have hprod : (s - α) ^ 2 * ((intervalLinearFactor d b ((X - C 1) * G)).eval s *
        (rootPoly [α, u, v]).eval s) =
        ((s - α) * G.eval s) ^ 2 * ((s - 1) * ((1 + s) * (1 - α) - w * (s - α))) := by
      rw [hFeval]
      linear_combination ((s - α) * G.eval s) * hid
    have hpos : 0 < (s - α) ^ 2 * ((intervalLinearFactor d b ((X - C 1) * G)).eval s *
        (rootPoly [α, u, v]).eval s) := by
      rw [hprod]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hsα hGs))
        (mul_pos_of_neg_of_neg (by linarith) hKneg)
    rw [hE0]
    exact pos_of_mul_pos_right hpos (sq_nonneg _)
  obtain ⟨μ, hμ, hμB, hgμ⟩ := exists_small_pos hg hg0
    (lt_min (sub_pos.2 hu) (lt_min (sub_pos.2 (hus.trans hsv)) (sub_pos.2 hv)))
  have hμ₁ := hμB.trans_le (min_le_left _ _)
  have hμ₂ := (hμB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hμ₃ := (hμB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  refine sameDegree_witness_false c a d b s hc hd (ss := [α, u, v])
    (rs := [u - μ, v - μ, 1 - μ]) hall rfl (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ ?_ hT hFs hgμ
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · simp only [ListAlternates, ListInterlaces, and_true]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl | rfl <;> rcases hx' with h | h | h <;> linarith
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith

/-! ### The equal-degree classification -/

/-- **Necessity of the equal-degree criterion.** If the diagonal pair
`T = (X² - 1) ∂ + c X - a`, `R = (X² - 1) ∂ + d X - b` with `c, d ≥ 0` maps every coprime
ordered pair `F ≪ E` of equal positive degree, with positive leading coefficients and roots in
`(-1, 1)`, to a pair in (possibly weak) proper position, then
`0 ≤ c s - a - (d s - b) ≤ 2` on `(-1, 1)` (RealRooted issue #2669, comment of 2026-12-01).
The test inputs have degrees `(2, 2)` and `(3, 3)`. -/
theorem intervalLinearFactor_sameDegree_bound_of_forall_strictInterl (c a d b : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree ≠ 0 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (s : ℝ) (hs₁ : -1 < s) (hs₂ : s < 1) :
    0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2 :=
  ⟨sameDegree_lower c a d b hc hd (fun F E h₁ h₂ h₃ h₄ => hall F E h₁ h₂ h₃ (by lia)) s hs₁ hs₂,
    sameDegree_upper c a d b hc hd (fun F E h₁ h₂ h₃ h₄ => hall F E h₁ h₂ h₃ (by lia)) s hs₁ hs₂⟩

/-- **The equal-degree classification (RealRooted issue #2669).** For `|a| < c` and
`|b| < d`, the diagonal pair `(T, R)` preserves coprime ordered interlacing of equal positive
degree for interval-rooted polynomials if and only if `0 ≤ c s - a - (d s - b) ≤ 2` on
`(-1, 1)`. -/
theorem intervalLinearFactor_strictInterl_sameDegree_iff (c a d b : ℝ) (ha : |a| < c)
    (hb : |b| < d) :
    (∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree ≠ 0 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) ↔
      ∀ s : ℝ, -1 < s → s < 1 → 0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2 :=
  ⟨fun h => intervalLinearFactor_sameDegree_bound_of_forall_strictInterl c a d b
      ((abs_nonneg a).trans ha.le) ((abs_nonneg b).trans hb.le) h,
    fun hbound _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
      (intervalLinearFactor_strictInterl_of_sameDegree c a d b ha hb hbound h₁ h₂ h₃ h₄ h₅ h₆
        h₇ h₈).1⟩

/-- The equal-degree criterion is the pair of endpoint conditions `w(-1), w(1) ∈ [0, 2]` for
`w = (c - d) X + b - a`. -/
theorem sameDegreeBound_iff_endpoints (c a d b : ℝ) :
    (∀ s : ℝ, -1 < s → s < 1 → 0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2) ↔
      (0 ≤ d - c + b - a ∧ d - c + b - a ≤ 2) ∧ (0 ≤ c - d + b - a ∧ c - d + b - a ≤ 2) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := le_at_endpoints_of_forall_Ioo (g := fun _ => 0)
      (h := fun s => c * s - a - (d * s - b)) (by fun_prop) (by fun_prop)
      fun s hs₁ hs₂ => (h s hs₁ hs₂).1
    obtain ⟨h₃, h₄⟩ := le_at_endpoints_of_forall_Ioo (h := fun _ => 2)
      (g := fun s => c * s - a - (d * s - b)) (by fun_prop) (by fun_prop)
      fun s hs₁ hs₂ => (h s hs₁ hs₂).2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ s hs₁ hs₂
    constructor <;> nlinarith

/-- **Both degree types (RealRooted issue #2669).** For `|a| < c` and `|b| < d`, the diagonal
pair `(T, R)` preserves both coprime successor-degree interlacing and coprime equal-degree
ordered interlacing of interval-rooted polynomials if and only if `T - R = k (X + 1)` with
`0 ≤ k ≤ 1`, that is, `c - d = b - a ∈ [0, 1]`. -/
theorem intervalLinearFactor_strictInterl_both_degrees_iff (c a d b : ℝ) (ha : |a| < c)
    (hb : |b| < d) :
    ((∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → HasPosLeadingCoeff F →
      HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      Interlaces (intervalLinearFactor c a F) (intervalLinearFactor d b E)) ∧
    (∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree ≠ 0 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))) ↔
      c - d = b - a ∧ 0 ≤ c - d ∧ c - d ≤ 1 := by
  rw [intervalLinearFactor_interlaces_iff c a d b ha hb, successorBound_iff_endpoints,
    intervalLinearFactor_strictInterl_sameDegree_iff c a d b ha hb,
    sameDegreeBound_iff_endpoints]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩

/-! ### Successor degree: test pairs of degrees `(1, 2)` suffice -/

/-- Two strict inequalities at `0` hold together at some small positive argument. -/
private theorem exists_small_pos₂ {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hg0 : 0 < g 0) (hh0 : 0 < h 0) {B : ℝ} (hB : 0 < B) :
    ∃ μ, 0 < μ ∧ μ < B ∧ 0 < g μ ∧ 0 < h μ := by
  obtain ⟨μ, hμ, hμB, hgh⟩ := exists_small_pos (hg.min hh) (lt_min hg0 hh0) hB
  exact ⟨μ, hμ, hμB, (lt_min_iff.1 hgh).1, (lt_min_iff.1 hgh).2⟩

/-- The value equation `R ((X - r) (X - q)) (s) = 0`, solved for `q`. -/
private theorem succ_root_eq (d b s r q : ℝ)
    (h : (q - s) * (1 - s ^ 2 - (d * s - b) * (s - r)) = (s - r) * (1 - s ^ 2)) :
    (s ^ 2 - 1) * (2 * s - r - q) + (d * s - b) * ((s - r) * (s - q)) = 0 := by
  linear_combination h

/-- The successor-degree contradiction: for `E = (X - r) (X - q)` with `R E (s) = 0` and a
negative kernel `1 - s² + w(s) (s - r)`, the linear `F` whose root moves from `q` slightly
toward `r` violates the Wronskian sign of proper position at `s`. -/
private theorem succ_witness_false (c a d b s r q : ℝ) (hc : 0 ≤ c) (hd : 0 < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ x ∈ F.roots, -1 < x ∧ x < 1) →
      (∀ x ∈ E.roots, -1 < x ∧ x < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (hr : -1 < r ∧ r < 1) (hq : -1 < q ∧ q < 1) (hqr : q ≠ r)
    (hsr : s ≠ r) (hsq : s ≠ q)
    (hRE : (s ^ 2 - 1) * (2 * s - r - q) + (d * s - b) * ((s - r) * (s - q)) = 0)
    (hK : 1 - s ^ 2 + (c * s - a - (d * s - b)) * (s - r) < 0) : False := by
  set E := (X - C r) * (X - C q) with hEdef
  have hEmon : E.Monic := (monic_X_sub_C r).mul (monic_X_sub_C q)
  have hEpos : HasPosLeadingCoeff E := by
    change 0 < E.leadingCoeff
    rw [hEmon.leadingCoeff]
    exact one_pos
  have hEdeg : E.natDegree = 2 := by
    rw [hEdef, natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero q), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hEsplit : E.Splits := (Splits.X_sub_C r).mul (Splits.X_sub_C q)
  have hEi : ∀ x ∈ E.roots, -1 < x ∧ x < 1 := by
    intro x hx
    rw [hEdef, roots_mul hEmon.ne_zero, roots_X_sub_C, roots_X_sub_C, Multiset.mem_add,
      Multiset.mem_singleton, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [hr, hq]
  have hEs : E.eval s ≠ 0 := by
    simp only [hEdef, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_ne_zero.2 hsr) (sub_ne_zero.2 hsq)
  have hRs : (intervalLinearFactor d b E).eval s = 0 := by
    simp only [hEdef, intervalLinearFactor_eval, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    linear_combination hRE
  have hg : Continuous fun η : ℝ =>
      -((intervalLinearFactor c a (X - C (q + η * (r - q)))).eval s * E.eval s) := by
    simp only [intervalLinearFactor_eval, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_one, eval_sub, eval_X, eval_C]
    fun_prop
  have hg0 : 0 < -((intervalLinearFactor c a (X - C (q + 0 * (r - q)))).eval s * E.eval s) := by
    rw [zero_mul, add_zero]
    have hid : (s - r) ^ 2 * ((intervalLinearFactor c a (X - C q)).eval s * E.eval s) =
        E.eval s ^ 2 * (1 - s ^ 2 + (c * s - a - (d * s - b)) * (s - r)) := by
      simp only [hEdef, intervalLinearFactor_eval, derivative_sub, derivative_X, derivative_C,
        sub_zero, eval_one, eval_mul, eval_sub, eval_X, eval_C]
      linear_combination (s - r) * ((s - r) * (s - q)) * hRE
    have hneg : (s - r) ^ 2 * ((intervalLinearFactor c a (X - C q)).eval s * E.eval s) < 0 := by
      rw [hid]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hEs) hK
    exact neg_pos.2 (neg_of_mul_neg_right hneg (sq_nonneg _))
  obtain ⟨η, hη, hη1, hgη⟩ := exists_small_pos hg hg0 one_pos
  set f := q + η * (r - q) with hfdef
  have hfi : -1 < f ∧ f < 1 := by
    constructor <;> nlinarith [mul_pos hη (show 0 < 1 - η by linarith)]
  have hEf : E.eval f < 0 := by
    have h : E.eval f = η * (η - 1) * (r - q) ^ 2 := by
      simp only [hEdef, hfdef, eval_mul, eval_sub, eval_X, eval_C]
      ring
    rw [h]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hη (by linarith))
      (sq_pos_of_ne_zero (sub_ne_zero.2 hqr.symm))
  have hFpos : HasPosLeadingCoeff (X - C f) := by
    change 0 < (X - C f).leadingCoeff
    rw [leadingCoeff_X_sub_C]
    exact one_pos
  have hFdeg : (X - C f).natDegree = 1 := natDegree_X_sub_C f
  have hFE : StrictInterl (X - C f) E := strictInterl_of_eval_mul_derivative_nonpos hFpos
    (Splits.X_sub_C f) (by rw [roots_X_sub_C]; exact Multiset.nodup_singleton f) hEpos
    (by rw [hFdeg, hEdeg]; norm_num) (by rw [hFdeg, hEdeg]) fun x hx => by
      rw [root_X_sub_C.1 hx |>.symm, derivative_X_sub_C, eval_one, mul_one]
      exact hEf.le
  have hcop : IsCoprime (X - C f) E :=
    isCoprime_of_no_common_real_root_of_isRealRooted (X_sub_C_ne_zero f) (Splits.X_sub_C f)
      fun x hx hEx => by
        rw [← root_X_sub_C.1 hx] at hEx
        exact hEf.ne hEx.eq_zero
  have hFi : ∀ x ∈ (X - C f).roots, -1 < x ∧ x < 1 := by
    intro x hx
    rw [roots_X_sub_C, Multiset.mem_singleton] at hx
    rw [hx]
    exact hfi
  have hout := hall _ _ (hFE.toInterlaces (by rw [hFdeg, hEdeg])) hcop hFdeg hFpos hEpos hFi hEi
  have hW := wronskian_eval_nonneg_of_strictInterl
    (intervalLinearFactor_hasPosLeadingCoeff_of_pos d b hEpos (by rw [hEdeg]; push_cast; linarith))
    (intervalLinearFactor_hasPosLeadingCoeff_of_pos c a hFpos (by rw [hFdeg]; push_cast; linarith))
    hout s
  rw [wronskian_eval_right_root _ hRs] at hW
  have hder := eval_derivative_mul_pos_of_nonneg d b s hd.le hEsplit (by rw [hEdeg]; norm_num)
    hEi hEs hRs
  nlinarith [mul_nonneg hW (sq_nonneg (E.eval s)), mul_pos hder hgη]

/-- `w(1) ≤ 2`: a root `s` of `R E` near `1` and roots of `E` near `1` and below `s`. -/
private theorem succ_right_upper (c a d b : ℝ) (hc : 0 ≤ c) (hb : |b| < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ x ∈ F.roots, -1 < x ∧ x < 1) →
      (∀ x ∈ E.roots, -1 < x ∧ x < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    c - d + b - a ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hb
  obtain ⟨ε, hε, hε2, h₁, h₂⟩ := exists_small_pos₂
    (g := fun ε => c * (1 - ε) - a - (d * (1 - ε) - b) - (1 - ε) - 1)
    (h := fun ε => (d + 2) * (1 - ε) - b) (by fun_prop) (by fun_prop)
    (by simp only [sub_zero]; linarith) (by simp only [sub_zero]; linarith)
    (show (0 : ℝ) < 2 by norm_num)
  set s := 1 - ε with hsdef
  have hs₁ : -1 < s := by linarith
  have hs₂ : s < 1 := by linarith
  obtain ⟨ρ, hρ, hρε, h₃, h₄⟩ := exists_small_pos₂
    (g := fun ρ => -(1 - s ^ 2 + (c * s - a - (d * s - b)) * (s - (1 - ρ))))
    (h := fun ρ => 1 - s ^ 2 - (d * s - b) * (s - (1 - ρ)) - (1 - ρ - s) * (1 - s))
    (by fun_prop) (by fun_prop)
    (by simp only [sub_zero]; nlinarith [mul_pos (show 0 < 1 - s by linarith) h₁])
    (by simp only [sub_zero]; nlinarith [mul_pos (show 0 < 1 - s by linarith) h₂]) hε
  set r := 1 - ρ with hrdef
  set D := 1 - s ^ 2 - (d * s - b) * (s - r) with hDdef
  have hsr : s < r := by linarith
  have hD : 0 < D := by nlinarith [mul_pos (sub_pos.2 hsr) (show 0 < 1 - s by linarith)]
  obtain ⟨q, hq⟩ : ∃ q, (q - s) * D = (s - r) * (1 - s ^ 2) :=
    ⟨s + (s - r) * (1 - s ^ 2) / D, by rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne']⟩
  have hqs : q < s := by
    have h' : (q - s) * D < 0 := by
      rw [hq]
      exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
    linarith [neg_of_mul_neg_left h' hD.le]
  have hq1 : -1 < q := by
    have h' : (q + 1) * D = (1 + s) * (D - (r - s) * (1 - s)) := by linear_combination hq
    have h'' : 0 < (q + 1) * D := by
      rw [h']
      exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left h'' hD.le]
  exact succ_witness_false c a d b s r q hc (by linarith [abs_nonneg b]) hall
    ⟨by linarith, by linarith⟩ ⟨hq1, by linarith⟩ (by linarith) hsr.ne hqs.ne'
    (succ_root_eq d b s r q hq) (by linarith)

/-- `w(-1) ≤ 0`: a root `s` of `R E` near `-1` and roots of `E` near `1` and above `s`. -/
private theorem succ_left_upper (c a d b : ℝ) (hc : 0 ≤ c) (hb : |b| < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ x ∈ F.roots, -1 < x ∧ x < 1) →
      (∀ x ∈ E.roots, -1 < x ∧ x < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    d - c + b - a ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hb
  obtain ⟨ε, hε, hε2, h₁, h₂⟩ := exists_small_pos₂
    (g := fun ε => c * (-1 + ε) - a - (d * (-1 + ε) - b) - (-1 + ε) - 1)
    (h := fun ε => -((d + 2) * (-1 + ε) - b + 2)) (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; linarith) (by simp only [add_zero]; linarith)
    (show (0 : ℝ) < 2 by norm_num)
  set s := -1 + ε with hsdef
  have hs₁ : -1 < s := by linarith
  have hs₂ : s < 1 := by linarith
  obtain ⟨ρ, hρ, hρε, h₃, h₄⟩ := exists_small_pos₂
    (g := fun ρ => -(1 - s ^ 2 + (c * s - a - (d * s - b)) * (s - (1 - ρ))))
    (h := fun ρ => -(2 * (1 - s ^ 2) - (d * s - b) * (s - (1 - ρ))))
    (by fun_prop) (by fun_prop)
    (by simp only [sub_zero]; nlinarith [mul_pos (show 0 < 1 - s by linarith) h₁])
    (by simp only [sub_zero]; nlinarith [mul_pos (show 0 < 1 - s by linarith) h₂])
    (show 0 < 1 - s by linarith)
  set r := 1 - ρ with hrdef
  set D := 1 - s ^ 2 - (d * s - b) * (s - r) with hDdef
  have hsr : s < r := by linarith
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  have hD : D < 0 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, (q - s) * D = (s - r) * (1 - s ^ 2) :=
    ⟨s + (s - r) * (1 - s ^ 2) / D, by rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne]⟩
  have hqs : s < q := by
    have h' : 0 < (q - s) * (-D) := by
      rw [mul_neg, hq]
      nlinarith [mul_pos (sub_pos.2 hsr) hs2]
    linarith [pos_of_mul_pos_left h' (by linarith)]
  have hqr : q < r := by
    have h' : (r - q) * (-D) = (r - s) * (-D - (1 - s ^ 2)) := by linear_combination hq
    have h'' : 0 < (r - q) * (-D) := by
      rw [h']
      exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left h'' (by linarith)]
  exact succ_witness_false c a d b s r q hc (by linarith [abs_nonneg b]) hall
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hqr.ne hsr.ne hqs.ne
    (succ_root_eq d b s r q hq) (by linarith)

/-- `w(-1) ≥ -2`: a root `s` of `R E` near `-1` and roots of `E` near `-1` and above `s`. -/
private theorem succ_left_lower (c a d b : ℝ) (hc : 0 ≤ c) (hb : |b| < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ x ∈ F.roots, -1 < x ∧ x < 1) →
      (∀ x ∈ E.roots, -1 < x ∧ x < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    -2 ≤ d - c + b - a := by
  by_contra h
  push Not at h
  obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hb
  obtain ⟨ε, hε, hε2, h₁, h₂⟩ := exists_small_pos₂
    (g := fun ε => (-1 + ε) - 1 - (c * (-1 + ε) - a - (d * (-1 + ε) - b)))
    (h := fun ε => b - (d + 2) * (-1 + ε)) (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; linarith) (by simp only [add_zero]; linarith)
    (show (0 : ℝ) < 2 by norm_num)
  set s := -1 + ε with hsdef
  have hs₁ : -1 < s := by linarith
  have hs₂ : s < 1 := by linarith
  obtain ⟨ρ, hρ, hρε, h₃, h₄⟩ := exists_small_pos₂
    (g := fun ρ => -(1 - s ^ 2 + (c * s - a - (d * s - b)) * (s - (-1 + ρ))))
    (h := fun ρ => 1 - s ^ 2 - (d * s - b) * (s - (-1 + ρ)) - (s - (-1 + ρ)) * (1 + s))
    (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₁])
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₂]) hε
  set r := -1 + ρ with hrdef
  set D := 1 - s ^ 2 - (d * s - b) * (s - r) with hDdef
  have hrs : r < s := by linarith
  have hD : 0 < D := by nlinarith [mul_pos (sub_pos.2 hrs) (show 0 < 1 + s by linarith)]
  obtain ⟨q, hq⟩ : ∃ q, (q - s) * D = (s - r) * (1 - s ^ 2) :=
    ⟨s + (s - r) * (1 - s ^ 2) / D, by rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne']⟩
  have hqs : s < q := by
    have h' : 0 < (q - s) * D := by
      rw [hq]
      exact mul_pos (by linarith) (by nlinarith)
    linarith [pos_of_mul_pos_left h' hD.le]
  have hq1 : q < 1 := by
    have h' : (1 - q) * D = (1 - s) * (D - (s - r) * (1 + s)) := by linear_combination -hq
    have h'' : 0 < (1 - q) * D := by
      rw [h']
      exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left h'' hD.le]
  exact succ_witness_false c a d b s r q hc (by linarith [abs_nonneg b]) hall
    ⟨by linarith, by linarith⟩ ⟨by linarith, hq1⟩ (by linarith) hrs.ne' hqs.ne
    (succ_root_eq d b s r q hq) (by linarith)

/-- `w(1) ≥ 0`: a root `s` of `R E` near `1` and roots of `E` near `-1` and below `s`. -/
private theorem succ_right_lower (c a d b : ℝ) (hc : 0 ≤ c) (hb : |b| < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ x ∈ F.roots, -1 < x ∧ x < 1) →
      (∀ x ∈ E.roots, -1 < x ∧ x < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    0 ≤ c - d + b - a := by
  by_contra h
  push Not at h
  obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hb
  obtain ⟨ε, hε, hε2, h₁, h₂⟩ := exists_small_pos₂
    (g := fun ε => (1 - ε) - 1 - (c * (1 - ε) - a - (d * (1 - ε) - b)))
    (h := fun ε => (d + 2) * (1 - ε) - b - 2) (by fun_prop) (by fun_prop)
    (by simp only [sub_zero]; linarith) (by simp only [sub_zero]; linarith)
    (show (0 : ℝ) < 2 by norm_num)
  set s := 1 - ε with hsdef
  have hs₁ : -1 < s := by linarith
  have hs₂ : s < 1 := by linarith
  obtain ⟨ρ, hρ, hρε, h₃, h₄⟩ := exists_small_pos₂
    (g := fun ρ => -(1 - s ^ 2 + (c * s - a - (d * s - b)) * (s - (-1 + ρ))))
    (h := fun ρ => -(2 * (1 - s ^ 2) - (d * s - b) * (s - (-1 + ρ))))
    (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₁])
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₂])
    (show 0 < 1 + s by linarith)
  set r := -1 + ρ with hrdef
  set D := 1 - s ^ 2 - (d * s - b) * (s - r) with hDdef
  have hrs : r < s := by linarith
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  have hD : D < 0 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, (q - s) * D = (s - r) * (1 - s ^ 2) :=
    ⟨s + (s - r) * (1 - s ^ 2) / D, by rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne]⟩
  have hqs : q < s := by
    have h' : 0 < (s - q) * (-D) := by
      have : (s - q) * (-D) = (s - r) * (1 - s ^ 2) := by linear_combination hq
      rw [this]
      exact mul_pos (by linarith) hs2
    linarith [pos_of_mul_pos_left h' (by linarith)]
  have hqr : r < q := by
    have h' : (q - r) * (-D) = (s - r) * (-D - (1 - s ^ 2)) := by linear_combination -hq
    have h'' : 0 < (q - r) * (-D) := by
      rw [h']
      exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left h'' (by linarith)]
  exact succ_witness_false c a d b s r q hc (by linarith [abs_nonneg b]) hall
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hqr.ne' hrs.ne' hqs.ne'
    (succ_root_eq d b s r q hq) (by linarith)

/-- **Successor-degree necessity from test pairs of degrees `(1, 2)`.** Let `c ≥ 0` and
`|b| < d`. If `T = (X² - 1) ∂ + c X - a`, `R = (X² - 1) ∂ + d X - b` map every coprime
interlacing pair `F ≪ E` with `deg F = 1`, positive leading coefficients and roots in
`(-1, 1)` to a pair in (possibly weak) proper position, then
`|c s - a - (d s - b) - s| ≤ 1` on `(-1, 1)` (RealRooted issue #2669, comment of
2026-12-01, Section 4). -/
theorem intervalLinearFactor_bound_of_forall_deg_one_two (c a d b : ℝ) (hc : 0 ≤ c)
    (hb : |b| < d)
    (hall : ∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ x ∈ F.roots, -1 < x ∧ x < 1) →
      (∀ x ∈ E.roots, -1 < x ∧ x < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (s : ℝ) (hs₁ : -1 < s) (hs₂ : s < 1) :
    |c * s - a - (d * s - b) - s| ≤ 1 :=
  (successorBound_iff_endpoints c a d b).2
    ⟨⟨succ_left_lower c a d b hc hb hall, succ_left_upper c a d b hc hb hall⟩,
      succ_right_lower c a d b hc hb hall, succ_right_upper c a d b hc hb hall⟩ s hs₁ hs₂

/-- **Finite test for successor degree (RealRooted issue #2669).** For `|a| < c` and
`|b| < d`, the diagonal pair `(T, R)` preserves coprime successor-degree interlacing of all
interval-rooted polynomials as soon as it does so for input pairs of degrees `(1, 2)`. -/
theorem intervalLinearFactor_interlaces_iff_deg_one_two (c a d b : ℝ) (ha : |a| < c)
    (hb : |b| < d) :
    (∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → HasPosLeadingCoeff F →
      HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      Interlaces (intervalLinearFactor c a F) (intervalLinearFactor d b E)) ↔
    (∀ F E : ℝ[X], Interlaces F E → IsCoprime F E → F.natDegree = 1 →
      HasPosLeadingCoeff F → HasPosLeadingCoeff E → (∀ r ∈ F.roots, -1 < r ∧ r < 1) →
      (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      Interlaces (intervalLinearFactor c a F) (intervalLinearFactor d b E)) := by
  refine ⟨fun h F E h₁ h₂ _ h₄ h₅ h₆ h₇ => h F E h₁ h₂ h₄ h₅ h₆ h₇, fun h => ?_⟩
  refine (intervalLinearFactor_interlaces_iff c a d b ha hb).2 ?_
  exact intervalLinearFactor_bound_of_forall_deg_one_two c a d b ((abs_nonneg a).trans ha.le)
    hb fun F E h₁ h₂ h₃ h₄ h₅ h₆ h₇ => (h F E h₁ h₂ h₃ h₄ h₅ h₆ h₇).toStrictInterl

/-! ### Equal degree: test pairs of degrees `(2, 2)` suffice -/

/-- The degree-two upper witness: `F = (X - α)(X - q)` with `T F (s) = 0` and a negative
kernel `(1 + s)(1 - α) - w(s)(s - α)`, against a small perturbation of `(X - q)(X - 1)`. -/
private theorem sameDegree_two_upper_core (c a d b s α q : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 2 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (hα : -1 < α) (hαq : α < q) (hq : q < 1) (hs : s < 1) (hsα : s ≠ α) (hsq : s ≠ q)
    (hTF : (s ^ 2 - 1) * (2 * s - α - q) + (c * s - a) * ((s - α) * (s - q)) = 0)
    (hK : (1 + s) * (1 - α) - (c * s - a - (d * s - b)) * (s - α) < 0) : False := by
  set G := X - C q with hGdef
  have hF : rootPoly [α, q] = (X - C α) * G := by
    simp [rootPoly_cons, rootPoly_nil, hGdef]
  have hGs : G.eval s ≠ 0 := by
    simp only [hGdef, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.2 hsq
  have hsα' : s - α ≠ 0 := sub_ne_zero.2 hsα
  have hFeval : (rootPoly [α, q]).eval s = (s - α) * G.eval s := by
    rw [hF, eval_mul]
    simp
  have hFs : (rootPoly [α, q]).eval s ≠ 0 := by
    rw [hFeval]
    exact mul_ne_zero hsα' hGs
  have hT : (intervalLinearFactor c a (rootPoly [α, q])).eval s = 0 := by
    rw [hF]
    simp only [hGdef, intervalLinearFactor_eval, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    linear_combination hTF
  have hE0 : rootPoly [q - 0, 1 - 0] = (X - C 1) * G := by
    simp only [sub_zero, rootPoly_cons, rootPoly_nil, mul_one, hGdef]
    ring
  have hg : Continuous fun μ : ℝ => (intervalLinearFactor d b
      (rootPoly [q - μ, 1 - μ])).eval s * (rootPoly [α, q]).eval s := by
    simp only [rootPoly_cons, rootPoly_nil, mul_one, intervalLinearFactor_eval, derivative_mul,
      derivative_sub, derivative_X, derivative_C, eval_mul, eval_sub, eval_add, eval_X, eval_C,
      eval_one]
    fun_prop
  have hg0 : 0 < (intervalLinearFactor d b (rootPoly [q - 0, 1 - 0])).eval s *
      (rootPoly [α, q]).eval s := by
    have hid : (s - α) ^ 2 * (intervalLinearFactor d b ((X - C 1) * G)).eval s =
        (s - 1) * (s - α) * (intervalLinearFactor c a ((X - C α) * G)).eval s +
          (s - α) * G.eval s * (s - 1) *
            ((1 + s) * (1 - α) - (c * s - a - (d * s - b)) * (s - α)) := by
      simp only [intervalLinearFactor_eval, derivative_mul, derivative_sub, derivative_X,
        derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      ring
    rw [← hF, hT, mul_zero, zero_add] at hid
    have hprod : (s - α) ^ 2 * ((intervalLinearFactor d b ((X - C 1) * G)).eval s *
        (rootPoly [α, q]).eval s) = ((s - α) * G.eval s) ^ 2 *
          ((s - 1) * ((1 + s) * (1 - α) - (c * s - a - (d * s - b)) * (s - α))) := by
      rw [hFeval]
      linear_combination ((s - α) * G.eval s) * hid
    have hpos : 0 < (s - α) ^ 2 * ((intervalLinearFactor d b ((X - C 1) * G)).eval s *
        (rootPoly [α, q]).eval s) := by
      rw [hprod]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hsα' hGs))
        (mul_pos_of_neg_of_neg (by linarith) hK)
    rw [hE0]
    exact pos_of_mul_pos_right hpos (sq_nonneg _)
  obtain ⟨μ, hμ, hμB, hgμ⟩ := exists_small_pos hg hg0 (lt_min (sub_pos.2 hαq) (sub_pos.2 hq))
  have hμ₁ := hμB.trans_le (min_le_left _ _)
  have hμ₂ := hμB.trans_le (min_le_right _ _)
  refine sameDegree_witness_false c a d b s hc hd (ss := [α, q]) (rs := [q - μ, 1 - μ]) hall
    rfl (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ ?_ hT hFs hgμ
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    linarith
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    linarith
  · simp only [ListAlternates, ListInterlaces, and_true]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> linarith
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith

/-- `w(1) ≤ 2` from degree-two pairs: `s` near `1`, `α` near `-1` and `q ∈ (α, s)`. -/
private theorem sameDegree_two_right_upper (c a d b : ℝ) (ha : |a| < c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 2 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    c - d + b - a ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  obtain ⟨ε, hε, hε2, h₁, h₂⟩ := exists_small_pos₂
    (g := fun ε => c * (1 - ε) - a - (d * (1 - ε) - b) - 2)
    (h := fun ε => (c + 2) * (1 - ε) - a - 2) (by fun_prop) (by fun_prop)
    (by simp only [sub_zero]; linarith) (by simp only [sub_zero]; linarith)
    (show (0 : ℝ) < 2 by norm_num)
  set s := 1 - ε with hsdef
  have hs₁ : -1 < s := by linarith
  have hs₂ : s < 1 := by linarith
  obtain ⟨ρ, hρ, hρε, h₃, h₄⟩ := exists_small_pos₂
    (g := fun ρ => -((1 + s) * (1 - (-1 + ρ)) - (c * s - a - (d * s - b)) * (s - (-1 + ρ))))
    (h := fun ρ => -(2 * (1 - s ^ 2) - (c * s - a) * (s - (-1 + ρ))))
    (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₁])
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₂])
    (show 0 < 1 + s by linarith)
  set α := -1 + ρ with hαdef
  set D := 1 - s ^ 2 - (c * s - a) * (s - α) with hDdef
  have hαs : α < s := by linarith
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  have hD : D < 0 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, (q - s) * D = (s - α) * (1 - s ^ 2) :=
    ⟨s + (s - α) * (1 - s ^ 2) / D, by rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne]⟩
  have hqs : q < s := by
    have h' : 0 < (s - q) * (-D) := by
      have : (s - q) * (-D) = (s - α) * (1 - s ^ 2) := by linear_combination hq
      rw [this]
      exact mul_pos (by linarith) hs2
    linarith [pos_of_mul_pos_left h' (by linarith)]
  have hαq : α < q := by
    have h' : (q - α) * (-D) = (s - α) * (-D - (1 - s ^ 2)) := by linear_combination -hq
    have h'' : 0 < (q - α) * (-D) := by
      rw [h']
      exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left h'' (by linarith)]
  exact sameDegree_two_upper_core c a d b s α q ((abs_nonneg a).trans ha.le) hd hall
    (by linarith) hαq (by linarith) hs₂ hαs.ne' hqs.ne' (succ_root_eq c a s α q hq)
    (by linarith)

/-- `w(-1) ≤ 2` from degree-two pairs: `s` and `α < s` near `-1` and `q ∈ (s, 1)`. -/
private theorem sameDegree_two_left_upper (c a d b : ℝ) (ha : |a| < c) (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 2 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) :
    d - c + b - a ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  obtain ⟨ε, hε, hε2, h₁, h₂⟩ := exists_small_pos₂
    (g := fun ε => c * (-1 + ε) - a - (d * (-1 + ε) - b) - 2)
    (h := fun ε => a - (c + 2) * (-1 + ε)) (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; linarith) (by simp only [add_zero]; linarith)
    (show (0 : ℝ) < 2 by norm_num)
  set s := -1 + ε with hsdef
  have hs₁ : -1 < s := by linarith
  have hs₂ : s < 1 := by linarith
  obtain ⟨ρ, hρ, hρε, h₃, h₄⟩ := exists_small_pos₂
    (g := fun ρ => -((1 + s) * (1 - (-1 + ρ)) - (c * s - a - (d * s - b)) * (s - (-1 + ρ))))
    (h := fun ρ => 1 - s ^ 2 - (c * s - a) * (s - (-1 + ρ)) - (s - (-1 + ρ)) * (1 + s))
    (by fun_prop) (by fun_prop)
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₁])
    (by simp only [add_zero]; nlinarith [mul_pos (show 0 < 1 + s by linarith) h₂]) hε
  set α := -1 + ρ with hαdef
  set D := 1 - s ^ 2 - (c * s - a) * (s - α) with hDdef
  have hαs : α < s := by linarith
  have hD : 0 < D := by nlinarith [mul_pos (sub_pos.2 hαs) (show 0 < 1 + s by linarith)]
  obtain ⟨q, hq⟩ : ∃ q, (q - s) * D = (s - α) * (1 - s ^ 2) :=
    ⟨s + (s - α) * (1 - s ^ 2) / D, by rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne']⟩
  have hqs : s < q := by
    have h' : 0 < (q - s) * D := by
      rw [hq]
      exact mul_pos (by linarith) (by nlinarith)
    linarith [pos_of_mul_pos_left h' hD.le]
  have hq1 : q < 1 := by
    have h' : (1 - q) * D = (1 - s) * (D - (s - α) * (1 + s)) := by linear_combination -hq
    have h'' : 0 < (1 - q) * D := by
      rw [h']
      exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left h'' hD.le]
  exact sameDegree_two_upper_core c a d b s α q ((abs_nonneg a).trans ha.le) hd hall
    (by linarith) (by linarith) hq1 hs₂ hαs.ne' hqs.ne (succ_root_eq c a s α q hq)
    (by linarith)

/-- **Equal-degree necessity from test pairs of degrees `(2, 2)`.** Let `|a| < c` and
`d ≥ 0`. If `T = (X² - 1) ∂ + c X - a`, `R = (X² - 1) ∂ + d X - b` map every coprime ordered
pair `F ≪ E` of degrees `(2, 2)` with positive leading coefficients and roots in `(-1, 1)` to a
pair in (possibly weak) proper position, then `0 ≤ c s - a - (d s - b) ≤ 2` on `(-1, 1)`
(RealRooted issue #2669, comment of 2026-12-01, Section 4). -/
theorem intervalLinearFactor_sameDegree_bound_of_forall_deg_two (c a d b : ℝ) (ha : |a| < c)
    (hd : 0 ≤ d)
    (hall : ∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 2 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E))
    (s : ℝ) (hs₁ : -1 < s) (hs₂ : s < 1) :
    0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2 := by
  refine ⟨sameDegree_lower c a d b ((abs_nonneg a).trans ha.le) hd hall s hs₁ hs₂, ?_⟩
  have h₁ := sameDegree_two_left_upper c a d b ha hd hall
  have h₂ := sameDegree_two_right_upper c a d b ha hd hall
  nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith) (show 0 ≤ 2 - (d - c + b - a) by linarith),
    mul_nonneg (show 0 ≤ 1 + s by linarith) (show 0 ≤ 2 - (c - d + b - a) by linarith)]

/-- **Finite test for equal degree (RealRooted issue #2669).** For `|a| < c` and `|b| < d`,
the diagonal pair `(T, R)` preserves coprime ordered interlacing of equal positive degree for
all interval-rooted polynomials as soon as it does so for input pairs of degrees `(2, 2)`. -/
theorem intervalLinearFactor_strictInterl_sameDegree_iff_deg_two (c a d b : ℝ) (ha : |a| < c)
    (hb : |b| < d) :
    (∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree ≠ 0 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) ↔
    (∀ F E : ℝ[X], StrictInterl F E → IsCoprime F E → F.natDegree = E.natDegree →
      F.natDegree = 2 → HasPosLeadingCoeff F → HasPosLeadingCoeff E →
      (∀ r ∈ F.roots, -1 < r ∧ r < 1) → (∀ r ∈ E.roots, -1 < r ∧ r < 1) →
      StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) := by
  refine ⟨fun h F E h₁ h₂ h₃ h₄ => h F E h₁ h₂ h₃ (by lia), fun h => ?_⟩
  exact (intervalLinearFactor_strictInterl_sameDegree_iff c a d b ha hb).2
    (intervalLinearFactor_sameDegree_bound_of_forall_deg_two c a d b ha
      ((abs_nonneg b).trans hb.le) h)

end RealRooted.IntervalDifferential
