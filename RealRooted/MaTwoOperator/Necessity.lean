module

public import RealRooted.MaTwoOperator.Defs
import RealRooted.MaTwoOperator.Op
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.Interlacing.OuterDifference
import RealRooted.MaTwoOperator.PartialFractions
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Ma's two-operator interlacing problem: necessity of the parameter range

If `0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1` fail, there is an admissible pair `F ≪ G` (with `G`
a cubic) such that `op α β F` does not interlace `op a b G` (Shi-Mei Ma, Theorem B;
RealRooted issue #2972).

Write `A = α - a`, `B = β - b`, `D(x) = A (x + 1) + B (x - 1)` and
`K(x, u) = 1 - x² + D(x) (x - u)`.

1. `exists_bad_point`: failure of the parameter range gives interior `x ≠ u` with
   `K(x, u) < 0`.
2. `exists_cubic_roots`, `eval_op_cubic_eq_zero`: the cubic `G = (X - u)(X - v)(X - w)` with
   `1/(x-u) + 1/(x-v) + 1/(x-w) = a/(1-x) - b/(1+x)` has `(op a b G)(x) = 0`.
3. `admissible_cubic`: `F = (X - v)(X - w) + ε ((X - u)(X - w) + (X - u)(X - v))` gives an
   admissible pair, by the right-root criterion.
4. `eval_op_cubic_mul_eval`: the sign identity for `(op α β F)(x) G(x)`.
5. `not_strictInterl_of_eval_mul_neg`: a negative value of `(op α β F)(x) G(x)` at a root `x`
   of `op a b G` rules out `op α β F ≪ op a b G`.
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted.MaTwoOperator

/-- A continuous function negative at `0` is negative at some point of `(0, 1)`. -/
private theorem exists_pos_lt_one_of_continuous {h : ℝ → ℝ} (hc : Continuous h) (h0 : h 0 < 0) :
    ∃ t, 0 < t ∧ t < 1 ∧ h t < 0 := by
  have h1 : ∀ᶠ t in 𝓝 0, h t < 0 := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  obtain ⟨t, ht, ht'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  exact ⟨t, ht'.1, ht'.2, ht⟩

/-- **Bad point.** If the parameter range of Theorem B fails, there are interior points
`x ≠ u` with `1 - x² + ((α - a)(x + 1) + (β - b)(x - 1))(x - u) < 0`. -/
theorem exists_bad_point {α β a b : ℝ} (hbad : ¬ ParamOK α β a b) :
    ∃ x u : ℝ, -1 < x ∧ x < 1 ∧ -1 < u ∧ u < 1 ∧ u ≠ x ∧
      1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - u) < 0 := by
  set A := α - a
  set B := β - b
  have hcases : A < 0 ∨ 1 < A ∨ B < 0 ∨ 1 < B := by
    unfold ParamOK at hbad
    by_contra h
    push Not at h
    exact hbad ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1],
      by linarith [h.2.2.2]⟩
  rcases hcases with hA | hA | hB | hB
  · -- `x = 1 - t`, `u = -1 + t`
    obtain ⟨t, ht0, ht1, ht⟩ := exists_pos_lt_one_of_continuous
      (h := fun t ↦ 1 - (1 - t) ^ 2 + (A * (1 - t + 1) + B * (1 - t - 1)) * (1 - t - (-1 + t)))
      (by fun_prop) (by norm_num; linarith)
    refine ⟨1 - t, -1 + t, by linarith, by linarith, by linarith, by linarith, ?_, ht⟩
    intro h
    have : t = 1 := by linarith
    linarith
  · -- `x = 1 - t`, `u = 1 - t²`
    obtain ⟨t, ht0, ht1, ht⟩ := exists_pos_lt_one_of_continuous
      (h := fun t ↦ (2 - t) - (A * (2 - t) - B * t) * (1 - t)) (by fun_prop)
      (by norm_num; linarith)
    refine ⟨1 - t, 1 - t ^ 2, by linarith, by linarith, by nlinarith, by nlinarith, ?_, ?_⟩
    · intro h
      nlinarith
    · have e : 1 - (1 - t) ^ 2 + (A * (1 - t + 1) + B * (1 - t - 1)) * (1 - t - (1 - t ^ 2)) =
          t * ((2 - t) - (A * (2 - t) - B * t) * (1 - t)) := by ring
      rw [e]
      exact mul_neg_of_pos_of_neg ht0 ht
  · -- `x = -1 + t`, `u = 1 - t`
    obtain ⟨t, ht0, ht1, ht⟩ := exists_pos_lt_one_of_continuous
      (h := fun t ↦ 1 - (-1 + t) ^ 2 + (A * (-1 + t + 1) + B * (-1 + t - 1)) * (-1 + t - (1 - t)))
      (by fun_prop) (by norm_num; linarith)
    refine ⟨-1 + t, 1 - t, by linarith, by linarith, by linarith, by linarith, ?_, ht⟩
    intro h
    have : t = 1 := by linarith
    linarith
  · -- `x = -1 + t`, `u = -1 + t²`
    obtain ⟨t, ht0, ht1, ht⟩ := exists_pos_lt_one_of_continuous
      (h := fun t ↦ (2 - t) + (A * t + B * t - 2 * B) * (1 - t)) (by fun_prop)
      (by norm_num; linarith)
    refine ⟨-1 + t, -1 + t ^ 2, by linarith, by linarith, by nlinarith, by nlinarith, ?_, ?_⟩
    · intro h
      nlinarith
    · have e : 1 - (-1 + t) ^ 2 + (A * (-1 + t + 1) + B * (-1 + t - 1)) * (-1 + t - (-1 + t ^ 2)) =
          t * ((2 - t) + (A * t + B * t - 2 * B) * (1 - t)) := by ring
      rw [e]
      exact mul_neg_of_pos_of_neg ht0 ht

/-- **Two extra roots.** For interior `x ≠ u` and any `c`, there are interior `v < x < w`,
both different from `u`, with `1/(x - v) + 1/(x - w) = c`. -/
theorem exists_cubic_roots {x u : ℝ} (hx1 : -1 < x) (hx2 : x < 1) (hux : u ≠ x) (c : ℝ) :
    ∃ v w : ℝ, -1 < v ∧ v < x ∧ x < w ∧ w < 1 ∧ v ≠ u ∧ w ≠ u ∧
      1 / (x - v) + 1 / (x - w) = c := by
  have hxu : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr hux.symm)
  set δ := min (min |x - u| (x + 1)) (1 - x) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hxu (by linarith)) (by linarith)
  have hδ1 : δ ≤ |x - u| := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ x + 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 - x := min_le_right _ _
  set R := 1 / δ + |c| + 1 with hR
  have hc := le_abs_self c
  have hδinv : 0 < 1 / δ := by positivity
  have hR0 : 0 < R := by positivity
  have hRc : 1 / δ < R - c := by linarith [abs_nonneg c]
  have hRc0 : 0 < R - c := hδinv.trans hRc
  have hsmall : ∀ s, 1 / δ < s → 0 < 1 / s ∧ 1 / s < δ := by
    intro s hs
    have hs0 : 0 < s := hδinv.trans hs
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hs0]
    rw [div_lt_iff₀ hδ0] at hs
    linarith
  obtain ⟨h1, h2⟩ := hsmall R (by linarith [abs_nonneg c])
  obtain ⟨h3, h4⟩ := hsmall (R - c) hRc
  refine ⟨x - 1 / R, x + 1 / (R - c), by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_⟩
  · intro h
    have : |x - u| = 1 / R := by rw [← h]; simp; linarith
    linarith
  · intro h
    have : |x - u| = 1 / (R - c) := by rw [← h]; simp; linarith
    linarith
  · have e1 : x - (x - 1 / R) = 1 / R := by ring
    have e2 : x - (x + 1 / (R - c)) = -(1 / (R - c)) := by ring
    rw [e1, e2]
    simp

/-- The value at `x` of the derivative of `(X - u)(X - v)(X - w)`. -/
private theorem eval_derivative_cubic (u v w x : ℝ) :
    (derivative ((X - C u) * (X - C v) * (X - C w))).eval x =
      (x - v) * (x - w) + (x - u) * (x - w) + (x - u) * (x - v) := by
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, one_mul, mul_one]
  ring

private theorem eval_cubic (u v w x : ℝ) :
    ((X - C u) * (X - C v) * (X - C w)).eval x = (x - u) * (x - v) * (x - w) := by
  simp

/-- **The cubic.** If `1/(x - u) + 1/(x - v) + 1/(x - w) = a/(1 - x) - b/(1 + x)`, then `x` is
a root of `op a b ((X - u)(X - v)(X - w))`. -/
theorem eval_op_cubic_eq_zero {a b x u v w : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) (hu : x ≠ u)
    (hv : x ≠ v) (hw : x ≠ w)
    (hsum : 1 / (x - u) + 1 / (x - v) + 1 / (x - w) = a / (1 - x) - b / (1 + x)) :
    (op a b ((X - C u) * (X - C v) * (X - C w))).IsRoot x := by
  rw [IsRoot.def, eval_op, eval_derivative_cubic, eval_cubic]
  have hu' : x - u ≠ 0 := sub_ne_zero.mpr hu
  have hv' : x - v ≠ 0 := sub_ne_zero.mpr hv
  have hw' : x - w ≠ 0 := sub_ne_zero.mpr hw
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := fun h ↦ hx2 (by linarith)
  have key : (x - v) * (x - w) + (x - u) * (x - w) + (x - u) * (x - v) =
      (x - u) * (x - v) * (x - w) * (a / (1 - x) - b / (1 + x)) := by
    rw [← hsum]
    field_simp
  have key2 : (x ^ 2 - 1) * (a / (1 - x) - b / (1 + x)) =
      -(a * (x + 1) + b * (x - 1)) := by
    field_simp
    ring
  rw [key]
  linear_combination (x - u) * (x - v) * (x - w) * key2

/-- **Sign identity.** At a root `x` of `op a b G` with `G = (X - u)(X - v)(X - w)` and
`F = (X - v)(X - w) + ε ((X - u)(X - w) + (X - u)(X - v))`, the value
`(op α β F)(x) G(x)` equals `Σ_r c_r (G(x)/(x - r))² K(x, r)` with residues `c = (1, ε, ε)`. -/
theorem eval_op_cubic_mul_eval {α β a b x u v w ε : ℝ}
    (hx : (op a b ((X - C u) * (X - C v) * (X - C w))).IsRoot x) :
    (op α β ((X - C v) * (X - C w) + C ε * ((X - C u) * (X - C w) + (X - C u) * (X - C v)))).eval
        x * ((X - C u) * (X - C v) * (X - C w)).eval x =
      (x - v) ^ 2 * (x - w) ^ 2 *
          (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - u)) +
        ε * ((x - u) ^ 2 * (x - w) ^ 2 *
            (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - v)) +
          (x - u) ^ 2 * (x - v) ^ 2 *
            (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - w))) := by
  rw [eval_op_mul_eval_of_isRoot hx, eval_derivative_cubic, eval_cubic]
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
    sub_zero, zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    one_mul, mul_one]
  ring

/-- **Admissible input pair.** For distinct interior `u, v, w` and `ε > 0`, the pair
`F = (X - v)(X - w) + ε ((X - u)(X - w) + (X - u)(X - v))`, `G = (X - u)(X - v)(X - w)` is
admissible. -/
theorem admissible_cubic {u v w ε : ℝ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : -1 < u ∧ u < 1) (hv : -1 < v ∧ v < 1) (hw : -1 < w ∧ w < 1) (hε : 0 < ε) :
    Admissible ((X - C v) * (X - C w) + C ε * ((X - C u) * (X - C w) + (X - C u) * (X - C v)))
      ((X - C u) * (X - C v) * (X - C w)) := by
  set F := (X - C v) * (X - C w) + C ε * ((X - C u) * (X - C w) + (X - C u) * (X - C v))
    with hF
  set G := (X - C u) * (X - C v) * (X - C w) with hG
  have hFq : F = C (1 + ε + ε) * X ^ 2 + C (-(v + w) - ε * (u + w + u + v)) * X +
      C (v * w + ε * (u * w + u * v)) := by
    rw [hF]
    simp only [map_add, map_mul, map_neg, map_one, map_sub]
    ring
  have hlc : (1 + ε + ε) ≠ 0 := by positivity
  have hGm : G.Monic := ((monic_X_sub_C u).mul (monic_X_sub_C v)).mul (monic_X_sub_C w)
  have hG0 : G ≠ 0 := hGm.ne_zero
  have hFdeg : F.natDegree = 2 := by rw [hFq]; exact natDegree_quadratic hlc
  have hGdeg : G.natDegree = 3 := by
    rw [hG, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero u) (X_sub_C_ne_zero v))
      (X_sub_C_ne_zero w), natDegree_mul (X_sub_C_ne_zero u) (X_sub_C_ne_zero v)]
    simp
  have hroots : G.roots = {u} + {v} + {w} := by
    rw [hG, roots_mul (by rw [← hG]; exact hG0), roots_mul (by
      exact mul_ne_zero (X_sub_C_ne_zero u) (X_sub_C_ne_zero v))]
    simp [roots_X_sub_C]
  have hisRoot : ∀ r, G.IsRoot r → r = u ∨ r = v ∨ r = w := by
    intro r hr
    rw [IsRoot.def, hG, eval_cubic] at hr
    rcases mul_eq_zero.mp hr with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  have hFeval : ∀ r, F.eval r =
      (r - v) * (r - w) + ε * ((r - u) * (r - w) + (r - u) * (r - v)) := by
    intro r
    simp [hF]
  have hsign : ∀ r, G.IsRoot r → 0 < F.eval r * G.derivative.eval r := by
    intro r hr
    rw [hFeval, hG, eval_derivative_cubic]
    have hu' := sub_ne_zero.mpr huv
    have hv' := sub_ne_zero.mpr hvw
    have hw' := sub_ne_zero.mpr huw
    rcases hisRoot r hr with rfl | rfl | rfl
    · have e : ((r - v) * (r - w) + ε * ((r - r) * (r - w) + (r - r) * (r - v))) *
          ((r - v) * (r - w) + (r - r) * (r - w) + (r - r) * (r - v)) =
          ((r - v) * (r - w)) ^ 2 := by ring
      rw [e]
      positivity
    · have e : ((r - r) * (r - w) + ε * ((r - u) * (r - w) + (r - u) * (r - r))) *
          ((r - r) * (r - w) + (r - u) * (r - w) + (r - u) * (r - r)) =
          ε * ((r - u) * (r - w)) ^ 2 := by ring
      rw [e]
      have : (r - u) * (r - w) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Ne.symm huv)) (sub_ne_zero.mpr hvw)
      positivity
    · have e : ((r - v) * (r - r) + ε * ((r - u) * (r - r) + (r - u) * (r - v))) *
          ((r - v) * (r - r) + (r - u) * (r - r) + (r - u) * (r - v)) =
          ε * ((r - u) * (r - v)) ^ 2 := by ring
      rw [e]
      have : (r - u) * (r - v) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Ne.symm huw)) (sub_ne_zero.mpr (Ne.symm hvw))
      positivity
  have hposF : HasPosLeadingCoeff F := by
    unfold HasPosLeadingCoeff
    rw [hFq, leadingCoeff_quadratic hlc]
    positivity
  have hposG : HasPosLeadingCoeff G := by
    unfold HasPosLeadingCoeff
    rw [hGm.leadingCoeff]
    norm_num
  have hsplit : G.Splits := splits_iff_card_roots.mpr (by rw [hroots, hGdeg]; simp)
  have hnodup : G.roots.Nodup := by
    rw [hroots]
    simp [huv, huw, hvw]
  refine ⟨hposF, hposG, by rw [hFdeg, hGdeg],
    strictInterl_of_eval_mul_derivative_pos_right hposF hposG hsplit hnodup
      (by rw [hFdeg, hGdeg]) hsign, hnodup, fun r hr hF0 ↦ ?_, fun r hr ↦ ?_⟩
  · have := hsign r hr
    rw [hF0.eq_zero, zero_mul] at this
    exact lt_irrefl _ this
  · rcases hisRoot r ((mem_roots hG0).mp hr) with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw

/-- **Contradiction step.** If `F ≪ G` is admissible, `x` is a root of `op a b G` and
`(op α β F)(x) G(x) < 0`, then `op α β F` does not interlace `op a b G`. -/
theorem not_strictInterl_of_eval_mul_neg {α β a b x : ℝ} {F G : ℝ[X]} (ha : 0 < a)
    (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hadm : Admissible F G)
    (hx : (op a b G).IsRoot x) (hneg : (op α β F).eval x * G.eval x < 0) :
    ¬ StrictInterl (op α β F) (op a b G) := by
  intro hPQ
  have hP := hasPosLeadingCoeff_op hα hβ hadm.posF
  have hQ := hasPosLeadingCoeff_op ha hb hadm.posG
  have h1 := hPQ.eval_mul_eval_derivative_nonneg hP hQ hx
  obtain ⟨hGQ, -, -, hno⟩ := admissible_op_self (a := a) (b := b) ha hb hadm.posG
    hadm.strictInterl.2.1.2 hadm.nodup hadm.interior
  have h2 := hGQ.eval_mul_derivative_pos_of_right_root_of_no_common hadm.posG hQ hno hx
  have h3 := mul_nonneg h1 h2.le
  have h4 : 0 < ((op a b G).derivative.eval x) ^ 2 := by
    have : (op a b G).derivative.eval x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      exact lt_irrefl _ h2
    positivity
  nlinarith [mul_neg_of_neg_of_pos hneg h4]

/-- **Necessity in Theorem B.** If the parameter range `0 ≤ α - a ≤ 1`, `0 ≤ β - b ≤ 1`
fails, some admissible pair `F ≪ G` has `op α β F` not interlacing `op a b G`. -/
theorem exists_admissible_not_strictInterl {α β a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hbad : ¬ ParamOK α β a b) :
    ∃ F G : ℝ[X], Admissible F G ∧ ¬ StrictInterl (op α β F) (op a b G) := by
  obtain ⟨x, u, hx1, hx2, hu1, hu2, hux, hK⟩ := exists_bad_point hbad
  obtain ⟨v, w, hv1, hvx, hxw, hw1, hvu, hwu, hsum⟩ :=
    exists_cubic_roots hx1 hx2 hux (a / (1 - x) - b / (1 + x) - 1 / (x - u))
  have hQx : (op a b ((X - C u) * (X - C v) * (X - C w))).IsRoot x :=
    eval_op_cubic_eq_zero (by linarith) (by linarith) (Ne.symm hux) hvx.ne' hxw.ne
      (by linear_combination hsum)
  set M := (x - u) ^ 2 * (x - w) ^ 2 *
      (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - v)) +
    (x - u) ^ 2 * (x - v) ^ 2 *
      (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - w))
  set t0 := (x - v) ^ 2 * (x - w) ^ 2 *
    (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - u))
  have ht0 : t0 < 0 := by
    have : 0 < (x - v) ^ 2 * (x - w) ^ 2 := by
      have := sub_ne_zero.mpr hvx.ne'
      have := sub_ne_zero.mpr hxw.ne
      positivity
    exact mul_neg_of_pos_of_neg this hK
  obtain ⟨ε, hε, -, hεneg⟩ := exists_pos_lt_one_of_continuous (h := fun ε ↦ t0 + ε * M)
    (by fun_prop) (by simpa using ht0)
  refine ⟨_, _, admissible_cubic (u := u) (v := v) (w := w) (ε := ε) (Ne.symm hvu) (Ne.symm hwu)
    (hvx.trans hxw).ne ⟨hu1, hu2⟩ ⟨hv1, by linarith⟩ ⟨by linarith, hw1⟩ hε, ?_⟩
  refine not_strictInterl_of_eval_mul_neg ha hb hα hβ
    (admissible_cubic (Ne.symm hvu) (Ne.symm hwu) (hvx.trans hxw).ne ⟨hu1, hu2⟩
      ⟨hv1, by linarith⟩ ⟨by linarith, hw1⟩ hε) hQx ?_
  rw [eval_op_cubic_mul_eval hQx]
  exact hεneg

end RealRooted.MaTwoOperator
