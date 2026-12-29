module

public import RealRooted.BasisTransform.AffineOrderTwoInterlacer
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.WagnerRightSum.Sign
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# The target interval of an affine order-two basis map

This continues `RealRooted.BasisTransform.AffineOrderTwoInterlacer` (issue #2187, item 3).
With `E = [-β - √K, -β + √K]` and `I = [-2β - 2√K, -2β + 2√K]`:

* `affineOrderTwoMap_eval_endpoint`: the endpoint formula
  `U(p)(2c - 2β) = p(c - β) + (η (2c - 2β) + s - (c - β)) p'(c - β)` for `c ^ 2 = K`;
* `affineOrderTwoMap_roots_mem_Icc_of_closedDisk`: if `|s - (2η - 1)β| ≤ (2η - 1)√K`, every
  nonzero input with complex roots in the closed disk `|u + β| ≤ √K` has a real-rooted output
  with all roots in `I`;
* `affineOrderTwo_target_condition_of_pow`: conversely, for `η > 0`, the repeated inputs
  `(u + β) ^ n` force that condition;
* `affineOrderTwoMap_roots_mem_Icc_iff`, `affineOrderTwoMap_roots_mem_Icc_iff_closedDisk`: the
  resulting target criteria for interval and disk inputs.

For sufficiency we do not use the interlacer: at a real point `y = m + K / m - 2β` outside
`I` (`|m| > √K`), the identity
`(l₁ - l₂) U(p)(y) = (l₁ + (η - 1) y + s) p(l₁) - (l₂ + (η - 1) y + s) p(l₂)` and the circle
inversion estimate exclude a zero, since `|A₂| ≤ |A₁|` for the two affine factors exactly under
the stated condition.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- `F_p` is the divided difference of `u p(u)`. -/
theorem affineOrderTwoF_eq_V_X_mul (β K : ℝ) (p : ℝ[X]) :
    affineOrderTwoF β K p = affineOrderTwoV β K (X * p) := by
  have h : divX (X * p) = p := by
    ext n
    simp [coeff_divX]
  rw [affineOrderTwoV, affineOrderTwoF, h]

/-- **Endpoint formula.** At an endpoint `y = 2 c - 2 β` of `I` (`c ^ 2 = K`),
`U(p)(y) = p(c - β) + (η y + s - (c - β)) p'(c - β)`. -/
theorem affineOrderTwoMap_eval_endpoint {β K : ℝ} (η s : ℝ) (hK : 0 < K) (p : ℝ[X]) {c : ℝ}
    (hc : c ^ 2 = K) :
    (affineOrderTwoMap β K η s p).eval (2 * c - 2 * β) =
      p.eval (c - β) + (η * (2 * c - 2 * β) + s - (c - β)) * (derivative p).eval (c - β) := by
  rw [affineOrderTwoMap_eq, eval_add, eval_mul, affineOrderTwoF_eq_V_X_mul,
    affineOrderTwoV_eval_endpoint hK _ hc, affineOrderTwoV_eval_endpoint hK _ hc]
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, eval_C]
  ring

/-- The scalar inequality behind the target interval: for real `m` with `|m| > √K` and
`|σ| ≤ (2η - 1)√K`, the two affine factors attached to `m` and `K / m` satisfy
`A₂ ^ 2 ≤ A₁ ^ 2` and `A₁ ≠ 0`. -/
private theorem target_factor_ineq {K η σ m : ℝ} (hK : 0 < K)
    (hcond : |σ| ≤ (2 * η - 1) * √K) (hm : √K < |m|) :
    (η * (K / m) + (η - 1) * m + σ) ^ 2 ≤ (η * m + (η - 1) * (K / m) + σ) ^ 2 ∧
      η * m + (η - 1) * (K / m) + σ ≠ 0 := by
  have hs := Real.sqrt_pos.2 hK
  have hsq := Real.sq_sqrt hK.le
  have h2η : 0 ≤ 2 * η - 1 := by
    by_contra h
    push Not at h
    nlinarith [abs_nonneg σ]
  obtain ⟨hσ₁, hσ₂⟩ := abs_le.1 hcond
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; linarith
  set k := K / m with hk
  have hmk : m * k = K := by rw [hk]; field_simp
  have hdiff : (η * m + (η - 1) * k + σ) ^ 2 - (η * k + (η - 1) * m + σ) ^ 2 =
      (m - k) * ((2 * η - 1) * (m + k) + 2 * σ) := by ring
  have hne : m ≠ k ∧ 0 ≤ (m - k) * ((2 * η - 1) * (m + k) + 2 * σ) := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · rw [abs_of_neg hneg] at hm
      have hk0 : k < 0 := by rw [hk]; exact div_neg_of_pos_of_neg hK hneg
      have hmk' : m < k := by nlinarith
      have hsum : m + k ≤ -2 * √K := by nlinarith [sq_nonneg (m + √K)]
      refine ⟨hmk'.ne, mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hsum h2η]
    · rw [abs_of_pos hpos] at hm
      have hk0 : 0 < k := by rw [hk]; exact div_pos hK hpos
      have hmk' : k < m := by nlinarith
      have hsum : 2 * √K ≤ m + k := by nlinarith [sq_nonneg (m - √K)]
      refine ⟨hmk'.ne', mul_nonneg (by linarith) ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hsum h2η]
  refine ⟨by linarith [hne.2], fun h0 => hne.1 ?_⟩
  have h2 : (η * k + (η - 1) * m + σ) ^ 2 ≤ 0 := by
    rw [h0] at hdiff
    linarith [hne.2]
  have h2' : η * k + (η - 1) * m + σ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm h2 (sq_nonneg _))
  linarith

/-- Under the target condition, `U(p)` does not vanish at `m + K / m - 2 β` when `|m| > √K`. -/
private theorem affineOrderTwoMap_eval_ne_zero {β K η s : ℝ} (hK : 0 < K)
    (hcond : |s - (2 * η - 1) * β| ≤ (2 * η - 1) * √K) {p : ℝ[X]} (hp : 0 < p.natDegree)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) {m : ℝ} (hm : √K < |m|) :
    (affineOrderTwoMap β K η s p).eval (m + K / m - 2 * β) ≠ 0 := by
  intro h0
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; linarith [Real.sqrt_nonneg K]
  have hμ0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hcast (f : ℝ[X]) (x : ℝ) : aeval (x : ℂ) f = ((f.eval x : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval x f
  obtain ⟨hs, hpr⟩ := affineOrderTwo_charPoints (β := β) (K := K)
    (y := ((m + K / m - 2 * β : ℝ) : ℂ)) hμ0 (by push_cast; ring)
  have hU := affineOrderTwoMap_aeval (η := η) (s := s) hs hpr p
  have hM := norm_aeval_div_sub_lt hK hp hroots (μ := (m : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have e1 : (m : ℂ) - β = ((m - β : ℝ) : ℂ) := by push_cast; ring
  have e2 : (K : ℂ) / m - β = ((K / m - β : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2] at hU hM
  rw [hcast, hcast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hM
  simp only [hcast, h0] at hU
  set p₁ := p.eval (m - β)
  set p₂ := p.eval (K / m - β)
  have hreal : ((((m - β + ((η - 1) * (m + K / m - 2 * β) + s)) * p₁ -
      (K / m - β + ((η - 1) * (m + K / m - 2 * β) + s)) * p₂) : ℝ) : ℂ) = 0 := by
    push_cast at hU ⊢
    linear_combination -hU
  have hreal' := Complex.ofReal_eq_zero.1 hreal
  obtain ⟨hle, hne⟩ := target_factor_ineq (σ := s - (2 * η - 1) * β) hK hcond hm
  set A₁ := η * m + (η - 1) * (K / m) + (s - (2 * η - 1) * β)
  set A₂ := η * (K / m) + (η - 1) * m + (s - (2 * η - 1) * β)
  have hA : A₁ * p₁ = A₂ * p₂ := by linear_combination hreal'
  have hsq : p₂ ^ 2 < p₁ ^ 2 := sq_lt_sq.2 hM
  have hA1 : 0 < A₁ ^ 2 := by positivity
  have hA2 : (A₁ * p₁) ^ 2 = (A₂ * p₂) ^ 2 := by rw [hA]
  nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg p₂), mul_lt_mul_of_pos_left hsq hA1]

/-- A real point outside `[-2√K, 2√K]` is `m + K / m` for some real `m` with `|m| > √K`. -/
private theorem exists_charPoint_of_lt_abs {K w : ℝ} (hK : 0 < K) (hw : 2 * √K < |w|) :
    ∃ m : ℝ, √K < |m| ∧ m + K / m = w := by
  have hs := Real.sqrt_pos.2 hK
  have hsq := Real.sq_sqrt hK.le
  have hw2 : 4 * K < w ^ 2 := by
    rw [← sq_abs w]
    nlinarith
  set d := √(w ^ 2 - 4 * K)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = w ^ 2 - 4 * K := Real.sq_sqrt (by linarith)
  rcases le_or_gt 0 w with hw0 | hw0
  · rw [abs_of_nonneg hw0] at hw
    have hm : √K < (w + d) / 2 := by linarith
    refine ⟨(w + d) / 2, by rwa [abs_of_pos (by linarith)], ?_⟩
    have hne : w + d ≠ 0 := by linarith
    field_simp
    linear_combination hd2
  · rw [abs_of_neg hw0] at hw
    have hm : (w - d) / 2 < -√K := by linarith
    refine ⟨(w - d) / 2, by rw [abs_of_neg (by linarith)]; linarith, ?_⟩
    have hne : w - d ≠ 0 := by linarith
    field_simp
    linear_combination hd2

/-- **Target sufficiency (issue #2187, item 3, `⇐`).** If `|s - (2η - 1) β| ≤ (2η - 1) √K`
(which forces `η ≥ 1/2`), every nonzero real input whose complex roots lie in the closed disk
`|u + β| ≤ √K` is sent to a real-rooted polynomial with all roots in
`I = [-2β - 2√K, -2β + 2√K]`. -/
theorem affineOrderTwoMap_roots_mem_Icc_of_closedDisk {β K η s : ℝ} (hK : 0 < K)
    (hcond : |s - (2 * η - 1) * β| ≤ (2 * η - 1) * √K) {p : ℝ[X]} (hp0 : p ≠ 0)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) :
    (affineOrderTwoMap β K η s p).Splits ∧ ∀ r, (affineOrderTwoMap β K η s p).IsRoot r →
      r ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K) := by
  have hs := Real.sqrt_pos.2 hK
  have hη : 0 ≤ η := by nlinarith [(abs_nonneg _).trans hcond]
  refine ⟨affineOrderTwoMap_splits_of_closedDisk s hK hη hroots, fun r hr => ?_⟩
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
  · exfalso
    rw [eq_C_of_natDegree_eq_zero hp, affineOrderTwoMap, basisTransform_C,
      affineOrderTwoBasis_zero, mul_one, IsRoot.def, eval_C] at hr
    exact hp0 (by rw [eq_C_of_natDegree_eq_zero hp, hr, C_0])
  by_contra hI
  have hw : 2 * √K < |r + 2 * β| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hI
    rcases hI with h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  obtain ⟨m, hm, hmw⟩ := exists_charPoint_of_lt_abs hK hw
  refine affineOrderTwoMap_eval_ne_zero hK hcond hp hroots hm ?_
  rw [hmw, add_sub_cancel_right]
  exact hr

/-- The repeated input `(u + β) ^ n` at the two endpoints of `I`. -/
private theorem affineOrderTwoMap_pow_eval_endpoint {β K : ℝ} (η s : ℝ) (hK : 0 < K) (n : ℕ)
    {c : ℝ} (hc : c ^ 2 = K) :
    (affineOrderTwoMap β K η s ((X + C β) ^ (n + 1))).eval (2 * c - 2 * β) =
      c ^ n * (c + (n + 1) * (η * (2 * c - 2 * β) + s - (c - β))) := by
  rw [affineOrderTwoMap_eval_endpoint η s hK _ hc, derivative_X_add_C_pow]
  simp only [eval_pow, eval_add, eval_X, eval_C, eval_mul, sub_add_cancel,
    add_tsub_cancel_right]
  push_cast
  ring

/-- **Target necessity (issue #2187, item 3, `⇒`).** For `η > 0`, if the outputs of all repeated
inputs `(u + β) ^ n` have their roots in `I`, then `|s - (2η - 1) β| ≤ (2η - 1) √K`. -/
theorem affineOrderTwo_target_condition_of_pow {β K η s : ℝ} (hK : 0 < K) (hη : 0 < η)
    (h : ∀ n : ℕ, ∀ r, (affineOrderTwoMap β K η s ((X + C β) ^ n)).IsRoot r →
      r ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K)) :
    |s - (2 * η - 1) * β| ≤ (2 * η - 1) * √K := by
  have hs := Real.sqrt_pos.2 hK
  have hsq := Real.sq_sqrt hK.le
  -- degree and leading coefficient of the output of `(u + β) ^ (2N + 1)`
  have hout (N : ℕ) : HasPosLeadingCoeff (affineOrderTwoMap β K η s ((X + C β) ^ (2 * N + 1))) ∧
      (affineOrderTwoMap β K η s ((X + C β) ^ (2 * N + 1))).natDegree = 2 * N + 1 := by
    have hP := (isMonicOfDegree_X_add_one β).pow (2 * N + 1)
    rw [one_mul] at hP
    have hc := affineOrderTwoMap_coeff_natDegree β K η s hP.monic (by rw [hP.natDegree_eq]; lia)
    rw [hP.natDegree_eq] at hc
    have hdeg := natDegree_eq_of_le_of_coeff_ne_zero
      ((affineOrderTwoMap_natDegree_le β K η s _).trans hP.natDegree_eq.le)
      (by rw [hc]; exact hη.ne')
    refine ⟨?_, hdeg⟩
    rw [HasPosLeadingCoeff, leadingCoeff, hdeg, hc]
    exact hη
  refine abs_le.2 ⟨?_, ?_⟩
  · -- right endpoint
    by_contra hlt
    push Not at hlt
    set a := (2 * η - 1) * √K + (s - (2 * η - 1) * β)
    have ha : a < 0 := by simp only [a]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (√K / -a)
    have hNa : √K < N * -a := by rwa [div_lt_iff₀ (by linarith)] at hN
    have hval := affineOrderTwoMap_pow_eval_endpoint (β := β) η s hK (2 * N) hsq
    have hneg : (affineOrderTwoMap β K η s ((X + C β) ^ (2 * N + 1))).eval
        (2 * √K - 2 * β) < 0 := by
      rw [hval]
      refine mul_neg_of_pos_of_neg (pow_pos hs _) ?_
      have : η * (2 * √K - 2 * β) + s - (√K - β) = a := by simp only [a]; ring
      rw [this]
      push_cast
      nlinarith
    obtain ⟨hpos, hdeg⟩ := hout N
    obtain ⟨u, hu, hroot⟩ := exists_isRoot_ge_of_eval_nonpos_of_tendsto_atTop_atTop hneg.le
      (tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.1 (by lia)) hpos.le)
    have hu' : 2 * √K - 2 * β < u := hu.lt_of_ne fun he => by
      rw [← he] at hroot
      exact hneg.ne hroot
    linarith [(h _ u hroot).2]
  · -- left endpoint
    by_contra hlt
    push Not at hlt
    set a := (s - (2 * η - 1) * β) - (2 * η - 1) * √K
    have ha : 0 < a := by simp only [a]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (√K / a)
    have hNa : √K < N * a := by rwa [div_lt_iff₀ ha] at hN
    have hval := affineOrderTwoMap_pow_eval_endpoint (β := β) η s hK (2 * N)
      (c := -√K) (by rw [neg_sq, hsq])
    have hpos' : 0 < (affineOrderTwoMap β K η s ((X + C β) ^ (2 * N + 1))).eval
        (2 * -√K - 2 * β) := by
      rw [hval, Even.neg_pow ⟨N, by ring⟩]
      refine mul_pos (pow_pos hs _) ?_
      have : η * (2 * -√K - 2 * β) + s - (-√K - β) = a := by simp only [a]; ring
      rw [this]
      push_cast
      nlinarith
    obtain ⟨hpos, hdeg⟩ := hout N
    obtain ⟨u, hu, hroot⟩ := exists_isRoot_le_of_eval_nonneg_of_tendsto_atBot_atBot hpos'.le
      (tendsto_eval_atBot_atBot_of_posLeadingCoeff_odd hpos
        (natDegree_pos_iff_degree_pos.1 (by lia)) (by rw [hdeg]; exact odd_two_mul_add_one N))
    have hu' : u < 2 * -√K - 2 * β := hu.lt_of_ne fun he => by
      rw [he] at hroot
      exact hpos'.ne' hroot
    linarith [(h _ u hroot).1]

private theorem pow_mem_closedDisk (β K : ℝ) (n : ℕ) :
    (X + C β) ^ n ≠ 0 ∧ ((X + C β) ^ n).Splits ∧
      ∀ r ∈ ((X + C β) ^ n).roots, r ∈ Set.Icc (-β - √K) (-β + √K) := by
  refine ⟨pow_ne_zero _ (X_add_C_ne_zero β), (Splits.X_add_C β).pow n, fun r hr => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hr
  have h := isRoot_of_mem_roots hr
  rw [IsRoot.def, eval_pow, eval_add, eval_X, eval_C, pow_eq_zero_iff hn.ne'] at h
  have hr' : r = -β := by linarith
  subst hr'
  constructor <;> linarith [Real.sqrt_nonneg K]

/-- **Target interval criterion (issue #2187, item 3), interval inputs.** For `η > 0`, the
basis map sends every nonzero real-rooted input with roots in `E = [-β - √K, -β + √K]` to a
polynomial with all roots in `I = [-2β - 2√K, -2β + 2√K]` if and only if `η ≥ 1/2` and
`|s - (2η - 1)β| ≤ (2η - 1)√K`. -/
theorem affineOrderTwoMap_roots_mem_Icc_iff {β K η s : ℝ} (hK : 0 < K) (hη : 0 < η) :
    (∀ p : ℝ[X], p ≠ 0 → p.Splits → (∀ r ∈ p.roots, r ∈ Set.Icc (-β - √K) (-β + √K)) →
      ∀ r, (affineOrderTwoMap β K η s p).IsRoot r →
        r ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K)) ↔
      1 / 2 ≤ η ∧ |s - (2 * η - 1) * β| ≤ (2 * η - 1) * √K := by
  have hs := Real.sqrt_pos.2 hK
  constructor
  · intro h
    have hc := affineOrderTwo_target_condition_of_pow hK hη fun n =>
      h _ (pow_mem_closedDisk β K n).1 (pow_mem_closedDisk β K n).2.1
        (pow_mem_closedDisk β K n).2.2
    exact ⟨by nlinarith [(abs_nonneg _).trans hc], hc⟩
  · rintro ⟨-, hc⟩ p hp0 hp hroots
    exact (affineOrderTwoMap_roots_mem_Icc_of_closedDisk hK hc hp0
      (norm_add_le_of_roots_mem_Icc hp hroots)).2

/-- **Target interval criterion (issue #2187, item 3), disk inputs.** For `η > 0`, the basis map
sends every nonzero real input whose complex roots lie in the closed disk `|u + β| ≤ √K` to a
polynomial with all roots in `I` if and only if `η ≥ 1/2` and `|s - (2η - 1)β| ≤ (2η - 1)√K`. -/
theorem affineOrderTwoMap_roots_mem_Icc_iff_closedDisk {β K η s : ℝ} (hK : 0 < K)
    (hη : 0 < η) :
    (∀ p : ℝ[X], p ≠ 0 → (∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) →
      ∀ r, (affineOrderTwoMap β K η s p).IsRoot r →
        r ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K)) ↔
      1 / 2 ≤ η ∧ |s - (2 * η - 1) * β| ≤ (2 * η - 1) * √K := by
  rw [← affineOrderTwoMap_roots_mem_Icc_iff hK hη]
  constructor
  · intro h p hp0 hp hroots
    exact h p hp0 (norm_add_le_of_roots_mem_Icc hp hroots)
  · intro h p hp0 hroots
    have hc := (affineOrderTwoMap_roots_mem_Icc_iff hK hη).1 h
    exact (affineOrderTwoMap_roots_mem_Icc_of_closedDisk hK hc.2 hp0 hroots).2

end RealRooted
