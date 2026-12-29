module

public import RealRooted.OperatorMatrix.CouplingUniformBound
import Mathlib.Tactic

/-!
# Degree-cap asymptotics of the least coupling

Keep the endpoint coefficients of the scalar coupling criterion fixed and let the middle
coefficient grow affinely with the degree cap, `k_N = s + N δ`.  With
`J(t) = a² + j t + b² t²`, `S_N(t) = theta₀ a² + k_N t + theta₂ b² t²`, `h = j + 2 a b`,
`C₀ = s + a b (theta₀ + theta₂)` and `eta = a b (theta₀ - theta₂)² / 4`, the uniform bound of
`RealRooted.OperatorMatrix.CouplingUniformBound` holds at every cap, and we obtain

* `tendsto_leastCoupling_cap_sub`: for `δ ≠ 0`,
  `W_N = (N δ + C₀ - h 1_{δ > 0})² / (4 h) + eta + o(1)`, the expansion (6) of
  RealRooted issue #2150 with an `o(1)` remainder (the `O(N⁻¹)` form is in `CouplingRates`);
* `tendsto_leastCoupling_cap_div_sq`: `W_N / N² → δ² / (4 h)` for every `δ`;
* `tendsto_leastCoupling_couplingS_div_sq`: the limit (7) for the original diagonal
  operators `a_i I + b_i theta + X (c_i I + e_i (N I - theta))` with `b_i, e_i > 0`,
  `W_N / N² → (√(b₂ e₁) - √(b₁ e₂))² / 4`;
* the worked example `T₁ = theta + X (I + (N I - theta))`, `T₂ = 4 theta + X (N I - theta)`:
  `(N - 1)² / 4 ≤ W_N ≤ (N - 1)² / 4 + 1 / 2`, `W_3 ≥ 6 / 5`, and
  `W_N - (N - 1)² / 4 → 1 / 2`.

All statements concern the scalar `CouplingRayCriterion`; the operator-preservation
equivalence of issue #2150 is in `CouplingPreservation`.
-/

public section

noncomputable section

namespace RealRooted.OperatorMatrix

open Filter Topology

private theorem couplingIntervalDistance_of_le {c h : ℝ} (hc : h ≤ c) (hh : 0 ≤ h) :
    couplingIntervalDistance c h = c - h := by
  unfold couplingIntervalDistance
  rw [max_eq_right (show -c ≤ c - h by linarith), max_eq_right (sub_nonneg.2 hc)]

private theorem couplingIntervalDistance_of_nonpos {c h : ℝ} (hc : c ≤ 0) (hh : 0 ≤ h) :
    couplingIntervalDistance c h = -c := by
  unfold couplingIntervalDistance
  rw [max_eq_left (show c - h ≤ -c by linarith), max_eq_right (neg_nonneg.2 hc)]

/-- The expansion (6) of issue #2150: for a nonzero cap slope `δ`, the least coupling equals
the shifted quadratic `(N δ + C₀ - h 1_{δ > 0})² / (4 h)` plus `eta`, up to `o(1)`. -/
theorem tendsto_leastCoupling_cap_sub {a b j s δ θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) (hδ : δ ≠ 0) :
    Tendsto (fun N : ℕ ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + (s + N * δ) * t + θ₂ * b ^ 2 * t ^ 2) -
      (N * δ + (s + a * b * (θ₀ + θ₂)) - if 0 < δ then j + 2 * a * b else 0) ^ 2 /
        (4 * (j + 2 * a * b))) atTop (𝓝 (a * b * (θ₀ - θ₂) ^ 2 / 4)) := by
  rcases hδ.lt_or_gt with hneg | hpos
  · have hk : Tendsto (fun N : ℕ => s + N * δ) atTop atBot :=
      tendsto_atBot_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg)
    refine ((tendsto_leastCoupling_sub_atBot (j := j) ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh).comp
      hk).congr' ?_
    filter_upwards [hk.eventually (eventually_le_atBot (-(a * b * (θ₀ + θ₂))))] with N hN
    rw [Function.comp_apply, ite_eq_right (not_lt.2 hneg.le),
      couplingIntervalDistance_of_nonpos (by linarith) hh.le]
    ring
  · have hk : Tendsto (fun N : ℕ => s + N * δ) atTop atTop :=
      tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    refine ((tendsto_leastCoupling_sub_atTop (j := j) ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh).comp
      hk).congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop
      (j + 2 * a * b - a * b * (θ₀ + θ₂)))] with N hN
    rw [Function.comp_apply, ite_eq_left hpos,
      couplingIntervalDistance_of_le (by linarith) hh.le]
    ring

private theorem tendsto_sq_affine_div {δ e h : ℝ} :
    Tendsto (fun N : ℕ => (N * δ + e) ^ 2 / (4 * h) / (N : ℝ) ^ 2) atTop
      (𝓝 (δ ^ 2 / (4 * h))) := by
  have h1 := (((tendsto_const_nhds (x := δ)).add
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul e)).pow 2).div_const (4 * h)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp

/-- The leading coefficient of the least coupling along an affine cap dependence
`k_N = s + N δ` is `δ² / (4 h)`, for every slope `δ`. -/
theorem tendsto_leastCoupling_cap_div_sq {a b j s δ θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    Tendsto (fun N : ℕ ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + (s + N * δ) * t + θ₂ * b ^ 2 * t ^ 2) / (N : ℝ) ^ 2) atTop
      (𝓝 (δ ^ 2 / (4 * (j + 2 * a * b)))) := by
  have hD : ∃ e : ℝ, ∀ᶠ N : ℕ in atTop,
      couplingIntervalDistance (s + N * δ + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 =
        (N * δ + e) ^ 2 := by
    rcases lt_trichotomy δ 0 with hneg | rfl | hpos
    · refine ⟨s + a * b * (θ₀ + θ₂), ?_⟩
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg).eventually
        (eventually_le_atBot (-(s + a * b * (θ₀ + θ₂))))] with N hN
      rw [couplingIntervalDistance_of_nonpos (by linarith) hh.le]
      ring
    · exact ⟨couplingIntervalDistance (s + a * b * (θ₀ + θ₂)) (j + 2 * a * b),
        Eventually.of_forall fun N => by simp⟩
    · refine ⟨s + a * b * (θ₀ + θ₂) - (j + 2 * a * b), ?_⟩
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually
        (eventually_ge_atTop (j + 2 * a * b - (s + a * b * (θ₀ + θ₂))))] with N hN
      rw [couplingIntervalDistance_of_le (by linarith) hh.le]
      ring
  obtain ⟨e, he⟩ := hD
  have hlim := tendsto_sq_affine_div (δ := δ) (e := e) (h := j + 2 * a * b)
  have hup : Tendsto (fun N : ℕ => (N * δ + e) ^ 2 / (4 * (j + 2 * a * b)) / (N : ℝ) ^ 2 +
      a * b * (θ₀ - θ₂) ^ 2 / 4 * ((N : ℝ)⁻¹) ^ 2) atTop
      (𝓝 (δ ^ 2 / (4 * (j + 2 * a * b)))) := by
    have := hlim.add (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul
      (a * b * (θ₀ - θ₂) ^ 2 / 4))
    rwa [zero_pow two_ne_zero, mul_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hup ?_ ?_
  · filter_upwards [he] with N hN
    rw [← hN]
    exact div_le_div_of_nonneg_right
      (uniform_bound_le_leastCoupling ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh) (sq_nonneg _)
  · filter_upwards [he] with N hN
    rw [← hN]
    calc _ ≤ (couplingIntervalDistance (s + N * δ + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
            (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (leastCoupling_le_uniform_bound ha.le hb.le hθ₀ hθ₀' hθ₂ hθ₂' hh) (sq_nonneg _)
      _ = _ := by ring

/-- The leading coefficient (7) of issue #2150 for the original diagonal operators
`a_i I + b_i theta + X (c_i I + e_i (N I - theta))` with positive derivative weights and the
endpoint inequalities: `W_N / N² → (√(b₂ e₁) - √(b₁ e₂))² / 4`. -/
theorem tendsto_leastCoupling_couplingS_div_sq {p₁ p₂ : CouplingDiagonal} (hb₁ : 0 < p₁.b)
    (hb₂ : 0 < p₂.b) (he₁ : 0 < p₁.e) (he₂ : 0 < p₂.e)
    (hs₀ : 0 ≤ p₂.a * p₁.b - p₁.a * p₂.b) (hs₀' : p₂.a * p₁.b - p₁.a * p₂.b ≤ p₁.b * p₂.b)
    (hs₂ : 0 ≤ p₁.c * p₂.e - p₂.c * p₁.e) (hs₂' : p₁.c * p₂.e - p₂.c * p₁.e ≤ p₁.e * p₂.e) :
    Tendsto (fun N : ℕ ↦ leastCoupling (couplingJ p₁ p₂) (couplingS N p₁ p₂) / (N : ℝ) ^ 2)
      atTop (𝓝 ((√(p₂.b * p₁.e) - √(p₁.b * p₂.e)) ^ 2 / 4)) := by
  have hB : 0 < p₁.b * p₂.b := mul_pos hb₁ hb₂
  have hE : 0 < p₁.e * p₂.e := mul_pos he₁ he₂
  have ha : 0 < √(p₁.b * p₂.b) := Real.sqrt_pos.2 hB
  have hb : 0 < √(p₁.e * p₂.e) := Real.sqrt_pos.2 hE
  have ha2 : √(p₁.b * p₂.b) ^ 2 = p₁.b * p₂.b := Real.sq_sqrt hB.le
  have hb2 : √(p₁.e * p₂.e) ^ 2 = p₁.e * p₂.e := Real.sq_sqrt hE.le
  have hx : 0 < √(p₂.b * p₁.e) := Real.sqrt_pos.2 (mul_pos hb₂ he₁)
  have hy : 0 < √(p₁.b * p₂.e) := Real.sqrt_pos.2 (mul_pos hb₁ he₂)
  have hx2 : √(p₂.b * p₁.e) ^ 2 = p₂.b * p₁.e := Real.sq_sqrt (mul_pos hb₂ he₁).le
  have hy2 : √(p₁.b * p₂.e) ^ 2 = p₁.b * p₂.e := Real.sq_sqrt (mul_pos hb₁ he₂).le
  have hab : √(p₁.b * p₂.b) * √(p₁.e * p₂.e) = √(p₂.b * p₁.e) * √(p₁.b * p₂.e) := by
    rw [← Real.sqrt_mul hB.le, ← Real.sqrt_mul (mul_pos hb₂ he₁).le]
    congr 1
    ring
  have hJ : couplingJ p₁ p₂ = fun t ↦ √(p₁.b * p₂.b) ^ 2 + (p₁.b * p₂.e + p₂.b * p₁.e) * t +
      √(p₁.e * p₂.e) ^ 2 * t ^ 2 := by
    funext t
    rw [ha2, hb2]
    simp only [couplingJ, CouplingDiagonal.derivativeWeight]
    ring
  have hS : ∀ N : ℕ, couplingS N p₁ p₂ = fun t ↦
      (p₂.a * p₁.b - p₁.a * p₂.b) / (p₁.b * p₂.b) * √(p₁.b * p₂.b) ^ 2 +
        ((p₂.a * p₁.e - p₁.a * p₂.e + p₁.c * p₂.b - p₂.c * p₁.b) +
          N * (p₂.b * p₁.e - p₁.b * p₂.e)) * t +
        (p₁.c * p₂.e - p₂.c * p₁.e) / (p₁.e * p₂.e) * √(p₁.e * p₂.e) ^ 2 * t ^ 2 := by
    intro N
    funext t
    rw [ha2, hb2]
    simp only [couplingS, CouplingDiagonal.diagonalEval, CouplingDiagonal.derivativeWeight]
    field_simp
    ring
  simp only [hJ, hS]
  have hh : 0 < p₁.b * p₂.e + p₂.b * p₁.e + 2 * √(p₁.b * p₂.b) * √(p₁.e * p₂.e) := by
    positivity
  convert tendsto_leastCoupling_cap_div_sq ha hb (div_nonneg hs₀ hB.le)
    ((div_le_one hB).2 hs₀') (div_nonneg hs₂ hE.le) ((div_le_one hE).2 hs₂') hh using 2
  have hden : p₁.b * p₂.e + p₂.b * p₁.e + 2 * √(p₁.b * p₂.b) * √(p₁.e * p₂.e) =
      (√(p₂.b * p₁.e) + √(p₁.b * p₂.e)) ^ 2 := by
    linear_combination 2 * hab - hx2 - hy2
  have hδ : p₂.b * p₁.e - p₁.b * p₂.e =
      (√(p₂.b * p₁.e) - √(p₁.b * p₂.e)) * (√(p₂.b * p₁.e) + √(p₁.b * p₂.e)) := by
    linear_combination -hx2 + hy2
  rw [hden, hδ]
  have : √(p₂.b * p₁.e) + √(p₁.b * p₂.e) ≠ 0 := by positivity
  field_simp

/-! ### The worked example -/

private theorem example_couplingJ :
    couplingJ ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩ = fun t ↦ (2 : ℝ) ^ 2 + 5 * t + 1 ^ 2 * t ^ 2 := by
  funext t
  simp only [couplingJ, CouplingDiagonal.derivativeWeight]
  ring

private theorem example_couplingS (N : ℕ) :
    couplingS N ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩ =
      fun t ↦ 0 * (2 : ℝ) ^ 2 + (3 * N + 4) * t + 1 * 1 ^ 2 * t ^ 2 := by
  funext t
  simp only [couplingS, CouplingDiagonal.diagonalEval, CouplingDiagonal.derivativeWeight]
  ring

private theorem example_distance (N : ℕ) (hN : 1 ≤ N) :
    couplingIntervalDistance (3 * N + 4 + 2 * 1 * (0 + 1)) (5 + 2 * 2 * 1) ^ 2 /
      (4 * (5 + 2 * 2 * 1)) = ((N : ℝ) - 1) ^ 2 / 4 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [couplingIntervalDistance_of_le (by linarith) (by norm_num)]
  ring

/-- The worked example of issue #2150: for `T₁ = theta + X (I + (N I - theta))` and
`T₂ = 4 theta + X (N I - theta)`, the least coupling satisfies
`(N - 1)² / 4 ≤ W_N ≤ (N - 1)² / 4 + 1 / 2` at every cap `N ≥ 1`. -/
theorem leastCoupling_example_bounds (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) - 1) ^ 2 / 4 ≤
        leastCoupling (couplingJ ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩)
          (couplingS N ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩) ∧
      leastCoupling (couplingJ ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩)
          (couplingS N ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩) ≤ ((N : ℝ) - 1) ^ 2 / 4 + 1 / 2 := by
  rw [example_couplingJ, example_couplingS, ← example_distance N hN]
  refine ⟨uniform_bound_le_leastCoupling (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) le_rfl (by norm_num), ?_⟩
  convert leastCoupling_le_uniform_bound (k := 3 * N + 4) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) le_rfl (by norm_num : (0 : ℝ) < 5 + 2 * 2 * 1) using 2
  norm_num

/-- At cap `N = 3` the example needs coupling at least `6 / 5`, strictly above the central-ray
value `1`: the ray `t = 5` already forces it. -/
theorem leastCoupling_example_three :
    6 / 5 ≤ leastCoupling (couplingJ ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩)
      (couplingS 3 ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩) := by
  rw [example_couplingJ, example_couplingS]
  have hne := exists_couplingRayCriterion_of_fractions (a := 2) (b := 1) (j := 5)
    (k := 3 * ((3 : ℕ) : ℝ) + 4) (θ₀ := 0) (θ₂ := 1) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hcrit := couplingRayCriterion_leastCoupling
    (couplingQuadJ_nonneg (a := 2) (b := 1) (j := 5) (by norm_num)) hne
  set W := leastCoupling (fun t ↦ (2 : ℝ) ^ 2 + 5 * t + 1 ^ 2 * t ^ 2)
    (fun t ↦ 0 * (2 : ℝ) ^ 2 + (3 * ((3 : ℕ) : ℝ) + 4) * t + 1 * 1 ^ 2 * t ^ 2)
  have h5 := (hcrit 5 (by norm_num)).2
  simp only [Nat.cast_ofNat] at h5
  rcases h5 with h | h
  · norm_num at h
  · linarith

/-- The example has the asymptotic expansion `W_N = (N - 1)² / 4 + 1 / 2 + o(1)`; the endpoint
fractions `0` and `1` contribute the sharp constant `1 / 2`. -/
theorem tendsto_leastCoupling_example_sub :
    Tendsto (fun N : ℕ ↦ leastCoupling (couplingJ ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩)
        (couplingS N ⟨0, 1, 1, 1⟩ ⟨0, 4, 0, 1⟩) - ((N : ℝ) - 1) ^ 2 / 4) atTop
      (𝓝 (1 / 2)) := by
  have hk : Tendsto (fun N : ℕ => 3 * (N : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have h := (tendsto_leastCoupling_sub_atTop (a := 2) (b := 1) (j := 5) (θ₀ := 0) (θ₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)).comp hk
  rw [show (2 : ℝ) * 1 * (0 - 1) ^ 2 / 4 = 1 / 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Function.comp_apply, example_couplingJ, example_couplingS, ← example_distance N hN]

end RealRooted.OperatorMatrix
