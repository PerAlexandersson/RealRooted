module

public import RealRooted.OperatorMatrix.CouplingUniformBound
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-!
# Explicit rates for the least coupling

With the notation of `RealRooted.OperatorMatrix.CouplingUniformBound`
(`J(t) = a² + j t + b² t²`, `S(t) = theta₀ a² + k t + theta₂ b² t²`, `h = j + 2 a b`,
`C = k + a b (theta₀ + theta₂)`, `D = dist(C, [0, h])² / (4 h)` and
`eta = a b (theta₀ - theta₂)² / 4`), the least coupling `W` satisfies `D ≤ W ≤ D + eta`, and
`W - D → eta` as `k → ±∞`.  This module gives the rates stated in RealRooted issue #2150:

* `eventually_exists_couplingViolation_rate`: the sharpness rays violate the coupling
  `M² / (4 h) + a b (p - q)² / 4 - c / M` for large `M`, for every `c` with
  `4 c h + a b h² (q - p)² (q - p - 2 q) > 0`;
* `isBigO_leastCoupling_sub_atTop`, `isBigO_leastCoupling_sub_atBot`: the sharpness (2) with
  rate, `W(k) - D(k) - eta = O(|k|⁻¹)`;
* `isBigO_leastCoupling_cap_sub`: the cap expansion (6) with rate, for `k_N = s + N δ`,
  `δ ≠ 0`: `W_N = (N δ + C₀ - h 1_{δ > 0})² / (4 h) + eta + O(N⁻¹)`.

The upper half is `leastCoupling_le_uniform_bound`; for the lower half, the explicit remainder
of the sharpness computation is `(a / b)² M⁻¹ G(M⁻¹)` for an explicit cubic `G` with
`G(0) = 4 c h + a b h² (q - p)² (q - p - 2 q)`.  All statements concern the scalar
`CouplingRayCriterion`.
-/

public section

noncomputable section

namespace RealRooted.OperatorMatrix

open Filter Topology Asymptotics

/-- Quantitative sharpness rays.  If `4 c h + a b h² (q - p)² (q - p - 2 q) > 0`, then for all
large `M` the ray `t = (a / b) (1 - h (q - p) / M)` violates the coupling
`M² / (4 h) + a b (p - q)² / 4 - c / M`. -/
theorem eventually_exists_couplingViolation_rate {a b h p q c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : 0 < 4 * c * h + a * b * h ^ 2 * (q - p) ^ 2 * (q - p - 2 * q)) :
    ∀ᶠ M in atTop, ∃ t, 0 < t ∧
      0 < M * t - (a - b * t) * (p * a - q * b * t) ∧
      4 * (M ^ 2 / (4 * h) + a * b * (p - q) ^ 2 / 4 - c / M) * t *
          (h * t + (a - b * t) ^ 2) <
        (M * t - (a - b * t) * (p * a - q * b * t)) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, p = q - d := ⟨q - p, by ring⟩
  let G : ℝ → ℝ := fun m => 4 * c * h + d ^ 3 * h ^ 2 * (a * b) -
      2 * d ^ 2 * h ^ 2 * q * (a * b) +
    m * (-8 * c * d * h ^ 2 - d ^ 4 * h ^ 3 * (a * b) + 2 * d ^ 3 * h ^ 3 * q * (a * b)) +
    m ^ 2 * (4 * c * d ^ 2 * h ^ 3 + 4 * c * d ^ 2 * h ^ 2 * (a * b) +
      d ^ 5 * h ^ 3 * (a * b) ^ 2 - 2 * d ^ 4 * h ^ 3 * q * (a * b) ^ 2) +
    m ^ 3 * (-4 * c * d ^ 3 * h ^ 3 * (a * b) + d ^ 4 * h ^ 4 * q ^ 2 * (a * b) ^ 2)
  let δ : ℝ → ℝ := fun m => -(h * d) + a * b * (h * d * m) * (d - q * (h * d * m))
  have hG : Tendsto (fun M : ℝ => G M⁻¹) atTop (𝓝 (G 0)) :=
    ((show Continuous G by fun_prop).tendsto 0).comp tendsto_inv_atTop_zero
  have hG0 : 0 < G 0 := by
    simp only [G]
    linear_combination hc
  have hδ : Tendsto (fun M : ℝ => δ M⁻¹) atTop (𝓝 (δ 0)) :=
    ((show Continuous δ by fun_prop).tendsto 0).comp tendsto_inv_atTop_zero
  have hD : Tendsto (fun M : ℝ => M + δ M⁻¹) atTop atTop := tendsto_id.atTop_add hδ
  filter_upwards [hG.eventually (eventually_gt_nhds hG0), hD.eventually_gt_atTop 0,
    eventually_gt_atTop (max (h * d) 0)] with M hGM hDM hMc
  have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hMc
  have hMc' : 0 < M - h * d := sub_pos.2 (lt_of_le_of_lt (le_max_left _ _) hMc)
  set t := a * (M - h * d) / (b * M) with htdef
  have ht : 0 < t := by positivity
  have hP : M * t - (a - b * t) * ((q - d) * a - q * b * t) = a / b * (M + δ M⁻¹) := by
    simp only [htdef, δ]
    field_simp
    ring
  have hkey : (M * t - (a - b * t) * ((q - d) * a - q * b * t)) ^ 2 -
      4 * (M ^ 2 / (4 * h) + a * b * (q - d - q) ^ 2 / 4 - c / M) * t *
        (h * t + (a - b * t) ^ 2) = (a / b) ^ 2 * M⁻¹ * G M⁻¹ := by
    simp only [htdef, G]
    field_simp
    ring
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hP]
    positivity
  · have : 0 < (a / b) ^ 2 * M⁻¹ * G M⁻¹ := by positivity
    linarith

/-- A coupling at which the quadratic ray criterion fails lies below the least coupling. -/
private theorem lt_leastCoupling_quad {a b j k θ₀ θ₂ w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b)
    (hw : ¬ CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) w) :
    w < leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
      (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) :=
  lt_of_not_ge fun hle => hw ((couplingRayCriterion_leastCoupling (couplingQuadJ_nonneg hh)
    (exists_couplingRayCriterion_of_fractions ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh)).mono
      (couplingQuadJ_nonneg hh) hle)

/-- Turning eventual failure just below `D(k) + eta - c / M(k)`, with `M(k)` comparable to
`|k|`, into an `O(|k|⁻¹)` bound. -/
private theorem isBigO_of_eventually_not {l : Filter ℝ} {a b j θ₀ θ₂ c : ℝ} {M : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b)
    (hev : ∀ᶠ k in l, k ≠ 0 ∧ |k| ≤ 2 * M k ∧
      ¬ CouplingRayCriterion (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2)
        (couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
          (4 * (j + 2 * a * b)) + a * b * (θ₀ - θ₂) ^ 2 / 4 - c / M k)) :
    (fun k ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) -
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) - a * b * (θ₀ - θ₂) ^ 2 / 4) =O[l] fun k ↦ k⁻¹ := by
  refine IsBigO.of_bound (2 * |c|) ?_
  filter_upwards [hev] with k ⟨hk0, hkM, hnot⟩
  have hlt := lt_leastCoupling_quad ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh hnot
  have hle := leastCoupling_le_uniform_bound (k := k) ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh
  have hk := abs_pos.2 hk0
  have hM : 0 < M k := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonpos (by linarith)]
  have h1 : c / M k ≤ |c| / M k := div_le_div_of_nonneg_right (le_abs_self c) hM.le
  have h2 : |c| / M k ≤ 2 * |c| * |k|⁻¹ := by
    rw [div_le_iff₀ hM]
    calc |c| = |c| * (|k| * |k|⁻¹) := by field_simp
      _ ≤ |c| * (2 * M k * |k|⁻¹) := by gcongr
      _ = 2 * |c| * |k|⁻¹ * M k := by ring
  linarith

/-- The rate `O(|k|⁻¹)` in the sharpness (2) of issue #2150, tail `k → +∞`:
`W(k) - D(k) - eta = O(k⁻¹)`. -/
theorem isBigO_leastCoupling_sub_atTop {a b j θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    (fun k ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) -
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) - a * b * (θ₀ - θ₂) ^ 2 / 4) =O[atTop] fun k ↦ k⁻¹ := by
  set K := a * b * (θ₀ + θ₂) - (j + 2 * a * b) with hK
  have hM : Tendsto (fun k : ℝ => k + K) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine isBigO_of_eventually_not (M := fun k => k + K)
    (c := 1 + a * b * (j + 2 * a * b) * (θ₀ - θ₂) ^ 2 * (2 - θ₀ - θ₂) / 4)
    ha.le hb.le hθ₀ hθ₀' hθ₂ hθ₂' hh ?_
  filter_upwards [hM.eventually (eventually_exists_couplingViolation_rate (p := 1 - θ₀)
      (q := 1 - θ₂) (c := 1 + a * b * (j + 2 * a * b) * (θ₀ - θ₂) ^ 2 * (2 - θ₀ - θ₂) / 4)
      ha hb hh (by linear_combination 4 * hh)),
    eventually_ge_atTop (-K), eventually_gt_atTop 0, eventually_ge_atTop (2 * |K|)]
    with k ⟨t, ht, hP, hlt⟩ hk hk0 hkK
  refine ⟨hk0.ne', ?_, fun hcrit => ?_⟩
  · rw [abs_of_pos hk0]
    have := neg_abs_le K
    linarith
  have hdist : couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) = k + K := by
    unfold couplingIntervalDistance
    rw [max_eq_right (show -(k + a * b * (θ₀ + θ₂)) ≤
        k + a * b * (θ₀ + θ₂) - (j + 2 * a * b) by linarith),
      max_eq_right (show 0 ≤ k + a * b * (θ₀ + θ₂) - (j + 2 * a * b) by linarith)]
    ring
  have h2 := (hcrit t ht).2
  simp only [hdist] at h2
  rcases h2 with h2 | h2
  · linarith
  · linarith

/-- The rate `O(|k|⁻¹)` in the sharpness (2) of issue #2150, tail `k → -∞`. -/
theorem isBigO_leastCoupling_sub_atBot {a b j θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) :
    (fun k ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + k * t + θ₂ * b ^ 2 * t ^ 2) -
      couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) - a * b * (θ₀ - θ₂) ^ 2 / 4) =O[atBot] fun k ↦ k⁻¹ := by
  set K := a * b * (θ₀ + θ₂) with hK
  have hM : Tendsto (fun k : ℝ => -k + -K) atBot atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop
  refine isBigO_of_eventually_not (M := fun k => -k + -K)
    (c := 1 + a * b * (j + 2 * a * b) * (θ₂ - θ₀) ^ 2 * (θ₀ + θ₂) / 4)
    ha.le hb.le hθ₀ hθ₀' hθ₂ hθ₂' hh ?_
  filter_upwards [hM.eventually (eventually_exists_couplingViolation_rate (p := θ₀)
      (q := θ₂) (c := 1 + a * b * (j + 2 * a * b) * (θ₂ - θ₀) ^ 2 * (θ₀ + θ₂) / 4)
      ha hb hh (by linear_combination 4 * hh)),
    eventually_le_atBot (-K), eventually_lt_atBot 0, eventually_le_atBot (-(2 * |K|))]
    with k ⟨t, ht, hP, hlt⟩ hk hk0 hkK
  refine ⟨hk0.ne, ?_, fun hcrit => ?_⟩
  · rw [abs_of_neg hk0]
    have := le_abs_self K
    linarith
  have hdist : couplingIntervalDistance (k + a * b * (θ₀ + θ₂)) (j + 2 * a * b) = -k + -K := by
    unfold couplingIntervalDistance
    rw [max_eq_left (show k + a * b * (θ₀ + θ₂) - (j + 2 * a * b) ≤
        -(k + a * b * (θ₀ + θ₂)) by linarith),
      max_eq_right (show 0 ≤ -(k + a * b * (θ₀ + θ₂)) by linarith)]
    ring
  have h1 := (hcrit t ht).1
  simp only [hdist] at h1
  rcases h1 with h1 | h1
  · linarith
  · linarith

/-- The interval distance to the right of the interval (copied from
`CouplingCapAsymptotic`, where it is private). -/
private theorem couplingIntervalDistance_of_le {c h : ℝ} (hc : h ≤ c) (hh : 0 ≤ h) :
    couplingIntervalDistance c h = c - h := by
  unfold couplingIntervalDistance
  rw [max_eq_right (show -c ≤ c - h by linarith), max_eq_right (sub_nonneg.2 hc)]

/-- The interval distance to the left of the interval (copied from `CouplingCapAsymptotic`,
where it is private). -/
private theorem couplingIntervalDistance_of_nonpos {c h : ℝ} (hc : c ≤ 0) (hh : 0 ≤ h) :
    couplingIntervalDistance c h = -c := by
  unfold couplingIntervalDistance
  rw [max_eq_left (show c - h ≤ -c by linarith), max_eq_right (neg_nonneg.2 hc)]

/-- An affine sequence with nonzero slope has reciprocal `O(N⁻¹)`. -/
private theorem isBigO_inv_affine {s δ : ℝ} (hδ : δ ≠ 0) :
    (fun N : ℕ ↦ (s + N * δ)⁻¹) =O[atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  have hδ' := abs_pos.2 hδ
  refine IsBigO.of_bound (2 / |δ|) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * |s| / |δ| + 1)]
    with N hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 ≤ 2 * |s| / |δ| := by positivity
    linarith
  have h1 : 2 * |s| ≤ N * |δ| := (div_le_iff₀ hδ').1 (by linarith)
  have h2 : N * |δ| ≤ |s + N * δ| + |s| := by
    have := abs_sub_abs_le_abs_sub (N * δ) (-s)
    rw [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add, add_comm (N * δ)] at this
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, Nat.abs_cast]
  calc |s + N * δ|⁻¹ ≤ (N * |δ| / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 / |δ| * (N : ℝ)⁻¹ := by ring

/-- The expansion (6) of issue #2150 with the remainder `O(N⁻¹)`: for a nonzero cap slope
`δ`, `W_N = (N δ + C₀ - h 1_{δ > 0})² / (4 h) + eta + O(N⁻¹)`. -/
theorem isBigO_leastCoupling_cap_sub {a b j s δ θ₀ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ₀) (hθ₀' : θ₀ ≤ 1) (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ ≤ 1)
    (hh : 0 < j + 2 * a * b) (hδ : δ ≠ 0) :
    (fun N : ℕ ↦ leastCoupling (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ θ₀ * a ^ 2 + (s + N * δ) * t + θ₂ * b ^ 2 * t ^ 2) -
      (N * δ + (s + a * b * (θ₀ + θ₂)) - if 0 < δ then j + 2 * a * b else 0) ^ 2 /
        (4 * (j + 2 * a * b)) - a * b * (θ₀ - θ₂) ^ 2 / 4) =O[atTop]
      fun N : ℕ ↦ (N : ℝ)⁻¹ := by
  refine IsBigO.trans ?_ (isBigO_inv_affine (s := s) hδ)
  rcases hδ.lt_or_gt with hneg | hpos
  · have hk : Tendsto (fun N : ℕ => s + N * δ) atTop atBot :=
      tendsto_atBot_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg)
    refine ((isBigO_leastCoupling_sub_atBot (j := j) ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh).comp_tendsto
      hk).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hk.eventually (eventually_le_atBot (-(a * b * (θ₀ + θ₂))))] with N hN
    have hd : couplingIntervalDistance (s + N * δ + a * b * (θ₀ + θ₂)) (j + 2 * a * b) =
        -(s + N * δ + a * b * (θ₀ + θ₂)) := by
      rw [couplingIntervalDistance_of_nonpos (by linarith) hh.le]
    rw [Function.comp_apply, ite_eq_right (not_lt.2 hneg.le), hd]
    ring
  · have hk : Tendsto (fun N : ℕ => s + N * δ) atTop atTop :=
      tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    refine ((isBigO_leastCoupling_sub_atTop (j := j) ha hb hθ₀ hθ₀' hθ₂ hθ₂' hh).comp_tendsto
      hk).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hk.eventually (eventually_ge_atTop
      (j + 2 * a * b - a * b * (θ₀ + θ₂)))] with N hN
    have hd : couplingIntervalDistance (s + N * δ + a * b * (θ₀ + θ₂)) (j + 2 * a * b) =
        s + N * δ + a * b * (θ₀ + θ₂) - (j + 2 * a * b) := by
      rw [couplingIntervalDistance_of_le (by linarith) hh.le]
    rw [Function.comp_apply, ite_eq_left hpos, hd]
    ring

end RealRooted.OperatorMatrix
