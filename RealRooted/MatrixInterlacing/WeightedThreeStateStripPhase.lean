module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Continuous characteristic phase for the weighted three-state strip

We multiply the upper characteristic root by `sqrt (rho-r)`, which does not
change its argument in the open interval. The resulting root and residue
extend continuously to both endpoints. Source: RealRooted issue #2089.
-/

@[expose] public section

noncomputable section

namespace RealRooted

/-- The real residue, extended to the compact characteristic interval. -/
def weightedStripAmplitude (rho e r : ℝ) : ℝ :=
  (rho - (1 - e) * r) / (3 * rho - 2 * r)

/-- The upper characteristic root multiplied by `sqrt (rho-r)`. -/
def weightedStripPhaseRoot (rho r : ℝ) : ℂ :=
  ⟨(1 + r / 2) * Real.sqrt (rho - r), r * Real.sqrt ((3 * rho + r) / 4)⟩

/-- The complex residue in coordinates that extend to both endpoints. -/
def weightedStripPhaseAmplitude (rho e r : ℝ) : ℂ :=
  ⟨(1 - weightedStripAmplitude rho e r) / 2,
    (1 - 3 * weightedStripAmplitude rho e r) * Real.sqrt (rho - r) /
      (4 * Real.sqrt ((3 * rho + r) / 4))⟩

/-- The continuous row phase `n theta + phi` on the characteristic interval. -/
def weightedStripPhase (rho e : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  n * Complex.arg (weightedStripPhaseRoot rho r) +
    Complex.arg (weightedStripPhaseAmplitude rho e r)

/-- The real residue is between zero and one half on the closed interval. -/
theorem weightedStripAmplitude_mem {rho e r : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (hr : r ∈ Set.Icc 0 rho) :
    0 ≤ weightedStripAmplitude rho e r ∧ weightedStripAmplitude rho e r ≤ 1 / 2 := by
  have hd : 0 < 3 * rho - 2 * r := by linarith [hr.2]
  rw [weightedStripAmplitude]
  constructor
  · apply div_nonneg _ hd.le
    nlinarith [hr.2, mul_nonneg he hr.1]
  · rw [div_le_iff₀ hd]
    nlinarith [hr.2, mul_le_mul_of_nonneg_right hehalf hr.1]

/-- The extended upper root stays away from the argument branch cut. -/
theorem weightedStripPhaseRoot_mem_slitPlane {rho r : ℝ} (hrho : 0 < rho)
    (hr : r ∈ Set.Icc 0 rho) : weightedStripPhaseRoot rho r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : r < rho
  · left
    change 0 < (1 + r / 2) * Real.sqrt (rho - r)
    exact mul_pos (by linarith [hr.1]) (Real.sqrt_pos.mpr (sub_pos.mpr h))
  · right
    change r * Real.sqrt ((3 * rho + r) / 4) ≠ 0
    have heq : r = rho := le_antisymm hr.2 (le_of_not_gt h)
    subst r
    positivity

/-- The extended residue stays in the open right half-plane. -/
theorem weightedStripPhaseAmplitude_re_pos {rho e r : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (hr : r ∈ Set.Icc 0 rho) :
    0 < (weightedStripPhaseAmplitude rho e r).re := by
  have h := (weightedStripAmplitude_mem hrho he hehalf hr).2
  change 0 < (1 - weightedStripAmplitude rho e r) / 2
  linarith

/-- The real residue is continuous on the compact characteristic interval. -/
theorem weightedStripAmplitude_continuousOn {rho : ℝ} (hrho : 0 < rho) (e : ℝ) :
    ContinuousOn (weightedStripAmplitude rho e) (Set.Icc 0 rho) := by
  unfold weightedStripAmplitude
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro r hr
  linarith [hr.2]

/-- The scaled upper characteristic root is continuous everywhere. -/
theorem weightedStripPhaseRoot_continuous (rho : ℝ) :
    Continuous (weightedStripPhaseRoot rho) := by
  unfold weightedStripPhaseRoot
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The complex residue extends continuously to both characteristic endpoints. -/
theorem weightedStripPhaseAmplitude_continuousOn {rho : ℝ} (hrho : 0 < rho) (e : ℝ) :
    ContinuousOn (weightedStripPhaseAmplitude rho e) (Set.Icc 0 rho) := by
  have hA := weightedStripAmplitude_continuousOn hrho e
  have hi : ContinuousOn (fun r : ℝ =>
      (1 - 3 * weightedStripAmplitude rho e r) * Real.sqrt (rho - r) /
        (4 * Real.sqrt ((3 * rho + r) / 4))) (Set.Icc 0 rho) := by
    refine ((continuousOn_const.sub (hA.const_mul 3)).mul (by fun_prop)).div
      (by fun_prop) ?_
    intro r hr
    have hs : 0 < (3 * rho + r) / 4 := by linarith [hr.1]
    exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr hs)).ne'
  unfold weightedStripPhaseAmplitude
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.sub hA).div_const 2)).add
      ((Complex.continuous_ofReal.comp_continuousOn hi).mul continuousOn_const)

/-- The row phase is continuous on the closed characteristic interval. -/
theorem weightedStripPhase_continuousOn {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    ContinuousOn (weightedStripPhase rho e n) (Set.Icc 0 rho) := by
  apply ContinuousOn.add
  · apply ContinuousOn.mul continuousOn_const
    exact fun r hr => (Complex.continuousAt_arg
      (weightedStripPhaseRoot_mem_slitPlane hrho hr)).comp_continuousWithinAt
        ((weightedStripPhaseRoot_continuous rho).continuousAt.continuousWithinAt)
  · intro r hr
    apply (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inl (weightedStripPhaseAmplitude_re_pos hrho he hehalf hr)))).comp_continuousWithinAt
      (weightedStripPhaseAmplitude_continuousOn hrho e r hr)

/-- At the zero endpoint, the phase is zero. -/
theorem weightedStripPhase_zero {rho e : ℝ} (hrho : 0 < rho) (n : ℕ) :
    weightedStripPhase rho e n 0 = 0 := by
  have hA : weightedStripAmplitude rho e 0 = 1 / 3 := by
    simp only [weightedStripAmplitude, mul_zero, sub_zero]
    field_simp [hrho.ne']
  have hL : weightedStripPhaseRoot rho 0 = (Real.sqrt rho : ℝ) := by
    apply Complex.ext <;> simp [weightedStripPhaseRoot]
  have hB : weightedStripPhaseAmplitude rho e 0 = (1 / 3 : ℝ) := by
    apply Complex.ext <;> norm_num [weightedStripPhaseAmplitude, hA]
  rw [weightedStripPhase, hL, hB,
    Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg rho),
    Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  simp

/-- At the upper endpoint, the phase is `n pi / 2`. -/
theorem weightedStripPhase_rho {rho e : ℝ} (hrho : 0 < rho)
    (hehalf : e ≤ 1 / 2) (n : ℕ) :
    weightedStripPhase rho e n rho = n * Real.pi / 2 := by
  have hA : weightedStripAmplitude rho e rho = e := by
    unfold weightedStripAmplitude
    field_simp [hrho.ne']
    ring
  have hL : weightedStripPhaseRoot rho rho =
      (rho * Real.sqrt rho : ℝ) * Complex.I := by
    have hc : (3 * rho + rho) / 4 = rho := by ring
    apply Complex.ext <;> simp [weightedStripPhaseRoot, hc]
  have hB : weightedStripPhaseAmplitude rho e rho = ((1 - e) / 2 : ℝ) := by
    apply Complex.ext <;> simp [weightedStripPhaseAmplitude, hA]
  rw [weightedStripPhase, hL, hB,
    Complex.arg_real_mul _ (mul_pos hrho (Real.sqrt_pos.mpr hrho)), Complex.arg_I,
    Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ (1 - e) / 2)]
  ring

/-- The continuous phase tends to zero at the lower characteristic endpoint. -/
theorem weightedStripPhase_tendsto_zero {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    Filter.Tendsto (weightedStripPhase rho e n)
      (nhdsWithin 0 (Set.Ioo 0 rho)) (nhds 0) := by
  have h := (weightedStripPhase_continuousOn hrho he hehalf n 0
    ⟨le_rfl, hrho.le⟩).mono Set.Ioo_subset_Icc_self
  simpa only [weightedStripPhase_zero hrho] using h.tendsto

/-- The continuous phase tends to `n pi / 2` at the upper characteristic endpoint. -/
theorem weightedStripPhase_tendsto_rho {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    Filter.Tendsto (weightedStripPhase rho e n)
      (nhdsWithin rho (Set.Ioo 0 rho)) (nhds ((n : ℝ) * Real.pi / 2)) := by
  have h := (weightedStripPhase_continuousOn hrho he hehalf n rho
    ⟨hrho.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self
  simpa only [weightedStripPhase_rho hrho hehalf] using h.tendsto

end RealRooted

namespace RealRooted

private theorem exists_first_last_passages {f : ℝ → ℝ} {a b L U : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hLU : L < U)
    (ha : f a ≤ L) (hb : U ≤ f b) :
    ∃ x y, x < y ∧ Set.Icc x y ⊆ Set.Icc a b ∧
      IsLeast {t | t ∈ Set.Icc a b ∧ f t = U} y ∧
      IsGreatest {t | t ∈ Set.Icc a y ∧ f t = L} x ∧
      (∀ t ∈ Set.Ioo x y, f t ∈ Set.Ioo L U) ∧
      ∀ t ∈ Set.Icc a b, t < y → f t < U := by
  let upper := Set.Icc a b ∩ f ⁻¹' {U}
  have huc : IsCompact upper := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hun : upper.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hf ⟨ha.trans hLU.le, hb⟩
    exact ⟨t, ht, he⟩
  obtain ⟨y, hy⟩ := huc.exists_isLeast hun
  have hyab : y ∈ Set.Icc a b := hy.1.1
  have hfy : f y = U := hy.1.2
  have hbelow {t : ℝ} (ht : t ∈ Set.Icc a b) (hty : t < y) : f t < U := by
    by_contra hn
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc ht.1
      (hf.mono (Set.Icc_subset_Icc le_rfl ht.2)) ⟨ha.trans hLU.le, le_of_not_gt hn⟩
    have hyz := hy.2 (show z ∈ upper from ⟨⟨hz.1, hz.2.trans ht.2⟩, he⟩)
    linarith [hz.2]
  let lower := Set.Icc a y ∩ f ⁻¹' {L}
  have hfl : ContinuousOn f (Set.Icc a y) :=
    hf.mono (Set.Icc_subset_Icc le_rfl hyab.2)
  have hlc : IsCompact lower := isCompact_Icc.of_isClosed_subset
    (hfl.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    Set.inter_subset_left
  have hln : lower.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hyab.1 hfl
      ⟨ha, by rw [hfy]; exact hLU.le⟩
    exact ⟨t, ht, he⟩
  obtain ⟨x, hx⟩ := hlc.exists_isGreatest hln
  have hxay : x ∈ Set.Icc a y := hx.1.1
  have hfx : f x = L := hx.1.2
  have hxy : x < y := hxay.2.lt_of_ne (by intro h; rw [h, hfy] at hfx; linarith)
  refine ⟨x, y, hxy, Set.Icc_subset_Icc hxay.1 hyab.2, hy, hx, ?_,
    fun t ht hty => hbelow ht hty⟩
  intro t ht
  refine ⟨?_, hbelow ⟨hxay.1.trans ht.1.le, ht.2.le.trans hyab.2⟩ ht.2⟩
  by_contra hn
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc ht.2.le
    (hfl.mono (Set.Icc_subset_Icc (hxay.1.trans ht.1.le) le_rfl))
    ⟨le_of_not_gt hn, by rw [hfy]; exact hLU.le⟩
  have hzx := hx.2 (show z ∈ lower from
    ⟨⟨(hxay.1.trans ht.1.le).trans hz.1, hz.2⟩, he⟩)
  linarith [hz.1, ht.1]

/-- First passage through `(j+1) pi` and the preceding last passage through
`j pi` enclose an open phase band. This includes the terminal even-row band
and assumes no monotonicity of the phase. -/
theorem weightedStripPhase_exists_passages {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n j : ℕ) (hj : 2 * (j + 1) ≤ n) :
    ∃ x y, x < y ∧ Set.Icc x y ⊆ Set.Icc 0 rho ∧
      IsLeast {t | t ∈ Set.Icc 0 rho ∧ weightedStripPhase rho e n t =
        (j + 1 : ℝ) * Real.pi} y ∧
      IsGreatest {t | t ∈ Set.Icc 0 y ∧ weightedStripPhase rho e n t =
        (j : ℝ) * Real.pi} x ∧
      (∀ t ∈ Set.Ioo x y, weightedStripPhase rho e n t ∈
        Set.Ioo ((j : ℝ) * Real.pi) ((j + 1 : ℝ) * Real.pi)) ∧
      ∀ t ∈ Set.Icc 0 rho, t < y →
        weightedStripPhase rho e n t < (j + 1 : ℝ) * Real.pi := by
  apply exists_first_last_passages hrho.le (weightedStripPhase_continuousOn hrho he hehalf n)
  · linarith [Real.pi_pos]
  · rw [weightedStripPhase_zero hrho]
    exact mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
  · rw [weightedStripPhase_rho hrho hehalf]
    have h : (2 : ℝ) * (j + 1) ≤ n := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

end RealRooted
