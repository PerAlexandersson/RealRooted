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

/-- For `e < 1`, the extended real residue is below one on the closed interval. -/
theorem weightedStripAmplitude_lt_one {rho e r : ℝ} (hrho : 0 < rho) (he : e < 1)
    (hr : r ∈ Set.Icc 0 rho) : weightedStripAmplitude rho e r < 1 := by
  have hd : 0 < 3 * rho - 2 * r := by linarith [hr.2]
  rw [weightedStripAmplitude, div_lt_one hd]
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    linarith
  · nlinarith [mul_pos (sub_pos.2 he) h0, hr.2]

/-- For `e < 1`, the extended phase amplitude stays in the open right half-plane. -/
theorem weightedStripPhaseAmplitude_re_pos_of_lt_one {rho e r : ℝ} (hrho : 0 < rho)
    (he : e < 1) (hr : r ∈ Set.Icc 0 rho) : 0 < (weightedStripPhaseAmplitude rho e r).re := by
  have h := weightedStripAmplitude_lt_one hrho he hr
  change 0 < (1 - weightedStripAmplitude rho e r) / 2
  linarith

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
  have hs : ∀ r ∈ Set.Icc 0 rho, 4 * Real.sqrt ((3 * rho + r) / 4) ≠ 0 := fun r hr =>
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [hr.1]))).ne'
  unfold weightedStripPhaseAmplitude
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop (disch := assumption)

/-- The row phase is continuous on the closed characteristic interval whenever the phase
amplitude stays in the open right half-plane. -/
private theorem weightedStripPhase_continuousOn_of_re_pos {rho e : ℝ} (hrho : 0 < rho)
    (hB : ∀ r ∈ Set.Icc 0 rho, 0 < (weightedStripPhaseAmplitude rho e r).re) (n : ℕ) :
    ContinuousOn (weightedStripPhase rho e n) (Set.Icc 0 rho) := by
  apply ContinuousOn.add
  · apply ContinuousOn.mul continuousOn_const
    exact fun r hr => (Complex.continuousAt_arg
      (weightedStripPhaseRoot_mem_slitPlane hrho hr)).comp_continuousWithinAt
        ((weightedStripPhaseRoot_continuous rho).continuousAt.continuousWithinAt)
  · intro r hr
    apply (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inl (hB r hr)))).comp_continuousWithinAt
      (weightedStripPhaseAmplitude_continuousOn hrho e r hr)

/-- The row phase is continuous on the closed characteristic interval. -/
theorem weightedStripPhase_continuousOn {rho e : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    ContinuousOn (weightedStripPhase rho e n) (Set.Icc 0 rho) :=
  weightedStripPhase_continuousOn_of_re_pos hrho
    (fun _ hr => weightedStripPhaseAmplitude_re_pos hrho he hehalf hr) n

/-- For `e < 1`, the row phase is continuous on the closed characteristic interval. -/
theorem weightedStripPhase_continuousOn_of_lt_one {rho e : ℝ} (hrho : 0 < rho) (he : e < 1)
    (n : ℕ) : ContinuousOn (weightedStripPhase rho e n) (Set.Icc 0 rho) :=
  weightedStripPhase_continuousOn_of_re_pos hrho
    (fun _ hr => weightedStripPhaseAmplitude_re_pos_of_lt_one hrho he hr) n

/-- At the zero endpoint, the real residue is `1 / 3`, the scaled root is `sqrt rho`, and the
complex residue is `1 / 3`. -/
theorem weightedStripPhase_data_zero {rho : ℝ} (hrho : 0 < rho) (e : ℝ) :
    weightedStripAmplitude rho e 0 = 1 / 3 ∧
      weightedStripPhaseRoot rho 0 = (Real.sqrt rho : ℝ) ∧
      weightedStripPhaseAmplitude rho e 0 = (1 / 3 : ℝ) := by
  have hA : weightedStripAmplitude rho e 0 = 1 / 3 := by
    simp only [weightedStripAmplitude, mul_zero, sub_zero]
    field_simp [hrho.ne']
  refine ⟨hA, by apply Complex.ext <;> simp [weightedStripPhaseRoot], ?_⟩
  apply Complex.ext <;> norm_num [weightedStripPhaseAmplitude, hA]

/-- At the zero endpoint, the phase is zero. -/
theorem weightedStripPhase_zero {rho e : ℝ} (hrho : 0 < rho) (n : ℕ) :
    weightedStripPhase rho e n 0 = 0 := by
  obtain ⟨-, hL, hB⟩ := weightedStripPhase_data_zero hrho e
  rw [weightedStripPhase, hL, hB,
    Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg rho),
    Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  simp

/-- For `e ≤ 1`, the phase at the upper endpoint is `n pi / 2`. -/
theorem weightedStripPhase_rho_of_le_one {rho e : ℝ} (hrho : 0 < rho) (he : e ≤ 1) (n : ℕ) :
    weightedStripPhase rho e n rho = n * Real.pi / 2 := by
  have hA : weightedStripAmplitude rho e rho = e :=
    (div_eq_iff (ne_of_gt (by linarith))).2 (by ring)
  have hL : weightedStripPhaseRoot rho rho = (rho * Real.sqrt rho : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [weightedStripPhaseRoot, show (3 * rho + rho) / 4 = rho by ring]
  have hB : weightedStripPhaseAmplitude rho e rho = ((1 - e) / 2 : ℝ) := by
    apply Complex.ext <;> simp [weightedStripPhaseAmplitude, hA]
  rw [weightedStripPhase, hL, hB, Complex.arg_real_mul _ (mul_pos hrho (Real.sqrt_pos.mpr hrho)),
    Complex.arg_I, Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ (1 - e) / 2)]
  ring

/-- At the upper endpoint, the phase is `n pi / 2`. -/
theorem weightedStripPhase_rho {rho e : ℝ} (hrho : 0 < rho)
    (hehalf : e ≤ 1 / 2) (n : ℕ) :
    weightedStripPhase rho e n rho = n * Real.pi / 2 :=
  weightedStripPhase_rho_of_le_one hrho (by linarith) n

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
  have hcpt {c d e : ℝ} (hg : ContinuousOn f (Set.Icc c d)) :
      IsCompact {t | t ∈ Set.Icc c d ∧ f t = e} :=
    (show IsCompact (Set.Icc c d ∩ f ⁻¹' {e}) from isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left)
  obtain ⟨y, hy⟩ := (hcpt hf).exists_isLeast (intermediate_value_Icc hab hf ⟨ha.trans hLU.le, hb⟩)
  have hbelow (t : ℝ) (ht : t ∈ Set.Icc a b) (hty : t < y) : f t < U := by
    by_contra hn
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc ht.1
      (hf.mono (Set.Icc_subset_Icc le_rfl ht.2)) ⟨ha.trans hLU.le, le_of_not_gt hn⟩
    linarith [hz.2, hy.2 ⟨⟨hz.1, hz.2.trans ht.2⟩, he⟩]
  have hfl : ContinuousOn f (Set.Icc a y) := hf.mono (Set.Icc_subset_Icc le_rfl hy.1.1.2)
  have hLy : L ≤ f y := hLU.le.trans_eq hy.1.2.symm
  obtain ⟨x, hx⟩ := (hcpt hfl).exists_isGreatest (intermediate_value_Icc hy.1.1.1 hfl ⟨ha, hLy⟩)
  have hxy : x < y := hx.1.1.2.lt_of_ne (by rintro rfl; linarith [hx.1.2, hy.1.2])
  refine ⟨x, y, hxy, Set.Icc_subset_Icc hx.1.1.1 hy.1.1.2, hy, hx, fun t ht => ⟨?_,
    hbelow t ⟨hx.1.1.1.trans ht.1.le, ht.2.le.trans hy.1.1.2⟩ ht.2⟩, hbelow⟩
  by_contra hn
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc ht.2.le
    (hfl.mono (Set.Icc_subset_Icc (hx.1.1.1.trans ht.1.le) le_rfl)) ⟨le_of_not_gt hn, hLy⟩
  linarith [hz.1, ht.1, hx.2 ⟨⟨(hx.1.1.1.trans ht.1.le).trans hz.1, hz.2⟩, he⟩]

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

/-- For `e < 1`, the first passage through `(j+1) pi` and the preceding last passage through
`j pi` enclose an open phase band.  No monotonicity of the phase is assumed. -/
theorem weightedStripPhase_exists_passages_of_lt_one {rho e : ℝ} (hrho : 0 < rho)
    (he : e < 1) (n j : ℕ) (hj : 2 * (j + 1) ≤ n) :
    ∃ x y, x < y ∧ Set.Icc x y ⊆ Set.Icc 0 rho ∧
      IsLeast {t | t ∈ Set.Icc 0 rho ∧ weightedStripPhase rho e n t =
        (j + 1 : ℝ) * Real.pi} y ∧
      IsGreatest {t | t ∈ Set.Icc 0 y ∧ weightedStripPhase rho e n t =
        (j : ℝ) * Real.pi} x ∧
      (∀ t ∈ Set.Ioo x y, weightedStripPhase rho e n t ∈
        Set.Ioo ((j : ℝ) * Real.pi) ((j + 1 : ℝ) * Real.pi)) ∧
      ∀ t ∈ Set.Icc 0 rho, t < y →
        weightedStripPhase rho e n t < (j + 1 : ℝ) * Real.pi := by
  apply exists_first_last_passages hrho.le (weightedStripPhase_continuousOn_of_lt_one hrho he n)
  · linarith [Real.pi_pos]
  · rw [weightedStripPhase_zero hrho]
    exact mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
  · rw [weightedStripPhase_rho_of_le_one hrho he.le]
    have h : (2 : ℝ) * (j + 1) ≤ n := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

end RealRooted
