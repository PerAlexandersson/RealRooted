module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Collision intervals and a continuous lower-half-plane phase

An excursion between two levels supplies a collision interval directly from a
continuous normalized real part. No classification of the discriminant roots is
needed for this selection. The phase is the negative arccosine of the normalized
real part, so it remains continuous on the closed lower half-plane away from zero.
-/

@[expose] public section

namespace RealRooted.EffectiveBKW.PathCube

open Set

/-- A continuous crossing contains a closed subinterval with prescribed boundary
levels and strictly intermediate values throughout its interior. -/
theorem exists_interval_of_continuousOn_crossing {f : ℝ → ℝ} {A B L U : ℝ}
    (hAB : A ≤ B) (hf : ContinuousOn f (Icc A B)) (hLU : L < U)
    (hA : f A < L) (hB : U < f B) :
    ∃ x y, x < y ∧ Icc x y ⊆ Icc A B ∧ f x = L ∧ f y = U ∧
      ∀ t ∈ Ioo x y, f t ∈ Ioo L U := by
  have hcomp : ∀ {a b : ℝ} (v : ℝ), ContinuousOn f (Icc a b) → IsCompact (Icc a b ∩ f ⁻¹' {v}) :=
    fun v h => isCompact_Icc.of_isClosed_subset
      (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y, hy⟩ := (hcomp U hf).exists_isLeast
    (intermediate_value_Icc hAB hf ⟨(hA.trans hLU).le, hB.le⟩)
  have hfy : f y = U := hy.1.2
  have hlow := hf.mono (Icc_subset_Icc le_rfl hy.1.1.2)
  obtain ⟨x, hx⟩ := (hcomp L hlow).exists_isGreatest
    (intermediate_value_Icc hy.1.1.1 hlow ⟨hA.le, hLU.le.trans hfy.ge⟩)
  have hfx : f x = L := hx.1.2
  refine ⟨x, y, hx.1.1.2.lt_of_ne (by rintro rfl; linarith),
    Icc_subset_Icc hx.1.1.1 hy.1.1.2, hfx, hfy, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra he
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc ht.2.le
      (hlow.mono (Icc_subset_Icc (hx.1.1.1.trans ht.1.le) le_rfl))
      ⟨le_of_not_gt he, hLU.le.trans hfy.ge⟩
    linarith [hx.2 (show z ∈ Icc A y ∩ f ⁻¹' {L} from
      ⟨⟨(hx.1.1.1.trans ht.1.le).trans hz.1, hz.2⟩, hfz⟩), hz.1, ht.1]
  · by_contra he
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (hx.1.1.1.trans ht.1.le)
      (hf.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hy.1.1.2)))
      ⟨(hA.trans hLU).le, le_of_not_gt he⟩
    linarith [hy.2 (show z ∈ Icc A B ∩ f ⁻¹' {U} from
      ⟨⟨hz.1, hz.2.trans (ht.2.le.trans hy.1.1.2)⟩, hfz⟩), hz.2, ht.2]

/-- The continuous phase taking values in the lower semicircle. -/
noncomputable def lowerPhase (z : ℂ) : ℝ := -Real.arccos (z.re / ‖z‖)

/-- The chosen phase always lies between minus pi and zero. -/
theorem lowerPhase_mem (z : ℂ) : lowerPhase z ∈ Icc (-Real.pi) 0 := by
  constructor
  · exact neg_le_neg (Real.arccos_le_pi _)
  · exact neg_nonpos.mpr (Real.arccos_nonneg _)

/-- Nonvanishing makes the lower-semicircle formula continuous on any domain. -/
theorem continuousOn_lowerPhase {s : Set ℝ} {F : ℝ → ℂ} (hF : ContinuousOn F s)
    (hne : ∀ t ∈ s, F t ≠ 0) : ContinuousOn (fun t ↦ lowerPhase (F t)) s := by
  exact (((Complex.continuous_re.comp_continuousOn hF).div hF.norm
    (fun t ht ↦ norm_ne_zero_iff.mpr (hne t ht))).arccos).neg

/-- On the closed lower half-plane, the continuous phase is an exact polar lift. -/
theorem lowerPhase_polar {z : ℂ} (hz : z ≠ 0) (him : z.im ≤ 0) :
    (‖z‖ : ℂ) * Complex.exp ((lowerPhase z : ℂ) * Complex.I) = z := by
  have hstar : starRingEnd ℂ z ≠ 0 := by simpa using hz
  have him' : 0 ≤ (starRingEnd ℂ z).im := by simpa using neg_nonneg.mpr him
  have harg := Complex.arg_of_im_nonneg_of_ne_zero him' hstar
  have h := congrArg (starRingEnd ℂ)
    (Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ z))
  rw [harg] at h
  simpa [lowerPhase, map_mul, ← Complex.exp_conj, neg_mul] using h

end RealRooted.EffectiveBKW.PathCube
