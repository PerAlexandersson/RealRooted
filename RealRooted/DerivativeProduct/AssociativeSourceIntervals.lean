module

public import Mathlib.Analysis.Real.Sqrt
public import RealRooted.DerivativeProduct.AssociativeSourceQuadratics
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.AssociativeSourceDomains
import RealRooted.QuadraticRoot
import Mathlib.Tactic

/-!
# Sharp invariant intervals for normalized generalized geometric transforms

Square images at the two endpoints force an invariant nonempty compact interval to
contain `[-1,0]`. Together with the sharp source domain, this proves the exact criterion.
Source: unpublished manuscript, RealRooted #2369, Corollary 5.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem exists_sqrt_mem {β c : ℝ} (hβ : 0 < β) {S : Set ℝ}
    (h : IsRealRootedIn S (normalizedBetaTransform β ((X - C c) ^ 2))) :
    ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = β⁻¹ ^ 2 - 4 * β⁻¹ * c - 4 * β⁻¹ * c ^ 2 ∧
      (2 * c - β⁻¹ - t) / (2 * (1 + β⁻¹)) ∈ S ∧
      (2 * c - β⁻¹ + t) / (2 * (1 + β⁻¹)) ∈ S := by
  rw [pow_two, normalizedBetaTransform_pair] at h
  have ha : 0 < 1 + β⁻¹ := by positivity
  have hd : 0 ≤ (β⁻¹ - c - c) ^ 2 - 4 * (1 + β⁻¹) * (c * c) := by
    have := (quadraticPoly_splits_iff_le ha).mp h.splits
    linarith
  have hroots := roots_quadratic_posLead ha hd
  refine ⟨√((β⁻¹ - c - c) ^ 2 - 4 * (1 + β⁻¹) * (c * c)), Real.sqrt_nonneg _,
    ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hd]
    ring
  · refine h.mem_of_mem_roots ?_
    rw [hroots]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    left
    ring
  · refine h.mem_of_mem_roots ?_
    rw [hroots]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    right
    ring

/-- Real-number core of the left endpoint bound. -/
private theorem normalizedBeta_endpoint_aux {b A t : ℝ} (hb : 0 < b) (ht0 : 0 ≤ t)
    (ht2 : t ^ 2 = b ^ 2 - 4 * b * A - 4 * b * A ^ 2) (ht : t ≤ -b * (1 + 2 * A)) :
    A ≤ -1 := by
  by_contra hA
  have h1 : 1 + 2 * A ≤ 0 := by nlinarith
  nlinarith [pow_le_pow_left₀ ht0 ht 2, mul_pos hb (add_pos one_pos hb),
    mul_nonneg (neg_nonneg.2 h1) (by linarith : 0 ≤ A + 1)]

/-- A nonempty compact interval is invariant under `S_β` exactly when it contains `[-1,0]`
and is contained in the sharp normalized source domain. -/
theorem forall_isRealRootedIn_Icc_normalizedBetaTransform_iff {β A B : ℝ}
    (hβ : 0 < β) (hAB : A ≤ B) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc A B) p →
      IsRealRootedIn (Icc A B) (normalizedBetaTransform β p)) ↔
      -(1 + √(1 + β⁻¹)) / 2 ≤ A ∧ A ≤ -1 ∧
        0 ≤ B ∧ B ≤ (-1 + √(1 + β⁻¹)) / 2 := by
  refine ⟨fun h ↦ ?_, fun h p hp ↦
    hp.normalizedBetaTransform_Icc hβ h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  have hsub := (forall_splits_normalizedBetaTransform_iff hβ (Icc A B)).mp
    fun p hp ↦ (h p hp).splits
  obtain ⟨t, ht0, ht2, h1, _⟩ := exists_sqrt_mem hβ
    (h _ ((IsRealRootedIn.X_sub_C (⟨le_rfl, hAB⟩ : A ∈ Icc A B)).pow 2))
  obtain ⟨u, hu0, hu2, _, h2⟩ := exists_sqrt_mem hβ
    (h _ ((IsRealRootedIn.X_sub_C (⟨hAB, le_rfl⟩ : B ∈ Icc A B)).pow 2))
  refine ⟨(hsub ⟨le_rfl, hAB⟩).1, normalizedBeta_endpoint_aux (inv_pos.mpr hβ) ht0 ht2
    (by linarith [(le_div_iff₀ (by positivity)).mp h1.1]), ?_, (hsub ⟨hAB, le_rfl⟩).2⟩
  have := normalizedBeta_endpoint_aux (A := -1 - B) (inv_pos.mpr hβ) hu0 (by rw [hu2]; ring)
    (by linarith [(div_le_iff₀ (by positivity)).mp h2.2])
  linarith

end RealRooted
