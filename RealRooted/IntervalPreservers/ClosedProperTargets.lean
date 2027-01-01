module

import RealRooted.IntervalPreservers.ProperTargetTheorem
public import RealRooted.IntervalPreservers.Sharpness

/-!
# Closed proper targets in coefficient space

The root-limit argument of `AdmissibleClosed` needs closedness, not compactness.
Combining it with the proper-target theorem extends the closure criterion used by
`cor:rayMinimal`.
-/

open Polynomial Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The closure criterion for every closed proper real target
(`thm:minimal`, used by `cor:rayMinimal`). -/
theorem universal_iff_test_closure_closed (n : ℕ) (J : Set ℝ) (hJ : IsClosed J)
    (hproper : J ≠ Set.univ) (a b : ℝ) (hab : a < b) (hsegment : Icc a b ⊆ J)
    (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, p.val.Monic ∧ p.val.natDegree = n ∧
      ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    (∀ T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X],
      (∀ p ∈ A, Admissible J (T p)) → PreservesExactDegree n J T) ↔ TestsInClosure n A := by
  refine ⟨fun h => ?_, fun hclosure T hpass => ?_⟩
  · by_contra hclosure
    obtain ⟨T, _, _, _, hp, _, hbad⟩ := exists_complex_separator n J a b hab hsegment A hA hclosure
    exact hbad (h (T.comp (degreeLT ℂ (n + 1)).subtype) hp)
  · exact (complex_theorem_1_1_proper n J hproper T).mpr fun i j m hsum t ht =>
      admissible_on_coefficient_closure_closed n J hJ T A hpass _ (hclosure i j m hsum t ht)

end

end

end RealRooted.IntervalPreservers
