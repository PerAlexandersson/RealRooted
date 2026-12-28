module

public import RealRooted.IntervalPreservers.RealInputs

/-! # The source-segment products in `thm:interval` -/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Source-segment test products are monic (`thm:interval`). -/
theorem segmentTest_monic {K : Type*} [Field K] (i j m : ℕ) (a b t : K) :
    ((X - C a) ^ i * (X - C b) ^ j * (X - C t) ^ m).Monic :=
  (((monic_X_sub_C a).pow i).mul ((monic_X_sub_C b).pow j)).mul ((monic_X_sub_C t).pow m)

/-- Their exact degree is the sum of the multiplicities (`thm:interval`). -/
theorem segmentTest_natDegree {K : Type*} [Field K] (i j m : ℕ) (a b t : K) :
    ((X - C a) ^ i * (X - C b) ^ j * (X - C t) ^ m).natDegree = i + j + m := by
  rw [(((monic_X_sub_C a).pow i).mul ((monic_X_sub_C b).pow j)).natDegree_mul
    ((monic_X_sub_C t).pow m),
    ((monic_X_sub_C a).pow i).natDegree_mul ((monic_X_sub_C b).pow j)]
  simp

/-- The real source-segment products are supported on the original
closed interval (`thm:interval`). -/
theorem real_segmentTest_rooted (i j m : ℕ) (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ Icc a b) :
    IsRealRootedIn (Icc a b) ((X - C a) ^ i * (X - C b) ^ j * (X - C t) ^ m) :=
  (((IsRealRootedIn.X_sub_C (S := Icc a b) (r := a) ⟨le_rfl, hab⟩).pow i).mul
    ((IsRealRootedIn.X_sub_C (S := Icc a b) (r := b) ⟨hab, le_rfl⟩).pow j)).mul
    ((IsRealRootedIn.X_sub_C ht).pow m)

end

end

end RealRooted.IntervalPreservers
