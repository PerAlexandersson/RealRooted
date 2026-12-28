module

public import RealRooted.IntervalPreservers.FixedDegreeSufficiency
public import RealRooted.IntervalPreservers.PoleAdmissibility
import RealRooted.IntervalPreservers.AdmissibleClosed

/-!
# The exact-degree theorem for every proper real target

We apply the fixed-degree criterion after `eq:pole` and undo the output
transformation. The target is never replaced by a closure. We retain
all original compact-target declarations (`thm:interval`).
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The omitted-point argument proves sufficiency without any compactness
or closedness assumption on the target (`thm:interval`, `eq:pole`). -/
theorem preservesExactDegree_of_tests_omitted_point (n : ℕ) (J : Set ℝ) (a : ℝ) (ha : a ∉ J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (htest : PassesTests n J (extend n T)) :
    PreservesExactDegree n J T := by
  let D := (Finset.univ : Finset (Fin (n + 1))).sup
    (fun j => (T (endpointBasis n j)).natDegree)
  have hbound (p : degreeLT ℂ (n + 1)) : (T p).natDegree ≤ D := map_natDegree_le n T p
  let S : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X] :=
    (mobiusTransformLinearMap D (a : ℂ) 1 1 0).comp T
  have hS (p : ℂ[X]) : extend n S p = poleTransform D a (extend n T p) := rfl
  have htestS : PassesTests n (poleTarget a J) (extend n S) := by
    intro i j m hsum t ht
    rw [hS]
    have h := (admissible_iff_poleTransform D a J ha _ (hbound (truncate n _))).mp
      (htest i j m hsum t ht)
    rcases h with hz | hd
    · exact Or.inl hz
    · exact hd.2
  have hexact : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      extend n S (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) ≠ 0 →
        (extend n S (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)).natDegree = D := by
    intro i j m hsum t ht hne
    rw [hS] at hne ⊢
    have h := (admissible_iff_poleTransform D a J ha _ (hbound (truncate n _))).mp
      (htest i j m hsum t ht)
    exact (h.resolve_left hne).1
  intro p hpm hpd hpr
  have h := fixed_degree_tests_suffice n D (poleTarget a J) S htestS hexact p hpm hpd hpr
  apply (admissible_iff_poleTransform D a J ha (T p) (hbound p)).mpr
  exact h

/-- Theorem 1.1 for any real target with a specified omitted point,
including empty, unbounded, nonclosed and disconnected targets. -/
theorem complex_theorem_1_1_omitted_point (n : ℕ) (J : Set ℝ) (a : ℝ) (ha : a ∉ J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) :
    PreservesExactDegree n J T ↔ PassesTests n J (extend n T) := by
  constructor
  · intro h i j m hsum t ht
    let p : degreeLT ℂ (n + 1) := ⟨X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m, by
      rw [mem_degreeLT]
      exact degree_le_natDegree.trans_lt (by rw [test_natDegree, hsum]; norm_cast; lia)⟩
    rw [← show p.val = X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m from rfl, extend_coe]
    apply h p (test_monic i j m (t : ℂ)) ((test_natDegree i j m (t : ℂ)).trans hsum)
    have hr : IsRealRootedIn (Icc (0 : ℝ) 1)
        (X ^ i * (X - 1) ^ j * (X - C t) ^ m) := by
      have h0 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 0) (by simp)).pow i
      have h1 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 1) (by simp)).pow j
      simpa using (h0.mul h1).mul ((IsRealRootedIn.X_sub_C ht).pow m)
    have hadm := (admissible_complexify_iff _ _).mpr (Or.inr hr)
    have hcomplex : complexify (X ^ i * (X - 1) ^ j * (X - C t) ^ m) = p.val := by
      simp [complexify, p]
    rw [hcomplex] at hadm
    exact hadm.resolve_left (test_monic i j m (t : ℂ)).ne_zero
  · exact preservesExactDegree_of_tests_omitted_point n J a ha T

/-- The proper-target formulation of Theorem 1.1 leaves out the whole
real line and preserves the existing exact-degree predicate. -/
theorem complex_theorem_1_1_proper (n : ℕ) (J : Set ℝ) (hJ : J ≠ Set.univ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) :
    PreservesExactDegree n J T ↔ PassesTests n J (extend n T) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ J := by
    by_contra h
    push Not at h
    exact hJ (Set.eq_univ_of_forall h)
  exact complex_theorem_1_1_omitted_point n J a ha T

end

end

end RealRooted.IntervalPreservers
