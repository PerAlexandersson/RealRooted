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
  have h (i j m : ℕ) (hsum : i + j + m = n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (admissible_iff_poleTransform D a J ha _ (hbound (truncate n _))).mp (htest i j m hsum t ht)
  have htestS : PassesTests n (poleTarget a J) (extend n S) := by
    intro i j m hsum t ht
    rw [hS]
    exact (h i j m hsum t ht).elim Or.inl fun hd => hd.2
  have hexact : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      extend n S (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) ≠ 0 →
        (extend n S (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)).natDegree = D := by
    intro i j m hsum t ht hne
    rw [hS] at hne ⊢
    exact ((h i j m hsum t ht).resolve_left hne).1
  exact fun p hpm hpd hpr => (admissible_iff_poleTransform D a J ha (T p) (hbound p)).mpr
    (fixed_degree_tests_suffice n D (poleTarget a J) S htestS hexact p hpm hpd hpr)

/-- Theorem 1.1 for any real target with a specified omitted point,
including empty, unbounded, nonclosed and disconnected targets. -/
theorem complex_theorem_1_1_omitted_point (n : ℕ) (J : Set ℝ) (a : ℝ) (ha : a ∉ J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) :
    PreservesExactDegree n J T ↔ PassesTests n J (extend n T) :=
  ⟨PreservesExactDegree.passesTests, preservesExactDegree_of_tests_omitted_point n J a ha T⟩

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
