module

public import RealRooted.IntervalPreservers.ComplexAffineInput

/-!
# Every nondegenerate compact source segment

We transport `thm:interval` by complex-linear affine substitution and
remove input scalars. The proper real target is unchanged.
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The one-value tests on a general compact source (`thm:interval`). -/
@[expose] def SegmentTests (n : ℕ) (a b : ℝ) (J : Set ℝ)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc a b,
    Admissible J (T ((X - C (a : ℂ)) ^ i * (X - C (b : ℂ)) ^ j * (X - C (t : ℂ)) ^ m))

/-- The tests are themselves monic, of the indicated exact degree,
and supported on the source segment (`thm:interval`). -/
theorem segmentTest_data (i j m : ℕ) (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ Icc a b) :
    let p : ℂ[X] := (X - C (a : ℂ)) ^ i * (X - C (b : ℂ)) ^ j * (X - C (t : ℂ)) ^ m
    p.Monic ∧ p.natDegree = i + j + m ∧ Admissible (Icc a b) p := by
  have hm := (((monic_X_sub_C (a : ℂ)).pow i).mul ((monic_X_sub_C (b : ℂ)).pow j)).mul
    ((monic_X_sub_C (t : ℂ)).pow m)
  have hd : ((X - C (a : ℂ)) ^ i * (X - C (b : ℂ)) ^ j *
      (X - C (t : ℂ)) ^ m).natDegree = i + j + m := by
    rw [(((monic_X_sub_C (a : ℂ)).pow i).mul ((monic_X_sub_C (b : ℂ)).pow j)).natDegree_mul
      ((monic_X_sub_C (t : ℂ)).pow m),
      ((monic_X_sub_C (a : ℂ)).pow i).natDegree_mul ((monic_X_sub_C (b : ℂ)).pow j)]
    simp
  have hr := (((IsRealRootedIn.X_sub_C (S := Icc a b) (r := a) ⟨le_rfl, hab⟩).pow i).mul
    ((IsRealRootedIn.X_sub_C (S := Icc a b) (r := b) ⟨hab, le_rfl⟩).pow j)).mul
    ((IsRealRootedIn.X_sub_C ht).pow m)
  have hc := (admissible_complexify_iff (Icc a b) _).mpr (Or.inr hr)
  refine ⟨hm, hd, ?_⟩
  simpa [complexify] using hc

/-- Theorem 1.1 on `[a,b]`, allowing arbitrary nonzero complex input
scalars and every proper real target. Degree zero and zero outputs are
included. -/
theorem complex_segment_exact_iff_tests_proper (n : ℕ) (a b : ℝ) (hab : a < b)
    (J : Set ℝ) (hJ : J ≠ Set.univ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    (∀ p : ℂ[X], p.natDegree = n → Admissible (Icc a b) p → Admissible J (T p)) ↔
      SegmentTests n a b J T := by
  constructor
  · intro h i j m hsum t ht
    have hd := segmentTest_data i j m a b t hab.le ht
    exact h _ (hd.2.1.trans hsum) hd.2.2
  · intro h p hpd hp
    by_cases hp0 : p = 0
    · simpa only [hp0, map_zero] using admissible_zero J
    have hroots := hp.resolve_left hp0
    let L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hab
    have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    let R := complexAffineInput (L : ℂ)⁻¹ (-(a : ℂ) / (L : ℂ))
    let F := complexAffineInput (L : ℂ) (a : ℂ)
    let V : ℂ[X] →ₗ[ℂ] ℂ[X] := T.comp R
    have hV : PassesTests n J V := by
      intro i j m hsum t ht
      have ht' : a + (b - a) * t ∈ Icc a b := by
        have hnn : 0 ≤ b - a := (sub_pos.mpr hab).le
        constructor <;> nlinarith [ht.1, ht.2]
      have hc := (h i j m hsum (a + (b - a) * t) ht').smul
        ((((b - a : ℝ) : ℂ)⁻¹) ^ (i + j + m))
      change Admissible J (T (complexAffineInput _ _ _))
      rw [complexAffineInput_test a b hab, map_smul]
      exact hc
    have hqdeg : (F p).natDegree = n := by
      rw [complexAffineInput_natDegree _ _ hLC, hpd]
    have hqroot : Admissible (Icc (0 : ℝ) 1) (F p) :=
      Or.inr (complexAffineInput_source_roots a b hab p hroots)
    have hout := complex_exact_degree_scalar_proper n J hJ V hV (F p) hqdeg hqroot
    change Admissible J (T (complexAffineInput (L : ℂ)⁻¹ (-(a : ℂ) / (L : ℂ))
      (complexAffineInput (L : ℂ) (a : ℂ) p))) at hout
    rwa [(complexAffineInput_inverse (L : ℂ) (a : ℂ) hLC p).1] at hout

/-- All input degrees through `N` on a general compact source segment
(`thm:interval`). -/
theorem complex_segment_through_iff_tests_proper (N : ℕ) (a b : ℝ) (hab : a < b)
    (J : Set ℝ) (hJ : J ≠ Set.univ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    (∀ p : ℂ[X], p.natDegree ≤ N → Admissible (Icc a b) p → Admissible J (T p)) ↔
      ∀ n ≤ N, SegmentTests n a b J T := by
  constructor
  · intro h n hn
    exact (complex_segment_exact_iff_tests_proper n a b hab J hJ T).mp
      (fun p hpd hp => h p (by rwa [hpd]) hp)
  · intro h p hpd hp
    exact (complex_segment_exact_iff_tests_proper p.natDegree a b hab J hJ T).mpr
      (h p.natDegree hpd) p rfl hp

/-- The full-ring criterion on a general compact source segment
(`thm:interval`). -/
theorem complex_segment_all_iff_tests_proper (a b : ℝ) (hab : a < b)
    (J : Set ℝ) (hJ : J ≠ Set.univ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    (∀ p : ℂ[X], Admissible (Icc a b) p → Admissible J (T p)) ↔
      ∀ n : ℕ, SegmentTests n a b J T := by
  constructor
  · intro h n
    exact (complex_segment_exact_iff_tests_proper n a b hab J hJ T).mp (fun p _ hp => h p hp)
  · intro h p hp
    exact (complex_segment_exact_iff_tests_proper p.natDegree a b hab J hJ T).mpr
      (h p.natDegree) p rfl hp

end

end

end RealRooted.IntervalPreservers
