module

public import RealRooted.IntervalPreservers.ProperTargetTheorem

/-!
# Proper-target criteria through a degree and on the whole ring

We apply `thm:interval` in each degree and remove arbitrary nonzero
complex input scalars. No target closedness or boundedness is required.
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The finite restriction of a full complex operator (`thm:interval`). -/
private def properRestrictOperator (n : ℕ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X] :=
  T.comp (degreeLT ℂ (n + 1)).subtype

private theorem proper_extend_restrictOperator (n : ℕ) (T : ℂ[X] →ₗ[ℂ] ℂ[X])
    (p : ℂ[X])
    (hp : p.natDegree ≤ n) : extend n (properRestrictOperator n T) p = T p := by
  let p' : degreeLT ℂ (n + 1) := ⟨p, by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)⟩
  change extend n (properRestrictOperator n T) p'.val = T p'.val
  rw [extend_coe]
  rfl

/-- The complex exact-degree implication for an operator on all polynomials
(`thm:interval`), with no assumptions on its behavior in other input degrees. -/
theorem complex_exact_degree_of_tests_proper (n : ℕ) (J : Set ℝ) (hJ : J ≠ Set.univ)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (htest : PassesTests n J T)
    (p : ℂ[X]) (hpm : p.Monic) (hpdeg : p.natDegree = n)
    (hproots : ∀ z : ℂ, p.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    Admissible J (T p) := by
  have htests : PassesTests n J (extend n (properRestrictOperator n T)) := by
    intro i j m hsum t ht
    rw [proper_extend_restrictOperator n T _ (by rw [test_natDegree, hsum])]
    exact htest i j m hsum t ht
  let p' : degreeLT ℂ (n + 1) := ⟨p, by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by rw [hpdeg]; norm_cast; lia)⟩
  exact (complex_theorem_1_1_proper n J hJ (properRestrictOperator n T)).mpr htests
    p' hpm hpdeg hproots

/-- The tests through `n` characterize complex interval-input preservation
through `n`, allowing arbitrary nonzero input scalars (`thm:interval`). -/
theorem complex_preserves_iff_tests_proper (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (n : ℕ)
    (J : Set ℝ) (hJ : J ≠ Set.univ) :
    (∀ p : ℂ[X], p.natDegree ≤ n → Admissible (Icc (0 : ℝ) 1) p →
      Admissible J (T p)) ↔
    ∀ i j m : ℕ, i + j + m ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      Admissible J (T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)) := by
  constructor
  · intro h i j m hsum t ht
    apply h _ (by rw [test_natDegree]; exact hsum)
    have htest : PassesTests (i + j + m) (Icc (0 : ℝ) 1) LinearMap.id := by
      intro a b c _ s hs
      have hr := ((RealRooted.IsRealRootedIn.X_sub_C
        (S := Icc (0 : ℝ) 1) (r := 0) (by simp)).pow a).mul
        ((RealRooted.IsRealRootedIn.X_sub_C
          (S := Icc (0 : ℝ) 1) (r := 1) (by simp)).pow b)
      have hr' := hr.mul ((RealRooted.IsRealRootedIn.X_sub_C hs).pow c)
      have h := (admissible_complexify_iff _ _).mpr (Or.inr hr')
      simpa [complexify] using h
    exact htest i j m rfl t ht
  · intro h p hp hadm
    by_cases hp0 : p = 0
    · simpa only [hp0, map_zero] using admissible_zero J
    obtain ⟨q, hqm, hqr, heq⟩ := hadm.exists_real_monic hp0
    have hqdeg : q.natDegree = p.natDegree := by
      have hdegree := congrArg natDegree heq
      rw [natDegree_smul _ (leadingCoeff_ne_zero.mpr hp0), natDegree_map] at hdegree
      exact hdegree.symm
    have htest : PassesTests q.natDegree J T := by
      intro i j m hsum t ht
      exact h i j m (by lia) t ht
    have hqad := (admissible_complexify_iff _ _).mpr (Or.inr hqr)
    have hqmapne : complexify q ≠ 0 := by simpa [complexify] using hqm.ne_zero
    have hout := complex_exact_degree_of_tests_proper q.natDegree J hJ T htest (complexify q)
      (by change (q.map Complex.ofRealHom).Monic; exact hqm.map _)
      (by change (q.map Complex.ofRealHom).natDegree = _; simp)
      (hqad.resolve_left hqmapne)
    rw [heq, map_smul]
    exact hout.smul _

/-- Testing the one-parameter family in every degree characterizes the
full complex operator (`thm:interval`, semigroup criterion when `J = [0,1]`). -/
theorem complex_preserves_all_iff_tests_proper (T : ℂ[X] →ₗ[ℂ] ℂ[X])
    (J : Set ℝ) (hJ : J ≠ Set.univ) :
    (∀ p : ℂ[X], Admissible (Icc (0 : ℝ) 1) p → Admissible J (T p)) ↔
      ∀ i j m : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        Admissible J (T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)) := by
  constructor
  · intro h i j m t ht
    exact (complex_preserves_iff_tests_proper T (i + j + m) J hJ).mp
      (fun p _ hp => h p hp) i j m le_rfl t ht
  · intro h p hp
    apply (complex_preserves_iff_tests_proper T p.natDegree J hJ).mpr
      (fun i j m _ t ht => h i j m t ht) p le_rfl hp

end

end

end RealRooted.IntervalPreservers
