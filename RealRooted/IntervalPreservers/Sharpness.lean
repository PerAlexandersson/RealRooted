module

public import RealRooted.IntervalPreservers.ZeroDegreeSeparation
public import RealRooted.IntervalPreservers.ComplexExtension
public import RealRooted.IntervalPreservers.AdmissibleClosed

/-!
# Theorem 1.2: sharpness of the test family

We prove the coefficient-space closure characterization in `t:sharp` of
the interval-preserver manuscript. The separating operator is complex linear,
has rank at most three, and passes every other input degree. Its degree
filtration is preserved when the omitted degree is at least two.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The coefficient-space closure condition for Theorem `t:sharp`. -/
@[expose] def TestsInClosure (n : ℕ) (A : Set (degreeLT ℂ (n + 1))) : Prop :=
  ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
    (degreeLTEquiv ℂ (n + 1))
      (truncate n (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)) ∈
        closure ((degreeLTEquiv ℂ (n + 1)) '' A)

/-- The prescribed test input is real-rooted in the source interval (`t:sharp`). -/
theorem real_test_rooted (i j m : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRealRootedIn (Icc (0 : ℝ) 1) (X ^ i * (X - 1) ^ j * (X - C t) ^ m) := by
  have h0 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 0) (by simp)).pow i
  have h1 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 1) (by simp)).pow j
  simpa using (h0.mul h1).mul ((IsRealRootedIn.X_sub_C ht).pow m)

/-- Bounded complex coefficient coordinates commute with complexification
(`t:sharp`, comparison of real and complex coefficient closures). -/
theorem coefficients_complexify (n : ℕ) (p : ℝ[X]) :
    (degreeLTEquiv ℂ (n + 1)) (truncate n (complexify p)) =
      (fun k : Fin (n + 1) => (p.coeff k : ℂ)) := by
  funext k
  change (truncate n (p.map Complex.ofRealHom) : ℂ[X]).coeff k = (p.coeff k : ℂ)
  rw [truncate_coeff, coeff_map]
  rfl

/-- Failure of the closure condition supplies one complex rank-three
separator, passing the supplied family and all other degrees (`t:sharp`). -/
theorem exists_complex_separator (n : ℕ) (J : Set ℝ) (a b : ℝ)
    (hab : a < b) (hJ : Icc a b ⊆ J) (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, p.val.Monic ∧ p.val.natDegree = n ∧
      ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1)
    (hclosure : ¬ TestsInClosure n A) :
    ∃ T : ℂ[X] →ₗ[ℂ] ℂ[X], Module.rank ℂ T.range ≤ 3 ∧
      (∀ p : ℂ[X], (T p).natDegree ≤ 2) ∧
      (2 ≤ n → ∀ p : ℂ[X], (T p).natDegree ≤ p.natDegree) ∧
      (∀ p ∈ A, Admissible J (T p.val)) ∧
      (∀ p : ℂ[X], p.Monic → p.natDegree ≠ n →
        (∀ z : ℂ, p.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) →
        Admissible J (T p)) ∧
      ¬ PreservesExactDegree n J (T.comp (degreeLT ℂ (n + 1)).subtype) := by
  classical
  change ¬ ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
    (degreeLTEquiv ℂ (n + 1))
      (truncate n (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)) ∈
        closure ((degreeLTEquiv ℂ (n + 1)) '' A) at hclosure
  push Not at hclosure
  obtain ⟨i, j, m, hlen, t, ht, hmiss⟩ := hclosure
  let E : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℂ) := fun v k => (v k : ℂ)
  have hE : Continuous E := continuous_pi fun k =>
    Complex.continuous_ofReal.comp (continuous_apply k)
  let K := E ⁻¹' closure ((degreeLTEquiv ℂ (n + 1)) '' A)
  have hK : IsClosed K := isClosed_closure.preimage hE
  let p₀ : ℝ[X] := X ^ i * (X - 1) ^ j * (X - C t) ^ m
  have hmaptest : complexify p₀ = X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m := by
    simp [p₀, complexify]
  have hmissR : (fun k : Fin (n + 1) => p₀.coeff k) ∉ K := by
    intro h
    apply hmiss
    rw [← hmaptest, coefficients_complexify]
    exact h
  obtain ⟨S, _, hSdeg, hSfilt, hSpass, hSother, hSbad⟩ :=
    exists_global_separator_all_degrees n i j m hlen t J a b hab hJ K hK hmissR
  let T := complexExtension S
  have hTreal (p : ℝ[X]) : T (complexify p) = complexify (S p) :=
    complexExtension_complexify S p
  have hrepr (p : ℂ[X]) (hpm : p.Monic)
      (hpI : ∀ z : ℂ, p.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
      ∃ q : ℝ[X], q.Monic ∧ IsRealRootedIn (Icc (0 : ℝ) 1) q ∧ p = complexify q ∧
        q.natDegree = p.natDegree := by
    obtain ⟨q, hqm, hqr, heq⟩ :=
      (show Admissible (Icc (0 : ℝ) 1) p from Or.inr hpI).exists_real_monic hpm.ne_zero
    have hpq : p = complexify q := by
      change p = q.map Complex.ofRealHom
      simpa only [hpm.leadingCoeff, one_smul] using heq
    refine ⟨q, hqm, hqr, hpq, ?_⟩
    rw [hpq]
    change q.natDegree = (q.map Complex.ofRealHom).natDegree
    simp
  refine ⟨T, complexExtension_rank_le_three S hSdeg,
    complexExtension_degree_le S 2 hSdeg,
    fun hn => complexExtension_filtration S (hSfilt hn), ?_, ?_, ?_⟩
  · intro p hpA
    obtain ⟨hpm, hpd, hpI⟩ := hA p hpA
    obtain ⟨q, hqm, hqr, hpq, hqd⟩ := hrepr p.val hpm hpI
    obtain ⟨u, hu, huI⟩ := exists_tupleInput n q hqr hqm (hqd.trans hpd)
    have hpv : p = truncate n (complexify q) := by
      rw [← hpq, truncate_coe]
    have hKu : tupleCoefficients n u ∈ K := by
      change (fun k : Fin (n + 1) => ((tupleInput u).coeff k : ℂ)) ∈
        closure ((degreeLTEquiv ℂ (n + 1)) '' A)
      rw [hu, ← coefficients_complexify, ← hpv]
      exact subset_closure (mem_image_of_mem _ hpA)
    rw [hpq, hTreal]
    apply (admissible_complexify_iff J _).mpr
    exact Or.inr (hu ▸ hSpass u huI hKu)
  · intro p hpm hpd hpI
    obtain ⟨q, hqm, hqr, hpq, hqd⟩ := hrepr p hpm hpI
    rw [hpq, hTreal]
    apply (admissible_complexify_iff J _).mpr
    exact hSother q hqm (by rwa [hqd]) hqr
  · intro hpres
    let p : degreeLT ℂ (n + 1) := ⟨complexify p₀, by
      rw [mem_degreeLT]
      change (p₀.map Complex.ofRealHom).degree < (n + 1 : ℕ)
      rw [degree_map_eq_of_injective Complex.ofRealHom.injective]
      apply degree_le_natDegree.trans_lt
      rw [show p₀.natDegree = n by exact (test_natDegree i j m t).trans hlen]
      exact_mod_cast Nat.lt_succ_self n⟩
    have hpr : Admissible (Icc (0 : ℝ) 1) (complexify p₀) :=
      (admissible_complexify_iff _ _).mpr (Or.inr (real_test_rooted i j m t ht))
    have hpm : (complexify p₀).Monic := (test_monic i j m t).map _
    have hpd : (complexify p₀).natDegree = n := by
      change (p₀.map Complex.ofRealHom).natDegree = n
      rw [natDegree_map]
      exact (test_natDegree i j m t).trans hlen
    have h := hpres p hpm hpd (hpr.resolve_left hpm.ne_zero)
    change Admissible J (T (complexify p₀)) at h
    rw [hTreal] at h
    exact not_admissible_complexify_of_not_splits J (S p₀) hSbad h

/-- Theorem 1.2 (`t:sharp`): a family tests every complex operator exactly
when its coefficient-space closure contains the prescribed family. The
necessity already holds when only rank-three operators are tested. -/
theorem rank_three_universal_iff_test_closure (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (a b : ℝ) (hab : a < b) (hsegment : Icc a b ⊆ J)
    (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, p.val.Monic ∧ p.val.natDegree = n ∧
      ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    (∀ T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X], Module.rank ℂ T.range ≤ 3 →
      (∀ p ∈ A, Admissible J (T p)) → PreservesExactDegree n J T) ↔ TestsInClosure n A := by
  constructor
  · intro huniv
    by_contra hclosure
    obtain ⟨T, hrank, _, _, hpass, _, hbad⟩ :=
      exists_complex_separator n J a b hab hsegment A hA hclosure
    have hr : Module.rank ℂ (T.comp (degreeLT ℂ (n + 1)).subtype).range ≤ 3 := by
      have hsub : (T.comp (degreeLT ℂ (n + 1)).subtype).range ≤ T.range := by
        rintro q ⟨p, rfl⟩
        exact LinearMap.mem_range_self T p.val
      exact (Submodule.rank_mono hsub).trans hrank
    exact hbad (huniv _ hr hpass)
  · intro hclosure T _ hpass
    exact preservesExactDegree_of_test_closure n J hJ T A hpass hclosure

/-- The unrestricted-operator version of Theorem 1.2 (`t:sharp`). -/
theorem universal_iff_test_closure (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (a b : ℝ) (hab : a < b) (hsegment : Icc a b ⊆ J)
    (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, p.val.Monic ∧ p.val.natDegree = n ∧
      ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    (∀ T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X],
      (∀ p ∈ A, Admissible J (T p)) → PreservesExactDegree n J T) ↔ TestsInClosure n A := by
  constructor
  · intro h
    exact (rank_three_universal_iff_test_closure n J hJ a b hab hsegment A hA).mp
      (fun T _ hpass => h T hpass)
  · intro hclosure T hpass
    exact preservesExactDegree_of_test_closure n J hJ T A hpass hclosure

/-- The all-degree version of Theorem 1.2 (`t:sharp`), already necessary
for operators whose range has dimension at most three. -/
theorem rank_three_all_degree_universal_iff_closure (J : Set ℝ) (hJ : IsCompact J)
    (a b : ℝ) (hab : a < b) (hsegment : Icc a b ⊆ J)
    (A : ∀ n : ℕ, Set (degreeLT ℂ (n + 1)))
    (hA : ∀ n : ℕ, ∀ p ∈ A n, p.val.Monic ∧ p.val.natDegree = n ∧
      ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    (∀ T : ℂ[X] →ₗ[ℂ] ℂ[X], Module.rank ℂ T.range ≤ 3 →
      (∀ n : ℕ, ∀ p ∈ A n, Admissible J (T p.val)) →
      ∀ n : ℕ, PreservesExactDegree n J (T.comp (degreeLT ℂ (n + 1)).subtype)) ↔
        ∀ n : ℕ, TestsInClosure n (A n) := by
  constructor
  · intro huniv n
    by_contra hclosure
    obtain ⟨T, hrank, _, _, hpass, hother, hbad⟩ :=
      exists_complex_separator n J a b hab hsegment (A n) (hA n) hclosure
    apply hbad
    apply huniv T hrank
    intro m p hp
    by_cases hmn : m = n
    · subst m
      exact hpass p hp
    · obtain ⟨hpm, hpd, hpI⟩ := hA m p hp
      exact hother p.val hpm (by rwa [hpd]) hpI
  · intro hclosure T _ hpass n
    exact preservesExactDegree_of_test_closure n J hJ
      (T.comp (degreeLT ℂ (n + 1)).subtype) (A n) (hpass n) (hclosure n)

end

end

end RealRooted.IntervalPreservers
