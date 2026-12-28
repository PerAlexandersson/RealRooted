module

public import RealRooted.IntervalPreservers.InteriorFactor

/-!
# Two interior values as a product family

We identify `EE_(n,2)` from `def:tests` with the four-factor family in
`lem:moveZero` and `cor:twoValues`, including absent interior values.
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The four-factor input is monic (`def:tests`). -/
theorem twoValue_monic {K : Type*} [Field K] (a b i j : ℕ) (s t : K) :
    (X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j).Monic :=
  (test_monic a b i s).mul ((monic_X_sub_C t).pow j)

/-- Its exact degree is the sum of all four multiplicities (`def:tests`). -/
theorem twoValue_natDegree {K : Type*} [Field K] (a b i j : ℕ) (s t : K) :
    (X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j).natDegree = a + b + i + j := by
  rw [(test_monic a b i s).natDegree_mul ((monic_X_sub_C t).pow j), test_natDegree]
  simp

/-- The four-factor input has all roots in the source interval (`def:tests`). -/
theorem twoValue_rooted (a b i j : ℕ) (s t : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRealRootedIn (Icc (0 : ℝ) 1)
      (X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j) := by
  have h0 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 0) (by simp)).pow a
  have h1 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 1) (by simp)).pow b
  simpa only [C_0, sub_zero, C_1] using
    ((h0.mul h1).mul ((IsRealRootedIn.X_sub_C hs).pow i)).mul
      ((IsRealRootedIn.X_sub_C ht).pow j)

private theorem input_eq_four (s t : ℝ) (u : List ℝ)
    (hu : ∀ x ∈ u, x = 0 ∨ x = 1 ∨ x = s ∨ x = t) :
    ∃ a b i j : ℕ, a + b + i + j = u.length ∧
      input u = X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j := by
  induction u with
  | nil => exact ⟨0, 0, 0, 0, rfl, by simp⟩
  | cons x u ih =>
    obtain ⟨a, b, i, j, hlen, heq⟩ := ih (fun y hy => hu y (by simp [hy]))
    rcases hu x (by simp) with h | h | h | h
    · refine ⟨a + 1, b, i, j, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, h, heq]
      simp only [C_0, sub_zero, pow_succ]
      ring
    · refine ⟨a, b + 1, i, j, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, h, heq]
      simp only [C_1, pow_succ]
      ring
    · refine ⟨a, b, i + 1, j, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, h, heq, pow_succ]
      ring
    · refine ⟨a, b, i, j + 1, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, h, heq, pow_succ]
      ring

/-- At most two distinct interior roots give the displayed test family
with both parameters in the closed interval (`lem:moveZero`). -/
theorem eq_twoValue_of_interior_card_le_two (p : ℝ[X])
    (hp : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hm : p.Monic)
    (hcard : (interiorRoots p).card ≤ 2) :
    ∃ a b i j : ℕ, a + b + i + j = p.natDegree ∧
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        p = X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j := by
  classical
  let F := interiorRoots p
  have hFmem (x : ℝ) (hx : x ∈ F) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(Finset.mem_filter.mp hx).2.1.le, (Finset.mem_filter.mp hx).2.2.le⟩
  obtain ⟨s, hs, t, ht, hcover⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ F, x = s ∨ x = t := by
    by_cases hF : F.Nonempty
    · obtain ⟨s, hs⟩ := hF
      have hecard : (F.erase s).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hs]
        exact Nat.sub_le_sub_right hcard 1
      by_cases he : (F.erase s).Nonempty
      · obtain ⟨t, ht⟩ := he
        refine ⟨s, hFmem s hs, t, hFmem t (Finset.mem_of_mem_erase ht), fun x hx => ?_⟩
        by_cases hxs : x = s
        · exact Or.inl hxs
        · exact Or.inr (Finset.card_le_one.mp hecard x (Finset.mem_erase.mpr ⟨hxs, hx⟩) t ht)
      · refine ⟨s, hFmem s hs, s, hFmem s hs, fun x hx => ?_⟩
        by_cases hxs : x = s
        · exact Or.inl hxs
        · exact (he ⟨x, Finset.mem_erase.mpr ⟨hxs, hx⟩⟩).elim
    · exact ⟨0, by simp, 0, by simp, fun x hx => (hF ⟨x, hx⟩).elim⟩
  obtain ⟨u, hlen, hu, heq⟩ := exists_input_of_monic _ p hp hm
  have hfour : ∀ x ∈ u, x = 0 ∨ x = 1 ∨ x = s ∨ x = t := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    by_cases hx1 : x = 1
    · exact Or.inr (Or.inl hx1)
    apply Or.inr ∘ Or.inr
    apply hcover x
    apply Finset.mem_filter.mpr
    refine ⟨?_, lt_of_le_of_ne (hu x hx).1 (Ne.symm hx0),
      lt_of_le_of_ne (hu x hx).2 hx1⟩
    apply Multiset.mem_toFinset.mpr
    apply (p.mem_roots hm.ne_zero).mpr
    rw [heq]
    change (input u).eval x = 0
    rw [input, eval_list_prod]
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    refine ⟨X - C x, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    simp
  obtain ⟨a, b, i, j, hsum, hproduct⟩ := input_eq_four s t u hfour
  exact ⟨a, b, i, j, hsum.trans hlen, s, hs, t, ht, heq.trans hproduct⟩

end

end

end RealRooted.IntervalPreservers
