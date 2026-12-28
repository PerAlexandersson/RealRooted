module

public import RealRooted.IntervalPreservers.ExtremeInput
import Mathlib.Data.Finset.Card

/-!
# The distinct interior factor

We separate one copy of each distinct interior input root in the proof of
`t:main`, §3 of the interval-preserver manuscript.
-/

open Polynomial Set RealRooted Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The distinct roots in the open interval used in `t:main`. -/
@[expose] def interiorRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun x => x ∈ Ioo (0 : ℝ) 1)

/-- We can remove exactly one copy of each interior root, leaving a monic
interval-rooted factor and a simple monic open-interval factor (`t:main`). -/
theorem exists_interior_factor (p : ℝ[X]) (hp : IsRealRootedIn (Icc (0 : ℝ) 1) p)
    (hm : p.Monic) :
    ∃ q g : ℝ[X], q.Monic ∧ IsRealRootedIn (Icc (0 : ℝ) 1) q ∧
      g.Monic ∧ IsRealRootedIn (Ioo (0 : ℝ) 1) g ∧ HasSimpleRoots g ∧
      p = q * g ∧ g.natDegree = (interiorRoots p).card := by
  classical
  let F := interiorRoots p
  let R := p.roots - F.val
  let q : ℝ[X] := (R.map fun x => X - C x).prod
  let g : ℝ[X] := ∏ x ∈ F, (X - C x)
  have hF : F.val ≤ p.roots := by
    apply Finset.val_le_iff_val_subset.mpr
    intro x hx
    exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have hq : IsRealRootedIn (Icc (0 : ℝ) 1) q := by
    apply IsRealRootedIn.multiset_prod_X_sub_C
    intro x hx
    exact hp.mem_of_mem_roots (Multiset.mem_of_le (tsub_le_self) hx)
  have hg : IsRealRootedIn (Ioo (0 : ℝ) 1) g := by
    apply IsRealRootedIn.prod F
    intro x hx
    exact IsRealRootedIn.X_sub_C (Finset.mem_filter.mp hx).2
  have hgm : g.Monic := monic_prod_X_sub_C id F
  have hgroots : g.roots = F.val := roots_prod_X_sub_C F
  refine ⟨q, g, monic_multisetProd_X_sub_C R, hq, hgm, hg, ?_, ?_, ?_⟩
  · apply HasSimpleRoots.of_roots_nodup hgm.ne_zero
    rw [hgroots]
    exact F.nodup
  · rw [hp.splits.eq_prod_roots_of_monic hm]
    change (p.roots.map fun x => X - C x).prod =
      (R.map fun x => X - C x).prod * (F.val.map fun x => X - C x).prod
    rw [← Multiset.prod_add, ← Multiset.map_add]
    congr 2
    exact (tsub_add_cancel_of_le hF).symm
  · rw [hg.splits.natDegree_eq_card_roots, hgroots]
    rfl

private theorem input_eq_test_of_three (t : ℝ) (u : List ℝ)
    (hu : ∀ x ∈ u, x = 0 ∨ x = 1 ∨ x = t) :
    ∃ i j m : ℕ, i + j + m = u.length ∧
      input u = X ^ i * (X - 1) ^ j * (X - C t) ^ m := by
  induction u with
  | nil => exact ⟨0, 0, 0, rfl, by simp⟩
  | cons a u ih =>
    obtain ⟨i, j, m, hlen, heq⟩ := ih (fun x hx => hu x (by simp [hx]))
    rcases hu a (by simp) with ha | ha | ha
    · refine ⟨i + 1, j, m, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, ha, heq]
      simp only [map_zero, sub_zero, pow_succ]
      ring
    · refine ⟨i, j + 1, m, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, ha, heq]
      simp only [map_one, pow_succ]
      ring
    · refine ⟨i, j, m + 1, by simp only [List.length_cons]; lia, ?_⟩
      rw [input_cons, ha, heq, pow_succ]
      ring

/-- At most one distinct interior root is exactly the test family in `t:main`. -/
theorem eq_test_of_interior_card_le_one (p : ℝ[X])
    (hp : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hm : p.Monic)
    (hcard : (interiorRoots p).card ≤ 1) :
    ∃ i j m : ℕ, i + j + m = p.natDegree ∧
      ∃ t ∈ Icc (0 : ℝ) 1, p = X ^ i * (X - 1) ^ j * (X - C t) ^ m := by
  classical
  obtain ⟨u, hlen, hu, heq⟩ := exists_input_of_monic _ p hp hm
  obtain ⟨t, ht⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ interiorRoots p, x = t := by
    by_cases hF : (interiorRoots p).Nonempty
    · obtain ⟨t, ht⟩ := hF
      exact ⟨t, ⟨(Finset.mem_filter.mp ht).2.1.le, (Finset.mem_filter.mp ht).2.2.le⟩,
        fun x hx =>
        Finset.card_le_one.mp hcard x hx t ht⟩
    · exact ⟨0, by simp, fun x hx => (hF ⟨x, hx⟩).elim⟩
  have hthree : ∀ x ∈ u, x = 0 ∨ x = 1 ∨ x = t := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    by_cases hx1 : x = 1
    · exact Or.inr (Or.inl hx1)
    apply Or.inr ∘ Or.inr
    apply ht.2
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
  obtain ⟨i, j, m, hsum, htest⟩ := input_eq_test_of_three t u hthree
  exact ⟨i, j, m, hsum.trans hlen, t, ht.1, heq.trans htest⟩

end

end

end RealRooted.IntervalPreservers
