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
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp
    (Finset.val_le_iff_val_subset.mpr fun x hx =>
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1 :
      (interiorRoots p).val ≤ p.roots)
  have hgm := monic_prod_X_sub_C id (interiorRoots p)
  have hgroots := roots_prod_X_sub_C (interiorRoots p)
  refine ⟨(R.map fun x => X - C x).prod, ∏ x ∈ interiorRoots p, (X - C x),
    monic_multisetProd_X_sub_C R, ?_, hgm, ?_, ?_, ?_, ?_⟩
  · exact IsRealRootedIn.multiset_prod_X_sub_C fun x hx =>
      hp.mem_of_mem_roots (hR ▸ Multiset.mem_add.2 (Or.inr hx))
  · exact IsRealRootedIn.prod _ fun x hx =>
      IsRealRootedIn.X_sub_C (Finset.mem_filter.mp hx).2
  · exact HasSimpleRoots.of_roots_nodup hgm.ne_zero (hgroots ▸ (interiorRoots p).nodup)
  · conv_lhs => rw [hp.splits.eq_prod_roots_of_monic hm, hR]
    rw [Multiset.map_add, Multiset.prod_add, mul_comm]
    rfl
  · exact natDegree_finsetProd_X_sub_C_eq_card _ id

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
  have hmem : ∀ x ∈ u, x ≠ 0 → x ≠ 1 → x ∈ interiorRoots p := fun x hx hx0 hx1 =>
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((p.mem_roots hm.ne_zero).mpr (by
      simp [heq, input, eval_list_prod, List.prod_eq_zero_iff, hx])),
      lt_of_le_of_ne (hu x hx).1 hx0.symm, lt_of_le_of_ne (hu x hx).2 hx1⟩
  obtain ⟨t, ht, hthree⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ u, x = 0 ∨ x = 1 ∨ x = t := by
    by_cases h : ∃ x ∈ u, x ≠ 0 ∧ x ≠ 1
    · obtain ⟨t, htu, ht0, ht1⟩ := h
      refine ⟨t, hu t htu, fun x hx => ?_⟩
      by_cases h0 : x = 0
      · exact Or.inl h0
      by_cases h1 : x = 1
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr (Finset.card_le_one.mp hcard x (hmem x hx h0 h1) t
        (hmem t htu ht0 ht1)))
    · exact ⟨0, by simp, fun x hx => by_contra fun hc => h ⟨x, hx, by tauto, by tauto⟩⟩
  obtain ⟨i, j, m, hsum, htest⟩ := input_eq_test_of_three t u hthree
  exact ⟨i, j, m, hsum.trans hlen, t, ht, heq.trans htest⟩

end

end

end RealRooted.IntervalPreservers
