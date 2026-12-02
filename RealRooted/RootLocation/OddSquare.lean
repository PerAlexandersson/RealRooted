module

public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.ProperPosition
import Mathlib.Tactic

/-!
# A square interlacing an odd-degree polynomial

For ordered roots `r₁ ≤ ⋯ ≤ r₂ₖ₊₁`, the square with roots
`r₂, r₂, r₄, r₄, …, r₂ₖ, r₂ₖ` interlaces the original polynomial. This is the odd-source
reference construction of
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial Set

namespace RealRooted

/-- Pair successive roots, leaving the last one unpaired. -/
private theorem exists_interlacing_square_root_list (J : Set ℝ) :
    ∀ xs : List ℝ, xs.Pairwise (· ≤ ·) → Odd xs.length → (∀ r ∈ xs, r ∈ J) →
      ∃ (q : ℝ[X]) (ys : List ℝ), q.Monic ∧ IsRealRootedIn J q ∧
        ys.Pairwise (· ≤ ·) ∧ (↑ys : Multiset ℝ) = (q ^ 2).roots ∧
        ys.length + 1 = xs.length ∧ ListInterlaces ys xs ∧ ∀ r ∈ ys, r ∈ xs
  | [], _, ho, _ => by simp at ho
  | [_], _, _, _ => by
    refine ⟨1, [], monic_one, IsRealRootedIn.one, by simp, ?_, rfl, trivial, by simp⟩
    simp
  | a :: b :: xs, hs, ho, hJ => by
    have hxs := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
    have hob : Odd xs.length := by
      obtain ⟨k, hk⟩ := ho
      refine ⟨k - 1, ?_⟩
      simp only [List.length_cons] at hk
      lia
    obtain ⟨q, ys, hqm, hqJ, hys, hyroot, hlen, hint, hsub⟩ :=
      exists_interlacing_square_root_list J xs hxs hob (fun r hr ↦ hJ r (by simp [hr]))
    have hb : ∀ r ∈ xs, b ≤ r := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
    have hbys : ∀ r ∈ ys, b ≤ r := fun r hr ↦ hb r (hsub r hr)
    have htail : ListInterlaces (b :: ys) (b :: xs) := by
      cases xs with
      | nil => simp at hlen
      | cons x xs => exact ⟨le_rfl, hb x (by simp), hint⟩
    refine ⟨(X - C b) * q, b :: b :: ys, (monic_X_sub_C b).mul hqm,
      (IsRealRootedIn.X_sub_C (hJ b (by simp))).mul hqJ, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨le_rfl, hbys⟩, hbys, hys⟩
    · rw [mul_pow, roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero b))
          (pow_ne_zero _ hqm.ne_zero)), ← hyroot]
      simp [roots_pow, two_smul, Multiset.cons_add]
    · exact ⟨(List.pairwise_cons.mp hs).1 b (by simp), le_rfl, htail⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub r hr))

/-- An odd-degree real-rooted polynomial has a monic square interlacer one degree lower,
with the square root rooted in the original source set. -/
theorem IsRealRootedIn.exists_monic_square_interlacer {J : Set ℝ} {p : ℝ[X]}
    (hp : IsRealRootedIn J p) (ho : Odd p.natDegree) :
    ∃ q : ℝ[X], q.Monic ∧ IsRealRootedIn J q ∧
      StrictInterl (q ^ 2) p ∧ (q ^ 2).natDegree + 1 = p.natDegree := by
  let xs := p.roots.sort (· ≤ ·)
  have hxs : (↑xs : Multiset ℝ) = p.roots := Multiset.sort_eq _ _
  have hlen : xs.length = p.natDegree := by
    simp only [xs, Multiset.length_sort, ← hp.splits.natDegree_eq_card_roots]
  obtain ⟨q, ys, hqm, hqJ, hys, hyroot, hxy, hint, _⟩ :=
    exists_interlacing_square_root_list J xs (Multiset.pairwise_sort _ _) (hlen ▸ ho)
      (fun r hr ↦ hp.mem_of_mem_roots (by rw [← hxs]; exact hr))
  have hq := hqJ.pow 2
  refine ⟨q, hqm, hqJ, ⟨⟨hq.ne_zero, hq.splits⟩, ⟨hp.ne_zero, hp.splits⟩,
    ys, xs, hys, Multiset.pairwise_sort _ _, hyroot, hxs, Or.inl ⟨hxy, hint⟩⟩, ?_⟩
  rw [hq.splits.natDegree_eq_card_roots, ← hyroot, Multiset.coe_card, hxy, hlen]

end RealRooted
