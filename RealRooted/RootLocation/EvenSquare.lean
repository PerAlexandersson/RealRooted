module

public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.ProperPosition
import Mathlib.Tactic

/-!
# A square alternating with an even-degree polynomial

For ordered roots `r₁ ≤ ⋯ ≤ r₂ₖ`, the square with roots `r₂, r₂, r₄, r₄, …, r₂ₖ, r₂ₖ`
alternates with the original polynomial. All its roots remain in the source set, including
repeated roots and boundary roots. This is the rounded reference of
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial Set

namespace RealRooted

/-- Insert a left endpoint before the right list of an alternating pair. -/
private theorem listInterlaces_cons_of_alternates {xs ys : List ℝ} {a : ℝ}
    (h : ListAlternates xs ys) (hlen : xs.length = ys.length)
    (ha : ∀ x ∈ xs, a ≤ x) : ListInterlaces xs (a :: ys) := by
  cases xs with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    trivial
  | cons x xs =>
    cases ys with
    | nil => simp at hlen
    | cons y ys => exact ⟨ha x (by simp), h.1, h.2⟩

/-- Pair successive roots and repeat the right member of each pair. -/
private theorem exists_square_root_list (J : Set ℝ) :
    ∀ xs : List ℝ, xs.Pairwise (· ≤ ·) → Even xs.length → (∀ r ∈ xs, r ∈ J) →
      ∃ (q : ℝ[X]) (ys : List ℝ), q.Monic ∧ IsRealRootedIn J q ∧
        ys.Pairwise (· ≤ ·) ∧ (↑ys : Multiset ℝ) = (q ^ 2).roots ∧
        xs.length = ys.length ∧ ListAlternates xs ys ∧ ∀ r ∈ ys, r ∈ xs
  | [], _, _, _ =>
    ⟨1, [], monic_one, IsRealRootedIn.one, by simp, by simp, rfl, trivial, by simp⟩
  | [a], _, he, _ => by simp at he
  | a :: b :: xs, hs, he, hJ => by
    obtain ⟨hb, hxs⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp hs).2
    obtain ⟨q, ys, hqm, hqJ, hys, hyroot, hlen, halt, hsub⟩ :=
      exists_square_root_list J xs hxs (by simpa [Nat.even_add_one] using he)
        (fun r hr ↦ hJ r (by simp [hr]))
    have hbys : ∀ r ∈ ys, b ≤ r := fun r hr ↦ hb r (hsub r hr)
    refine ⟨(X - C b) * q, b :: b :: ys, (monic_X_sub_C b).mul hqm,
      (IsRealRootedIn.X_sub_C (hJ b (by simp))).mul hqJ, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · simpa [List.pairwise_cons, hys] using hbys
    · rw [mul_pow, roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero b))
        (pow_ne_zero _ hqm.ne_zero)), ← hyroot]
      simp [roots_pow, two_smul, Multiset.cons_add]
    · exact ⟨(List.pairwise_cons.mp hs).1 b (by simp), le_rfl, le_rfl,
        listInterlaces_cons_of_alternates halt hlen hb⟩
    · intro r hr
      simp only [List.mem_cons] at hr ⊢
      rcases hr with rfl | rfl | hr <;> simp [*]

/-- Every even-degree real-rooted polynomial has an alternating monic square of the same
degree, with its square root rooted in the original source set. -/
theorem IsRealRootedIn.exists_monic_square_strictInterl {J : Set ℝ} {p : ℝ[X]}
    (hp : IsRealRootedIn J p) (he : Even p.natDegree) :
    ∃ q : ℝ[X], q.Monic ∧ IsRealRootedIn J q ∧
      StrictInterl p (q ^ 2) ∧ (q ^ 2).natDegree = p.natDegree := by
  let xs := p.roots.sort (· ≤ ·)
  have hxs : (↑xs : Multiset ℝ) = p.roots := Multiset.sort_eq _ _
  have hlen : xs.length = p.natDegree := by
    simp only [xs, Multiset.length_sort, ← hp.splits.natDegree_eq_card_roots]
  obtain ⟨q, ys, hqm, hqJ, hys, hyroot, hxy, halt, _⟩ := exists_square_root_list J xs
    (Multiset.pairwise_sort _ _) (hlen ▸ he) (fun r hr ↦ hp.mem_of_mem_roots (by
      rw [← hxs]
      exact hr))
  have hq := hqJ.pow 2
  refine ⟨q, hqm, hqJ, ⟨⟨hp.ne_zero, hp.splits⟩, ⟨hq.ne_zero, hq.splits⟩,
    xs, ys, Multiset.pairwise_sort _ _, hys, hxs, hyroot, Or.inr ⟨hxy, halt⟩⟩, ?_⟩
  rw [hq.splits.natDegree_eq_card_roots, ← hyroot, Multiset.coe_card, ← hxy, hlen]

end RealRooted
