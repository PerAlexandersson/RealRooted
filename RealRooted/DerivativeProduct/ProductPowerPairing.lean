module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Algebra.Polynomial.Roots
/-!
# Pairing source roots in finitely many classes

Repeated roots are retained as multiset occurrences. If the image of every pair in a common
class is an admissible fixed factor, a test through the number of classes suffices: remove
pairs until at most one occurrence remains in each class.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372).
-/

public section

open Polynomial Set

namespace RealRooted

private theorem exists_pair_of_not_nodup_map {α β : Type*} (f : α → β)
    (m : Multiset α) (h : ¬ (m.map f).Nodup) :
    ∃ r s t, m = r ::ₘ s ::ₘ t ∧ f r = f s := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.nodup_zero, not_true_eq_false] at h
  | @cons r m ih =>
    by_cases hm : (m.map f).Nodup
    · have hr : f r ∈ m.map f := by
        simpa only [Multiset.map_cons, Multiset.nodup_cons, hm, and_true, not_not] using h
      obtain ⟨s, hs, hrs⟩ := Multiset.mem_map.mp hr
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hs
      exact ⟨r, s, t, congrArg (r ::ₘ ·) ht, hrs.symm⟩
    · obtain ⟨s, t, u, hu, hst⟩ := ih hm
      refine ⟨s, t, r ::ₘ u, ?_, hst⟩
      rw [hu]
      rw [Multiset.cons_swap r s, Multiset.cons_swap r t]

/-- A finite partition of the source into `n` classes reduces all input degrees to degrees at
most `n`, provided each same-class pair image is an admissible preserving factor. -/
theorem isRealRootedIn_derivProductPowMap_of_finite_partition
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {n : ℕ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (color : ℝ → Fin n)
    (hpair : ∀ r ∈ J, ∀ s ∈ J, color r = color s →
      IsRealRootedIn {x | w.eval x ≤ 0} (assocProduct a w (g - C r) (g - C s)))
    (htest : ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ n →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  have hm : ∀ m : Multiset ℝ, (∀ r ∈ m, r ∈ J) → IsRealRootedIn univ
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g
        (m.map fun r ↦ X - C r).prod) := by
    intro m
    induction m using Multiset.strongInductionOn with
    | ih m ih =>
      intro hm
      by_cases hsmall : m.card ≤ n
      · apply htest _ (IsRealRootedIn.multiset_prod_X_sub_C hm)
        simpa only [natDegree_multiset_prod_X_sub_C_eq_card] using hsmall
      · have hnot : ¬ (m.map color).Nodup := by
          intro hnodup
          have hc := Finset.card_le_univ (s := (m.map color).toFinset)
          rw [Multiset.toFinset_card_of_nodup hnodup, Multiset.card_map,
            Fintype.card_fin] at hc
          exact hsmall hc
        obtain ⟨r, s, t, rfl, hrs⟩ := exists_pair_of_not_nodup_map color m hnot
        have hr : r ∈ J := hm r (by simp)
        have hs : s ∈ J := hm s (by simp)
        have ht : ∀ x ∈ t, x ∈ J := fun x hx ↦ hm x (by simp [hx])
        have hi := ih t
          ((Multiset.lt_cons_self t s).trans (Multiset.lt_cons_self _ r)) ht
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [← mul_assoc, derivProductPowMap_mul (assocCoeff_zero _ _)
          (assocProduct_assoc ha.le hw hA),
          derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
          derivProductPowMap_X_sub_C (assocCoeff_zero _ _)]
        exact assocProduct_isRealRootedIn_univ ha hw hA (hpair r hr s hs hrs) hi
  rw [hp.splits.eq_prod_roots, linearMap_C_mul]
  exact (hm p.roots (fun r hr ↦ hp.mem_of_mem_roots hr)).C_mul
    (leadingCoeff_ne_zero.mpr hp.ne_zero)

end RealRooted
