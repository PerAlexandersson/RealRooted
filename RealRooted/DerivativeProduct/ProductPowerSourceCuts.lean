module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import Mathlib.Topology.Order.Basic
import RealRooted.DerivativeProduct.ProductPowerPairing
import RealRooted.DerivativeProduct.ProductPowerRoots
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Source cuts and bounded-degree tests

A finite set of source cuts partitions the source into at most one more class than the
number of cuts. Equal cut counts forbid strict separation, including when a source root
is itself a cut. Pairing is by multiset occurrences, so repeated roots need no approximation.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372).
-/

public section

open Polynomial Set

namespace RealRooted

private theorem not_between_of_card_filter_eq {E : Finset ℝ} {r s : ℝ}
    (h : (E.filter (· < r)).card = (E.filter (· < s)).card) {e : ℝ} (he : e ∈ E) :
    ¬ ((r < e ∧ e < s) ∨ (s < e ∧ e < r)) := by
  classical
  suffices hh : ∀ {r s : ℝ}, r < e → e < s →
      (E.filter (· < r)).card < (E.filter (· < s)).card by
    rintro (hrs | hsr)
    · exact (hh hrs.1 hrs.2).ne h
    · exact (hh hsr.1 hsr.2).ne h.symm
  intro r s hre hes
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      ((Finset.mem_filter.mp hx).2.trans hre).trans hes⟩
  · intro heq
    have hem : e ∈ E.filter (· < r) := heq ▸ Finset.mem_filter.mpr ⟨he, hes⟩
    exact (not_lt_of_ge hre.le) (Finset.mem_filter.mp hem).2

/-- A level strictly separating two points of an interval lies in its interior. -/
theorem mem_interior_of_between_source {J : Set ℝ} (hJ : J.OrdConnected)
    {r s e : ℝ} (hr : r ∈ J) (hs : s ∈ J)
    (he : (r < e ∧ e < s) ∨ (s < e ∧ e < r)) : e ∈ interior J := by
  rcases he with he | he
  · apply mem_interior.mpr
    exact ⟨Ioo r s, fun x hx ↦ hJ.out hr hs ⟨hx.1.le, hx.2.le⟩, isOpen_Ioo, he⟩
  · apply mem_interior.mpr
    exact ⟨Ioo s r, fun x hx ↦ hJ.out hs hr ⟨hx.1.le, hx.2.le⟩, isOpen_Ioo, he⟩

/-- If pairs whose source roots are not strictly separated by a cut are admissible, tests
through `max 2 (E.card + 1)` imply preservation in every input degree. -/
theorem isRealRootedIn_derivProductPowMap_of_source_cuts
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} (E : Finset ℝ)
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hpair : ∀ r ∈ J, ∀ s ∈ J,
      (∀ e ∈ E, ¬ ((r < e ∧ e < s) ∨ (s < e ∧ e < r))) →
      IsRealRootedIn {x | w.eval x ≤ 0} (assocProduct a w (g - C r) (g - C s)))
    (htest : ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ max 2 (E.card + 1) →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  let color : ℝ → Fin (E.card + 1) := fun r ↦
    ⟨(E.filter (· < r)).card, Nat.lt_succ_of_le (Finset.card_filter_le E _)⟩
  apply isRealRootedIn_derivProductPowMap_of_finite_partition ha hw hA color
    (fun r hr s hs hrs ↦ hpair r hr s hs fun e he ↦
      not_between_of_card_filter_eq (congrArg Fin.val hrs) he)
    (fun q hq hqd ↦ htest q hq (hqd.trans (le_max_right _ _))) hp

end RealRooted
