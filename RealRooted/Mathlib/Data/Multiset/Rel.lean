/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.List.Forall2
import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Multiset.ZeroCons

/-!
# Additional lemmas for multiset relations

This file provides reusable lemmas for multiset relations
(heterogeneous composition is `Multiset.Rel.comp` in Tau Ceti).  It is intended for upstreaming to
`Mathlib.Data.Multiset.ZeroCons`.
-/

public section

namespace Multiset

/-- Related multisets have equally many elements satisfying corresponding predicates. -/
theorem Rel.card_filter_eq {α β : Type*} {R : α → β → Prop}
    {s : Multiset α} {t : Multiset β} (hrel : Multiset.Rel R s t)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hpred : ∀ a ∈ s, ∀ b ∈ t, R a b → (P a ↔ Q b)) :
    (s.filter P).card = (t.filter Q).card := by
  induction hrel with
  | zero => simp
  | @cons a b s t hab hrel ih =>
      have hpq : P a ↔ Q b := hpred a (by simp) b (by simp) hab
      have htail : ∀ c ∈ s, ∀ d ∈ t, R c d → (P c ↔ Q d) :=
        fun c hc d hd hcd => hpred c (by simp [hc]) d (by simp [hd]) hcd
      by_cases ha : P a
      · have hb : Q b := hpq.mp ha
        simp [ha, hb, ih htail]
      · have hb : ¬Q b := fun hb => ha (hpq.mpr hb)
        simp [ha, hb, ih htail]

private theorem rel_uncross_min_cons {α : Type*} [LinearOrder α]
    {R : α → α → Prop} {a b : α} {as bs : Multiset α}
    (huncross : ∀ {a c b d}, a ≤ c → b ≤ d → R a d → R c b →
      R a b ∧ R c d)
    (ha : ∀ c ∈ as, a ≤ c) (hb : ∀ d ∈ bs, b ≤ d)
    (hrel : Multiset.Rel R (a ::ₘ as) (b ::ₘ bs)) :
    R a b ∧ Multiset.Rel R as bs := by
  obtain ⟨d, ds, hdb, hds, heq⟩ := Multiset.rel_cons_right.mp hrel
  rcases Multiset.cons_eq_cons.mp heq with hsame | hswap
  · rcases hsame with ⟨rfl, rfl⟩
    exact ⟨hdb, hds⟩
  · rcases hswap with ⟨_, cs, has, hds'⟩
    subst as
    subst ds
    obtain ⟨c, ts, hac, hct, rfl⟩ := Multiset.rel_cons_left.mp hds
    have had : a ≤ d := ha d (by simp)
    have hbc : b ≤ c := hb c (by simp)
    obtain ⟨hab, hdc⟩ := huncross had hbc hac hdb
    exact ⟨hab, Multiset.Rel.cons hdc hct⟩

/-- A sorted multiset with head `a` and tail `as` decomposes accordingly. -/
private theorem sort_eq_cons_aux {α : Type*} [LinearOrder α] {s : Multiset α} {a : α}
    {as : List α} (hs : s.sort (· ≤ ·) = a :: as) :
    s = a ::ₘ (as : Multiset α) ∧ (∀ c ∈ (as : Multiset α), a ≤ c) ∧
      (as : Multiset α).sort (· ≤ ·) = as := by
  have hord : (a :: as).Pairwise (· ≤ ·) := hs ▸ Multiset.pairwise_sort s (· ≤ ·)
  have ha : ∀ c ∈ (as : Multiset α), a ≤ c :=
    fun c hc => (List.pairwise_cons.mp hord).1 c (by simpa using hc)
  have hsr : s = a ::ₘ (as : Multiset α) :=
    (Multiset.sort_eq s (· ≤ ·)).symm.trans (congrArg _ hs)
  refine ⟨hsr, ha, ?_⟩
  rw [hsr, Multiset.sort_cons a _ _ ha] at hs
  exact (List.cons.inj hs).2

/-- An uncrossable multiset relation pairs the corresponding sorted elements. -/
theorem Rel.forall₂_sort {α : Type*} [LinearOrder α] {R : α → α → Prop}
    (huncross : ∀ {a c b d}, a ≤ c → b ≤ d → R a d → R c b →
      R a b ∧ R c d)
    {s t : Multiset α} (hrel : Multiset.Rel R s t) :
    List.Forall₂ R (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) := by
  induction s using Multiset.strongInductionOn generalizing t with | _ s ih =>
  rcases hs : s.sort (· ≤ ·) with _ | ⟨a, as⟩
  · obtain rfl : s = 0 := (Multiset.sort_eq s _).symm.trans (congrArg _ hs)
    obtain rfl := Multiset.rel_zero_left.mp hrel
    simp
  · obtain ⟨rfl, ha, hasort⟩ := sort_eq_cons_aux hs
    rcases ht : t.sort (· ≤ ·) with _ | ⟨b, bs⟩
    · obtain rfl : t = 0 := (Multiset.sort_eq t _).symm.trans (congrArg _ ht)
      simpa using Multiset.rel_zero_right.mp hrel
    · obtain ⟨rfl, hb, hbsort⟩ := sort_eq_cons_aux ht
      obtain ⟨hab, htail⟩ := rel_uncross_min_cons huncross ha hb hrel
      exact .cons hab (by simpa [hasort, hbsort] using ih _ (Multiset.lt_cons_self _ _) htail)

end Multiset
