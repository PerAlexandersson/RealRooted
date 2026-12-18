module

public import RealRooted.Basic.ProperPosition

/-!
# Canonically ordered polynomial roots

This file packages the increasing root list of a real polynomial and relates
coordinate bounds on equal-length root lists to same-degree interlacing.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The `i`th root of a polynomial, in increasing order. The default value is
irrelevant when the polynomial has the expected degree and splits. -/
noncomputable def orderedRoot (p : ℝ[X]) (n : ℕ) (i : Fin n) : ℝ :=
  (p.roots.sort (· ≤ ·)).getD i 0

/-- The `i`th ordered root is a root, when `p` has `n` roots counted with multiplicity. -/
theorem orderedRoot_mem_roots {p : ℝ[X]} {n : ℕ} (hcard : p.roots.card = n) (i : Fin n) :
    orderedRoot p n i ∈ p.roots := by
  have hi : i.val < (p.roots.sort (· ≤ ·)).length := by simp [hcard]
  rw [orderedRoot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    ← Multiset.mem_sort (· ≤ ·)]
  exact List.getElem_mem hi

/-- The `i`th ordered root is a root of a split polynomial of the corresponding degree. -/
theorem orderedRoot_isRoot_of_splits
    {p : ℝ[X]} {n : ℕ} (hp : p.Splits)
    (hdeg : p.natDegree = n) (i : Fin n) :
    p.IsRoot (orderedRoot p n i) :=
  Polynomial.isRoot_of_mem_roots <|
    orderedRoot_mem_roots (by rw [Polynomial.splits_iff_card_roots.mp hp, hdeg]) i

/-- For two nonzero, split polynomials of degree `n`, interlacing is
equivalent to the coordinate bounds on their canonically ordered roots. -/
theorem strictInterl_iff_orderedRoot_bounds
    {p q : ℝ[X]} {n : ℕ}
    (hpNe : p ≠ 0) (hpSplits : p.Splits)
    (hqNe : q ≠ 0) (hqSplits : q.Splits)
    (hpDegree : p.natDegree = n) (hqDegree : q.natDegree = n) :
    StrictInterl p q ↔
      (∀ i : Fin n, orderedRoot p n i ≤ orderedRoot q n i) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        orderedRoot q n i ≤ orderedRoot p n ⟨i.val + 1, hi⟩) := by
  constructor
  · intro h
    obtain ⟨_, _, ss, rs, hss, hrs, hss_eq, hrs_eq, hshape⟩ := h
    have hssLength : ss.length = n := by
      rw [← Multiset.coe_card, hss_eq, Polynomial.splits_iff_card_roots.mp hpSplits, hpDegree]
    have hrsLength : rs.length = n := by
      rw [← Multiset.coe_card, hrs_eq, Polynomial.splits_iff_card_roots.mp hqSplits, hqDegree]
    obtain ⟨_, halt⟩ := hshape.resolve_left (by intro hbad; lia)
    have hssCanonical : p.roots.sort (· ≤ ·) = ss := by
      rw [← hss_eq, Multiset.coe_sort]
      exact List.mergeSort_eq_self (· ≤ ·) hss
    have hrsCanonical : q.roots.sort (· ≤ ·) = rs := by
      rw [← hrs_eq, Multiset.coe_sort]
      exact List.mergeSort_eq_self (· ≤ ·) hrs
    obtain ⟨hleft, hright⟩ :=
      listAlternates_getD_bounds ss rs halt (by lia)
    constructor
    · intro i
      change (p.roots.sort (· ≤ ·)).getD i.val 0 ≤
        (q.roots.sort (· ≤ ·)).getD i.val 0
      rw [hssCanonical, hrsCanonical]
      exact hleft i.val (by lia)
    · intro i hi
      change (q.roots.sort (· ≤ ·)).getD i.val 0 ≤
        (p.roots.sort (· ≤ ·)).getD (i.val + 1) 0
      rw [hssCanonical, hrsCanonical]
      exact hright i.val (by lia)
  · rintro ⟨hleft, hright⟩
    let ss := p.roots.sort (· ≤ ·)
    let rs := q.roots.sort (· ≤ ·)
    have hssLength : ss.length = n := by
      rw [show ss = p.roots.sort (· ≤ ·) by rfl, Multiset.length_sort,
        Polynomial.splits_iff_card_roots.mp hpSplits, hpDegree]
    have hrsLength : rs.length = n := by
      rw [show rs = q.roots.sort (· ≤ ·) by rfl, Multiset.length_sort,
        Polynomial.splits_iff_card_roots.mp hqSplits, hqDegree]
    refine ⟨⟨hpNe, hpSplits⟩, ⟨hqNe, hqSplits⟩, ss, rs,
      Multiset.pairwise_sort .., Multiset.pairwise_sort .., ?_, ?_,
      Or.inr ⟨by lia, ?_⟩⟩
    · simp [ss]
    · simp [rs]
    · apply listAlternates_of_getD_bounds ss rs (by lia)
      · intro i hi
        let k : Fin n := ⟨i, by lia⟩
        simpa only [orderedRoot, ss, rs, k] using hleft k
      · intro i hi
        let k : Fin n := ⟨i, by lia⟩
        simpa only [orderedRoot, ss, rs, k] using hright k (by lia)

/-- Same-degree interlacing bounds corresponding increasing roots. -/
theorem StrictInterl.orderedRoot_le {p q : ℝ[X]} {n : ℕ}
    (h : StrictInterl p q) (hpDegree : p.natDegree = n) (hqDegree : q.natDegree = n)
    (i : Fin n) :
    orderedRoot p n i ≤ orderedRoot q n i :=
  (strictInterl_iff_orderedRoot_bounds h.1.1 h.1.2 h.2.1.1 h.2.1.2
    hpDegree hqDegree).mp h |>.1 i

/-- The two coordinate bounds for successor-degree interlacing, in the
library's increasing root order. -/
theorem Interlaces.orderedRoot_bounds_of_natDegree {g f : ℝ[X]} {n : ℕ}
    (h : Interlaces g f) (hgdeg : g.natDegree = n)
    (hfdeg : f.natDegree = n + 1) (i : Fin n) :
    orderedRoot f (n + 1) i.castSucc ≤ orderedRoot g n i ∧
      orderedRoot g n i ≤ orderedRoot f (n + 1) i.succ := by
  obtain ⟨hf, hg, _, rs, ss, hrs, hss, hrs_eq, hss_eq, hint⟩ := h
  have hrs_len : rs.length = n + 1 := by
    rw [← Multiset.coe_card, hrs_eq, Polynomial.splits_iff_card_roots.mp hf.2, hfdeg]
  have hss_len : ss.length = n := by
    rw [← Multiset.coe_card, hss_eq, Polynomial.splits_iff_card_roots.mp hg.2, hgdeg]
  have hrs_canonical : f.roots.sort (· ≤ ·) = rs := by
    rw [← hrs_eq, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) hrs
  have hss_canonical : g.roots.sort (· ≤ ·) = ss := by
    rw [← hss_eq, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) hss
  have hbounds := listInterlaces_getD_bounds ss rs hint (by lia)
  constructor
  · change (f.roots.sort (· ≤ ·)).getD i.val 0 ≤
      (g.roots.sort (· ≤ ·)).getD i.val 0
    simpa only [hrs_canonical, hss_canonical] using hbounds.1 i.val (by lia)
  · change (g.roots.sort (· ≤ ·)).getD i.val 0 ≤
      (f.roots.sort (· ≤ ·)).getD (i.val + 1) 0
    simpa only [hrs_canonical, hss_canonical] using hbounds.2 i.val (by lia)

end RealRooted
