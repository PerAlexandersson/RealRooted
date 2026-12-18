module

public import RealRooted.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Multiset.Sort
public import RealRooted.Derivative.RootCounting
import RealRooted.Derivative.Algebra
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

@[expose] public section

open Polynomial Set

noncomputable section

namespace RealRooted

/-! ## Interleaving construction -/

/-- Recursively produce a root of `f'` between each consecutive pair in `rs`. -/
noncomputable def mkInterleaving (f : ℝ[X]) :
    (rs : List ℝ) → (hrs : ∀ r ∈ rs, f.IsRoot r) → List ℝ
  | [], _ | [_], _ => []
  | r₁ :: r₂ :: rest, hrs =>
    have hr₁ : f.IsRoot r₁ := hrs r₁ (.head _)
    have hr₂ : f.IsRoot r₂ := hrs r₂ (.tail _ (.head _))
    have hrest : ∀ r ∈ r₂ :: rest, f.IsRoot r :=
      List.forall_mem_of_forall_mem_cons hrs
    let s := if hlt : r₁ < r₂ then
      (exists_root_derivative_between hlt hr₁ hr₂).choose
    else r₁
    s :: mkInterleaving f (r₂ :: rest) hrest

private lemma mkInterleaving_length (f : ℝ[X]) :
    ∀ (rs : List ℝ) (hrs : ∀ r ∈ rs, f.IsRoot r),
    (mkInterleaving f rs hrs).length = rs.length - 1
  | [], _ | [_], _ => by simp [mkInterleaving]
  | _ :: r₂ :: rest, hrs => by
    simp [mkInterleaving, mkInterleaving_length f (r₂ :: rest)]

/-! ## Properties of the construction

Key change: we generalize the multiset condition to `≤` (sub-multiset)
so that the induction goes through when we drop the first element. -/

/-- Each constructed element is a root of f' in [r₁, r₂].
    Uses sub-multiset condition `≤` to handle repeated roots. -/
private lemma mkInterleaving_spec (f : ℝ[X]) :
    ∀ (rs : List ℝ) (hrs : ∀ r ∈ rs, f.IsRoot r)
      (_ : rs.Pairwise (· ≤ ·))
      (_ : (↑rs : Multiset ℝ) ≤ f.roots),
    (∀ s ∈ mkInterleaving f rs hrs, f.derivative.IsRoot s) ∧
    ListInterlaces (mkInterleaving f rs hrs) rs
  | [], _, _, _ | [_], _, _, _ => by
    refine ⟨?_, ?_⟩ <;> simp [mkInterleaving, ListInterlaces]
  | r₁ :: r₂ :: rest, hrs, hsorted, hsub => by
    have hr₁r₂ : r₁ ≤ r₂ := List.rel_of_pairwise_cons hsorted (.head _)
    have hrest : ∀ r ∈ r₂ :: rest, f.IsRoot r :=
      List.forall_mem_of_forall_mem_cons hrs
    have hsorted_tail := (List.pairwise_cons.mp hsorted).2
    have hsub_tail : (↑(r₂ :: rest) : Multiset ℝ) ≤ f.roots := by
      exact (Multiset.le_cons_self _ r₁).trans hsub
    have ih := mkInterleaving_spec f (r₂ :: rest) hrest hsorted_tail hsub_tail
    simp only [mkInterleaving]
    constructor
    · intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · split_ifs with hlt
        · grind
        · have heq : r₁ = r₂ := le_antisymm hr₁r₂ (not_lt.mp hlt)
          have hcount_list
              : 2 ≤ Multiset.count r₁ (↑(r₁ :: r₂ :: rest) : Multiset ℝ) := by
            simp [heq]
          have hcount : 2 ≤ Multiset.count r₁ f.roots :=
            le_trans hcount_list ((Multiset.le_iff_count.mp hsub) r₁)
          rw [count_roots] at hcount
          exact isRoot_derivative_of_rootMultiplicity_ge_two hcount
      · simp_all
    · refine ⟨?_, ?_, ih.2⟩
      · grind
      · grind

/-! ## Sub-multiset relation -/

/-- All elements of the interleaving of `r₁ :: rest` are ≥ r₁. -/
private lemma mkInterleaving_ge (f : ℝ[X]) :
    ∀ (r₁ : ℝ) (rest : List ℝ) (hrs : ∀ r ∈ r₁ :: rest, f.IsRoot r)
      (_ : (r₁ :: rest).Pairwise (· ≤ ·))
      (_ : (↑(r₁ :: rest) : Multiset ℝ) ≤ f.roots),
    ∀ x ∈ mkInterleaving f (r₁ :: rest) hrs, r₁ ≤ x
  | _, [], _, _, _ => by simp [mkInterleaving]
  | r₁, r₂ :: rest', hrs, hsorted, hsub => by
    intro x hx
    simp only [mkInterleaving, List.mem_cons] at hx
    have hr₁r₂ : r₁ ≤ r₂ := List.rel_of_pairwise_cons hsorted (.head _)
    rcases hx with rfl | hx
    · grind
    · have hrest : ∀ r ∈ r₂ :: rest', f.IsRoot r :=
        List.forall_mem_of_forall_mem_cons hrs
      have hsorted_tail := (List.pairwise_cons.mp hsorted).2
      have hsub_tail : (↑(r₂ :: rest') : Multiset ℝ) ≤ f.roots := by
        exact (Multiset.le_cons_self _ r₁).trans hsub
      exact le_trans hr₁r₂ (mkInterleaving_ge f r₂ rest' hrest hsorted_tail hsub_tail x hx)

/-- The sub-multiset relation: `↑ss ≤ f'.roots`. -/
private theorem mkInterleaving_sub_multiset (f : ℝ[X])
    (hdeg : 2 ≤ f.natDegree) :
    ∀ (rs : List ℝ) (hrs : ∀ r ∈ rs, f.IsRoot r)
      (_ : rs.Pairwise (· ≤ ·))
      (_ : (↑rs : Multiset ℝ) ≤ f.roots),
    -- (A) sub-multiset of f'.roots
    (↑(mkInterleaving f rs hrs) : Multiset ℝ) ≤ f.derivative.roots ∧
    -- (B) count bound for elements in rs
    (∀ a, a ∈ (↑rs : Multiset ℝ) →
      (↑(mkInterleaving f rs hrs) : Multiset ℝ).count a + 1 ≤ (↑rs : Multiset ℝ).count a)
  | [], _, _, _ | [_], _, _, _ => ⟨Multiset.zero_le _, by simp [mkInterleaving]⟩
  | r :: t :: rs, hrs, hsort, hsub => by
    have hrt : r ≤ t := List.rel_of_pairwise_cons hsort (.head _)
    have ht := List.forall_mem_of_forall_mem_cons hrs
    have htail := (List.pairwise_cons.mp hsort).2
    have hle : (↑(t :: rs) : Multiset ℝ) ≤ f.roots :=
      (Multiset.le_cons_self _ r).trans hsub
    obtain ⟨hder, hcount⟩ := mkInterleaving_sub_multiset f hdeg (t :: rs) ht htail hle
    let R : Multiset ℝ := ↑(t :: rs)
    let S : Multiset ℝ := ↑(mkInterleaving f (t :: rs) ht)
    have hR (a) (ha : a ∈ R) : t ≤ a := by
      rcases List.mem_cons.mp (Multiset.mem_coe.mp ha) with rfl | ha
      · exact le_rfl
      · exact List.rel_of_pairwise_cons htail ha
    have hS (a) (ha : a ∈ S) : t ≤ a :=
      mkInterleaving_ge f t rs ht htail hle a (Multiset.mem_coe.mp ha)
    let s := if h : r < t then
      (exists_root_derivative_between h (hrs r (.head _)) (ht t (.head _))).choose else r
    have hs : (r < s ∧ s < t) ∨ (s = r ∧ r = t) := by
      unfold s
      split_ifs with h
      · obtain ⟨h₁, h₂, _⟩ :=
          (exists_root_derivative_between h (hrs r (.head _)) (ht t (.head _))).choose_spec
        exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨rfl, le_antisymm hrt (not_lt.mp h)⟩
    change s ::ₘ S ≤ f.derivative.roots ∧
      ∀ a ∈ r ::ₘ R, (s ::ₘ S).count a + 1 ≤ (r ::ₘ R).count a
    have hb (a) (ha : a ∈ r ::ₘ R) : (s ::ₘ S).count a + 1 ≤ (r ::ₘ R).count a := by
      rw [Multiset.count_cons, Multiset.count_cons]
      by_cases h : a ∈ R
      · have hc : S.count a + 1 ≤ R.count a := hcount a h
        have := hR a h
        grind
      · have har := (Multiset.mem_cons.mp ha).resolve_right h
        have hat : a < t := lt_of_le_of_ne (har ▸ hrt) (fun e => h (by simp [R, e]))
        have hz : S.count a = 0 := Multiset.count_eq_zero.mpr fun h => hat.not_ge (hS a h)
        grind
    refine ⟨?_, hb⟩
    have hf' : f.derivative ≠ 0 := derivative_ne_zero.mpr (by lia)
    by_cases h : s ∈ S
    · have he : s = r := by have := hS s h; grind
      refine Multiset.le_iff_count.mpr fun a => ?_
      by_cases ha : a = s
      · subst a
        have hc := (hb s (Multiset.mem_cons.mpr (.inl he))).trans
          (Multiset.count_le_of_le s hsub)
        rw [count_roots] at hc ⊢
        have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f s hf'
        lia
      · rw [Multiset.count_cons, ite_eq_right ha, add_zero]
        exact Multiset.count_le_of_le a hder
    · refine (Multiset.cons_le_of_notMem h).mpr ⟨(mem_roots hf').mpr ?_, hder⟩
      exact (mkInterleaving_spec f (r :: t :: rs) hrs hsort hsub).1 s (.head _)

/-- The recursively selected witness is the penultimate entry of `ss`.
The product statement permits repeated entries and endpoint equality. -/
private lemma exists_penultimate_listInterlaces_prod_nonneg :
    ∀ {ss rs : List ℝ},
      ss.Pairwise (· ≤ ·) →
      ListInterlaces ss rs →
      2 ≤ ss.length →
      ∃ c ∈ ss, 0 ≤ (rs.map (c - ·)).prod := by
  intro ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
      cases ss with
      | nil => simp
      | cons t ts =>
          intro rs hss hint _
          cases rs with
          | nil =>
              simp [ListInterlaces] at hint
          | cons r₁ rs =>
              cases rs with
              | nil =>
                  simp [ListInterlaces] at hint
              | cons r₂ rest =>
                  obtain ⟨hr₁s, hsr₂, htail⟩ := hint
                  by_cases hts : ts = []
                  · subst ts
                    have hrest_len : rest.length = 1 := by
                      simpa using
                        (listInterlaces_cons_length_eq htail).symm
                    obtain ⟨r₃, rfl⟩ :=
                      List.length_eq_one_iff.mp hrest_len
                    change r₂ ≤ t ∧ t ≤ r₃ ∧ True at htail
                    obtain ⟨hr₂t, htr₃, _⟩ := htail
                    refine ⟨s, by simp, ?_⟩
                    simpa [mul_assoc] using
                      mul_nonneg (sub_nonneg.mpr hr₁s) (mul_nonneg_of_nonpos_of_nonpos
                        (sub_nonpos.mpr hsr₂)
                        (sub_nonpos.mpr (hsr₂.trans (hr₂t.trans htr₃))))
                  · have hss_cons := List.pairwise_cons.mp hss
                    obtain ⟨c, hc, hcprod⟩ := ih hss_cons.2 htail (by grind)
                    refine ⟨c, List.mem_cons_of_mem s hc, ?_⟩
                    simpa [List.map, List.prod_cons] using
                      mul_nonneg (sub_nonneg.mpr (hr₁s.trans (hss_cons.1 c hc))) hcprod

/-! ## Main theorem -/

/-- A nonzero degree-zero real-rooted polynomial precedes a nonzero
degree-one real-rooted polynomial. -/
lemma StrictInterl.of_degree_zero_right_of_degree_one
    {f g : ℝ[X]}
    (hf_ne : f ≠ 0) (hf_splits : f.Splits) (hg_ne : g ≠ 0) (hg_splits : g.Splits)
    (hf_deg0 : f.natDegree = 0) (hg_deg1 : g.natDegree = 1) :
    StrictInterl f g := by
  obtain ⟨r, hr_eq⟩ := Multiset.card_eq_one.mp (by
    simpa [hg_deg1] using Polynomial.splits_iff_card_roots.mp hg_splits)
  have hroots_f : f.roots = 0 := Multiset.card_eq_zero.mp (by
    simpa [hf_deg0] using Polynomial.splits_iff_card_roots.mp hf_splits)
  refine ⟨⟨hf_ne, hf_splits⟩, ⟨hg_ne, hg_splits⟩, [], [r], by simp,
    List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · simp [hroots_f]
  · simp [hr_eq]
  · exact Or.inl ⟨by simp, by simp [ListInterlaces]⟩

/-- **Derivative interlacing**: the derivative of a nonconstant real-rooted
polynomial `f` interlaces `f`. -/
theorem derivative_interlaces_of_natDegree_ne_zero {f : ℝ[X]} (hf : f.Splits)
    (hdeg : f.natDegree ≠ 0) :
    Interlaces f.derivative f := by
  obtain hdeg1 | hdeg : f.natDegree = 1 ∨ 2 ≤ f.natDegree := by lia
  · have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hdeg
    have hf'_deg : f.derivative.natDegree = 0 := by simp [f.natDegree_derivative, hdeg1]
    exact
      (StrictInterl.of_degree_zero_right_of_degree_one (derivative_ne_zero.mpr hdeg)
        (Splits.of_natDegree_eq_zero hf'_deg) hf0 hf hf'_deg hdeg1).toInterlaces (by lia)
  · set rs := f.roots.sort (· ≤ ·) with hrs_def
    have hrs_sorted : rs.Pairwise (· ≤ ·) := Multiset.pairwise_sort ..
    have hrs_multiset : (↑rs : Multiset ℝ) = f.roots := Multiset.sort_eq ..
    have hrs_length : rs.length = f.natDegree := by
      rw [hrs_def, Multiset.length_sort, Polynomial.splits_iff_card_roots.mp hf]
    have hrs_root : ∀ r ∈ rs, f.IsRoot r := by simp_all
    set ss := mkInterleaving f rs hrs_root
    have hss_length : ss.length = f.natDegree - 1 := by rw [mkInterleaving_length]; lia
    have hsub_rs : (↑rs : Multiset ℝ) ≤ f.roots := le_of_eq hrs_multiset
    have hss_interlaces := (mkInterleaving_spec f rs hrs_root hrs_sorted hsub_rs).2
    have hsub : (↑ss : Multiset ℝ) ≤ f.derivative.roots :=
      (mkInterleaving_sub_multiset f hdeg rs hrs_root hrs_sorted hsub_rs).1
    have hf'_ne : f.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by lia)
    have hf'_card : f.derivative.roots.card = f.derivative.natDegree := by
      apply le_antisymm (card_roots' _)
      calc f.derivative.natDegree
        _ = f.natDegree - 1 := f.natDegree_derivative
        _ = ss.length := hss_length.symm
        _ = (↑ss : Multiset ℝ).card := (Multiset.coe_card ss).symm
        _ ≤ f.derivative.roots.card := Multiset.card_le_card hsub
    have hss_eq : (↑ss : Multiset ℝ) = f.derivative.roots :=
      Multiset.eq_of_le_of_card_le hsub
        (le_of_eq (by rw [hf'_card, f.natDegree_derivative, ← hss_length,
          ← Multiset.coe_card]))
    have hss_sorted : ss.Pairwise (· ≤ ·) :=
      pairwise_le_of_listInterlaces ss rs hss_interlaces
    exact ⟨⟨by rintro rfl; simp at hf'_ne, hf⟩,
      ⟨hf'_ne, Polynomial.splits_iff_card_roots.mpr hf'_card⟩, by rw [f.natDegree_derivative]; lia,
      rs, ss, hrs_sorted, hss_sorted, hrs_multiset, hss_eq, hss_interlaces⟩

/-- A positive-leading splitting polynomial of degree at least four is
nonnegative at the penultimate derivative-root occurrence.

Repeated roots are retained: if the selected derivative root is also a root
of `p`, the conclusion is equality. -/
theorem exists_derivative_root_eval_nonneg_of_four_le_natDegree
    {p : ℝ[X]} (hp : p.Splits) (hp_pos : HasPosLeadingCoeff p)
    (hdeg : 4 ≤ p.natDegree) :
    ∃ c ∈ p.derivative.roots, 0 ≤ p.eval c := by
  obtain
      ⟨_, hpd, _, rs, ss, _, hss_sorted, hrs_eq, hss_eq, hint⟩ :=
    derivative_interlaces_of_natDegree_ne_zero hp (by lia)
  have hss_length : ss.length = p.derivative.natDegree := by
    rw [← Polynomial.splits_iff_card_roots.mp hpd.2, ← hss_eq, Multiset.coe_card]
  have hss_two : 2 ≤ ss.length := by
    rw [hss_length, p.natDegree_derivative]
    lia
  obtain ⟨c, hc, hcprod⟩ := exists_penultimate_listInterlaces_prod_nonneg
    hss_sorted hint hss_two
  have hc_roots : c ∈ p.derivative.roots := by simpa [← hss_eq] using hc
  refine ⟨c, hc_roots, ?_⟩
  rw [hp.eval_eq_prod_roots c, ← hrs_eq]
  exact mul_nonneg hp_pos.le hcprod

/-- The derivative of any nonconstant positive-leading real-rooted polynomial
interlaces the original polynomial, including the degree-one boundary case. -/
lemma interlaces_derivative_of_pos_natDegree
    {f : ℝ[X]}
    (hf_ne : f ≠ 0) (hf_splits : f.Splits) (hf_pos : HasPosLeadingCoeff f)
    (hdeg : 1 ≤ f.natDegree) :
    Interlaces f.derivative f := by
  by_cases hdeg1 : f.natDegree = 1
  · have hf'_pos : HasPosLeadingCoeff f.derivative := hf_pos.derivative (by lia)
    have hf'_ne : f.derivative ≠ 0 := by simp_all
    have hf'_deg0 : f.derivative.natDegree = 0 := by simp [hdeg1, f.natDegree_derivative]
    have hf'_rr : f.derivative ≠ 0 ∧ f.derivative.Splits :=
      ⟨hf'_ne, Polynomial.Splits.of_natDegree_eq_zero hf'_deg0⟩
    exact
      (StrictInterl.of_degree_zero_right_of_degree_one hf'_rr.1 hf'_rr.2 hf_ne hf_splits
        hf'_deg0 hdeg1).toInterlaces (by lia)
  · exact derivative_interlaces_of_natDegree_ne_zero hf_splits (by lia)

end RealRooted
