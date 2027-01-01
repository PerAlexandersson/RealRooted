module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Basic.Real.Basic
public import RealRooted.Mathlib.Data.Nat.Cast.Basic
public import RealRooted.Mathlib.Data.Nat.Choose.Cast
public import RealRooted.Mathlib.Data.List.Interleave
public import RealRooted.Basic.PolynomialFacts
public import RealRooted.Basic.RootLists

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ## Polynomial interlacing -/

/-- `StrictInterl f g` (`f ≪ g`, **f is interlaced by g**): both polynomials are
    nonzero and real-rooted, `g` has the rightmost root, and either:
    - **differ-by-1**: `deg f + 1 = deg g`, roots satisfy `ListInterlaces`
    - **same-degree**: `deg f = deg g`, roots satisfy `ListAlternates`

    Here `Strict` excludes the zero-polynomial degeneracy; the root comparisons
    remain weak, so repeated and shared roots are allowed. -/
def StrictInterl (f g : ℝ[X]) : Prop := (f ≠ 0 ∧ f.Splits) ∧ (g ≠ 0 ∧ g.Splits) ∧
  ∃ (ss rs : List ℝ),
    ss.Pairwise (· ≤ ·) ∧ rs.Pairwise (· ≤ ·) ∧
    (↑ss : Multiset ℝ) = f.roots ∧ (↑rs : Multiset ℝ) = g.roots ∧
    ((ss.length + 1 = rs.length ∧ ListInterlaces ss rs) ∨
      (ss.length = rs.length ∧ ListAlternates ss rs))

private lemma listInterlaces_right_tail_ge :
    ∀ {ss rs : List ℝ} {r : ℝ}, ListInterlaces ss (r :: rs) → ∀ x ∈ rs, r ≤ x
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp [ListInterlaces] at h
  | _ :: _, [], _, _ => by simp
  | s :: ss, r₂ :: rs, r, h => by
      rcases h with ⟨hr_s, hs_r₂, htail⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans hr_s hs_r₂
      · exact (hr_s.trans hs_r₂).trans (listInterlaces_right_tail_ge htail x hx)

private lemma listInterlaces_left_ge_head :
    ∀ {ss rs : List ℝ} {r : ℝ}, ListInterlaces ss (r :: rs) → ∀ x ∈ ss, r ≤ x
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp [ListInterlaces] at h
  | s :: ss, r₂ :: rs, r, h => by
      rcases h with ⟨hr_s, hs_r₂, htail⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr_s
      · exact (hr_s.trans hs_r₂).trans (listInterlaces_left_ge_head htail x hx)

private lemma listInterlaces_not_mem_of_lt_head {u r : ℝ} {ss rs : List ℝ}
    (hur : u < r) (h : ListInterlaces ss (r :: rs)) :
    u ∉ ss ∧ u ∉ r :: rs := by
  constructor <;> intro hu
  · linarith [listInterlaces_left_ge_head h u hu]
  · rcases List.mem_cons.mp hu with hu | hu
    · exact hur.ne hu
    · linarith [listInterlaces_right_tail_ge h u hu]

private lemma listInterlaces_count_left_le_right_of_head (u : ℝ) :
    ∀ {ss rs : List ℝ}, ListInterlaces ss (u :: rs) →
      ss.count u ≤ (u :: rs).count u
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [ListInterlaces] at h
  | s :: ss, r₂ :: rs, ⟨hus, hs_r₂, htail⟩ => by
      rcases (hus.trans hs_r₂).lt_or_eq with hu | hu
      · obtain ⟨hss_no_mem, htail_no_mem⟩ := listInterlaces_not_mem_of_lt_head hu htail
        simp [List.count_cons, List.count_eq_zero.mpr htail_no_mem,
          List.count_eq_zero.mpr hss_no_mem]
        split_ifs <;> lia
      · subst hu
        have hs : u = s := le_antisymm hus hs_r₂
        subst hs
        have ih := listInterlaces_count_left_le_right_of_head u htail
        simp at ih ⊢
        lia

private theorem listInterlaces_count_right_le_left_add_one (u : ℝ) :
    ∀ {ss rs : List ℝ}, ListInterlaces ss rs → rs.count u ≤ ss.count u + 1
  | [], [], _ => by simp
  | [], [r], _ => by
      by_cases hr : r = u <;> simp [hr]
  | [], _ :: _ :: _, h => by simp [ListInterlaces] at h
  | _ :: _, [], h => by simp [ListInterlaces] at h
  | _ :: _, [_], h => by simp [ListInterlaces] at h
  | s :: ss, r₁ :: r₂ :: rs, h => by
      rcases h with ⟨hr₁s, hs_r₂, htail⟩
      have ih := listInterlaces_count_right_le_left_add_one u htail
      by_cases hu : u < r₂
      · obtain ⟨h₁, h₂⟩ := listInterlaces_not_mem_of_lt_head hu htail
        simp only [List.count_cons, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]
        split_ifs <;> lia
      · have hsu : r₁ = u → s = u := by
          rintro rfl
          linarith
        by_cases hs : s = u <;> by_cases hr₁ : r₁ = u <;> simp [hs, hr₁] at ih ⊢ <;> lia

private theorem listInterlaces_count_left_le_right_add_one (u : ℝ) :
    ∀ {ss rs : List ℝ}, ListInterlaces ss rs → ss.count u ≤ rs.count u + 1
  | [], [], _ => by simp
  | [], [_], _ => by simp
  | [], _ :: _ :: _, h => by simp [ListInterlaces] at h
  | _ :: _, [], h => by simp [ListInterlaces] at h
  | _ :: _, [_], h => by simp [ListInterlaces] at h
  | s :: ss, r₁ :: r₂ :: rs, h => by
      rcases h with ⟨hr₁s, hs_r₂, htail⟩
      have ih := listInterlaces_count_left_le_right_add_one u htail
      by_cases hu : u < r₂
      · obtain ⟨h₁, h₂⟩ := listInterlaces_not_mem_of_lt_head hu htail
        simp only [List.count_cons, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]
        split_ifs <;> lia
      · by_cases hs : s = u
        · obtain rfl : r₂ = s := by linarith
          subst hs
          have hstrong := listInterlaces_count_left_le_right_of_head _ htail
          by_cases hr₁ : r₁ = r₂ <;> simp [hr₁] at hstrong ih ⊢ <;> lia
        · by_cases hr₁ : r₁ = u <;> simp [hs, hr₁] at ih ⊢ <;> lia

private theorem listAlternates_count_bounds (u : ℝ) :
    ∀ {ss rs : List ℝ}, ListAlternates ss rs →
      ss.count u ≤ rs.count u + 1 ∧ rs.count u ≤ ss.count u + 1
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [ListAlternates] at h
  | _ :: _, [], h => by simp [ListAlternates] at h
  | s :: ss, r :: rs, h => by
      rcases h with ⟨hsr, htail⟩
      have ih := listInterlaces_count_right_le_left_add_one u htail
      refine ⟨?_, ih.trans (by simp [List.count_cons])⟩
      by_cases hs : s = u
      · rcases (hs ▸ hsr).eq_or_lt with rfl | hu
        · have := listInterlaces_count_left_le_right_of_head _ htail
          simp [hs] at this ⊢
          lia
        · obtain ⟨h₁, h₂⟩ := listInterlaces_not_mem_of_lt_head hu htail
          simp [hs, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]
      · simpa [hs] using listInterlaces_count_left_le_right_add_one u htail

/-- In proper position, the multiplicities of every real root differ by at
most one. -/
theorem StrictInterl.rootMultiplicity_bounds {f g : ℝ[X]} (h : StrictInterl f g)
    (u : ℝ) :
    f.rootMultiplicity u - 1 ≤ g.rootMultiplicity u ∧
      g.rootMultiplicity u - 1 ≤ f.rootMultiplicity u := by
  rcases h with ⟨_, _, ss, rs, _, _, hss_eq, hrs_eq, hshape⟩
  rw [← count_roots f, ← count_roots g, ← hss_eq, ← hrs_eq, Multiset.coe_count,
    Multiset.coe_count]
  rcases hshape with ⟨_, hint⟩ | ⟨_, halt⟩
  · have := listInterlaces_count_left_le_right_add_one u hint
    have := listInterlaces_count_right_le_left_add_one u hint
    lia
  · have := listAlternates_count_bounds u halt
    lia

theorem StrictInterl.natDegree_bounds {f g : ℝ[X]} (h : StrictInterl f g) :
    f.natDegree ≤ g.natDegree ∧ g.natDegree ≤ f.natDegree + 1 := by
  rcases h with ⟨hf, hg, ss, rs, _, _, hss_eq, hrs_eq, _⟩
  have hss_len := hf.2.length_eq_natDegree_of_coe_eq_roots hss_eq
  have hrs_len := hg.2.length_eq_natDegree_of_coe_eq_roots hrs_eq
  lia

/-- The proper-position relation respects degree: `StrictInterl f g` forces
`f.natDegree ≤ g.natDegree`. -/
theorem StrictInterl.natDegree_le {f g : ℝ[X]} (h : StrictInterl f g) :
    f.natDegree ≤ g.natDegree :=
  h.natDegree_bounds.1

/-- The right endpoint in `StrictInterl f g` has degree at most one more than the left
endpoint. -/
theorem StrictInterl.natDegree_le_succ {f g : ℝ[X]} (h : StrictInterl f g) :
    g.natDegree ≤ f.natDegree + 1 :=
  h.natDegree_bounds.2

/-- Proper position forces equal natural degrees or a one-degree increase. -/
theorem StrictInterl.natDegree_eq_or_eq_succ {f g : ℝ[X]} (h : StrictInterl f g) :
    g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1 := by
  have hle := h.natDegree_le
  have hle_succ := h.natDegree_le_succ
  lia

/-- A polynomial cannot be in `StrictInterl` with a right endpoint of strictly lower
degree. -/
theorem StrictInterl.not_of_right_natDegree_lt_left {f g : ℝ[X]}
    (h : StrictInterl f g) (hdeg : g.natDegree < f.natDegree) : False :=
  (not_le_of_gt hdeg) h.natDegree_le

/-- A polynomial cannot be in `StrictInterl` with a right endpoint whose degree is more
than one larger. -/
theorem StrictInterl.not_of_left_natDegree_succ_lt_right {f g : ℝ[X]}
    (h : StrictInterl f g) (hdeg : f.natDegree + 1 < g.natDegree) : False :=
  (not_le_of_gt hdeg) h.natDegree_le_succ

lemma StrictInterl.forward_of_orientation_of_succDegree
    {f g : ℝ[X]}
    (hsucc : g.natDegree = f.natDegree + 1)
    (hprec_or : StrictInterl f g ∨ StrictInterl g f) :
    StrictInterl f g := by
  rcases hprec_or with hprec | hprec
  · exact hprec
  · exact (hprec.not_of_right_natDegree_lt_left (by lia)).elim

/-- Every root of the left-hand polynomial is bounded by any common upper bound
for the roots of the right-hand polynomial in a `StrictInterl` witness. -/
theorem StrictInterl.roots_le_of_right {f g : ℝ[X]} {c : ℝ}
    (h : StrictInterl f g)
    (hg_le : ∀ r ∈ g.roots, r ≤ c) :
    ∀ r ∈ f.roots, r ≤ c := by
  intro r hr
  rcases h with ⟨-, -, ss, rs, -, -, hss_eq, hrs_eq, ⟨-, hs⟩ | ⟨-, hs⟩⟩ <;>
    simp only [← hss_eq, ← hrs_eq, Multiset.mem_coe] at hr hg_le
  · exact listInterlaces_left_le_of_right_le hs hg_le r hr
  · exact listAlternates_left_le_of_right_le hs hg_le r hr

/-- In the same-degree case, `StrictInterl f g` orders the sums of the roots. -/
theorem StrictInterl.roots_sum_le_of_sameDegree {f g : ℝ[X]}
    (h : StrictInterl f g) (hdeg : f.natDegree = g.natDegree) :
    f.roots.sum ≤ g.roots.sum := by
  obtain ⟨hf, hg, ss, rs, -, -, hss_eq, hrs_eq, ⟨hlen, -⟩ | ⟨-, halt⟩⟩ := h
  · exfalso
    lia [hf.2.length_eq_natDegree_of_coe_eq_roots hss_eq,
      hg.2.length_eq_natDegree_of_coe_eq_roots hrs_eq]
  · simpa [← hss_eq, ← hrs_eq] using listAlternates_sum_le halt

/-- For monic polynomials in same-degree proper position, the next
coefficients are ordered opposite to the root sums. -/
theorem StrictInterl.nextCoeff_le_of_sameDegree_monic {f g : ℝ[X]}
    (h : StrictInterl f g) (hf_monic : f.Monic) (hg_monic : g.Monic)
    (hdeg : f.natDegree = g.natDegree) :
    g.nextCoeff ≤ f.nextCoeff := by
  rw [h.1.2.nextCoeff_eq_neg_sum_roots_of_monic hf_monic,
    h.2.1.2.nextCoeff_eq_neg_sum_roots_of_monic hg_monic]
  exact neg_le_neg (h.roots_sum_le_of_sameDegree hdeg)

/-- In the same-degree case, a reverse `StrictInterl g f` can be flipped back to
`StrictInterl f g` once the root sums have the forward order. -/
theorem StrictInterl.of_reverse_of_roots_sum_le {f g : ℝ[X]}
    (hgf : StrictInterl g f) (hdeg : f.natDegree = g.natDegree)
    (hsum : f.roots.sum ≤ g.roots.sum) :
    StrictInterl f g := by
  rcases hgf with ⟨hg, hf, ss, rs, hss, hrs, hss_eq, hrs_eq, hshape⟩
  have hss_len := hg.2.length_eq_natDegree_of_coe_eq_roots hss_eq
  have hrs_len := hf.2.length_eq_natDegree_of_coe_eq_roots hrs_eq
  rcases hshape with ⟨hlen, _⟩ | ⟨hlen, halt⟩
  · lia
  · refine ⟨hf, hg, rs, ss, hrs, hss, hrs_eq, hss_eq, Or.inr ⟨by lia, ?_⟩⟩
    apply listAlternates_symm_of_sum_le halt
    rwa [← Multiset.sum_coe, ← Multiset.sum_coe ss, hss_eq, hrs_eq]

/-- Relaxed interlacing convention used in some recursive arguments:
`Interl f g` holds if either side is zero, or if `StrictInterl f g` holds in the
strict nonzero sense. -/
def Interl (f g : ℝ[X]) : Prop :=
  f = 0 ∨ g = 0 ∨ StrictInterl f g

/-- `Interlaces g f`: differ-by-one interlacing.  Both polynomials are nonzero and
real-rooted, `g.natDegree + 1 = f.natDegree`, and the sorted roots of `g` lie
weakly between consecutive sorted roots of `f` (`ListInterlaces`).  This is the
`StrictInterl g f` case with a one-degree increase; see
`Interlaces.toStrictInterl` and `StrictInterl.toInterlaces`. -/
def Interlaces (g f : ℝ[X]) : Prop := (f ≠ 0 ∧ f.Splits) ∧ (g ≠ 0 ∧ g.Splits) ∧
  g.natDegree + 1 = f.natDegree ∧
  ∃ (rs ss : List ℝ),
    rs.Pairwise (· ≤ ·) ∧ ss.Pairwise (· ≤ ·) ∧
    (↑rs : Multiset ℝ) = f.roots ∧
    (↑ss : Multiset ℝ) = g.roots ∧
    ListInterlaces ss rs

namespace Interlaces

/-- Differ-by-one interlacing for a quadratic whose roots lie between the
ordered roots of a cubic. -/
theorem of_quadratic_cubic_root_lists
    {g f : ℝ[X]} {a b c u v : ℝ}
    (hf_ne : f ≠ 0) (hf_splits : f.Splits)
    (hg_ne : g ≠ 0) (hg_splits : g.Splits)
    (hfdeg : f.natDegree = 3) (hgdeg : g.natDegree = 2)
    (hf_roots : f.roots = (↑[a, b, c] : Multiset ℝ))
    (hg_roots : g.roots = (↑[u, v] : Multiset ℝ))
    (hab : a ≤ b) (hbc : b ≤ c) (huv : u ≤ v)
    (hau : a ≤ u) (hub : u ≤ b) (hbv : b ≤ v) (hvc : v ≤ c) :
    Interlaces g f := by
  exact ⟨⟨hf_ne, hf_splits⟩, ⟨hg_ne, hg_splits⟩, by rw [hgdeg, hfdeg], [a, b, c], [u, v],
    by simp [hab, hbc, hab.trans hbc], by simp [huv], hf_roots.symm, hg_roots.symm,
    by simp [ListInterlaces, hau, hub, hbv, hvc]⟩

end Interlaces

/-- A **Sturm sequence** is a list of polynomials where each consecutive
    pair interlaces (differ-by-1). -/
def IsSturmSeq : List ℝ[X] → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => Interlaces q p ∧ IsSturmSeq (q :: rest)

/-- A **generalized Sturm sequence** is a list of polynomials where each
    consecutive pair satisfies the weak interlacing relation `≪`, i.e. `StrictInterl`.

    This allows either differ-by-1 interlacing or same-degree alternation at
    each step. -/
def IsGeneralizedSturmSeq : List ℝ[X] → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => StrictInterl q p ∧ IsGeneralizedSturmSeq (q :: rest)

/-! ## Interlaces → StrictInterl -/

lemma Interlaces.toStrictInterl {g f : ℝ[X]} (h : Interlaces g f) : StrictInterl g f := by
  obtain ⟨hf, hg, _, rs, ss, hrs, hss, hrs_eq, hss_eq, hint⟩ := h
  refine ⟨hg, hf, _, _, hss, hrs, hss_eq, hrs_eq, Or.inl ⟨?_, hint⟩⟩
  have := hg.2.length_eq_natDegree_of_coe_eq_roots hss_eq
  have := hf.2.length_eq_natDegree_of_coe_eq_roots hrs_eq
  lia

lemma StrictInterl.toInterlaces {g f : ℝ[X]} (h : StrictInterl g f)
    (hdeg : g.natDegree + 1 = f.natDegree) : Interlaces g f := by
  rcases h with ⟨hg, hf, ss, rs, hss, hrs, hss_eq, hrs_eq, _⟩
  refine ⟨hf, hg, hdeg, _, _, hrs, hss, hrs_eq, hss_eq, ?_⟩
  have := hg.2.length_eq_natDegree_of_coe_eq_roots hss_eq
  have := hf.2.length_eq_natDegree_of_coe_eq_roots hrs_eq
  lia

/-- `Interlaces f g` is exactly proper position together with a one-step
increase in degree. -/
theorem Interlaces.iff_strictInterl_and_natDegree {f g : ℝ[X]} :
    Interlaces f g ↔ StrictInterl f g ∧ f.natDegree + 1 = g.natDegree := by
  refine ⟨fun h ↦ ⟨h.toStrictInterl, ?_⟩, fun h ↦ h.1.toInterlaces h.2⟩
  rcases h with ⟨-, -, hdeg, -⟩
  exact hdeg

/-! ## Canonical root-list interleavings -/

lemma StrictInterl.exists_interleaves_of_succDegree {f g : ℝ[X]}
    (h : StrictInterl f g) (hdeg : g.natDegree = f.natDegree + 1) :
    ∃ ss rs : List ℝ,
      ss.length = f.natDegree ∧
      rs.length = g.natDegree ∧
      ss.length + 1 = rs.length ∧
      ss.Pairwise (· ≤ ·) ∧ rs.Pairwise (· ≤ ·) ∧
      (↑ss : Multiset ℝ) = f.roots ∧
      (↑rs : Multiset ℝ) = g.roots ∧
      List.Interleaves (fun x y : ℝ => x ≤ y) ss rs := by
  rcases h with ⟨hf, hg, ss, rs, hss, hrs, hss_eq, hrs_eq, hshape⟩
  have hss_len := hf.2.length_eq_natDegree_of_coe_eq_roots hss_eq
  have hrs_len := hg.2.length_eq_natDegree_of_coe_eq_roots hrs_eq
  refine ⟨ss, rs, hss_len, hrs_len, ?_⟩
  rcases hshape with hdiff | hsame
  · exact ⟨hdiff.1, hss, hrs, hss_eq, hrs_eq,
      interleaves_of_listInterlaces_of_length hdiff.1 hdiff.2⟩
  · exfalso
    lia

lemma StrictInterl.exists_interleaves_of_natDegree_eq {f g : ℝ[X]}
    (h : StrictInterl f g) (hdeg : f.natDegree = g.natDegree) :
    ∃ ss rs : List ℝ,
      ss.length = f.natDegree ∧
      rs.length = g.natDegree ∧
      ss.length = rs.length ∧
      ss.Pairwise (· ≤ ·) ∧ rs.Pairwise (· ≤ ·) ∧
      (↑ss : Multiset ℝ) = f.roots ∧
      (↑rs : Multiset ℝ) = g.roots ∧
      List.Interleaves (fun x y : ℝ => x ≤ y) rs ss := by
  obtain ⟨hf, hg, ss, rs, h1, h2, h3, h4, hshape⟩ := h
  have hs := hf.2.length_eq_natDegree_of_coe_eq_roots h3
  have hr := hg.2.length_eq_natDegree_of_coe_eq_roots h4
  obtain ⟨hl, ha⟩ := hshape.resolve_left fun hd => by lia
  exact ⟨ss, rs, hs, hr, hl, h1, h2, h3, h4, interleaves_of_listAlternates_of_length hl ha⟩

/-- Same-degree proper position exposes sorted root lists in its oriented
`ListAlternates` branch. -/
lemma StrictInterl.exists_listAlternates_of_natDegree_eq {f g : ℝ[X]}
    (h : StrictInterl f g) (hdeg : f.natDegree = g.natDegree) :
    ∃ ss rs : List ℝ,
      ss.Pairwise (· ≤ ·) ∧ rs.Pairwise (· ≤ ·) ∧
        (↑ss : Multiset ℝ) = f.roots ∧
        (↑rs : Multiset ℝ) = g.roots ∧ ListAlternates ss rs := by
  obtain ⟨hf, hg, ss, rs, hss, hrs, hssRoots, hrsRoots, hshape⟩ := h
  refine ⟨ss, rs, hss, hrs, hssRoots, hrsRoots, (hshape.resolve_left fun _ => ?_).2⟩
  lia [hf.2.length_eq_natDegree_of_coe_eq_roots hssRoots,
    hg.2.length_eq_natDegree_of_coe_eq_roots hrsRoots]

/-- A nonzero real-rooted polynomial is in same-degree proper position with
itself. -/
lemma StrictInterl.refl {f : ℝ[X]} (hf₀ : f ≠ 0) (hf : f.Splits) : StrictInterl f f := by
  set rs := f.roots.sort (· ≤ ·)
  have hrs_sorted : rs.Pairwise (· ≤ ·) := Multiset.pairwise_sort ..
  have hrs_eq : (↑rs : Multiset ℝ) = f.roots := Multiset.sort_eq ..
  exact ⟨⟨hf₀, hf⟩, ⟨hf₀, hf⟩, rs, rs, hrs_sorted, hrs_sorted, hrs_eq, hrs_eq,
    Or.inr ⟨by lia, listAlternates_self_of_pairwise rs hrs_sorted⟩⟩

/-- Multiplying the left polynomial in a proper-position relation by a nonzero
real scalar preserves proper position. -/
lemma StrictInterl.C_mul_left {f g : ℝ[X]} (h : StrictInterl f g) {a : ℝ} (ha : a ≠ 0) :
    StrictInterl (C a * f) g := by
  rcases h with ⟨hf, hg, ss, rs, hss, hrs, hss_eq, hrs_eq, hshape⟩
  refine ⟨?_, hg, ss, rs, hss, hrs, ?_, hrs_eq, hshape⟩
  · exact ⟨mul_ne_zero (C_ne_zero.mpr ha) hf.1, hf.2.C_mul a⟩
  · rwa [roots_C_mul _ ha]

/-- Multiplying the right polynomial in a proper-position relation by a nonzero
real scalar preserves proper position. -/
lemma StrictInterl.C_mul_right {f g : ℝ[X]} (h : StrictInterl f g) {a : ℝ} (ha : a ≠ 0) :
    StrictInterl f (C a * g) := by
  rcases h with ⟨hf, hg, ss, rs, hss, hrs, hss_eq, hrs_eq, hshape⟩
  refine ⟨hf, ?_, ss, rs, hss, hrs, hss_eq, ?_, hshape⟩
  · exact ⟨mul_ne_zero (C_ne_zero.mpr ha) hg.1, hg.2.C_mul a⟩
  · rwa [roots_C_mul _ ha]

/-- A nonzero scalar multiple of a nonzero real-rooted polynomial is in
same-degree strict proper position with that polynomial. -/
lemma StrictInterl.C_mul_self {f : ℝ[X]} (hf₀ : f ≠ 0) (hf : f.Splits) {a : ℝ}
    (ha : a ≠ 0) : StrictInterl (C a * f) f :=
  (StrictInterl.refl hf₀ hf).C_mul_left ha

lemma IsSturmSeq.toGeneralizedSturmSeq {ps : List ℝ[X]} (h : IsSturmSeq ps) :
    IsGeneralizedSturmSeq ps := by
  induction ps with grind [IsGeneralizedSturmSeq, eq_def, Interlaces.toStrictInterl]

/-- If consecutive terms of `P` interlace, then the descending lists
`L n = [P n, ..., P 0]`, given by `L 0 = [P 0]` and `L (n + 1) = P (n + 1) :: L n`,
are Sturm sequences. -/
theorem isSturmSeq_of_interlaces_succ {P : ℕ → ℝ[X]} {L : ℕ → List ℝ[X]}
    (h : ∀ n, Interlaces (P n) (P (n + 1))) (h0 : L 0 = [P 0])
    (hs : ∀ n, L (n + 1) = P (n + 1) :: L n) (n : ℕ) : IsSturmSeq (L n) := by
  induction n with
  | zero => rw [h0]; trivial
  | succ n ih =>
    rw [hs]
    cases n with
    | zero => rw [h0]; exact ⟨h 0, trivial⟩
    | succ n => rw [hs] at ih ⊢; exact ⟨h (n + 1), ih⟩

/-- The generalized Sturm version of `isSturmSeq_of_interlaces_succ`. -/
theorem isGeneralizedSturmSeq_of_strictInterl_succ {P : ℕ → ℝ[X]} {L : ℕ → List ℝ[X]}
    (h : ∀ n, StrictInterl (P n) (P (n + 1))) (h0 : L 0 = [P 0])
    (hs : ∀ n, L (n + 1) = P (n + 1) :: L n) (n : ℕ) : IsGeneralizedSturmSeq (L n) := by
  induction n with
  | zero => rw [h0]; trivial
  | succ n ih =>
    rw [hs]
    cases n with
    | zero => rw [h0]; exact ⟨h 0, trivial⟩
    | succ n => rw [hs] at ih ⊢; exact ⟨h (n + 1), ih⟩

/-- Reversed finite prefixes of a sequence with interlacing consecutive terms are Sturm
sequences. -/
theorem isSturmSeq_reverse_range_map {P : ℕ → ℝ[X]}
    (h : ∀ n, Interlaces (P n) (P (n + 1))) (n : ℕ) :
    IsSturmSeq ((List.range (n + 1)).reverse.map P) :=
  isSturmSeq_of_interlaces_succ (L := fun n ↦ (List.range (n + 1)).reverse.map P) h (by simp)
    (fun _ ↦ by simp [List.range_succ]) n

/-- Reversed finite prefixes of a sequence whose consecutive terms are in strict proper
position are generalized Sturm sequences. -/
theorem isGeneralizedSturmSeq_reverse_range_map {P : ℕ → ℝ[X]}
    (h : ∀ n, StrictInterl (P n) (P (n + 1))) (n : ℕ) :
    IsGeneralizedSturmSeq ((List.range (n + 1)).reverse.map P) :=
  isGeneralizedSturmSeq_of_strictInterl_succ (L := fun n ↦ (List.range (n + 1)).reverse.map P) h
    (by simp) (fun _ ↦ by simp [List.range_succ]) n

-- ============================================================
-- Basic lemmas
-- ============================================================

lemma StrictInterl.toInterl {f g : ℝ[X]} (h : StrictInterl f g) : Interl f g :=
  Or.inr (Or.inr h)

/-- A polynomial that splits whenever it is nonzero is zero-aware interlacing
with itself. -/
lemma Interl.refl {f : ℝ[X]} (hf : f ≠ 0 → f.Splits) : Interl f f := by
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · exact (StrictInterl.refl hf0 (hf hf0)).toInterl

lemma Interl.toStrictInterl_of_ne {f g : ℝ[X]} (h : Interl f g)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    StrictInterl f g := by
  grind [Interl]

lemma interl_zero_left (f : ℝ[X]) : Interl 0 f :=
  Or.inl rfl

lemma interl_zero_right (f : ℝ[X]) : Interl f 0 :=
  Or.inr (Or.inl rfl)

lemma interl_zero_zero : Interl (0 : ℝ[X]) 0 :=
  interl_zero_left 0

/-- Multiplying the left polynomial in a zero-aware interlacing relation by a
nonnegative scalar preserves the relation. -/
lemma Interl.C_mul_left_of_nonneg {f g : ℝ[X]} (h : Interl f g)
    {a : ℝ} (ha : 0 ≤ a) : Interl (C a * f) g := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [interl_zero_left]
  rcases h with hf0 | hg0 | hstrict
  · simp [hf0, interl_zero_left]
  · simpa [hg0] using interl_zero_right (C a * f)
  · exact (hstrict.C_mul_left ha_pos.ne').toInterl

/-- Multiplying the right polynomial in a zero-aware interlacing relation by a
nonnegative scalar preserves the relation. -/
lemma Interl.C_mul_right_of_nonneg {f g : ℝ[X]} (h : Interl f g)
    {a : ℝ} (ha : 0 ≤ a) : Interl f (C a * g) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [interl_zero_right]
  rcases h with hf0 | hg0 | hstrict
  · simpa [hf0] using interl_zero_left (C a * g)
  · simp [hg0, interl_zero_right]
  · exact (hstrict.C_mul_right ha_pos.ne').toInterl

end RealRooted
