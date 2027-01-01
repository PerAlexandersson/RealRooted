module

public import RealRooted.LiuOppositeSigns
import RealRooted.LiuOppositeSigns.RootCountRelStability
public import RealRooted.LiuOppositeSigns.NoCommonRoots
import RealRooted.RootMatchingSort
import RealRooted.LiuOppositeSigns.RootDeletion
public import RealRooted.CommonInterleaver.RootDesc

/-!
# Closure of Liu root-count compatibility

This file shows that Liu root-count compatibility, and hence Liu's left and right
root-count branches, are closed under arbitrarily small perturbations of the ordered
roots.  The compatibility closure needs no degree relation: at a threshold away from all
roots, close roots give the same root counts.  It is the ordered-root limit step used
after derivative-shift regularization.
-/

public section

namespace RealRooted
namespace LiuOppositeSigns

open Polynomial

/-- Along two entrywise `ρ`-close lists, the entries of the first list strictly above `x` and
the entries of the second list at or above `x` are equally many, provided every entry of the first
list is at distance at least `ρ` from `x`. -/
private theorem length_filter_lt_eq_length_filter_le_of_forall₂
    {xs ys : List ℝ} {x ρ : ℝ} (hfar : ∀ a ∈ xs, ρ ≤ |a - x|)
    (h : List.Forall₂ (fun a b : ℝ => |b - a| < ρ) xs ys) :
    (xs.filter (x < ·)).length = (ys.filter (x ≤ ·)).length := by
  refine (List.rel_filter (R := fun a b : ℝ => ρ ≤ |a - x| ∧ |b - a| < ρ) ?_
    ((List.forall₂_and_left _ _).2 ⟨hfar, h⟩)).length_eq
  intro a b ⟨hax, hab⟩
  rw [abs_lt] at hab
  simp only [decide_eq_true_eq]
  rcases abs_cases (a - x) with ⟨h, _⟩ | ⟨h, _⟩ <;> constructor <;> intro <;> linarith

/-- Root-count compatibility is closed under close compatible pairs: if, for every `ρ > 0`,
some compatible pair has descending root sequences entrywise `ρ`-close to those of `p` and `q`,
then `p` and `q` are compatible.  No degree relation between `p` and `q` is needed. -/
theorem RootCountCompatible.of_forall_pos_exists_close
    {p q : ℝ[X]} (hp_ne : p ≠ 0) (hq_ne : q ≠ 0)
    (hclose : ∀ ρ : ℝ, 0 < ρ →
      ∃ p' q' : ℝ[X],
        List.Forall₂ (fun x x' : ℝ => |x' - x| < ρ) (rootSeqDesc p) (rootSeqDesc p') ∧
        List.Forall₂ (fun y y' : ℝ => |y' - y| < ρ) (rootSeqDesc q) (rootSeqDesc q') ∧
        RootCountCompatible p' q') :
    RootCountCompatible p q := by
  refine RootCountCompatible.of_rootCountAbove_abs_sub_le_one_of_nonRoot hp_ne hq_ne
    fun x hpx hqx => ?_
  have hx : x ∉ ((p.roots + q.roots).toFinset : Set ℝ) := by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add, mem_roots hp_ne, mem_roots hq_ne]
    exact fun h => h.elim hpx hqx
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 (p.roots + q.roots).toFinset.finite_toSet.isClosed.isOpen_compl x hx
  obtain ⟨p', q', hpp', hqq', hcompat⟩ := hclose ρ hρ
  have hcoe (f : ℝ[X]) : (rootSeqDesc f : Multiset ℝ) = f.roots := by simp [rootSeqDesc]
  have hcount {f f' : ℝ[X]} (hf : f.roots ≤ p.roots + q.roots)
      (h : List.Forall₂ (fun a b : ℝ => |b - a| < ρ) (rootSeqDesc f) (rootSeqDesc f')) :
      (f.roots.filter (x < ·)).card = rootCountAtOrAbove f' x := by
    rw [rootCountAtOrAbove, ← hcoe f, ← hcoe f', Multiset.filter_coe, Multiset.filter_coe,
      Multiset.coe_card, Multiset.coe_card]
    refine length_filter_lt_eq_length_filter_le_of_forall₂ (fun a ha => not_lt.1 fun hlt =>
      hball (by rwa [Metric.mem_ball, Real.dist_eq]) ?_) h
    simpa using Multiset.mem_of_le hf (hcoe f ▸ Multiset.mem_coe.2 ha)
  rw [hcount (Multiset.le_add_right _ _) hpp', hcount (Multiset.le_add_left _ _) hqq']
  exact hcompat x

/-- A fixed left branch is closed under close approximations. -/
theorem LeftRootCountBranch.of_forall_pos_exists_close
    {f g : ℝ[X]} {r s : ℝ}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hr : IsLargestRoot f r) (hs : IsLargestRoot g s)
    (hclose : ∀ ρ : ℝ, 0 < ρ →
      ∃ f' g' : ℝ[X], ∃ r' s' : ℝ,
        f' ≠ 0 ∧
        g' ≠ 0 ∧
        Multiset.Rel
          (fun x x' : ℝ => |x' - x| < ρ)
          f.roots f'.roots ∧
        Multiset.Rel
          (fun y y' : ℝ => |y' - y| < ρ)
          g.roots g'.roots ∧
        LeftRootCountBranch f' g' r' s') :
    LeftRootCountBranch f g r s := by
  choose! F G R S hF hG hFF hGG hB using hclose
  refine ⟨hr, hs, ?_, RootCountCompatible.of_forall_pos_exists_close
    (hr.deleteRootFactor_ne_zero hf_ne) hg_ne fun ρ hρ => ?_⟩
  · exact le_of_forall_pos_exists_close_le fun ρ hρ => ⟨S ρ, R ρ,
      IsLargestRoot.abs_sub_lt_of_roots_rel hg_ne (hG ρ hρ) hs (hB ρ hρ).g_largest (hGG ρ hρ),
      IsLargestRoot.abs_sub_lt_of_roots_rel hf_ne (hF ρ hρ) hr (hB ρ hρ).f_largest (hFF ρ hρ),
      (hB ρ hρ).largest_ge⟩
  · refine ⟨deleteRootFactor (F ρ) (R ρ), G ρ, ?_, ?_, (hB ρ hρ).count⟩
    · simpa only [rootSeqDesc_eq_sort_ge] using forall₂_sort_ge_deleteRootFactor_of_roots_rel
        hf_ne (hF ρ hρ) hr (hB ρ hρ).f_largest (hFF ρ hρ)
    · simpa only [rootSeqDesc_eq_sort_ge] using forall₂_sort_ge_of_rel_abs_sub_lt (hGG ρ hρ)

/-- A fixed right branch is closed under close approximations. -/
theorem RightRootCountBranch.of_forall_pos_exists_close
    {f g : ℝ[X]} {r s : ℝ}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hr : IsLargestRoot f r) (hs : IsLargestRoot g s)
    (hrlt : r < s)
    (hclose : ∀ ρ : ℝ, 0 < ρ →
      ∃ f' g' : ℝ[X], ∃ r' s' : ℝ,
        f' ≠ 0 ∧
        g' ≠ 0 ∧
        Multiset.Rel
          (fun x x' : ℝ => |x' - x| < ρ)
          f.roots f'.roots ∧
        Multiset.Rel
          (fun y y' : ℝ => |y' - y| < ρ)
          g.roots g'.roots ∧
        RightRootCountBranch f' g' r' s') :
    RightRootCountBranch f g r s := by
  exact (LeftRootCountBranch.of_forall_pos_exists_close hg_ne hf_ne hs hr fun ρ hρ ↦
    let ⟨f', g', r', s', a, b, e, f, h⟩ := hclose ρ hρ
    ⟨g', f', s', r', b, a, f, e, h.toLeftBranch_symm⟩).toRightBranch_symm_of_lt hrlt

/-- Liu's disjunctive root-count branch is closed under close splitting approximations. -/
theorem RootCountBranches.of_forall_pos_exists_roots_rel
    {f g : ℝ[X]} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hf : f.Splits) (hg : g.Splits) (hno : NoCommonRoots f g)
    (hf_deg : f.natDegree ≠ 0) (hg_deg : g.natDegree ≠ 0)
    (hclose : ∀ ρ : ℝ, 0 < ρ →
      ∃ f' g' : ℝ[X],
        f' ≠ 0 ∧
        g' ≠ 0 ∧
        f'.Splits ∧
        g'.Splits ∧
        Multiset.Rel
          (fun x x' : ℝ => |x' - x| < ρ)
          f.roots f'.roots ∧
        Multiset.Rel
          (fun y y' : ℝ => |y' - y| < ρ)
          g.roots g'.roots ∧
        RootCountBranches f' g') :
    RootCountBranches f g := by
  obtain ⟨r, hr⟩ := exists_isLargestRoot hf_ne hf (Nat.pos_of_ne_zero hf_deg)
  obtain ⟨s, hs⟩ := exists_isLargestRoot hg_ne hg (Nat.pos_of_ne_zero hg_deg)
  have hne : r ≠ s := by rintro rfl; exact hno r hr.isRoot hs.isRoot
  have approx (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ f' g' : ℝ[X], ∃ r' s' : ℝ, f' ≠ 0 ∧ g' ≠ 0 ∧
        Multiset.Rel (fun x y : ℝ => |y - x| < ρ) f.roots f'.roots ∧
        Multiset.Rel (fun x y : ℝ => |y - x| < ρ) g.roots g'.roots ∧
        (r < s → RightRootCountBranch f' g' r' s') ∧
        (s < r → LeftRootCountBranch f' g' r' s') := by
    let δ := min ρ (|r - s| / 2)
    have hδ : 0 < δ := lt_min hρ (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
    obtain ⟨f', g', hf', hg', -, -, hff, hgg, r', s', hb⟩ := hclose δ hδ
    have hle : δ ≤ ρ := min_le_left _ _
    have hgap : δ ≤ |r - s| / 2 := min_le_right _ _
    refine ⟨f', g', r', s', hf', hg', hff.mono fun _ _ _ _ h => h.trans_le hle,
      hgg.mono fun _ _ _ _ h => h.trans_le hle, ?_⟩
    have hfr := hb.elim (fun h => h.f_largest) (fun h => h.f_largest)
    have hgs' := hb.elim (fun h => h.g_largest) (fun h => h.g_largest)
    have h₁ := abs_lt.mp (IsLargestRoot.abs_sub_lt_of_roots_rel hf_ne hf' hr hfr hff)
    have h₂ := abs_lt.mp (IsLargestRoot.abs_sub_lt_of_roots_rel hg_ne hg' hs hgs' hgg)
    constructor
    · intro h
      rw [abs_of_neg (sub_neg.mpr h)] at hgap
      exact hb.resolve_left fun hl => by linarith [hl.largest_ge]
    · intro h
      rw [abs_of_pos (sub_pos.mpr h)] at hgap
      exact hb.resolve_right fun hr' => by linarith [hr'.largest_lt]
  rcases lt_or_gt_of_ne hne with h | h
  · apply RootCountBranches.of_right
    apply RightRootCountBranch.of_forall_pos_exists_close hf_ne hg_ne hr hs h
    intro ρ hρ
    obtain ⟨p, q, x, y, hp, hq, hfp, hgq, hR, _⟩ := approx ρ hρ
    exact ⟨p, q, x, y, hp, hq, hfp, hgq, hR h⟩
  · apply RootCountBranches.of_left
    apply LeftRootCountBranch.of_forall_pos_exists_close hf_ne hg_ne hr hs
    intro ρ hρ
    obtain ⟨p, q, x, y, hp, hq, hfp, hgq, _, hL⟩ := approx ρ hρ
    exact ⟨p, q, x, y, hp, hq, hfp, hgq, hL h⟩

end LiuOppositeSigns
end RealRooted
