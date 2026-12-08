module

public import RealRooted.CommonInterleaver.RootDesc
public import RealRooted.RootLocation.Basic
import RealRooted.CommonInterleaver.RootCountCombinatorics
import Mathlib.Tactic

/-!
# Root-count bounds from a common interleaver

Equal-degree polynomials with a common interleaver have threshold counts differing by at most
one. In particular, if one is rooted in a closed interval, the other has at most one root on
each side, with multiplicity. This supplies the counting step of
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial Set

namespace RealRooted

/-- Equal-degree polynomials with a common right interleaver have lower counts differing by
at most one, including at thresholds which are roots. -/
theorem HasCommonInterleaver.card_roots_filter_le {f g : ℝ[X]}
    (h : HasCommonInterleaver [f, g]) (hdeg : g.natDegree = f.natDegree) (x : ℝ) :
    (f.roots.filter (· ≤ x)).card ≤ (g.roots.filter (· ≤ x)).card + 1 ∧
      (g.roots.filter (· ≤ x)).card ≤ (f.roots.filter (· ≤ x)).card + 1 := by
  obtain ⟨q, hq⟩ := h
  have hf := hq f (by simp)
  have hg := hq g (by simp)
  rcases hf.natDegree_eq_or_eq_succ with hd | hd
  · have hfd := sameDegreeRootCountOriented_of_strictInterl hf hd x
    have hgd := sameDegreeRootCountOriented_of_strictInterl hg (hd.trans hdeg.symm) x
    constructor <;> lia
  · have hfd := succDegreeRootCountLowerOriented_of_strictInterl hf hd x
    have hgd := succDegreeRootCountLowerOriented_of_strictInterl hg (by lia) x
    constructor <;> lia

/-- Equal-degree polynomials with a common interleaver have upper counts differing by at most
one. The counts are unnormalized, even when the polynomials are images of a degree-expanding map.
-/
theorem HasCommonInterleaver.card_roots_filter_gt {f g : ℝ[X]}
    (h : HasCommonInterleaver [f, g]) (hdeg : g.natDegree = f.natDegree) (x : ℝ) :
    (f.roots.filter (x < ·)).card ≤ (g.roots.filter (x < ·)).card + 1 ∧
      (g.roots.filter (x < ·)).card ≤ (f.roots.filter (x < ·)).card + 1 := by
  obtain ⟨q, hq⟩ := h
  have hf := hq f (by simp)
  have hg := hq g (by simp)
  have hc := (show HasCommonInterleaver [f, g] from ⟨q, hq⟩).card_roots_filter_le hdeg x
  have hfc := card_roots_filter_gt_add_le_of_splits hf.1.2 x
  have hgc := card_roots_filter_gt_add_le_of_splits hg.1.2 x
  constructor <;> lia

/-- The empirical root CDFs of equal positive-degree polynomials with a common interleaver
differ by at most the reciprocal of their degree, uniformly in the threshold. -/
theorem HasCommonInterleaver.abs_root_cdf_sub_le {f g : ℝ[X]}
    (h : HasCommonInterleaver [f, g]) (hdeg : g.natDegree = f.natDegree)
    (hpos : 0 < f.natDegree) (x : ℝ) :
    |((f.roots.filter (· ≤ x)).card : ℝ) / f.natDegree -
      ((g.roots.filter (· ≤ x)).card : ℝ) / f.natDegree| ≤ 1 / (f.natDegree : ℝ) := by
  obtain ⟨hf, hg⟩ := h.card_roots_filter_le hdeg x
  have hf' : ((f.roots.filter (· ≤ x)).card : ℝ) ≤
      (g.roots.filter (· ≤ x)).card + 1 := by exact_mod_cast hf
  have hg' : ((g.roots.filter (· ≤ x)).card : ℝ) ≤
      (f.roots.filter (· ≤ x)).card + 1 := by exact_mod_cast hg
  have habs : |((f.roots.filter (· ≤ x)).card : ℝ) -
      (g.roots.filter (· ≤ x)).card| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < f.natDegree by exact_mod_cast hpos)]
  exact div_le_div_of_nonneg_right habs (Nat.cast_nonneg _)

/-- A common-interleaver comparison with an equal-degree polynomial rooted to the left of
`v` bounds the upper exterior count by one. -/
theorem HasCommonInterleaver.card_roots_filter_gt_le_one {f g : ℝ[X]} {v : ℝ}
    (h : HasCommonInterleaver [f, g]) (hdeg : g.natDegree = f.natDegree)
    (hg : IsRealRootedIn (Iic v) g) : (f.roots.filter (v < ·)).card ≤ 1 := by
  have hz : g.roots.filter (v < ·) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro r hr
    exact not_lt.mpr (hg.mem_of_mem_roots hr)
  simpa only [hz, Multiset.card_zero, zero_add] using (h.card_roots_filter_gt hdeg v).1

/-- A common-interleaver comparison with an equal-degree polynomial rooted to the right of
`u` bounds the lower exterior count by one. -/
theorem HasCommonInterleaver.card_roots_filter_lt_le_one {f g : ℝ[X]} {u : ℝ}
    (h : HasCommonInterleaver [f, g]) (hdeg : g.natDegree = f.natDegree)
    (hg : IsRealRootedIn (Ici u) g) : (f.roots.filter (· < u)).card ≤ 1 := by
  classical
  let s := f.roots.toFinset.filter (· < u)
  by_cases hs : s.Nonempty
  · let t := s.max' hs
    have ht : t < u := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hfilter : f.roots.filter (· < u) = f.roots.filter (· ≤ t) := by
      apply Multiset.filter_congr
      intro r hr
      exact ⟨fun hru ↦ Finset.le_max' s r (by simpa [s] using And.intro hr hru),
        fun hrt ↦ hrt.trans_lt ht⟩
    have hz : g.roots.filter (· ≤ t) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro r hr hrt
      exact (not_lt.mpr (hg.mem_of_mem_roots hr)) (hrt.trans_lt ht)
    rw [hfilter]
    simpa only [hz, Multiset.card_zero, zero_add] using (h.card_roots_filter_le hdeg t).1
  · have hz : f.roots.filter (· < u) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro r hr hru
      exact hs ⟨r, by simpa [s] using And.intro hr hru⟩
    simp only [hz, Multiset.card_zero, zero_le]

end RealRooted
