module

public import RealRooted.PositiveInverseAverage.Finite
public import RealRooted.SimpleRoots
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
# Simple roots from vanishing finite positive averages

The sharp nonconcentration hypothesis from issue #2681 admits a finite certificate:
two distinct shifts with positive weights. We exclude every square linear factor by
removing it and reweighting each average by its square. Half-open intervals on either
side of that root select too many distinct roots of the quotient. This also covers
endpoint-only averages, without a separate grid-values argument.

The source is the unpublished pencil argument in issue #2416, comment 7304885167.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*}

/-- A finite positive measure is nonconcentrated if two distinct listed shifts have
positive weights. Repeated shifts and zero weights are allowed. -/
def Nonconcentrated (w s : ι → ℝ) : Prop :=
  ∃ i j, 0 < w i ∧ 0 < w j ∧ s i ≠ s j

/-- A nonconcentrated measure on `[a,b]` has an active shift above `a`. -/
theorem Nonconcentrated.exists_shift_gt {w s : ι → ℝ} (h : Nonconcentrated w s)
    {a b : ℝ} (hs : ∀ i, s i ∈ Set.Icc a b) : ∃ i, 0 < w i ∧ a < s i := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  by_cases hai : a < s i
  · exact ⟨i, hi, hai⟩
  · have hia : s i = a := le_antisymm (le_of_not_gt hai) (hs i).1
    exact ⟨j, hj, lt_of_le_of_ne (hs j).1 (by simpa only [hia] using hij)⟩

/-- A nonconcentrated measure on `[a,b]` has an active shift below `b`. -/
theorem Nonconcentrated.exists_shift_lt {w s : ι → ℝ} (h : Nonconcentrated w s)
    {a b : ℝ} (hs : ∀ i, s i ∈ Set.Icc a b) : ∃ i, 0 < w i ∧ s i < b := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  by_cases hib : s i < b
  · exact ⟨i, hi, hib⟩
  · have hbi : s i = b := le_antisymm (hs i).2 (le_of_not_gt hib)
    exact ⟨j, hj, lt_of_le_of_ne (hs j).2 (by simpa only [hbi] using hij.symm)⟩

variable [Fintype ι]

/-- Squared distance from any single point has positive mass for a nonconcentrated finite
measure. This is the exact positivity needed after removing a double root. -/
theorem Nonconcentrated.sum_sq_pos {w s : ι → ℝ} (h : Nonconcentrated w s)
    (hw : ∀ i, 0 ≤ w i) (r x : ℝ) : 0 < ∑ i, w i * (r - s i - x) ^ 2 := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  apply sum_pos' (fun k _ => mul_nonneg (hw k) (sq_nonneg _))
  by_cases hix : r - s i - x = 0
  · refine ⟨j, mem_univ j, mul_pos hj (sq_pos_of_ne_zero ?_)⟩
    intro hjx
    exact hij (by linarith)
  · exact ⟨i, mem_univ i, mul_pos hi (sq_pos_of_ne_zero hix)⟩

/-- The left-endpoint version of the half-open zero-selection lemma. -/
theorem exists_zero_of_sum_eq_zero_Ioc {w t : ι → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, t i ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) (hzero : ∑ i, w i * f (t i) = 0)
    (hk : ∃ k, 0 < w k ∧ a < t k) : ∃ x ∈ Set.Ioc a b, f x = 0 := by
  have hfneg : ContinuousOn (fun x => f (-x)) (Set.Icc (-b) (-a)) :=
    hf.comp continuous_neg.continuousOn (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  obtain ⟨x, hx, hfx⟩ := exists_zero_of_sum_eq_zero_Ico hw
    (t := fun i => -t i) (fun i => ⟨neg_le_neg (ht i).2, neg_le_neg (ht i).1⟩)
    hfneg (by simpa only [neg_neg] using hzero) (by
      obtain ⟨k, hkw, hkt⟩ := hk
      exact ⟨k, hkw, neg_lt_neg hkt⟩)
  exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, hfx⟩

private theorem exists_zero_of_positive_mass {w t : ι → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hmass : 0 < ∑ i, w i)
    (ht : ∀ i, t i ∈ Set.Icc a b) (hf : ContinuousOn f (Set.Icc a b))
    (hzero : ∑ i, w i * f (t i) = 0) : ∃ x ∈ Set.Icc a b, f x = 0 := by
  have hconv : Convex ℝ (f '' Set.Icc a b) :=
    (isPreconnected_Icc.image f hf).convex
  have hmem := hconv.centerMass_mem (fun i (_ : i ∈ univ) => hw i) hmass
    (fun i (_ : i ∈ univ) => Set.mem_image_of_mem f (ht i))
  simp only [Finset.centerMass, smul_eq_mul, hzero, mul_zero] at hmem
  exact hmem

/-- A nonzero polynomial of degree at most `n + 1` with vanishing nonconcentrated positive
averages on `n` separated intervals has no repeated real root. The support may consist only
of the two endpoints. -/
theorem hasSimpleRoots_of_average_roots {w s : ι → ℝ} {a b : ℝ} {q : ℝ[X]} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, s i ∈ Set.Icc a b)
    (hnot : Nonconcentrated w s) (hq : q ≠ 0)
    (r : Fin n → ℝ) (hr : ∀ i, (average w s q).IsRoot (r i))
    (hgap : ∀ i j, i < j → r i - a ≤ r j - b)
    (hdegree : q.natDegree ≤ n + 1) : HasSimpleRoots q := by
  classical
  intro x hx
  have hxpos : 0 < q.rootMultiplicity x := (rootMultiplicity_pos hq).mpr hx
  by_contra hsimple
  have hx2 : 2 ≤ q.rootMultiplicity x := by lia
  obtain ⟨v, hqv⟩ := (le_rootMultiplicity_iff hq).mp hx2
  have hv : v ≠ 0 := by
    intro hv0
    exact hq (by rw [hqv, hv0, mul_zero])
  have hdeg : 2 + v.natDegree = q.natDegree := by
    rw [hqv, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero x)) hv,
      natDegree_pow, natDegree_X_sub_C]
  have hroot (i : Fin n) :
      ∃ z, z ∈ Set.Icc (r i - b) (r i - a) ∧ v.IsRoot z ∧
        (r i - a ≤ x → z < r i - a) ∧ (x ≤ r i - b → r i - b < z) := by
    let weights : ι → ℝ := fun j => w j * (r i - s j - x) ^ 2
    have hwn : ∀ j, 0 ≤ weights j := fun j => mul_nonneg (hw j) (sq_nonneg _)
    have hmass : 0 < ∑ j, weights j := hnot.sum_sq_pos hw (r i) x
    have hsample : ∀ j, r i - s j ∈ Set.Icc (r i - b) (r i - a) :=
      fun j => ⟨sub_le_sub_left (hs j).2 _, sub_le_sub_left (hs j).1 _⟩
    have hzero : ∑ j, weights j * v.eval (r i - s j) = 0 := by
      have hi := hr i
      rw [Polynomial.IsRoot.def, eval_average] at hi
      simpa only [weights, hqv, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_assoc] using hi
    by_cases hleft : r i - a ≤ x
    · obtain ⟨k, hkw, hks⟩ := hnot.exists_shift_gt hs
      have hkt : r i - s k < r i - a := sub_lt_sub_left hks _
      have hwk : 0 < weights k := mul_pos hkw (sq_pos_of_ne_zero (by linarith))
      obtain ⟨z, hz, hvz⟩ := exists_zero_of_sum_eq_zero_Ico hwn hsample
        v.continuous.continuousOn hzero ⟨k, hwk, hkt⟩
      refine ⟨z, ⟨hz.1, hz.2.le⟩, hvz, fun _ => hz.2, ?_⟩
      intro hright
      have hab : a < b := lt_of_lt_of_le hks (hs k).2
      linarith
    · by_cases hright : x ≤ r i - b
      · obtain ⟨k, hkw, hks⟩ := hnot.exists_shift_lt hs
        have hkt : r i - b < r i - s k := sub_lt_sub_left hks _
        have hwk : 0 < weights k := mul_pos hkw (sq_pos_of_ne_zero (by linarith))
        obtain ⟨z, hz, hvz⟩ := exists_zero_of_sum_eq_zero_Ioc hwn hsample
          v.continuous.continuousOn hzero ⟨k, hwk, hkt⟩
        exact ⟨z, ⟨hz.1.le, hz.2⟩, hvz, fun h => (hleft h).elim, fun _ => hz.1⟩
      · obtain ⟨z, hz, hvz⟩ := exists_zero_of_positive_mass hwn hmass hsample
          v.continuous.continuousOn hzero
        exact ⟨z, hz, hvz, fun h => (hleft h).elim, fun h => (hright h).elim⟩
  choose z hz using hroot
  have hzmono : StrictMono z := by
    intro i j hij
    by_cases hleft : r i - a ≤ x
    · exact ((hz i).2.2.1 hleft).trans_le ((hgap i j hij).trans (hz j).1.1)
    · have hright : x ≤ r j - b := (le_of_not_ge hleft).trans (hgap i j hij)
      exact ((hz i).1.2.trans (hgap i j hij)).trans_lt ((hz j).2.2.2 hright)
  have hsub : univ.val.map z ≤ v.roots := by
    apply (Multiset.le_iff_subset (univ.nodup.map hzmono.injective)).mpr
    intro y hy
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
    exact (mem_roots hv).mpr (hz i).2.1
  have hn : n ≤ v.natDegree := by
    have hcard := (Multiset.card_le_card hsub).trans (card_roots' v)
    simpa only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] using hcard
  lia

end RealRooted.PositiveInverseAverage
